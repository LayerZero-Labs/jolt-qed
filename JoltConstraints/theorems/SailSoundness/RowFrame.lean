import JoltConstraints.theorems.SailSoundness.SourceBlock
import JoltConstraints.theorems.nextpc_frame
import JoltConstraints.theorems.execution_facts
import JoltConstraints.theorems.DeviceFrame

open Sail Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
  LeanRV64D LeanRV64D.Functions

set_option autoImplicit false

noncomputable section

namespace SailRowFrame

theorem rows_preserve {R : SailJoltState → SailJoltState → Prop} (refl : ∀ s, R s s)
    (trans : ∀ s t u, R s t → R t u → R s u)
    (row : ∀ i, StatePreservation.Preserves R (JoltISA.execInstr i)) :
    ∀ (instrs : List JoltISA.Instr) (s t : SailJoltState), RowsRun instrs s t → R s t
  | [], s, t, runs => by rw [show t = s from runs]; exact refl s
  | i :: rest, s, t, ⟨advice, middle, step, runs⟩ =>
    trans s middle t (row _ s middle _ step) (rows_preserve refl trans row rest middle t runs)

def SailKept (a b : SailState) : Prop :=
  ∀ r, r ∉ joltSailRegisters → b.regs.get? r = a.regs.get? r

def Kept (s t : SailJoltState) : Prop := SailKept s.sail t.sail

theorem kept_refl (s : SailJoltState) : Kept s s := fun _ _ => rfl

theorem kept_trans (s t u : SailJoltState) (h : Kept s t) (k : Kept t u) : Kept s u :=
  fun r hr => (k r hr).trans (h r hr)

theorem insert_kept (a : SailState) (reg : Register) (v : RegisterType reg)
    (mem : reg ∈ joltSailRegisters) : SailKept a { a with regs := a.regs.insert reg v } :=
  fun _ hr => System.extDHashMap_get?_insert_of_ne _ _ (fun same => hr (same ▸ mem))

theorem lift_kept {α : Type} {m : SailM α} (keeps : StatePreservation.Preserves SailKept m) :
    StatePreservation.Preserves Kept (liftSail m) :=
  StatePreservation.liftSail_rule (fun _ _ h => h) keeps

theorem readReg_kept (r : Register) :
    StatePreservation.Preserves Kept (liftSail (LeanRV64D.readReg r)) :=
  lift_kept fun sail after v runs => by
    rw [readReg_pure r sail v after runs]
    exact fun _ _ => rfl

theorem arch_pc_kept : StatePreservation.Preserves Kept (liftSail (get_arch_pc ())) :=
  lift_kept fun sail after v runs => by
    unfold get_arch_pc at runs
    rw [readReg_pure Register.PC sail v after runs]
    exact fun _ _ => rfl

theorem writeNext_kept (v : BitVec 64) :
    StatePreservation.Preserves Kept (liftSail (LeanRV64D.writeReg Register.nextPC v)) :=
  lift_kept fun sail after _ runs => by
    cases runs
    exact insert_kept sail Register.nextPC v (by simp [joltSailRegisters])

theorem jump_kept (target : BitVec 64) :
    StatePreservation.Preserves Kept (liftSail (jump_to target)) :=
  lift_kept fun sail after result runs => by
    rcases jump_to_shape target sail after result runs with same | written
    · rw [same]
      exact fun _ _ => rfl
    · rw [written]
      exact insert_kept sail _ _ (by simp [joltSailRegisters])

theorem wX_update_regs_kept (rd : regidx) (v : BitVec 64)
    (regs : Std.ExtDHashMap Register RegisterType) (r : Register) (hr : r ∉ joltSailRegisters) :
    (wX_update_regs rd v regs).get? r = regs.get? r := by
  obtain ⟨index⟩ := rd
  have small : index.toNat < 32 := index.isLt
  unfold wX_update_regs
  dsimp only
  generalize index.toNat = number at small ⊢
  interval_cases number
  all_goals first
    | rfl
    | exact System.extDHashMap_get?_insert_of_ne _ _
        (fun same => hr (same ▸ by simp [joltSailRegisters]))

theorem read_kept (src : JoltISA.Src) : StatePreservation.Preserves Kept (JoltISA.readSrc src) := by
  intro s t value h
  obtain ⟨rfl, _⟩ := lookup_readSrc_value src s t value h
  exact kept_refl _

theorem write_kept (dst : JoltISA.Dst) (v : BitVec 64) :
    StatePreservation.Preserves Kept (JoltISA.writeDst dst v) := by
  cases dst with
  | xreg rd =>
    exact lift_kept fun sail after _ runs => by
      rw [wX_bits_eq_stateAfterWrite rd v sail after runs]
      exact fun r hr => wX_update_regs_kept rd v sail.regs r hr
  | vreg vr =>
    intro s t result h
    simp only [JoltISA.writeDst, writeVReg] at h
    split at h
    · cases h
    · cases h
      exact kept_refl _

theorem load_kept (addr : BitVec 64) :
    StatePreservation.Preserves Kept (JoltISA.Mmu.load_doubleword addr) := by
  intro s t v h
  rw [JoltISA.Mmu.load_doubleword_state h]
  exact kept_refl _

theorem store_kept (addr value : BitVec 64) :
    StatePreservation.Preserves Kept (JoltISA.Mmu.store_doubleword addr value) := by
  intro s t v h r _
  rw [(JoltISA.Mmu.store_doubleword_regs h).1]

theorem halt_kept (kind : JoltHaltKind) :
    StatePreservation.Preserves Kept (modify (JoltISA.recordHalt kind) : JoltMonad Unit) :=
  StatePreservation.modify_rule _ (fun _ _ _ => rfl)

theorem row_kept (i : JoltISA.Instr) : StatePreservation.Preserves Kept (JoltISA.execInstr i) := by
  cases i
  case VirtualAdviceLoad dst count =>
    intro s t result h
    simp only [JoltISA.execInstr] at h
    split at h
    · cases h
    · rename_i value tape _
      exact StatePreservation.bind_rule kept_trans (write_kept dst _)
        (fun _ => StatePreservation.pure_rule kept_refl _)
        { s with adviceTape := tape } t result h
  case VirtualHostIO =>
    intro s t result h r _
    rw [execHostIO_keeps_sail s t result h]
  all_goals simp only [JoltISA.execInstr, JoltISA.execHalt]
  all_goals
    preservation_auto [read_kept _, write_kept _ _, readReg_kept _, writeNext_kept _,
      arch_pc_kept, jump_kept _, load_kept _, store_kept _ _,
      StatePreservation.pure_rule kept_refl _,
      StatePreservation.throw_rule Kept _,
      halt_kept _,
      StatePreservation.get_rule kept_refl]
      using (StatePreservation.bind_rule kept_trans)

theorem rows_kept (instrs : List JoltISA.Instr) (s t : SailJoltState) (runs : RowsRun instrs s t) :
    Kept s t :=
  rows_preserve kept_refl kept_trans row_kept instrs s t runs

def MemGrows (s t : SailJoltState) : Prop :=
  ∀ a, (s.sail.mem.get? a).isSome → (t.sail.mem.get? a).isSome

theorem grows_refl (s : SailJoltState) : MemGrows s s := fun _ h => h

theorem grows_trans (s t u : SailJoltState) (h : MemGrows s t) (k : MemGrows t u) :
    MemGrows s u :=
  fun a ha => k a (h a ha)

theorem write_ram_grows (mem : Std.ExtHashMap Nat (BitVec 8)) (ea : Nat) (value : BitVec 64)
    (a : Nat) (present : (mem.get? a).isSome) :
    ((JoltISA.Mmu.write_ram_doubleword mem ea value).get? a).isSome := by
  unfold JoltISA.Mmu.write_ram_doubleword
  generalize List.range 8 = ks
  induction ks generalizing mem with
  | nil => exact present
  | cons k ks ih => exact ih _ (JoltConstraints.insert_preserves_present _ _ _ _ present)

theorem store_raw_grows (s t : SailJoltState) (a : Nat) (v : BitVec 8)
    (stored : JoltISA.Mmu.store_raw? s a v = some t) : MemGrows s t := by
  simp only [JoltISA.Mmu.store_raw?, JoltDevice.store?] at stored
  split_ifs at stored
  all_goals simp only [Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq] at stored
  all_goals subst stored
  all_goals first
    | exact grows_refl _
    | exact fun b hb => JoltConstraints.insert_preserves_present _ _ _ _ hb

theorem store_grows (addr value : BitVec 64) :
    StatePreservation.Preserves MemGrows (JoltISA.Mmu.store_doubleword addr value) := by
  intro s t result runs
  simp only [JoltISA.Mmu.store_doubleword] at runs
  split at runs
  · cases runs
  · split at runs
    · split at runs
      · cases runs
        exact fun a ha => write_ram_grows _ _ _ a ha
      · cases runs
    · split at runs
      · rename_i stored
        cases runs
        exact InstructionFrame.storeFold_rule_of_step (relation := MemGrows) _ value s (List.range 8)
          (fun k _ before after kept store =>
            grows_trans _ _ _ kept (store_raw_grows before after _ _ store))
          (some s) (fun _ same => by cases same; exact grows_refl _) _ stored
      · cases runs

theorem grows_rules : InstructionFrame.Rules MemGrows where
  refl := grows_refl
  trans := grows_trans
  sail := fun _ after hm a ha => by
    show (after.mem.get? a).isSome
    rw [hm]
    exact ha
  vreg := fun _ _ _ _ ha => ha
  store := store_grows
  halt := fun _ _ _ ha => ha
  append := fun _ _ _ ha => ha

theorem rows_grow (instrs : List JoltISA.Instr) (s t : SailJoltState) (runs : RowsRun instrs s t) :
    MemGrows s t :=
  rows_preserve grows_refl grows_trans
    (fun i => InstructionFrame.execInstr_rule grows_rules i (fun _ _ _ _ _ _ _ _ ha => ha))
    instrs s t runs

theorem rows_protect (instrs : List JoltISA.Instr) (s t : SailJoltState) (runs : RowsRun instrs s t) :
    JoltISA.Mmu.ProtectedMemory s t :=
  rows_preserve JoltISA.Mmu.ProtectedMemory.refl (fun _ _ _ h k => h.trans k)
    JoltIOSetupFrame.execInstr_memory instrs s t runs

theorem rows_device (instrs : List JoltISA.Instr) (s t : SailJoltState) (runs : RowsRun instrs s t) :
    s.jolt_device = t.jolt_device :=
  rows_preserve (R := fun s t => s.jolt_device = t.jolt_device) (fun _ => rfl)
    (fun _ _ _ h k => h.trans k)
    (JoltConstraints.execInstr_device_relation Eq (fun _ => rfl) (fun _ _ _ h k => h.trans k))
    instrs s t runs

theorem rows_code_byte (instrs : List JoltISA.Instr) (s t : SailJoltState)
    (runs : RowsRun instrs s t) (a : Nat) (prot : JoltISA.Mmu.protected_byte s a = true)
    (b : BitVec 8) (hb : s.sail.mem.get? a = some b) : t.sail.mem.get? a = some b := by
  have same := (rows_protect instrs s t runs).bytes a prot
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (rows_grow instrs s t runs a (by rw [hb]; rfl))
  simp only [JoltISA.Mmu.ram_byte, hb, hc, Option.getD_some] at same
  rw [hc, same]

end SailRowFrame
