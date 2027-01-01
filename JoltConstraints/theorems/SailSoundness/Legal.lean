import JoltConstraints.theorems.SailSoundness.Bridge
import JoltConstraints.theorems.nextpc_frame
import JoltConstraints.theorems.execution_facts

open Sail Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
  LeanRV64D LeanRV64D.Functions

set_option autoImplicit false

noncomputable section

namespace SailLegal

structure Legal (js : SailJoltState) : Prop where
  mstatus_bits : js.vregs JoltISA.mstatusVReg &&& ~~~(0x88#64) = 0#64
  mtvec_mode : (js.vregs JoltISA.trapHandlerVReg).getLsbD 1 = false
  mepc_align : (js.vregs JoltISA.mepcVReg).getLsbD 0 = false
  reservation_pair : js.vregs 33#7 = 0#64 ∨ js.vregs 33#7 = js.vregs 32#7

def Window (s t : SailJoltState) : Prop :=
  ∀ r : JoltISA.VReg, 32 ≤ r.toNat → r.toNat < 40 → t.vregs r = s.vregs r

theorem Legal.of_window {s t : SailJoltState} (h : Legal s) (keep : Window s t) : Legal t := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [keep JoltISA.mstatusVReg (by decide) (by decide)]; exact h.mstatus_bits
  · rw [keep JoltISA.trapHandlerVReg (by decide) (by decide)]; exact h.mtvec_mode
  · rw [keep JoltISA.mepcVReg (by decide) (by decide)]; exact h.mepc_align
  · rw [keep 33#7 (by decide) (by decide), keep 32#7 (by decide) (by decide)]
    exact h.reservation_pair

def VFrame (r : JoltISA.VReg) (s t : SailJoltState) : Prop :=
  t.vregs r = s.vregs r

theorem vframe_refl (r : JoltISA.VReg) (s : SailJoltState) : VFrame r s s := rfl

theorem vframe_trans (r : JoltISA.VReg) (s t u : SailJoltState)
    (h : VFrame r s t) (k : VFrame r t u) : VFrame r s u := k.trans h

theorem lift_vframe {α : Type} (r : JoltISA.VReg) (m : SailM α) :
    StatePreservation.Preserves (VFrame r) (liftSail m) := by
  intro s t value h
  unfold liftSail at h
  cases hm : m s.sail <;> simp only [hm] at h
  · cases h; rfl
  · cases h

theorem read_vframe (r : JoltISA.VReg) (src : JoltISA.Src) :
    StatePreservation.Preserves (VFrame r) (JoltISA.readSrc src) := by
  intro s t value h
  obtain ⟨rfl, _⟩ := lookup_readSrc_value src s t value h
  rfl

theorem write_vframe (r : JoltISA.VReg) (dst : JoltISA.Dst)
    (value : BitVec 64) (hne : dst ≠ .vreg r) :
    StatePreservation.Preserves (VFrame r) (JoltISA.writeDst dst value) := by
  cases dst with
  | xreg rd => exact lift_vframe r (wX_bits rd value)
  | vreg vr =>
    intro s t result h
    simp only [JoltISA.writeDst, writeVReg] at h
    split at h
    · cases h
    · cases h
      exact ite_eq_right (fun he => hne (congrArg JoltISA.Dst.vreg he.symm))

theorem load_vframe (r : JoltISA.VReg) (addr : BitVec 64) :
    StatePreservation.Preserves (VFrame r) (JoltISA.Mmu.load_doubleword addr) := by
  intro s t value h
  rw [JoltISA.Mmu.load_doubleword_state h]
  rfl

theorem store_vframe (r : JoltISA.VReg) (addr value : BitVec 64) :
    StatePreservation.Preserves (VFrame r) (JoltISA.Mmu.store_doubleword addr value) := by
  intro s t result h
  exact congrFun (JoltISA.Mmu.store_doubleword_regs h).2 r

theorem halt_vframe (r : JoltISA.VReg) (kind : JoltHaltKind) :
    StatePreservation.Preserves (VFrame r)
      (modify (JoltISA.recordHalt kind) : JoltMonad Unit) :=
  StatePreservation.modify_rule _ (fun _ => rfl)

theorem row_vframe (i : JoltISA.Instr) (r : JoltISA.VReg)
    (hne : i.destination? ≠ some (.vreg r)) :
    StatePreservation.Preserves (VFrame r) (JoltISA.execInstr i) := by
  cases i
  case VirtualAdviceLoad dst count =>
    intro s t result h
    simp only [JoltISA.Instr.destination?, ne_eq, Option.some.injEq] at hne
    simp only [JoltISA.execInstr] at h
    split at h
    · cases h
    · rename_i value tape htape
      exact StatePreservation.bind_rule (vframe_trans r) (write_vframe r dst _ hne)
        (fun _ => StatePreservation.pure_rule (vframe_refl r) _)
        { s with adviceTape := tape } t result h
  case VirtualHostIO =>
    intro s t result h
    exact congrFun (execHostIO_keeps_state s t result h).2 r
  all_goals simp only [JoltISA.Instr.destination?, ne_eq, Option.some.injEq] at hne
  all_goals simp only [JoltISA.execInstr, JoltISA.execHalt]
  all_goals
    preservation_auto [read_vframe r _, write_vframe r _ _ (by assumption),
      lift_vframe r _, load_vframe r _, store_vframe r _ _,
      StatePreservation.pure_rule (vframe_refl r) _,
      StatePreservation.throw_rule (VFrame r) _,
      halt_vframe r _,
      StatePreservation.get_rule (vframe_refl r)]
      using (StatePreservation.bind_rule (vframe_trans r))

theorem destination_withRuntimeAdvice (i : JoltISA.Instr) (a : i.RuntimeAdvice) :
    (i.withRuntimeAdvice a).destination? = i.destination? := by
  cases i <;> rfl

def RowsAvoid (r : JoltISA.VReg) (instrs : List JoltISA.Instr) : Prop :=
  ∀ i ∈ instrs, i.destination? ≠ some (.vreg r)

theorem rows_vframe (r : JoltISA.VReg) :
    ∀ (instrs : List JoltISA.Instr) (s t : SailJoltState),
      RowsAvoid r instrs → RowsRun instrs s t → t.vregs r = s.vregs r
  | [], s, t, _, runs => by rw [show t = s from runs]
  | i :: rest, s, t, avoid, ⟨advice, middle, step, runs⟩ => by
    have first := row_vframe (i.withRuntimeAdvice advice) r
      (by rw [destination_withRuntimeAdvice]; exact avoid i List.mem_cons_self) s middle _ step
    rw [rows_vframe r rest middle t (fun j member => avoid j (List.mem_cons_of_mem _ member)) runs]
    exact first

def TouchesSystem : RiscvInstruction → Prop
  | .ECALL | .MRET | .LR_W .. | .LR_D .. | .SC_W .. | .SC_D .. |
      .CSRRW .. | .CSRRS .. | .CSRRC .. | .CSRRWI .. | .CSRRSI .. | .CSRRCI .. => True
  | _ => False

def safeDst : Option JoltISA.Dst → Bool
  | some (.vreg v) => !(decide (32 ≤ v.toNat) && decide (v.toNat < 40))
  | _ => true

def rowsSafe (instrs : List JoltISA.Instr) : Bool :=
  instrs.all fun i => safeDst i.destination?

theorem rowsSafe_avoid {instrs : List JoltISA.Instr} (safe : rowsSafe instrs = true)
    (r : JoltISA.VReg) (hlo : 32 ≤ r.toNat) (hhi : r.toNat < 40) : RowsAvoid r instrs := by
  intro i member same
  have ok := List.all_eq_true.mp safe i member
  rw [same] at ok
  simp only [safeDst, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.and_eq_false_imp,
    decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt] at ok
  omega

theorem plain_rows_safe (i : RiscvInstruction) (plain : ¬ TouchesSystem i)
    (expanded : JoltISA.JoltExecution) (expands : (SourceInstruction.riscv i).expand = expanded) :
    rowsSafe expanded.instrs = true := by
  cases i
  all_goals simp only [TouchesSystem, not_true_eq_false, not_false_eq_true] at plain
  all_goals simp only [SourceInstruction.expand, SourceInstruction.riscv,
    JoltISA.Native.toInstr, JoltISA.Expanded.expand] at expands
  all_goals subst expanded
  all_goals simp only [JoltISA.JoltExecution.ofNative, JoltISA.JoltExecution.ofProgram,
    JoltISA.JoltExecution.ofPureProgram, JoltISA.Instr.rewriteNative, JoltISA.sideEffectingDst,
    JoltISA.sideEffectingRdZeroDst]
  all_goals (try unfold_programs)
  all_goals (repeat' split) <;> rfl

def ProgramAvoids (r : JoltISA.VReg) : JoltISA.Program → Prop
  | .done _ => True
  | .instr i rest => i.destination? ≠ some (.vreg r) ∧ ProgramAvoids r rest

theorem program_vframe (r : JoltISA.VReg) (p : JoltISA.Program)
    (hsafe : ProgramAvoids r p) :
    StatePreservation.Preserves (VFrame r) (JoltISA.execProgram p) := by
  induction p with
  | done value => exact StatePreservation.pure_rule (vframe_refl r) value
  | instr i rest ih =>
    simp only [JoltISA.execProgram]
    apply StatePreservation.bind_rule (vframe_trans r) (row_vframe i r hsafe.1)
    intro result
    split
    · exact ih hsafe.2
    · exact StatePreservation.pure_rule (vframe_refl r) _

@[simp] theorem source_vreg (r : JoltISA.VReg) (s : SailJoltState) :
    JoltISA.sourceValue (.vreg r) s = s.vregs r := rfl

@[simp] theorem source_zreg (s : SailJoltState) :
    JoltISA.sourceValue (.xreg (.Regidx 0#5)) s = 0#64 := rfl

@[simp] theorem source_zero (r : regidx) (s : SailJoltState)
    (hz : JoltISA.isX0 r = true) : JoltISA.sourceValue (.xreg r) s = 0#64 := by
  rw [JoltISA.eq_regidx_zero_of_isX0_eq_true hz]
  rfl

theorem mtvec_mask_bit (src : BitVec 64) :
    (src[1] && (jolt_virtual_shift_right_bitmask_value (src &&& 2#64))[1]) = false := by
  have h : (src.getLsbD 1 &&
      (jolt_virtual_shift_right_bitmask_value (src &&& 2#64)).getLsbD 1) = false := by
    rw [SystemProofs.mtvec_mode_mask]
    cases hb : src.getLsbD 1 <;> simp
  simpa using h

theorem masked_and (old extra : BitVec 64)
    (h : old &&& ~~~(0x88#64) = 0#64) :
    old &&& (extra &&& ~~~(0x88#64)) = 0#64 := by
  calc
    _ = (old &&& ~~~(0x88#64)) &&& extra := by ac_rfl
    _ = 0#64 := by rw [h, BitVec.zero_and]

open Lean Elab Tactic in
elab "system_guard_row " h:ident : tactic => withMainContext do
  let decl ← (← getFVarId h).getDecl
  let some (_, lhs, _) := decl.type.eq? | throwError "expected an execution equality"
  unless lhs.isAppOf ``JoltISA.execProgram do throwError "expected a program"
  let p ← Lean.Meta.whnf lhs.getAppArgs[0]!
  unless p.isAppOf ``JoltISA.Program.instr do throwError "no row remains"

open Lean Elab Tactic in
elab "system_register_reads " h:ident : tactic => withMainContext do
  let decl ← (← getFVarId h).getDecl
  let some (_, lhs, _) := decl.type.eq? | throwError "expected an execution equality"
  let computation := if lhs.isAppOf ``EStateM.run then
      lhs.getAppArgs[lhs.getAppArgs.size - 2]! else lhs
  unless computation.isAppOf ``JoltISA.execInstr do throwError "expected a row"
  let instr := computation.getAppArgs[0]!
  let count := if instr.isAppOf ``JoltISA.Instr.XOR || instr.isAppOf ``JoltISA.Instr.AND ||
      instr.isAppOf ``JoltISA.Instr.OR || instr.isAppOf ``JoltISA.Instr.ANDN then 2 else 1
  evalTactic (← `(tactic| simp only [JoltISA.execInstr, EStateM.run] at $h:ident))
  for _ in [:count] do
    evalTactic (← `(tactic| replace $h := lookup_read_bind _ _ _ _ _ $h))

local macro "csr_rows" h:ident source:ident : tactic =>
  `(tactic|
    repeat' (
     simp (config := { failIfUnchanged := false }) only [EStateM.run] at $h:ident
     first
     | rw [SystemProofs.csrReadInto_run] at $h:ident
     | (
       system_guard_row $h
       replace $h := JoltISA.execProgram_instr_run_retire_inv _ _ _ _ $h
       rcases ($h:ident) with ⟨u, hstep, $h⟩
       system_register_reads hstep
       simp [($source:ident), JoltISA.writeDst, writeVReg, liftSail, wX_bits_stateAfterWrite,
         bind, EStateM.bind, pure, EStateM.pure, get, getThe, MonadStateOf.get,
         EStateM.get, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
         JoltISA.inlineTmp0, JoltISA.inlineTmp1, JoltISA.inlineTmp,
         JoltISA.inlineRegisterBase, JoltISA.numReservedVirtualRegisters,
         JoltISA.riscvRegisterBase, JoltISA.riscvRegisterCount,
         JoltISA.mstatusVReg, JoltISA.trapHandlerVReg, JoltISA.mepcVReg,
         JoltISA.mscratchVReg, JoltISA.mcauseVReg, JoltISA.mtvalVReg,
         JoltISA.SystemCSR.vreg, BitVec.reduceToNat, Nat.reduceLT,
         Bool.false_eq_true, ↓reduceIte] at hstep
       cases hstep)))

local macro "csr_clean_values" source:ident hm:ident ht:ident he:ident hp:ident : tactic =>
  `(tactic| (
    all_goals constructor
    all_goals
      simp [Riscv.andi, JoltISA.addWide_low, ($source:ident),
        SystemProofs.setCsr, SystemProofs.immediateSwapValue, SystemProofs.swapValue,
        SystemProofs.bitUpdate, JoltISA.csrImmediateMask,
        JoltISA.mstatusVReg, JoltISA.trapHandlerVReg, JoltISA.mepcVReg,
        JoltISA.mscratchVReg, JoltISA.mcauseVReg, JoltISA.mtvalVReg,
        JoltISA.SystemCSR.vreg, JoltISA.riscvRegisterBase, JoltISA.riscvRegisterCount,
        JoltISA.inlineTmp0, JoltISA.inlineTmp1, JoltISA.inlineTmp,
        JoltISA.inlineRegisterBase, JoltISA.numReservedVirtualRegisters,
        BitVec.and_assoc] at *
    all_goals
      simp (config := { failIfUnchanged := false })
        [Riscv.ori, ($hm:ident), ($ht:ident), ($he:ident), ($hp:ident),
          BitVec.and_or_distrib_right, BitVec.and_assoc, masked_and, mtvec_mask_bit]
    all_goals first | assumption | skip))

theorem csr_swap_preserves (csr : JoltISA.SystemCSR) (rs1 rd : regidx)
    (s t : SailJoltState) (hs : Legal s)
    (hrun : JoltISA.execProgram (JoltISA.csrrwProgram csr rs1 rd) s =
      .ok RETIRE_SUCCESS t) : Legal t := by
  have hm := hs.mstatus_bits
  have ht := hs.mtvec_mode
  have he := hs.mepc_align
  have hp := hs.reservation_pair
  have hsource (regs : JoltISA.VReg → BitVec 64) :
      JoltISA.sourceValue (.xreg rs1) { s with vregs := regs } =
        JoltISA.sourceValue (.xreg rs1) s := rfl
  cases csr
  all_goals unfold JoltISA.csrrwProgram at hrun
  all_goals simp only [JoltISA.SystemCSR.vreg, reduceCtorEq, false_and, true_and,
    ite_false] at hrun
  all_goals split_ifs at hrun
  all_goals csr_rows hrun hsource
  all_goals simp (config := { failIfUnchanged := false }) only
    [JoltISA.execProgram, pure] at hrun
  all_goals cases hrun
  csr_clean_values hsource hm ht he hp
  all_goals
    have hz : JoltISA.isX0 rs1 = true := by assumption
    simp [hz]

theorem csr_bit_preserves (clear : Bool) (csr : JoltISA.SystemCSR)
    (rs1 rd : regidx) (s t : SailJoltState) (hs : Legal s)
    (hrun : JoltISA.execProgram (JoltISA.csrBitUpdateProgram clear csr rs1 rd) s =
      .ok RETIRE_SUCCESS t) : Legal t := by
  have hm := hs.mstatus_bits
  have ht := hs.mtvec_mode
  have he := hs.mepc_align
  have hp := hs.reservation_pair
  have hsource (regs : JoltISA.VReg → BitVec 64) :
      JoltISA.sourceValue (.xreg rs1) { s with vregs := regs } =
        JoltISA.sourceValue (.xreg rs1) s := rfl
  cases csr <;> cases clear
  all_goals simp only [JoltISA.csrBitUpdateProgram, JoltISA.SystemCSR.vreg,
    Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and, decide_true,
    decide_false, reduceCtorEq, ite_false, ite_true] at hrun
  all_goals split_ifs at hrun
  all_goals csr_rows hrun hsource
  all_goals simp (config := { failIfUnchanged := false }) only
    [JoltISA.execProgram, pure, EStateM.pure] at hrun
  all_goals cases hrun
  csr_clean_values hsource hm ht he hp
  all_goals exact masked_and _ _ hm

theorem bit_one_of_mask_zero (v : BitVec 64) (h : v &&& 2#64 = 0#64) :
    v.getLsbD 1 = false := by
  simpa using congrArg (fun x : BitVec 64 => x.getLsbD 1) h

theorem csr_immediate_swap_preserves (csr : JoltISA.SystemCSR)
    (imm : BitVec 5) (rd : regidx) (s t : SailJoltState) (hs : Legal s)
    (hrun : JoltISA.execProgram (JoltISA.csrrwiProgram csr imm rd) s =
      .ok RETIRE_SUCCESS t) : Legal t := by
  rw [SystemProofs.csrrwiProgram_run] at hrun
  cases hrun
  have hm := hs.mstatus_bits
  have ht := hs.mtvec_mode
  have he := hs.mepc_align
  have hp := hs.reservation_pair
  cases csr
  csr_clean_values source_vreg hm ht he hp
  split_ifs with hmode
  · simpa using bit_one_of_mask_zero (imm.zeroExtend 64) hmode
  · simp

theorem csr_immediate_bit_preserves (clear : Bool) (csr : JoltISA.SystemCSR)
    (imm : BitVec 5) (rd : regidx) (s t : SailJoltState) (hs : Legal s)
    (hrun : JoltISA.execProgram (JoltISA.csrImmediateBitUpdateProgram clear csr imm rd) s =
      .ok RETIRE_SUCCESS t) : Legal t := by
  rw [SystemProofs.csrImmediateBitUpdateProgram_run] at hrun
  cases hrun
  have hm := hs.mstatus_bits
  have ht := hs.mtvec_mode
  have he := hs.mepc_align
  have hp := hs.reservation_pair
  cases csr <;> cases clear
  csr_clean_values source_vreg hm ht he hp
  all_goals first
    | exact masked_and _ _ hm
    | (split_ifs <;> simp)

theorem ecall_status_bits (raw : BitVec 64) :
    ((raw &&& 8#64) * 16#64) &&& ~~~(0x88#64) = 0#64 := by
  rw [show 8#64 = (1#64 <<< 3) from rfl, SystemProofs.and_singleBit]
  cases hb : raw.getLsbD 3 <;> simp

theorem mret_status_bits (raw : BitVec 64)
    (hm : raw &&& ~~~(0x88#64) = 0#64) :
    ((raw >>> 4) ||| 0x80#64) &&& ~~~(0x88#64) = 0#64 := by
  have he : raw &&& 0x88#64 = raw := by
    simpa using BitVec.and_not_eq_self_of_and_eq_zero raw (~~~(0x88#64)) hm
  rw [← he]
  simp [BitVec.ushiftRight_and_distrib, BitVec.and_or_distrib_right, BitVec.and_assoc]

theorem ecall_preserves (s t : SailJoltState) (pc next : BitVec 64)
    (hs : Legal s) (hpc : pc.getLsbD 0 = false)
    (hPC : s.sail.regs.get? Register.PC = some pc)
    (hn : s.sail.regs.get? Register.nextPC = some next)
    (hrun : JoltISA.execProgram JoltISA.ecallProgramAuto s = .ok RETIRE_SUCCESS t) : Legal t := by
  rw [System.ecallProgram_run s pc next hPC hn] at hrun
  cases hrun
  have hm := ecall_status_bits (s.vregs JoltISA.mstatusVReg)
  have ht := hs.mtvec_mode
  have he := hpc
  have hp := hs.reservation_pair
  csr_clean_values source_vreg hm ht he hp

theorem mret_preserves (s t : SailJoltState) (next : BitVec 64) (hs : Legal s)
    (hn : s.sail.regs.get? Register.nextPC = some next)
    (hrun : JoltISA.execProgram JoltISA.mretProgramAuto s = .ok RETIRE_SUCCESS t) : Legal t := by
  rw [System.mretProgram_run s next hn] at hrun
  cases hrun
  have hm := mret_status_bits (s.vregs JoltISA.mstatusVReg) hs.mstatus_bits
  have ht := hs.mtvec_mode
  have he := hs.mepc_align
  have hp := hs.reservation_pair
  csr_clean_values source_vreg hm ht he hp

theorem reserve_pair (double : Bool) (rs1 : regidx) (s t : SailJoltState)
    (hrun : JoltISA.execProgram (SystemProofs.lrReserveRows double rs1) s =
      .ok RETIRE_SUCCESS t) : t.vregs 33#7 = 0#64 ∨ t.vregs 33#7 = t.vregs 32#7 := by
  have hsource (regs : JoltISA.VReg → BitVec 64) :
      JoltISA.sourceValue (.xreg rs1) { s with vregs := regs } =
        JoltISA.sourceValue (.xreg rs1) s := rfl
  cases double
  all_goals simp only [SystemProofs.lrReserveRows, Bool.false_eq_true, ite_true, ite_false] at hrun
  all_goals csr_rows hrun hsource
  all_goals simp only [JoltISA.execProgram, pure] at hrun
  all_goals cases hrun
  all_goals simp [show sign_extend (m := 64) (0#12) = 0#64 from rfl]

inductive PairPlan : JoltISA.Program → Prop where
  | reserve (double : Bool) (rs1 : regidx) (rest : JoltISA.Program)
      (hsafe : ProgramAvoids 32#7 rest ∧ ProgramAvoids 33#7 rest) :
      PairPlan ((SystemProofs.lrReserveRows double rs1).append rest)
  | row (i : JoltISA.Instr) (rest : JoltISA.Program) (htail : PairPlan rest) :
      PairPlan (.instr i rest)

theorem pairPlan_pair (p : JoltISA.Program) (hp : PairPlan p)
    (s t : SailJoltState) (hrun : JoltISA.execProgram p s = .ok RETIRE_SUCCESS t) :
    t.vregs 33#7 = 0#64 ∨ t.vregs 33#7 = t.vregs 32#7 := by
  induction hp generalizing s t with
  | reserve double rs1 rest hsafe =>
    obtain ⟨u, hreserve, hrest⟩ := JoltISA.execProgram_append_succeeds_inv _ _ s t hrun
    have hpair := reserve_pair double rs1 s u hreserve
    have hw := program_vframe 32#7 rest hsafe.1 u t _ hrest
    have hd := program_vframe 33#7 rest hsafe.2 u t _ hrest
    change t.vregs 32#7 = u.vregs 32#7 at hw
    change t.vregs 33#7 = u.vregs 33#7 at hd
    simpa only [hw, hd] using hpair
  | row i rest htail ih =>
    obtain ⟨u, _, hrest⟩ := JoltISA.execProgram_instr_run_retire_inv i rest s t hrun
    exact ih u t hrest

theorem reservation_pair_plan (store double : Bool) (rd rs1 rs2 : regidx) :
    PairPlan (if store then SystemProofs.scRows double rd rs1 rs2
      else SystemProofs.lrRows double rd rs1) := by
  cases store <;> cases double
  all_goals simp only [SystemProofs.scRows, SystemProofs.lrRows,
    Bool.false_eq_true, ite_true, ite_false]
  all_goals simp only [JoltISA.lrwProgramAuto, JoltISA.lrdProgramAuto,
    JoltISA.scwProgramAuto, JoltISA.scdProgramAuto]
  all_goals split
  all_goals repeat' first
    | exact PairPlan.reserve false _ _
        (by simp [ProgramAvoids, JoltISA.Instr.destination?])
    | exact PairPlan.reserve true _ _
        (by simp [ProgramAvoids, JoltISA.Instr.destination?])
    | apply PairPlan.row

theorem reservation_csr_avoids (store double : Bool) (rd rs1 rs2 : regidx)
    (r : JoltISA.VReg) (hlo : 34 ≤ r.toNat) (hhi : r.toNat < 40) :
    ProgramAvoids r (if store then SystemProofs.scRows double rd rs1 rs2
      else SystemProofs.lrRows double rd rs1) := by
  cases store <;> cases double
  all_goals simp only [SystemProofs.scRows, SystemProofs.lrRows,
    Bool.false_eq_true, ite_true, ite_false]
  all_goals simp only [JoltISA.lrwProgramAuto, JoltISA.lrdProgramAuto,
    JoltISA.scwProgramAuto, JoltISA.scdProgramAuto]
  all_goals split <;> simp [ProgramAvoids, JoltISA.Instr.destination?]
  all_goals (repeat' constructor) <;> (rintro rfl; simp at hlo hhi)

theorem reservation_preserves (store double : Bool) (rd rs1 rs2 : regidx)
    (s t : SailJoltState) (hs : Legal s)
    (hrun : JoltISA.execProgram (if store then SystemProofs.scRows double rd rs1 rs2
      else SystemProofs.lrRows double rd rs1) s = .ok RETIRE_SUCCESS t) : Legal t := by
  have keep (r : JoltISA.VReg) (hlo : 34 ≤ r.toNat) (hhi : r.toNat < 40) :
      t.vregs r = s.vregs r := program_vframe r _
        (reservation_csr_avoids store double rd rs1 rs2 r hlo hhi) s t _ hrun
  refine ⟨?_, ?_, ?_, pairPlan_pair _ (reservation_pair_plan store double rd rs1 rs2) s t hrun⟩
  · rw [keep _ (by decide) (by decide)]; exact hs.mstatus_bits
  · rw [keep _ (by decide) (by decide)]; exact hs.mtvec_mode
  · rw [keep _ (by decide) (by decide)]; exact hs.mepc_align

theorem system_legal (i : RiscvInstruction) (sys : TouchesSystem i)
    (expanded : JoltISA.JoltExecution) (expands : (SourceInstruction.riscv i).expand = expanded)
    (s t : SailJoltState) (hs : Legal s) (pc next : BitVec 64) (hpc : pc.getLsbD 0 = false)
    (hPC : s.sail.regs.get? Register.PC = some pc)
    (hn : s.sail.regs.get? Register.nextPC = some next)
    (runs : RowsRun expanded.instrs s t) : Legal t := by
  cases i
  all_goals simp only [TouchesSystem] at sys
  all_goals simp only [SourceInstruction.expand, SourceInstruction.riscv,
    JoltISA.Expanded.expand] at expands
  all_goals subst expanded
  all_goals have hrun := SailBridge.program_run runs (by plain_program)
  case ECALL => exact ecall_preserves s t pc next hs hpc hPC hn hrun
  case MRET => exact mret_preserves s t next hs hn hrun
  case CSRRW rd csr rs1 =>
    rw [JoltISA.csrrwProgramAuto_eq] at hrun
    exact csr_swap_preserves csr rs1 rd s t hs hrun
  case CSRRS rd csr rs1 =>
    rw [JoltISA.csrrsProgramAuto_eq] at hrun
    exact csr_bit_preserves false csr rs1 rd s t hs hrun
  case CSRRC rd csr rs1 =>
    rw [JoltISA.csrrcProgramAuto_eq] at hrun
    exact csr_bit_preserves true csr rs1 rd s t hs hrun
  case CSRRWI rd csr uimm => exact csr_immediate_swap_preserves csr uimm rd s t hs hrun
  case CSRRSI rd csr uimm => exact csr_immediate_bit_preserves false csr uimm rd s t hs hrun
  case CSRRCI rd csr uimm => exact csr_immediate_bit_preserves true csr uimm rd s t hs hrun
  case LR_W rd rs1 _ _ => exact reservation_preserves false false rd rs1 (.Regidx 0) s t hs hrun
  case LR_D rd rs1 _ _ => exact reservation_preserves false true rd rs1 (.Regidx 0) s t hs hrun
  case SC_W rd rs1 rs2 _ _ => exact reservation_preserves true false rd rs1 rs2 s t hs hrun
  case SC_D rd rs1 rs2 _ _ => exact reservation_preserves true true rd rs1 rs2 s t hs hrun

theorem rows_legal (i : RiscvInstruction)
    (expanded : JoltISA.JoltExecution) (expands : (SourceInstruction.riscv i).expand = expanded)
    (s t : SailJoltState) (hs : Legal s) (pc next : BitVec 64) (hpc : pc.getLsbD 0 = false)
    (hPC : s.sail.regs.get? Register.PC = some pc)
    (hn : s.sail.regs.get? Register.nextPC = some next)
    (runs : RowsRun expanded.instrs s t) : Legal t := by
  by_cases sys : TouchesSystem i
  · exact system_legal i sys expanded expands s t hs pc next hpc hPC hn runs
  · exact hs.of_window fun r hlo hhi =>
      rows_vframe r _ s t (rowsSafe_avoid (plain_rows_safe i sys expanded expands) r hlo hhi) runs

end SailLegal
