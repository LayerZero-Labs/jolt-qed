import JoltConstraints.theorems.SailSoundness.SourceBlock
import JoltBytecode.InstructionEquivalence.ProofSupport.Projection
import JoltBytecode.InstructionEquivalence.ProofSupport.BundleLemmas

open Sail Sail.ConcurrencyInterfaceV1 LeanRV64D LeanRV64D.Functions JoltISA

set_option autoImplicit false

noncomputable section

namespace SailFrame

def csrRegisters : List Register :=
  [Register.mtvec, Register.mscratch, Register.mepc, Register.mcause, Register.mtval,
    Register.mstatus, Register.reservation_valid, Register.reservation_addr,
    Register.reservation_width, Register.minstret, Register.minstret_increment]

structure Synced (s g : SailJoltState) : Prop where
  regs : ∀ r, r ∉ csrRegisters → g.sail.regs.get? r = s.sail.regs.get? r
  mem : g.sail.mem = s.sail.mem
  vregs : g.vregs = s.vregs
  device : g.jolt_device = s.jolt_device
  tape : g.adviceTape = s.adviceTape
  host : g.hostIO = s.hostIO
  guard : g.code_guard = s.code_guard
  halted : g.halted = s.halted

inductive SameResult {α : Type} :
    EStateM.Result (Error exception) SailJoltState α →
    EStateM.Result (Error exception) SailJoltState α → Prop where
  | ok (a : α) {s g : SailJoltState} : Synced s g → SameResult (.ok a s) (.ok a g)
  | error (e : Error exception) {s g : SailJoltState} : Synced s g → SameResult (.error e s) (.error e g)

theorem SameResult.ok_exists {α : Type} {a : α} {s : SailJoltState}
    {q : EStateM.Result (Error exception) SailJoltState α}
    (h : SameResult (.ok a s) q) : ∃ g, q = .ok a g ∧ Synced s g := by
  cases h with
  | ok a he => exact ⟨_, rfl, he⟩

private def continueResult {α β : Type} (f : α → JoltMonad β) :
    EStateM.Result (Error exception) SailJoltState α →
      EStateM.Result (Error exception) SailJoltState β
  | .ok a s => f a s
  | .error e s => .error e s

def Tracks {α : Type} (m : JoltMonad α) : Prop :=
  ∀ s g, Synced s g → SameResult (m s) (m g)

theorem tracks_pure {α : Type} (a : α) : Tracks (pure a) :=
  fun _ _ h => .ok a h

theorem tracks_throw {α : Type} (e : Error exception) : Tracks (throw e : JoltMonad α) :=
  fun _ _ h => .error e h

theorem tracks_bind {α β : Type} {m : JoltMonad α} {f : α → JoltMonad β}
    (hm : Tracks m) (hf : ∀ a, Tracks (f a)) : Tracks (m >>= f) := by
  intro s g h
  have hb : ∀ st, (m >>= f) st = continueResult f (m st) := by
    intro st
    change EStateM.bind m f st = continueResult f (m st)
    unfold EStateM.bind
    cases m st <;> rfl
  rw [hb s, hb g]
  have same := hm s g h
  revert same
  generalize m s = r
  generalize m g = q
  intro same
  cases same with
  | ok a he => exact hf a _ _ he
  | error e he => exact .error e he

theorem tracks_ite {α : Type} {c : Prop} [Decidable c] {m n : JoltMonad α}
    (hm : Tracks m) (hn : Tracks n) : Tracks (if c then m else n) := by
  split <;> assumption

theorem tracks_modify (f : SailJoltState → SailJoltState)
    (hf : ∀ s g, Synced s g → Synced (f s) (f g)) : Tracks (modify f) :=
  fun s g h => .ok () (hf s g h)

theorem tracks_get_bind {α : Type} {f : SailJoltState → JoltMonad α}
    (hf : ∀ s g, Synced s g → f g = f s) (ht : ∀ s, Tracks (f s)) :
    Tracks (get >>= f) := by
  intro s g h
  change SameResult (f s s) (f g g)
  rw [hf s g h]
  exact ht s s g h

def SailTracks {α : Type} (m : SailM α) : Prop := Tracks (liftSail m)

theorem sail_pure {α : Type} (a : α) : SailTracks (pure a) := tracks_pure a

theorem sail_bind {α β : Type} {m : SailM α} {f : α → SailM β}
    (hm : SailTracks m) (hf : ∀ a, SailTracks (f a)) : SailTracks (m >>= f) := by
  unfold SailTracks
  rw [Projection.liftSail_bind]
  exact tracks_bind hm hf

theorem sail_ite {α : Type} {c : Prop} [Decidable c] {m n : SailM α}
    (hm : SailTracks m) (hn : SailTracks n) : SailTracks (if c then m else n) := by
  split <;> assumption

theorem sail_read (r : Register) (hr : r ∉ csrRegisters) :
    SailTracks (LeanRV64D.readReg r : SailM (RegisterType r)) := by
  intro s g h
  have hg := h.regs r hr
  unfold liftSail
  cases hs : s.sail.regs.get? r with
  | none =>
    rw [readReg_eq_of_get?_none r _ hs, readReg_eq_of_get?_none r _ (hg.trans hs)]
    exact .error _ h
  | some v =>
    rw [readReg_eq_of_get? r _ v hs, readReg_eq_of_get? r _ v (hg.trans hs)]
    exact .ok _ h

theorem sail_write (r : Register) (v : RegisterType r) :
    SailTracks (LeanRV64D.writeReg r v : SailM Unit) := by
  intro s g h
  refine .ok () { h with regs := fun r' hr' => ?_ }
  show (g.sail.regs.insert r v).get? r' = (s.sail.regs.insert r v).get? r'
  by_cases same : r = r'
  · subst same
    simp only [Std.ExtDHashMap.get?_insert_self]
  · rw [System.extDHashMap_get?_insert_of_ne _ _ same, System.extDHashMap_get?_insert_of_ne _ _ same]
    exact h.regs r' hr'

theorem sail_assert (b : Bool) (msg : String) : SailTracks (LeanRV64D.sail_assert b msg) := by
  intro s g h
  cases b
  · exact .error _ h
  · exact .ok _ h

theorem sail_and {m n : SailM Bool} (hm : SailTracks m) (hn : SailTracks n) :
    SailTracks (m <&&> n) := by
  unfold _root_.andM
  refine sail_bind hm fun b => ?_
  cases b
  · exact sail_pure _
  · exact hn

local macro "sail_tracks" : tactic =>
  `(tactic| repeat' (first
    | exact sail_read _ (by decide)
    | exact sail_write _ _
    | exact sail_assert _ _
    | exact sail_pure _
    | apply sail_and
    | apply sail_ite
    | apply sail_bind
    | split
    | intro _))

theorem sail_rX (r : regidx) : SailTracks (rX_bits r) := by
  unfold rX_bits rX
  sail_tracks

theorem sail_wX (r : regidx) (v : BitVec 64) : SailTracks (wX_bits r v) := by
  unfold wX_bits wX xreg_write_callback
  sail_tracks

theorem tracks_readSrc (src : Src) : Tracks (readSrc src) := by
  cases src with
  | xreg r => exact sail_rX r
  | vreg r =>
    intro s g h
    change SameResult (.ok (s.vregs r) s) (.ok (g.vregs r) g)
    rw [h.vregs]
    exact .ok _ h

theorem tracks_writeDst (dst : Dst) (v : BitVec 64) : Tracks (writeDst dst v) := by
  cases dst with
  | xreg r => exact sail_wX r v
  | vreg r =>
    unfold writeDst writeVReg
    apply tracks_ite (tracks_throw _)
    apply tracks_modify
    intro s g h
    exact { h with vregs := by dsimp only; rw [h.vregs] }

theorem sail_map {α β : Type} (f : α → β) {m : SailM α} (hm : SailTracks m) :
    SailTracks (f <$> m) := by
  have he : f <$> m = m >>= fun a => pure (f a) := by
    funext s
    cases m s <;> rfl
  rw [he]
  exact sail_bind hm fun _ => sail_pure _

def SailETracks {ε α : Type} (m : SailME ε α) : Prop := SailTracks (ExceptT.run m)

theorem sailE_pure {ε α : Type} (a : α) : SailETracks (pure a : SailME ε α) :=
  sail_pure (Except.ok (ε := Error exception ⊕ ε) a)

theorem sailE_bind {ε α β : Type} {m : SailME ε α} {f : α → SailME ε β}
    (hm : SailETracks m) (hf : ∀ a, SailETracks (f a)) : SailETracks (m >>= f) := by
  change SailTracks (ExceptT.run m >>= ExceptT.bindCont f)
  refine sail_bind hm fun result => ?_
  cases result with
  | error _ => exact sail_pure _
  | ok a => exact hf a

theorem sailE_lift {ε α : Type} {m : SailM α} (hm : SailTracks m) :
    SailETracks (liftM m : SailME ε α) := sail_map Except.ok hm

theorem sailE_and {ε : Type} {m n : SailME ε Bool}
    (hm : SailETracks m) (hn : SailETracks n) : SailETracks (m <&&> n) := by
  unfold _root_.andM
  refine sailE_bind hm fun b => ?_
  cases b
  · exact sailE_pure _
  · exact hn

theorem sailE_ite {ε α : Type} {c : Prop} [Decidable c] {m n : SailME ε α}
    (hm : SailETracks m) (hn : SailETracks n) : SailETracks (if c then m else n) := by
  split <;> assumption

theorem sailE_run {α : Type} {m : SailME α α} (hm : SailETracks m) :
    SailTracks (SailME.run m) := by
  unfold SailME.run Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.run
  refine sail_bind hm fun result => ?_
  cases result with
  | ok _ => exact sail_pure _
  | error e =>
    cases e with
    | inl e => exact tracks_throw e
    | inr _ => exact sail_pure _

theorem sail_next_pc (pc : BitVec 64) : SailTracks (set_next_pc pc) := by
  unfold set_next_pc
  exact sail_bind (sail_write _ _) fun _ => sail_pure _

theorem sail_enabled : SailTracks (currentlyEnabled extension.Ext_Zca) := by
  simp only [currentlyEnabled]
  refine sail_and (sail_pure _) ?_
  refine sail_bind ?_ fun _ => sail_pure _
  exact sail_and (sail_pure _) (sail_bind (sail_read _ (by decide)) fun _ => sail_pure _)

theorem sail_jump (pc : BitVec 64) : SailTracks (jump_to pc) := by
  unfold jump_to ext_control_check_pc
  apply sailE_run
  refine sailE_bind (sailE_lift (sail_assert _ _)) fun _ => ?_
  refine sailE_bind ?_ fun _ => ?_
  · refine sailE_and (sailE_pure _) ?_
    exact sailE_bind (sailE_lift sail_enabled) fun _ => sailE_pure _
  · exact sailE_ite (sailE_pure _)
      (sailE_bind (sailE_lift (sail_next_pc _)) fun _ => sailE_pure _)

theorem synced_mem {s g : SailJoltState} (h : Synced s g) (m : Std.ExtHashMap Nat (BitVec 8)) :
    Synced { s with sail := { s.sail with mem := m } } { g with sail := { g.sail with mem := m } } :=
  { h with mem := rfl }

theorem load_raw_synced {s g : SailJoltState} (h : Synced s g) :
    Mmu.load_raw? g = Mmu.load_raw? s := by
  funext a
  unfold Mmu.load_raw?
  rw [h.device, h.mem]

theorem tracks_load_doubleword (address : BitVec 64) : Tracks (Mmu.load_doubleword address) := by
  intro s g h
  unfold Mmu.load_doubleword
  dsimp only
  rw [h.device, h.mem, load_raw_synced h]
  split
  · exact .error _ h
  · split
    · split
      · exact .ok _ h
      · exact .error _ h
    · split
      · exact .ok _ h
      · exact .error _ h

theorem protected_store_synced {s g : SailJoltState} (h : Synced s g) (a : Nat) (v : BitVec 64)
    (width : Nat) :
    Mmu.assert_write_protected_store g a v width = Mmu.assert_write_protected_store s a v width := by
  simp only [Mmu.assert_write_protected_store, h.device, h.guard, h.mem]

inductive SameOption : Option SailJoltState → Option SailJoltState → Prop where
  | none : SameOption none none
  | some {s g : SailJoltState} : Synced s g → SameOption (some s) (some g)

theorem Synced.induction {P : SailJoltState → SailJoltState → Prop}
    (hP : ∀ (s : SailJoltState) (regs : Std.ExtDHashMap Register RegisterType)
      (choice : trivialChoiceSource.α) (tags : Unit) (count : Nat) (out : Array String),
      (∀ r, r ∉ csrRegisters → regs.get? r = s.sail.regs.get? r) →
      P s ⟨⟨regs, choice, s.sail.mem, tags, count, out⟩, s.vregs, s.jolt_device, s.adviceTape,
        s.hostIO, s.code_guard, s.halted⟩)
    {s g : SailJoltState} (h : Synced s g) : P s g := by
  obtain ⟨⟨regs, choice, mem, tags, count, out⟩, vregs, device, tape, host, guard, halted⟩ := g
  obtain ⟨hr, hm, hv, hd, ht, hh, hg, hhalt⟩ := h
  dsimp only at hr hm hv hd ht hh hg hhalt
  subst hm hv hd ht hh hg hhalt
  exact hP s regs choice tags count out hr

theorem store_raw_synced {s g : SailJoltState} (h : Synced s g) (a : Nat) (v : BitVec 8) :
    SameOption (Mmu.store_raw? s a v) (Mmu.store_raw? g a v) := by
  refine Synced.induction (P := fun s g => SameOption (Mmu.store_raw? s a v) (Mmu.store_raw? g a v))
    (fun s regs choice tags count out hr => ?_) h
  have h' : Synced s ⟨⟨regs, choice, s.sail.mem, tags, count, out⟩, s.vregs, s.jolt_device,
      s.adviceTape, s.hostIO, s.code_guard, s.halted⟩ := ⟨hr, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold Mmu.store_raw?
  dsimp only
  simp only [protected_store_synced h']
  split_ifs
  all_goals first
    | exact .none
    | exact .some h'
    | exact .some ⟨hr, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | (cases (s.jolt_device.store? s.sail.mem a v) with
        | none => exact .none
        | some m => exact .some ⟨hr, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem store_bytes_synced (a : Nat) (v : BitVec 64) (ks : List Nat)
    (current ghost : Option SailJoltState) (h : SameOption current ghost) :
    SameOption
      (ks.foldl (fun c k => c.bind fun st => Mmu.store_raw? st (a + k) (v.extractLsb' (8 * k) 8)) current)
      (ks.foldl (fun c k => c.bind fun st => Mmu.store_raw? st (a + k) (v.extractLsb' (8 * k) 8)) ghost) := by
  induction ks generalizing current ghost with
  | nil => exact h
  | cons k ks ih =>
    apply ih
    cases h with
    | none => exact .none
    | some he => exact store_raw_synced he (a + k) (v.extractLsb' (8 * k) 8)

theorem tracks_store_doubleword (address v : BitVec 64) :
    Tracks (Mmu.store_doubleword address v) := by
  intro s g h
  refine Synced.induction (P := fun s g =>
    SameResult (Mmu.store_doubleword address v s) (Mmu.store_doubleword address v g))
    (fun s regs choice tags count out hr => ?_) h
  have h' : Synced s ⟨⟨regs, choice, s.sail.mem, tags, count, out⟩, s.vregs, s.jolt_device,
      s.adviceTape, s.hostIO, s.code_guard, s.halted⟩ := ⟨hr, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold Mmu.store_doubleword
  dsimp only
  simp only [protected_store_synced h']
  split
  · exact .error _ h'
  · split
    · split
      · exact .ok _ ⟨hr, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact .error _ h'
    · have stored := store_bytes_synced address.toNat v (List.range 8) (some s) (some _) (.some h')
      generalize (List.range 8).foldl (fun c k => c.bind fun st =>
        Mmu.store_raw? st (address.toNat + k) (v.extractLsb' (8 * k) 8)) (some s) = real at stored ⊢
      generalize (List.range 8).foldl (fun c k => c.bind fun st =>
        Mmu.store_raw? st (address.toNat + k) (v.extractLsb' (8 * k) 8))
          (some ⟨⟨regs, choice, s.sail.mem, tags, count, out⟩, s.vregs, s.jolt_device,
            s.adviceTape, s.hostIO, s.code_guard, s.halted⟩) = ghost at stored ⊢
      cases stored with
      | none => exact .error _ h'
      | some he => exact .ok _ he

theorem sourceValue_synced {s g : SailJoltState} (h : Synced s g) (src : Src) :
    sourceValue src g = sourceValue src s := by
  cases src with
  | vreg q => simp only [sourceValue, h.vregs]
  | xreg q =>
    cases q
    simp only [sourceValue]
    split <;> first | rfl | rw [h.regs _ (by decide)]

theorem tracks_tape_modify (f : JoltAdviceTape → JoltAdviceTape) :
    Tracks (modify fun s : SailJoltState => { s with adviceTape := f s.adviceTape }) := by
  apply tracks_modify
  intro s g h
  exact { h with tape := congrArg f h.tape }

theorem tracks_halt (kind : JoltHaltKind) :
    Tracks (modify fun s : SailJoltState => { s with halted := some kind }) := by
  apply tracks_modify
  intro s g h
  exact { h with halted := rfl }

local macro "jolt_tracks" : tactic =>
  `(tactic| repeat' (first
    | exact tracks_readSrc _
    | exact tracks_writeDst _ _
    | exact tracks_pure _
    | exact tracks_throw _
    | exact tracks_tape_modify _
    | exact tracks_halt _
    | apply tracks_ite
    | refine tracks_bind ?_ (fun _ => ?_)
    | exact sail_jump _
    | exact sail_next_pc _
    | exact sail_read _ (by decide)
    | exact sail_write _ _
    | exact tracks_load_doubleword _
    | exact tracks_store_doubleword _ _
    | split))

theorem tracks_hostIO : Tracks execHostIO := by
  unfold execHostIO execHostIOWith
  refine tracks_get_bind (fun s g h => ?_) fun _ => ?_
  · have hload : Mmu.load? g = Mmu.load? s := by
      funext a
      unfold Mmu.load?
      rw [h.device, load_raw_synced h]
    simp only [hload, sourceValue_synced h, h.host]
  · dsimp only
    jolt_tracks
    all_goals exact tracks_tape_modify (fun tape => { tape with bytes := tape.bytes ++ _ })

theorem tracks_adviceLoad (rd : Dst) (n : BitVec 64) :
    Tracks (execInstr (.VirtualAdviceLoad rd n)) := by
  intro s g h
  simp only [execInstr, h.tape]
  cases readAdviceTape s.adviceTape n with
  | none => exact .error _ h
  | some pair =>
    obtain ⟨value, tape⟩ := pair
    exact tracks_bind (tracks_writeDst rd value) (fun _ => tracks_pure RETIRE_SUCCESS)
      { s with adviceTape := tape } { g with adviceTape := tape } { h with tape := rfl }

theorem tracks_execInstr (i : Instr) : Tracks (execInstr i) := by
  cases i
  case VirtualAdviceLoad rd n => exact tracks_adviceLoad rd n
  case VirtualHostIO => exact tracks_hostIO
  all_goals simp only [execInstr, execHalt]
  all_goals jolt_tracks

theorem rowsRun_synced : ∀ (instrs : List Instr) (s s' g : SailJoltState),
    RowsRun instrs s s' → Synced s g → ∃ g', RowsRun instrs g g' ∧ Synced s' g'
  | [], s, s', g, runs, h => ⟨g, rfl, by rw [show s' = s from runs]; exact h⟩
  | i :: rest, s, s', g, ⟨advice, middle, step, runs⟩, h => by
    have same := tracks_execInstr (i.withRuntimeAdvice advice) s g h
    rw [step] at same
    obtain ⟨gm, stepped, synced⟩ := same.ok_exists
    obtain ⟨g', runs', synced'⟩ := rowsRun_synced rest middle s' gm runs synced
    exact ⟨g', ⟨advice, gm, stepped, runs'⟩, synced'⟩

end SailFrame
