import JoltConstraints.theorems.SailSoundness.Fetch

open Sail Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
  LeanRV64D LeanRV64D.Functions

set_option autoImplicit false

noncomputable section

namespace SailPrelude

theorem should_inc (s : SailState) (hinv : Step.StepInvariant s) :
    ∃ inc, should_inc_minstret Privilege.Machine s = .ok inc s := by
  obtain ⟨c, hc⟩ := Step.readReg_present Register.mcountinhibit s (hinv.present _)
  obtain ⟨m, hm⟩ := Step.readReg_present Register.minstretcfg s (hinv.present _)
  unfold should_inc_minstret
  simp only [bind, EStateM.bind, hc, pure, EStateM.pure, _root_.andM]
  cases toBool (_get_Counterin_IR c == 0#1)
  · exact ⟨_, rfl⟩
  · simp only [EStateM.bind, hm]
    exact ⟨_, rfl⟩

theorem fixed_setReg {init t : SailState} (fixed : SailStepStart.Fixed init t) (r : Register)
    (hr : r ∈ decodeFreeRegisters) (v : RegisterType r) :
    SailStepStart.Fixed init (Step.setReg t r v) := fun r' hr' => by
  rw [Step.setReg_get?_ne _ _ (fun h => hr' (by rw [← h]; exact hr))]
  exact fixed r' hr'

theorem present_setReg {t : SailState} (present : AllRegistersPresent t) (r : Register)
    (v : RegisterType r) : AllRegistersPresent (Step.setReg t r v) :=
  insert_keeps_present _ _ _ present

theorem bind_ok {α β : Type} (m : SailM α) (f : α → SailM β) (P P' : SailState) (a : α)
    (h : m P = .ok a P') : (m >>= f) P = f a P' := by
  show EStateM.bind m f P = f a P'
  unfold EStateM.bind
  rw [h]

theorem executeFull_of_execute (ast : instruction) (P P' : SailState)
    (r : ExecutionResult) (ran : execute ast P = .ok r P') (notAs : ∀ o, r ≠ .ExecuteAs o) :
    Step.executeFull ast P = .ok r P' := by
  unfold Step.executeFull
  rw [bind_ok _ _ P P' r ran]
  cases r
  case ExecuteAs o => exact absurd rfl (notAs o)
  all_goals rfl

theorem executeFull_of_as (cast ast : instruction) (P P' : SailState)
    (r : ExecutionResult) (redirect : execute cast P = .ok (.ExecuteAs ast) P)
    (ran : execute ast P = .ok r P') :
    Step.executeFull cast P = .ok r P' := by
  unfold Step.executeFull
  rw [bind_ok _ _ P P (.ExecuteAs ast) redirect]
  exact ran

theorem executeAndFinish_of_full (ast : instruction) (bits : BitVec 32) (P P' : SailState)
    (r : ExecutionResult) (full : Step.executeFull ast P = .ok r P') :
    Step.executeAndFinish ast bits P = Step.stepFinish (.Step_Execute (r, bits)) P' := by
  unfold Step.executeAndFinish
  exact bind_ok _ _ P P' r full

theorem try_step_source (layout : MemoryLayout) (hl : SailPlatform.Layout layout layout.ram_size)
    (init s : SailState) (hInit : SailStepStart.InitRegs layout init)
    (fixed : SailStepStart.Fixed init s) (present : AllRegistersPresent s)
    (b : BitVec 64) (hb : s.regs.get? Register.mstatus = some b)
    (legal : b &&& ~~~0x88#64 = 0x1800#64)
    (row : SourceInstructionRow SourceInstruction) (i : RiscvInstruction)
    (dec : SailDecodesRowAt init row i)
    (hpc : s.regs.get? Register.PC = some row.address) (halign : row.address.getLsbD 0 = false)
    (hram : ∀ k, init.mem.get? (row.address.toNat + k) ≠ none →
      SailPlatform.InRam layout.ram_size row.address.toNat (k + 1))
    (code : ∀ k < (if row.is_compressed then 2 else 4), ∀ v,
      init.mem.get? (row.address.toNat + k) = some v → s.mem.get? (row.address.toNat + k) = some v) :
    ∃ (inc : Bool) (bits : BitVec 32) (ast : instruction), i.SailMatches ast ∧
      ∀ n r P', execute ast (Step.preludeState s inc row.address
          (if row.is_compressed then (2 : Int) else 4)) = .ok r P' →
        (∀ o, r ≠ .ExecuteAs o) →
        try_step n false s = Step.stepFinish (.Step_Execute (r, bits)) P' := by
  have ready := SailStepStart.ready hInit fixed present
  obtain ⟨inc, hinc⟩ := should_inc s ready.step
  let s1 := Step.setReg s Register.minstret_increment inc
  have fixed1 : SailStepStart.Fixed init s1 :=
    fixed_setReg fixed Register.minstret_increment (by decide) inc
  have ready1 := SailStepStart.ready hInit fixed1 (present_setReg present Register.minstret_increment inc)
  have hpc1 : s1.regs.get? Register.PC = some row.address := by
    rw [Step.setReg_get?_ne _ _ (by decide)]
    exact hpc
  have hb1 : s1.regs.get? Register.mstatus = some b := by
    rw [Step.setReg_get?_ne _ _ (by decide)]
    exact hb
  have context := SailStepStart.same_decode hInit fixed1 b hb1 legal
  obtain ⟨ast, hmatch, b0, b1, h0, h1, rvc, rest⟩ := dec
  have code0 := code 0 (by split <;> omega) b0 (by simpa using h0)
  have code1 := code 1 (by split <;> omega) b1 h1
  simp only [Nat.add_zero] at code0
  have ram1 := hram 1 (by rw [h1]; simp)
  refine ⟨inc, ?_⟩
  split at rest
  · rename_i compressed
    obtain ⟨cast, hdec, redirect⟩ := rest
    have hfetch := SailFetch.fetch_compressed s1 layout hl ready1 row.address hpc1 halign ram1
      b0 b1 code0 code1 (by rw [rvc, compressed])
    refine ⟨zero_extend (m := 32) (b1 ++ b0), ast, hmatch, fun n r P' ran notAs => ?_⟩
    rw [Step.try_step_compressed n s ready.step inc hinc row.address hpc (b1 ++ b0) cast hfetch
      (hdec s1 context)]
    simp only [compressed, ite_true] at ran
    exact executeAndFinish_of_full cast _ _ P' r (executeFull_of_as cast ast _ P' r (redirect _) ran)
  · rename_i notCompressed
    obtain ⟨b2, b3, h2, h3, hdec⟩ := rest
    have code2 := code 2 (by simp [notCompressed]) b2 h2
    have code3 := code 3 (by simp [notCompressed]) b3 h3
    have ram3 := hram 3 (by rw [h3]; simp)
    have hfetch := SailFetch.fetch_base s1 layout hl ready1 row.address hpc1 halign ram3
      b0 b1 b2 b3 code0 code1 code2 code3 (by rw [rvc]; simpa using notCompressed)
    refine ⟨zero_extend (m := 32) (b3 ++ b2 ++ b1 ++ b0 : BitVec 32), ast, hmatch,
      fun n r P' ran notAs => ?_⟩
    rw [Step.try_step_base n s ready.step inc hinc row.address hpc _ ast hfetch (hdec s1 context)]
    simp only [notCompressed, Bool.false_eq_true, ite_false] at ran
    exact executeAndFinish_of_full ast _ _ P' r (executeFull_of_execute ast _ P' r ran notAs)

end SailPrelude
