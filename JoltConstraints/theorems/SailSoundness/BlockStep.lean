import JoltConstraints.theorems.SailSoundness.AssumptionsSatisfied.Bundles
import JoltConstraints.theorems.SailSoundness.Prelude
import JoltConstraints.theorems.SailSoundness.Finish
import JoltConstraints.theorems.SailSoundness.Frame
import JoltConstraints.theorems.execution_facts

open Sail Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
  LeanRV64D LeanRV64D.Functions JoltISA JoltConstraints

set_option autoImplicit false

noncomputable section

namespace SailBlock

theorem project_of_not_csr (js : SailJoltState) (r : Register) (h : r ∉ SailFrame.csrRegisters) :
    (System.systemProject js).regs.get? r = js.sail.regs.get? r := by
  simp only [SailFrame.csrRegisters, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  exact System.systemProject_get?_of_not_overlaid js r ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
    h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩

theorem project_congr {a b : SailJoltState} (vregs : a.vregs = b.vregs) (r : Register)
    (base : r ∉ SailFrame.csrRegisters → a.sail.regs.get? r = b.sail.regs.get? r)
    (h1 : r ≠ Register.minstret) (h2 : r ≠ Register.minstret_increment) :
    (System.systemProject a).regs.get? r = (System.systemProject b).regs.get? r := by
  by_cases hr : r ∈ SailFrame.csrRegisters
  · simp only [SailFrame.csrRegisters, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd rfl h1
      | exact absurd rfl h2
      | simp [System.systemProject, Std.ExtDHashMap.get?_insert, vregs]
  · rw [project_of_not_csr a r hr, project_of_not_csr b r hr]
    exact base hr

theorem project_present (js : SailJoltState) (h : AllRegistersPresent js.sail) :
    AllRegistersPresent (System.systemProject js) :=
  have k := insert_keeps_present
  k _ _ _ (k _ _ _ (k _ _ _ (k _ _ _ (k _ _ _ (k _ _ _ (k _ _ _ (k _ _ _ (k _ _ _ h))))))))

theorem linked_of {Q : SailJoltState}
    (overlay : ∀ r, r ∈ SailFrame.csrRegisters → r ≠ Register.minstret →
      r ≠ Register.minstret_increment → Q.sail.regs.get? r = (System.systemProject Q).regs.get? r) :
    System.systemProject Q = Q.sail := by
  have regs : (System.systemProject Q).regs = Q.sail.regs := by
    apply Std.ExtDHashMap.ext_get?
    intro r
    by_cases hr : r ∈ SailFrame.csrRegisters ∧ r ≠ Register.minstret ∧
        r ≠ Register.minstret_increment
    · exact (overlay r hr.1 hr.2.1 hr.2.2).symm
    · apply System.systemProject_get?_of_not_overlaid
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;>
        simp [SailFrame.csrRegisters] at hr
  calc System.systemProject Q = { Q.sail with regs := (System.systemProject Q).regs } := rfl
    _ = Q.sail := by rw [regs]

theorem prelude_get? (s : SailState) (inc : Bool) (pc : BitVec 64) (len : Int) (r : Register)
    (h1 : r ≠ Register.minstret_increment) (h2 : r ≠ Register.nextPC) :
    (Step.preludeState s inc pc len).regs.get? r = s.regs.get? r := by
  unfold Step.preludeState
  rw [Step.setReg_get?_ne _ _ (Ne.symm h2), Step.setReg_get?_ne _ _ (Ne.symm h1)]

theorem rows_present : ∀ (instrs : List Instr) (s t : SailJoltState), RowsRun instrs s t →
    AllRegistersPresent s.sail → AllRegistersPresent t.sail
  | [], s, t, runs, h => by rw [show t = s from runs]; exact h
  | _ :: rest, s, t, ⟨_, middle, step, runs⟩, h =>
    rows_present rest middle t runs (execInstr_keeps_registers _ s middle _ step h)

theorem ecall_handler {Q Q' : SailJoltState} (h : System.EcallProgramEqSailAssumptions Q)
    (run : execProgram ecallProgramAuto Q = .ok RETIRE_SUCCESS Q') (pc : BitVec 64)
    (hpriv : (System.systemProject Q).regs.get? Register.cur_privilege = some Privilege.Machine)
    (hpc : (System.systemProject Q).regs.get? Register.PC = some pc) :
    ∃ ctl, execute (.ECALL ()) (System.systemProject Q) =
        .ok (.Trap (Privilege.Machine, ctl, pc)) (System.systemProject Q) ∧
      (exception_handler Privilege.Machine ctl pc >>= set_next_pc) (System.systemProject Q) =
        .ok () (System.systemProject Q') := by
  have exec := Step.execute_ECALL_machine _ pc hpriv hpc
  refine ⟨_, exec, ?_⟩
  have stmt := System.ecallProgram_eq_sail_projected Q h
  unfold System.ecallProgramEqSailStatement System.sailEcall at stmt
  have lhs : System.systemProjectResult ((execProgram ecallProgramAuto *> pure ()).run Q) =
      .ok () (System.systemProject Q') := by
    show System.systemProjectResult (EStateM.seqRight (execProgram ecallProgramAuto)
      (fun _ => pure ()) Q) = _
    simp only [EStateM.seqRight, run]
    rfl
  rw [lhs] at stmt
  simp only [EStateM.run, bind, EStateM.bind, exec] at stmt
  exact stmt.symm

end SailBlock
