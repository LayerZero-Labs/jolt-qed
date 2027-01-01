import JoltConstraints.theorems.Completeness.Helpers.RegistersValHistoryProofHelpers
import JoltConstraints.translation.Constraints.BytecodeReadSelectors
import JoltConstraints.translation.witness.helpers.rs1_ra
import JoltConstraints.translation.witness.helpers.rs1_value
import JoltConstraints.translation.witness.helpers.rs2_ra
import JoltConstraints.translation.witness.helpers.rs2_value

open LeanRV64D

/-!
Source-register reads for the honest register witness.
Each real row selects at most one first and one second source register.
The selected register's replayed history equals the row's pre-state value.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

open scoped BigOperators

namespace JoltConstraints

/-- The normalized first-register selector is the address of `JoltISA.Instr.rs1Operand?`,
when present; for example, ADD selects the address of its first source. -/
theorem bytecodeRs1Register_eq_rs1Operand (instruction : JoltISA.Instr) :
    bytecodeRs1Register instruction =
      (JoltISA.Instr.rs1Operand? instruction).map TraceWitness.sourceRegisterAddress := by
  cases instruction <;> rfl

/-- The normalized second-register selector is the address of `JoltISA.Instr.rs2Operand?`,
when present; for example, ADD selects the address of its second source. -/
theorem bytecodeRs2Register_eq_rs2Operand (instruction : JoltISA.Instr) :
    bytecodeRs2Register instruction =
      (JoltISA.Instr.rs2Operand? instruction).map TraceWitness.sourceRegisterAddress := by
  cases instruction <;> rfl

theorem rs1Ra_real
    {F : Type} [Field F] (p : WitnessParams)
    {joltInstance : JoltInstance SourceInstruction} {privateInputs : JoltPrivateInputs} (trace : HonestTrace joltInstance privateInputs)
    (t : Fin p.traceLength) (hb : t.val < trace.rows.size)
    (register : Fin 128) :
    TraceWitness.Rs1Ra (F := F) p trace register t =
      match JoltISA.Instr.rs1Operand?
          trace.bytecode[(trace.rows[t.val]'hb).rowIndex].instruction with
      | some src =>
          if register = TraceWitness.sourceRegisterAddress src then 1 else 0
      | none => 0 := by
  unfold TraceWitness.Rs1Ra
  simp only [dite_eq_left hb]
  cases instr :
      trace.bytecode[(trace.rows[t.val]'hb).rowIndex].instruction <;>
    simp [JoltISA.Instr.rs1Operand?]

/-- On a row of a trace, `Rs1Value` is its first source operand's pre-state
value, or zero when the instruction has no first source; for example, ADD reads
its first register operand here. -/
theorem rs1Value_real
    {F : Type} [Field F] (p : WitnessParams)
    (trace : Trace)
    (t : Fin p.traceLength) (hb : t.val < trace.rows.size) :
    TraceWitness.Rs1Value (F := F) p trace t =
      match JoltISA.Instr.rs1Operand?
          trace.bytecode[(trace.rows[t.val]'hb).rowIndex].instruction with
      | some src => ((JoltISA.sourceValue src (trace.rows[t.val]'hb).preState).toNat : F)
      | none => 0 := by
  unfold TraceWitness.Rs1Value
  simp only [dite_eq_left hb]
  cases instr :
      trace.bytecode[(trace.rows[t.val]'hb).rowIndex].instruction <;>
    simp [JoltISA.Instr.rs1Operand?]

theorem rs2Ra_real
    {F : Type} [Field F] (p : WitnessParams)
    {joltInstance : JoltInstance SourceInstruction} {privateInputs : JoltPrivateInputs} (trace : HonestTrace joltInstance privateInputs)
    (t : Fin p.traceLength) (hb : t.val < trace.rows.size)
    (register : Fin 128) :
    TraceWitness.Rs2Ra (F := F) p trace register t =
      match JoltISA.Instr.rs2Operand?
          trace.bytecode[(trace.rows[t.val]'hb).rowIndex].instruction with
      | some src =>
          if register = TraceWitness.sourceRegisterAddress src then 1 else 0
      | none => 0 := by
  unfold TraceWitness.Rs2Ra
  simp only [dite_eq_left hb]
  cases instr :
      trace.bytecode[(trace.rows[t.val]'hb).rowIndex].instruction <;>
    simp [JoltISA.Instr.rs2Operand?]

/-- On a row of a trace, `Rs2Value` is its second source operand's pre-state
value, or zero when the instruction has no second source; for example, ADD
reads its second register operand here. -/
theorem rs2Value_real
    {F : Type} [Field F] (p : WitnessParams)
    (trace : Trace)
    (t : Fin p.traceLength) (hb : t.val < trace.rows.size) :
    TraceWitness.Rs2Value (F := F) p trace t =
      match JoltISA.Instr.rs2Operand?
          trace.bytecode[(trace.rows[t.val]'hb).rowIndex].instruction with
      | some src => ((JoltISA.sourceValue src (trace.rows[t.val]'hb).preState).toNat : F)
      | none => 0 := by
  unfold TraceWitness.Rs2Value
  simp only [dite_eq_left hb]
  cases instr :
      trace.bytecode[(trace.rows[t.val]'hb).rowIndex].instruction <;>
    simp [JoltISA.Instr.rs2Operand?]

/-- On a real row, the replayed history of a canonical source register is the
source value in the row's pre-state. -/
theorem registersVal_source_eq_preState
    {F : Type} [Field F] (p : WitnessParams)
    {joltInstance : JoltInstance SourceInstruction} {privateInputs : JoltPrivateInputs} (trace : HonestTrace joltInstance privateInputs)
    (traceFits : p.ProverPaddedFor trace.rows.size)
    (initialRegistersZero : ∀ src : JoltISA.Src,
      JoltISA.sourceValue src trace.initialState = 0)
    (t : Fin p.traceLength) (hb : t.val < trace.rows.size)
    (src : JoltISA.Src) (hcanon : JoltISA.RegisterEncoding.sourceIsCanonical src = true) :
    TraceWitness.RegistersVal (F := F) p trace (TraceWitness.sourceRegisterAddress src) t =
      ((JoltISA.sourceValue src (trace.rows[t.val]'hb).preState).toNat : F) := by
  have h := register42_registersVal_preState (F := F) p trace traceFits
    initialRegistersZero (TraceWitness.sourceRegisterAddress src) t.val hb
  rw [JoltConstraints.RegisterEncoding.sourceOfRegisterAddress_sourceRegisterAddress src hcanon] at h
  exact h

end JoltConstraints
