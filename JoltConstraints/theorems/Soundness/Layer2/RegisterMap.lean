import JoltConstraints.theorems.register_encoding
import JoltConstraints.theorems.trace_interface
import JoltConstraints.translation.constraint_context
import JoltConstraints.translation.Constraints.BytecodeReadSelectors

open LeanRV64D

/-! Register addresses identify operands only when their representations are
canonical: x0–x31 use architectural registers, and addresses 32–127 use virtual
registers. The raw constructors can alias, so decoding an encoded operand
requires canonicality. Expanded bytecode supplies that condition. -/

set_option autoImplicit false

namespace JoltConstraints.Soundness

/-- The fixed destination selector encodes exactly the instruction's destination. -/
theorem bytecodeRdRegister_eq_destination (instruction : JoltISA.Instr) :
    bytecodeRdRegister instruction =
      instruction.destination?.map TraceWitness.destinationRegisterAddress := by
  cases instruction <;> rfl

/-- A real bytecode row inherits validity and operand canonicality directly
from expansion. The larger `expand_program_rows_valid` bundle's
`noEarlyNextPCChange` field depends on `sys_enable_experimental_extensions`;
the narrower facts here do not need that Sail configuration constant. -/
theorem bytecodeRow_rowOk
    {joltInstance : JoltInstance SourceInstruction} {privateInputs : JoltPrivateInputs}
    {params : WitnessParams}
    (context : ConstraintContext joltInstance privateInputs params)
    {address : Nat} {row : JoltInstructionRow}
    (present : bytecodeRow context.bytecode address = some row) :
    ExpansionRows.RowOk row := by
  cases address with
  | zero => simp [bytecodeRow] at present
  | succ index =>
    obtain ⟨inRange, rowEq⟩ := Array.getElem?_eq_some_iff.mp present
    subst row
    exact ExpansionRows.expand_program_rowOk _ _ context.expands _
      (Array.getElem_mem_toList inRange)

end JoltConstraints.Soundness
