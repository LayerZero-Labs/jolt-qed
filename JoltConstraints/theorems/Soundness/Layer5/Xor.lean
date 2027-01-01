import JoltConstraints.theorems.Soundness.Layer5.LookupWrite
import JoltConstraints.theorems.Soundness.Layer4.Bitwise
import JoltConstraints.theorems.Soundness.Layer5.RegisterInputs

open LeanRV64D

/-! Execute a selected XOR row using its constrained register operands and
lookup output. This includes the virtual-register comparison in SC's expansion;
no interpretation of those registers as a reservation is needed. -/

set_option autoImplicit false

namespace JoltConstraints.Soundness

open Sail Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail LeanRV64D LeanRV64D.Functions JoltISA

variable {F : Type} [Field F] {params : WitnessParams} {live : Fin 128 → Prop} {witness : WitnessType F params}
  {joltInstance : JoltInstance SourceInstruction} {privateInputs : JoltPrivateInputs}
  (charAbove2pow128Minus2pow64 : 2 ^ 128 - 2 ^ 64 < ringChar F)
  (context : ConstraintContext joltInstance privateInputs params)
  (equations : ConstraintEquations context.bytecode context.initialRam context.io context.entry witness)
  {t : Fin params.traceLength} {slot : Fin (2 ^ params.logBytecodeK)}
  (selected : bytecodeRa witness slot t = 1)
  {row : JoltInstructionRow} (rowIs : bytecodeRow context.bytecode slot.val = some row)
  {destination : Dst} {lhs rhs : Src}
  (instructionIs : row.instruction = .XOR destination lhs rhs)

include context rowIs instructionIs in
private theorem xor_canonical :
    (JoltISA.RegisterEncoding.destinationIsCanonical destination = true ∧
      JoltISA.RegisterEncoding.sourceIsCanonical lhs = true) ∧
    JoltISA.RegisterEncoding.sourceIsCanonical rhs = true := by
  simpa only [instructionIs, JoltISA.RegisterEncoding.instructionIsCanonical,
      JoltISA.Instr.destination?, JoltISA.Instr.rs1Operand?, JoltISA.Instr.rs2Operand?,
      Option.all_some, Option.all_none, Bool.and_true, Bool.true_and,
    Bool.and_eq_true] using (bytecodeRow_rowOk context rowIs).canonical

include charAbove2pow128Minus2pow64 context equations selected rowIs instructionIs

private theorem xor_inputs {pre : SailJoltState}
    (agrees : RegisterAgreementOn live witness t pre)
    (leftLive : live (TraceWitness.sourceRegisterAddress lhs))
    (rightLive : live (TraceWitness.sourceRegisterAddress rhs)) :
    witness.LeftInstructionInput t = ((sourceValue lhs pre).toNat : F) ∧
    witness.RightInstructionInput t = ((sourceValue rhs pre).toNat : F) := by
  have canonical := xor_canonical context rowIs instructionIs
  exact agrees.registerInputs (two_pow_127_lt_char charAbove2pow128Minus2pow64)
    context equations selected rowIs lhs rhs canonical.1.2 canonical.2
    (by rw [instructionIs]; rfl) (by rw [instructionIs]; rfl)
    (by rw [instructionIs]; rfl) leftLive rightLive

private theorem xor_write_value {pre : SailJoltState}
    (agrees : RegisterAgreementOn live witness t pre)
    (leftLive : live (TraceWitness.sourceRegisterAddress lhs))
    (rightLive : live (TraceWitness.sourceRegisterAddress rhs)) :
    witness.RdWriteValue t = (((sourceValue lhs pre ^^^ sourceValue rhs pre).toNat : F)) := by
  obtain ⟨left, right⟩ :=
    xor_inputs charAbove2pow128Minus2pow64 context equations selected rowIs instructionIs agrees leftLive rightLive
  exact lookupWrite_value_of_raf_zero (two_pow_127_lt_char charAbove2pow128Minus2pow64)
    context equations selected rowIs (sourceValue lhs pre) (sourceValue rhs pre) _ .Xor
    (by rw [instructionIs]; rfl) (by rw [instructionIs]; rfl)
    (by rw [instructionIs]; rfl) left right
    (lookupOutput_xor (two_pow_127_lt_char charAbove2pow128Minus2pow64) context equations t slot
      selected (sourceValue lhs pre) (sourceValue rhs pre))

/-- A selected XOR row executes with its constrained result and preserves
register agreement at the next cycle. Both operands are read before the write,
so source/destination aliases and virtual registers need no extra premises.
Execution applies runtime advice as in the trace definition. Execution and the
result also cover the last cycle, which has no next column.
The source registers must be live, and the destination is added to the live set.
For example, a division row can initialize a dead temporary from live operands. -/
theorem xor_step {pre : SailJoltState} (agrees : RegisterAgreementOn live witness t pre)
    (leftLive : live (TraceWitness.sourceRegisterAddress lhs))
    (rightLive : live (TraceWitness.sourceRegisterAddress rhs))
    (answer : BitVec 64) (advice : row.instruction.RuntimeAdvice) :
    let value := sourceValue lhs pre ^^^ sourceValue rhs pre
    witness.RdWriteValue t = (value.toNat : F) ∧
    execWithTapeAnswer (row.instruction.withRuntimeAdvice advice) answer pre =
      .ok RETIRE_SUCCESS (afterWriteDst destination value pre) ∧
    ∀ next : t.val + 1 < params.traceLength,
      RegisterAgreementOn
        (fun register => live register ∨ register = TraceWitness.destinationRegisterAddress destination)
        witness ⟨t.val + 1, next⟩ (afterWriteDst destination value pre) := by
  dsimp only
  have canonical := xor_canonical context rowIs instructionIs
  have encoded := xor_write_value charAbove2pow128Minus2pow64 context equations
    selected rowIs instructionIs agrees leftLive rightLive
  have leftRead := (agrees.read lhs canonical.1.2 leftLive).1
  have rightRead := (agrees.read rhs canonical.2 rightLive).1
  apply registerWriteOn_step context equations selected rowIs charAbove2pow128Minus2pow64 agrees
    destination (by rw [instructionIs]; rfl) _ encoded answer advice
  rw [withRuntimeAdvice_eq_of_noAdvice _ advice (by rw [instructionIs]; rfl)]
  rw [instructionIs]
  simp only [execWithTapeAnswer, execInstr, bind, EStateM.bind, leftRead, rightRead,
    jolt_xor_value]

end JoltConstraints.Soundness
