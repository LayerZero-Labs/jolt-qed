import JoltConstraints.theorems.Soundness.Layer5.LookupWrite
import JoltConstraints.theorems.Soundness.Layer4.Arithmetic
import JoltConstraints.theorems.Soundness.Layer5.RegisterInputs

open LeanRV64D

/-! One register-step proof for ADD, SUB and MUL. They share source recovery,
RangeCheck lookup consumption and register updates. Only the arithmetic flag,
the existing Layer 4 rule and the interpreter's operation vary.
At public pin ff6fc6568:
See : jolt/tracer/src/instruction/add.rs:17-26
See : jolt/tracer/src/instruction/sub.rs:17-26
See : jolt/tracer/src/instruction/mul.rs:17-26
See : jolt/crates/jolt-lookup-tables/src/instructions/riscv/add.rs:6-31
See : jolt/crates/jolt-lookup-tables/src/instructions/riscv/sub.rs:6-33
See : jolt/crates/jolt-lookup-tables/src/instructions/riscv/mul.rs:6-31 -/

set_option autoImplicit false

namespace JoltConstraints.Soundness

open Sail Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail LeanRV64D LeanRV64D.Functions JoltISA

/-- The three full-word arithmetic operations with two register operands. -/
inductive RegisterArithmetic where
  | add | sub | mul

/-- Select an existing ISA constructor; this does not define a new interpreter. -/
def RegisterArithmetic.instruction (operation : RegisterArithmetic)
    (destination : Dst) (lhs rhs : Src) : Instr :=
  match operation with
  | .add => .ADD destination lhs rhs
  | .sub => .SUB destination lhs rhs
  | .mul => .MUL destination lhs rhs

/-- The wrapped result stated by the shared step theorem. -/
def RegisterArithmetic.value (operation : RegisterArithmetic) (lhs rhs : BitVec 64) : BitVec 64 :=
  match operation with
  | .add => lhs + rhs
  | .sub => lhs - rhs
  | .mul => lhs * rhs

private def RegisterArithmetic.flag : RegisterArithmetic → CircuitFlags
  | .add => .AddOperands
  | .sub => .SubtractOperands
  | .mul => .MultiplyOperands

variable {F : Type} [Field F] {params : WitnessParams} {live : Fin 128 → Prop} {witness : WitnessType F params}
  {joltInstance : JoltInstance SourceInstruction} {privateInputs : JoltPrivateInputs}
  (charAbove2pow128Minus2pow64 : 2 ^ 128 - 2 ^ 64 < ringChar F)
  (context : ConstraintContext joltInstance privateInputs params)
  (equations : ConstraintEquations context.bytecode context.initialRam context.io context.entry witness)
  {t : Fin params.traceLength} {slot : Fin (2 ^ params.logBytecodeK)}
  (selected : bytecodeRa witness slot t = 1)
  {row : JoltInstructionRow} (rowIs : bytecodeRow context.bytecode slot.val = some row)
  (operation : RegisterArithmetic) {destination : Dst} {lhs rhs : Src}
  (instructionIs : row.instruction = operation.instruction destination lhs rhs)

include context rowIs instructionIs in
private theorem arithmetic_canonical :
    (JoltISA.RegisterEncoding.destinationIsCanonical destination = true ∧
      JoltISA.RegisterEncoding.sourceIsCanonical lhs = true) ∧
    JoltISA.RegisterEncoding.sourceIsCanonical rhs = true := by
  cases operation <;>
    simpa only [instructionIs, RegisterArithmetic.instruction,
      JoltISA.RegisterEncoding.instructionIsCanonical,
      JoltISA.Instr.destination?, JoltISA.Instr.rs1Operand?, JoltISA.Instr.rs2Operand?,
      Option.all_some, Option.all_none, Bool.and_true, Bool.true_and, Bool.and_eq_true] using
      (bytecodeRow_rowOk context rowIs).canonical

include charAbove2pow128Minus2pow64 context equations selected rowIs instructionIs

private theorem arithmetic_write_value {pre : SailJoltState}
    (agrees : RegisterAgreementOn live witness t pre)
    (leftLive : live (TraceWitness.sourceRegisterAddress lhs))
    (rightLive : live (TraceWitness.sourceRegisterAddress rhs)) :
    witness.RdWriteValue t =
      ((operation.value (sourceValue lhs pre) (sourceValue rhs pre)).toNat : F) := by
  have bound := two_pow_127_lt_char charAbove2pow128Minus2pow64
  have canonical := arithmetic_canonical context rowIs operation instructionIs
  obtain ⟨left, right⟩ := agrees.registerInputs bound context equations selected rowIs
    lhs rhs canonical.1.2 canonical.2
    (by cases operation <;> rw [instructionIs] <;> rfl)
    (by cases operation <;> rw [instructionIs] <;> rfl)
    (by cases operation <;> rw [instructionIs] <;> rfl) leftLive rightLive
  have writeFlag : witness.OpFlags .WriteLookupOutputToRD t = 1 := by
    cases operation <;>
      simpa only [bytecodeCircuitFlag, rowIs, instructionIs, RegisterArithmetic.instruction,
        JoltMetadata.circuitFlag, JoltMetadata.opcodeFlag] using!
        opFlag_of_selected_bytecode bound context equations .WriteLookupOutputToRD t slot selected
  have table : (bytecodeRow context.bytecode slot.val).bind
      (fun row => JoltMetadata.lookupTable row.instruction) = some .RangeCheck := by
    cases operation <;>
      simp only [rowIs, Option.bind_some, instructionIs, RegisterArithmetic.instruction,
        JoltMetadata.lookupTable]
  have active : witness.OpFlags operation.flag t = 1 := by
    have flag := opFlag_of_selected_bytecode bound context equations operation.flag t slot selected
    cases operation <;>
      simpa only [bytecodeCircuitFlag, rowIs, instructionIs, RegisterArithmetic.instruction,
        RegisterArithmetic.flag, JoltMetadata.circuitFlag, JoltMetadata.opcodeFlag] using! flag
  rw [rdWriteValue_eq_lookupOutput equations.rdWriteEqLookupIfWriteLookupToRd t writeFlag]
  cases operation with
  | add =>
    exact lookupOutput_rangeCheck_add charAbove2pow128Minus2pow64 context equations t slot
      selected table active _ _ left right
  | sub =>
    exact lookupOutput_rangeCheck_sub charAbove2pow128Minus2pow64 context equations t slot
      selected table active _ _ left right
  | mul =>
    exact lookupOutput_rangeCheck_mul charAbove2pow128Minus2pow64 context equations t slot
      selected table active _ _ left right

/-- ADD, SUB and MUL execute with their constrained wrapped result and preserve
register agreement. All source/destination aliases are allowed, and the write
and execution conclusions also cover the final cycle.
The source registers must be live, and the destination is added to the live set.
For example, a division row can initialize a dead temporary from live operands. -/
theorem arithmetic_step {pre : SailJoltState} (agrees : RegisterAgreementOn live witness t pre)
    (leftLive : live (TraceWitness.sourceRegisterAddress lhs))
    (rightLive : live (TraceWitness.sourceRegisterAddress rhs))
    (answer : BitVec 64) (advice : row.instruction.RuntimeAdvice) :
    let value := operation.value (sourceValue lhs pre) (sourceValue rhs pre)
    witness.RdWriteValue t = (value.toNat : F) ∧
    execWithTapeAnswer (row.instruction.withRuntimeAdvice advice) answer pre =
      .ok RETIRE_SUCCESS (afterWriteDst destination value pre) ∧
    ∀ next : t.val + 1 < params.traceLength,
      RegisterAgreementOn
        (fun register => live register ∨ register = TraceWitness.destinationRegisterAddress destination)
        witness ⟨t.val + 1, next⟩ (afterWriteDst destination value pre) := by
  dsimp only
  have canonical := arithmetic_canonical context rowIs operation instructionIs
  have leftRead := (agrees.read lhs canonical.1.2 leftLive).1
  have rightRead := (agrees.read rhs canonical.2 rightLive).1
  have encoded := arithmetic_write_value charAbove2pow128Minus2pow64 context equations selected rowIs
    operation instructionIs agrees leftLive rightLive
  apply registerWriteOn_step context equations selected rowIs charAbove2pow128Minus2pow64 agrees
    destination (by cases operation <;> rw [instructionIs] <;> rfl) _ encoded answer advice
  rw [withRuntimeAdvice_eq_of_noAdvice _ advice (by cases operation <;> rw [instructionIs] <;> rfl)]
  cases operation <;> rw [instructionIs] <;>
    simp only [RegisterArithmetic.instruction, RegisterArithmetic.value,
      execWithTapeAnswer, execInstr, bind, EStateM.bind, leftRead, rightRead,
      addWide_low, subWide_low, mulWide_low]

end JoltConstraints.Soundness
