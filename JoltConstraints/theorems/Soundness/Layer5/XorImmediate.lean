import JoltConstraints.theorems.Soundness.Layer5.LookupWrite
import JoltConstraints.theorems.Soundness.Layer4.Bitwise
import JoltConstraints.theorems.Soundness.Layer5.RegisterInputs

open LeanRV64D

/-! Execute a selected XORI row using the shared register/immediate inputs,
XOR lookup and register write. The immediate is already decoded to 64 bits.
At public pin ff6fc6568:
See : jolt/tracer/src/instruction/xori.rs:20-27
See : jolt/crates/jolt-lookup-tables/src/instructions/riscv/xori.rs:6-24 -/

set_option autoImplicit false

namespace JoltConstraints.Soundness

open Sail Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail LeanRV64D LeanRV64D.Functions JoltISA

variable {F : Type} [Field F] {params : WitnessParams} {witness : WitnessType F params}
  {joltInstance : JoltInstance SourceInstruction} {privateInputs : JoltPrivateInputs}
  (charAbove2pow128Minus2pow64 : 2 ^ 128 - 2 ^ 64 < ringChar F)
  (context : ConstraintContext joltInstance privateInputs params)
  (equations : ConstraintEquations context.bytecode context.initialRam context.io context.entry witness)
  {live : Fin 128 → Prop} {t : Fin params.traceLength} {slot : Fin (2 ^ params.logBytecodeK)}
  (selected : bytecodeRa witness slot t = 1)
  {row : JoltInstructionRow} (rowIs : bytecodeRow context.bytecode slot.val = some row)
  {destination : Dst} {source : Src} {imm : BitVec 64}
  (instructionIs : row.instruction = .XORI destination source imm)

include context rowIs instructionIs in
private theorem xori_canonical :
    JoltISA.RegisterEncoding.destinationIsCanonical destination = true ∧
    JoltISA.RegisterEncoding.sourceIsCanonical source = true := by
  simpa only [instructionIs, JoltISA.RegisterEncoding.instructionIsCanonical,
      JoltISA.Instr.destination?, JoltISA.Instr.rs1Operand?, JoltISA.Instr.rs2Operand?,
      Option.all_some, Option.all_none, Bool.and_true, Bool.true_and,
    Bool.and_eq_true] using (bytecodeRow_rowOk context rowIs).canonical

include charAbove2pow128Minus2pow64 context equations selected rowIs instructionIs

private theorem xori_inputs {pre : SailJoltState}
    (agrees : RegisterAgreementOn live witness t pre)
    (sourceLive : live (TraceWitness.sourceRegisterAddress source)) :
    witness.LeftInstructionInput t = ((sourceValue source pre).toNat : F) ∧
    witness.RightInstructionInput t = (imm.toNat : F) := by
  exact agrees.immediateInputs (two_pow_127_lt_char charAbove2pow128Minus2pow64)
    context equations selected rowIs source imm
    (xori_canonical context rowIs instructionIs).2
    (by rw [instructionIs]; rfl) (by rw [instructionIs]; rfl)
    (by rw [instructionIs]; rfl) sourceLive

private theorem xori_write_value {pre : SailJoltState}
    (agrees : RegisterAgreementOn live witness t pre)
    (sourceLive : live (TraceWitness.sourceRegisterAddress source)) :
    witness.RdWriteValue t = ((sourceValue source pre ^^^ imm).toNat : F) := by
  obtain ⟨left, right⟩ :=
    xori_inputs charAbove2pow128Minus2pow64 context equations selected rowIs instructionIs agrees sourceLive
  exact lookupWrite_value_of_raf_zero (two_pow_127_lt_char charAbove2pow128Minus2pow64)
    context equations selected rowIs (sourceValue source pre) imm _ .Xor
    (by rw [instructionIs]; rfl) (by rw [instructionIs]; rfl)
    (by rw [instructionIs]; rfl) left right
    (lookupOutput_xor (two_pow_127_lt_char charAbove2pow128Minus2pow64) context equations t slot
      selected (sourceValue source pre) imm)

/-- XORI writes its constrained bitwise result and preserves register agreement.
Source/destination aliases are allowed; execution also covers the final cycle.
The source is live; the destination joins the live set after the row.
For example, XORI can read a live source and initialize a temporary. -/
theorem xori_step {pre : SailJoltState} (agrees : RegisterAgreementOn live witness t pre)
    (sourceLive : live (TraceWitness.sourceRegisterAddress source))
    (answer : BitVec 64) (advice : row.instruction.RuntimeAdvice) :
    let value := sourceValue source pre ^^^ imm
    witness.RdWriteValue t = (value.toNat : F) ∧
    execWithTapeAnswer (row.instruction.withRuntimeAdvice advice) answer pre =
      .ok RETIRE_SUCCESS (afterWriteDst destination value pre) ∧
    ∀ next : t.val + 1 < params.traceLength,
      RegisterAgreementOn
        (fun register => live register ∨ register = TraceWitness.destinationRegisterAddress destination)
        witness ⟨t.val + 1, next⟩ (afterWriteDst destination value pre) := by
  dsimp only
  have sourceCanonical := (xori_canonical context rowIs instructionIs).2
  have encoded := xori_write_value charAbove2pow128Minus2pow64 context equations
    selected rowIs instructionIs agrees sourceLive
  have read := (agrees.read source sourceCanonical sourceLive).1
  apply registerWriteOn_step context equations selected rowIs charAbove2pow128Minus2pow64 agrees
    destination (by rw [instructionIs]; rfl) _ encoded answer advice
  rw [withRuntimeAdvice_eq_of_noAdvice _ advice
    (by rw [instructionIs]; rfl)]
  rw [instructionIs]
  simp only [execWithTapeAnswer, execInstr, bind, EStateM.bind, read, jolt_xor_value]

end JoltConstraints.Soundness
