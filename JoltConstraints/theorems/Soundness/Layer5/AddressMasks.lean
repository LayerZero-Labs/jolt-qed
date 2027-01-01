import JoltConstraints.theorems.Soundness.Layer5.LookupWrite
import JoltConstraints.theorems.Soundness.Layer4.Word
import JoltConstraints.theorems.Soundness.Layer4.Arithmetic
import JoltConstraints.theorems.Soundness.Layer5.RegisterInputs

open LeanRV64D

/-! Byte, halfword, and word lane-mask rows use the
checked wide sum of the base register and decoded immediate as the lookup index.
Jolt's tracer at ff6fc6568: `tracer/src/instruction/virtual_window_mask_b.rs`
(`VirtualWindowMaskB::exec`), and the corresponding H/W implementations. -/

set_option autoImplicit false

namespace JoltConstraints.Soundness

open Sail Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail LeanRV64D LeanRV64D.Functions JoltISA

/-- The three lane-mask widths; for example, `halfword` selects two bytes. -/
inductive AddressMask where
  | byte | halfword | word

/-- Construct a lane-mask row from its destination, base and immediate.
For example, `byte` constructs VirtualWindowMaskB. -/
def AddressMask.instruction (operation : AddressMask)
    (destination : Dst) (source : Src) (imm : BitVec 64) : Instr :=
  match operation with
  | .byte => .VirtualWindowMaskB destination source imm
  | .halfword => .VirtualWindowMaskH destination source imm
  | .word => .VirtualWindowMaskW destination source imm

/-- The lane mask computed from the base and immediate; for example, a byte
mask at effective address 2 is `0xFF0000`. -/
def AddressMask.value (operation : AddressMask) (source imm : BitVec 64) : BitVec 64 :=
  match operation with
  | .byte => jolt_virtual_window_mask_b_value64 source imm
  | .halfword => jolt_virtual_window_mask_h_value64 source imm
  | .word => jolt_virtual_window_mask_w_value64 source imm

/-- Select the width's lookup table; for example, `byte` uses WindowMaskB. -/
private def AddressMask.table : AddressMask → LookupTableKind
  | .byte => .WindowMaskB
  | .halfword => .WindowMaskH
  | .word => .WindowMaskW

private theorem masked_low (value : BitVec 128) (mask : Nat)
    (small : mask < 2 ^ 64) :
    (value &&& BitVec.ofNat 128 mask).toNat =
      (value.setWidth 64 &&& BitVec.ofNat 64 mask).toNat := by
  have bounded : value.toNat &&& mask < 2 ^ 64 := Nat.and_lt_two_pow _ small
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (lt_trans small (by norm_num : 2 ^ 64 < 2 ^ 128)),
    Nat.mod_eq_of_lt small, BitVec.toNat_setWidth]
  calc
    value.toNat &&& mask = (value.toNat &&& mask) % 2 ^ 64 :=
      (Nat.mod_eq_of_lt bounded).symm
    _ = value.toNat % 2 ^ 64 &&& mask % 2 ^ 64 := Nat.and_mod_two_pow
    _ = value.toNat % 2 ^ 64 &&& mask := by rw [Nat.mod_eq_of_lt small]

private theorem word_lane_low (value : BitVec 128) :
    ((value >>> 2) &&& (1 : BitVec 128)).toNat =
      (((value.setWidth 64) >>> 2) &&& (1 : BitVec 64)).toNat := by
  simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, BitVec.toNat_setWidth]
  change (value.toNat / 4 &&& 1) = ((value.toNat % 2 ^ 64) / 4 &&& 1)
  rw [Nat.and_one_is_mod, Nat.and_one_is_mod]
  norm_num at *
  omega

variable {F : Type} [Field F] {params : WitnessParams} {witness : WitnessType F params}
  {joltInstance : JoltInstance SourceInstruction} {privateInputs : JoltPrivateInputs}
  (charAbove2pow128Minus2pow64 : 2 ^ 128 - 2 ^ 64 < ringChar F)
  (context : ConstraintContext joltInstance privateInputs params)
  (equations : ConstraintEquations context.bytecode context.initialRam context.io context.entry witness)
  {live : Fin 128 → Prop} {t : Fin params.traceLength} {slot : Fin (2 ^ params.logBytecodeK)}
  (selected : bytecodeRa witness slot t = 1)
  {row : JoltInstructionRow} (rowIs : bytecodeRow context.bytecode slot.val = some row)
  (operation : AddressMask) {destination : Dst} {source : Src} {imm : BitVec 64}
  (instructionIs : row.instruction = operation.instruction destination source imm)

include context rowIs instructionIs in
/-- The selected mask row has canonical register operands, meaning valid
architectural or virtual indices; for example, x1 and temporary 41 are canonical. -/
private theorem addressMask_canonical :
    JoltISA.RegisterEncoding.destinationIsCanonical destination = true ∧
    JoltISA.RegisterEncoding.sourceIsCanonical source = true := by
  cases operation <;>
    simpa only [instructionIs, AddressMask.instruction,
      JoltISA.RegisterEncoding.instructionIsCanonical,
      JoltISA.Instr.destination?, JoltISA.Instr.rs1Operand?, JoltISA.Instr.rs2Operand?,
      Option.all_some, Option.all_none, Bool.and_true, Bool.true_and, Bool.and_eq_true] using
      (bytecodeRow_rowOk context rowIs).canonical

include charAbove2pow128Minus2pow64 context equations selected rowIs instructionIs

/-- The selected lane-mask lookup fixes the destination value.
For example, a byte mask at effective address 2 writes `0xFF0000`. -/
private theorem addressMask_write_value {pre : SailJoltState}
    (agrees : RegisterAgreementOn live witness t pre)
    (sourceLive : live (TraceWitness.sourceRegisterAddress source)) :
    witness.RdWriteValue t =
      ((operation.value (sourceValue source pre) imm).toNat : F) := by
  have bound := two_pow_127_lt_char charAbove2pow128Minus2pow64
  obtain ⟨left, right⟩ := agrees.immediateInputs bound context equations selected rowIs
    source imm (addressMask_canonical context rowIs operation instructionIs).2
    (by cases operation <;> rw [instructionIs] <;> rfl)
    (by cases operation <;> rw [instructionIs] <;> rfl)
    (by cases operation <;> rw [instructionIs] <;> rfl) sourceLive
  have writeFlag : witness.OpFlags .WriteLookupOutputToRD t = 1 := by
    have flag := opFlag_of_selected_bytecode bound context equations
      .WriteLookupOutputToRD t slot selected
    cases operation <;>
      simpa only [bytecodeCircuitFlag, rowIs, instructionIs,
        AddressMask.instruction, JoltMetadata.circuitFlag, JoltMetadata.opcodeFlag] using! flag
  have active : witness.OpFlags .AddOperands t = 1 := by
    have flag := opFlag_of_selected_bytecode bound context equations .AddOperands t slot selected
    cases operation <;>
      simpa only [bytecodeCircuitFlag, rowIs, instructionIs,
        AddressMask.instruction, JoltMetadata.circuitFlag, JoltMetadata.opcodeFlag] using! flag
  have table : (bytecodeRow context.bytecode slot.val).bind
      (fun row => JoltMetadata.lookupTable row.instruction) = some operation.table := by
    cases operation <;>
      simp only [rowIs, Option.bind_some, instructionIs, AddressMask.instruction,
        AddressMask.table, JoltMetadata.lookupTable]
  have raf := instructionRafFlag_one_of_arithmetic bound context equations t (Or.inl active)
  have encoded := rightLookupOperand_add equations.rightLookupAdd t active
    (sourceValue source pre) imm left right
  have valueBelow := addWideIndex_lt (sourceValue source pre) imm
  rw [rdWriteValue_eq_lookupOutput equations.rdWriteEqLookupIfWriteLookupToRd t writeFlag]
  cases operation with
  | byte =>
    have output := lookupOutput_windowMaskB_of_identity charAbove2pow128Minus2pow64 context equations
      t slot selected _ raf encoded valueBelow table
    have lane := masked_low (BitVec.ofNat 128 (JoltISA.addWide (sourceValue source pre) imm))
      7 (by norm_num : 7 < 2 ^ 64)
    simp only [BitVec.ofNat_eq_ofNat] at output
    rw [lane] at output
    simpa only [AddressMask.value, jolt_virtual_window_mask_b_value64,
      BitVec.setWidth_ofNat_of_le (by decide : 64 ≤ 128)] using! output
  | halfword =>
    have output := lookupOutput_windowMaskH_of_identity charAbove2pow128Minus2pow64 context equations
      t slot selected _ raf encoded valueBelow table
    have lane := masked_low (BitVec.ofNat 128 (JoltISA.addWide (sourceValue source pre) imm))
      6 (by norm_num : 6 < 2 ^ 64)
    simp only [BitVec.ofNat_eq_ofNat] at output
    rw [lane] at output
    simpa only [AddressMask.value, jolt_virtual_window_mask_h_value64,
      BitVec.setWidth_ofNat_of_le (by decide : 64 ≤ 128)] using! output
  | word =>
    have output := lookupOutput_windowMaskW_of_identity charAbove2pow128Minus2pow64 context equations
      t slot selected _ raf encoded valueBelow table
    have lane := word_lane_low
      (BitVec.ofNat 128 (JoltISA.addWide (sourceValue source pre) imm))
    simp only [BitVec.ofNat_eq_ofNat] at lane output
    rw [lane] at output
    simpa only [AddressMask.value, jolt_virtual_window_mask_w_value64,
      BitVec.setWidth_ofNat_of_le (by decide : 64 ≤ 128)] using! output

/-- Byte/halfword/word masks execute with their constrained values
and preserve register agreement at the next cycle.
The source is live; the destination joins the live set after the row.
For example, a window mask can read a live base and initialize a temporary. -/
theorem addressMask_step {pre : SailJoltState}
    (agrees : RegisterAgreementOn live witness t pre)
    (sourceLive : live (TraceWitness.sourceRegisterAddress source))
    (answer : BitVec 64) (advice : row.instruction.RuntimeAdvice) :
    let value := operation.value (sourceValue source pre) imm
    witness.RdWriteValue t = (value.toNat : F) ∧
    execWithTapeAnswer (row.instruction.withRuntimeAdvice advice) answer pre =
      .ok RETIRE_SUCCESS (afterWriteDst destination value pre) ∧
    ∀ next : t.val + 1 < params.traceLength,
      RegisterAgreementOn
        (fun register => live register ∨ register = TraceWitness.destinationRegisterAddress destination)
        witness ⟨t.val + 1, next⟩ (afterWriteDst destination value pre) := by
  dsimp only
  have sourceRead := (agrees.read source
    (addressMask_canonical context rowIs operation instructionIs).2 sourceLive).1
  have encoded := addressMask_write_value charAbove2pow128Minus2pow64 context equations
    selected rowIs operation instructionIs agrees sourceLive
  apply registerWriteOn_step context equations selected rowIs charAbove2pow128Minus2pow64 agrees
    destination (by cases operation <;> rw [instructionIs] <;> rfl) _ encoded answer advice
  rw [withRuntimeAdvice_eq_of_noAdvice _ advice
    (by cases operation <;> rw [instructionIs] <;> rfl)]
  cases operation <;> rw [instructionIs] <;>
    simp only [AddressMask.instruction, AddressMask.value,
      execWithTapeAnswer, execInstr, bind, EStateM.bind, sourceRead]

end JoltConstraints.Soundness
