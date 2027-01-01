import JoltBytecode.JoltISA.RegisterEncoding
import JoltConstraints.translation.Constraints.BytecodeReadData
import JoltConstraints.translation.witness.helpers.register_address
import JoltConstraints.translation.witness.helpers.destination_capture

open LeanRV64D

set_option autoImplicit false

namespace JoltConstraints

/-- The encoded first source register, with an absent operand represented by `none`.
For example, a floor load selects its base.
Jolt's tracer: `tracer/src/instruction/format/format_{load,s,shift_data}.rs`
(`NormalizedOperands::from`) at `ff6fc6568`. -/
def bytecodeRs1Register (instruction : JoltISA.Instr) : Option (Fin 128) :=
  instruction.rs1Operand?.map TraceWitness.sourceRegisterAddress

/-- The encoded second source register, with an absent operand represented by `none`.
For example, a floor store selects its value source and a floor load has none.
Jolt's tracer: `tracer/src/instruction/format/format_{load,s,shift_data}.rs`
(`NormalizedOperands::from`) at `ff6fc6568`. -/
def bytecodeRs2Register (instruction : JoltISA.Instr) : Option (Fin 128) :=
  instruction.rs2Operand?.map TraceWitness.sourceRegisterAddress

/-- The encoded destination register, with an absent operand represented by `none`.
For example, a floor load selects its destination and a floor store has none.
Jolt's tracer: `tracer/src/instruction/format/format_{load,s,shift_data}.rs`
(`NormalizedOperands::from`) at `ff6fc6568`. -/
def bytecodeRdRegister (instruction : JoltISA.Instr) : Option (Fin 128) :=
  instruction.destination?.map (TraceWitness.destinationRegisterAddress ∘ TraceWitness.capturedDestination)

/-- A fixed bytecode register-selector entry. Explicit register zero is distinct
from an absent operand; leading and trailing padding have no operands. -/
def bytecodeRegisterSelector {F : Type} [Field F] (bytecode : Array JoltInstructionRow)
    (operand : JoltISA.Instr → Option (Fin 128)) (register : Fin 128) (address : Nat) : F :=
  match bytecodeRow bytecode address with
  | some row => if operand row.instruction = some register then 1 else 0
  | none => 0

/-- Fixed lookup-table flags; a padding no-op selects no lookup table.
Rust: https://github.com/a16z/jolt/blob/ff6fc656813d950565c9f6e1258b78bdaf0e60e8/crates/jolt-claims/src/protocols/jolt/geometry/bytecode.rs -/
def bytecodeLookupTableFlag {F : Type} [Field F] (bytecode : Array JoltInstructionRow)
    (table : LookupTableKind) (address : Nat) : F :=
  match bytecodeRow bytecode address with
  | some row => if JoltMetadata.lookupTableFlag row.instruction table then 1 else 0
  | none => 0

/-- Fixed RAF flag: one for combined lookup operands; padding contributes zero.
Rust: https://github.com/a16z/jolt/blob/ff6fc656813d950565c9f6e1258b78bdaf0e60e8/crates/jolt-claims/src/protocols/jolt/geometry/bytecode.rs -/
def bytecodeRafFlag {F : Type} [Field F] (bytecode : Array JoltInstructionRow) (address : Nat) : F :=
  match bytecodeRow bytecode address with
  | some row => if JoltMetadata.instructionRafFlag row.instruction then 1 else 0
  | none => 0

end JoltConstraints
