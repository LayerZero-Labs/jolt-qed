import JoltBytecode.JoltISA.Instruction

open LeanRV64D

set_option autoImplicit false

namespace JoltISA

/-- First source register read by an instruction, matching `TraceWitness.Rs1Ra`.
For example, a floor LoadH selects its base, and ShiftDataH selects its value.
Jolt's prover: `crates/jolt-riscv/src/instructions/virt/load_h.rs` and
`crates/jolt-riscv/src/instructions/virt/shift_data_h.rs` (`jolt_instruction!`) at `ff6fc6568`. -/
def Instr.rs1Operand? : JoltISA.Instr → Option JoltISA.Src
  | .ADDI _ src _ | .ADDIW _ src _ | .ANDI _ src _ | .ORI _ src _ | .XORI _ src _
  | .SLTI _ src _ | .SLTIU _ src _ | .JALR _ src _ | .BEQ src _ _ | .BNE src _ _
  | .BLT src _ _ | .BGE src _ _ | .BLTU src _ _ | .BGEU src _ _ | .ADD _ src _
  | .ADDW _ src _ | .SUB _ src _ | .SUBW _ src _ | .MUL _ src _ | .MULW _ src _
  | .MULHU _ src _ | .ANDN _ src _ | .VirtualMULI _ src _ | .VirtualMULIW _ src _
  | .VirtualPow2 _ src _ | .VirtualPow2W _ src _ | .VirtualShiftRightBitmask _ src _
  | .VirtualShiftRightBitmaskW _ src _ | .VirtualSRLI _ src _ | .VirtualSRAI _ src _
  | .VirtualSRLIW _ src _ | .VirtualSRAIW _ src _ | .VirtualSRL _ src _ | .VirtualSRA _ src _
  | .VirtualSRLW _ src _ | .VirtualSRAW _ src _ | .VirtualROTRI _ src _
  | .VirtualROTRIW _ src _ | .VirtualRev8W _ src _ | .VirtualXORROT32 _ src _
  | .VirtualXORROT24 _ src _ | .VirtualXORROT16 _ src _ | .VirtualXORROT63 _ src _
  | .VirtualXORROTL1 _ src _
  | .VirtualXORROTW16 _ src _ | .VirtualXORROTW12 _ src _ | .VirtualXORROTW8 _ src _
  | .VirtualXORROTW7 _ src _ | .VirtualXORROTW22 _ src _ | .VirtualXORROTW19 _ src _
  | .VirtualXORROTW6 _ src _ | .OR _ src _ | .XOR _ src _ | .AND _ src _ | .SLT _ src _
  | .SLTU _ src _ | .VirtualWindowMaskB _ src _
  | .VirtualWindowMaskH _ src _ | .VirtualWindowMaskW _ src _ | .VirtualPext _ src _
  | .VirtualPextSigned _ src _ | .VirtualShiftDataB _ src _ _ | .VirtualShiftDataH _ src _ _
  | .VirtualShiftDataW _ src _ _ | .VirtualSignExtendWord _ src _ | .VirtualZeroExtendWord _ src _
  | .VirtualMovsign _ src _ | .LD _ _ src _ | .SD src _ _ | .VirtualAssertEQ src _ _
  | .VirtualAssertValidDiv0 src _ _ | .VirtualNegateIf _ src _
  | .VirtualAssertValidUnsignedRemainder src _ _ | .VirtualAssertMulUNoOverflow src _ _
  | .VirtualAssertLTE src _ _
  | .VirtualLoadB _ _ src _ _ | .VirtualLoadH _ _ src _ _ | .VirtualLoadW _ _ src _ _
  | .VirtualStoreB src _ _ _ | .VirtualStoreH src _ _ _ | .VirtualStoreW src _ _ _
  | .JoltSuccess _ src _ | .JoltPanic _ src _ => some src
  | .LUI _ _ | .AUIPC _ _ | .JAL _ _ | .FENCE | .VirtualHostIO | .VirtualPow2I _ _ | .VirtualPow2IW _ _
  | .VirtualShiftRightBitmaskI _ _ | .VirtualAdvice _ _ _ | .VirtualAdviceLoad _ _ => none

/-- Second source register read by an instruction, matching `TraceWitness.Rs2Ra`.
For example, StoreH selects the stored value, and ShiftDataH selects its address.
Jolt's prover: `crates/jolt-riscv/src/instructions/virt/store_h.rs` and
`crates/jolt-riscv/src/instructions/virt/shift_data_h.rs` (`jolt_instruction!`) at `ff6fc6568`. -/
def Instr.rs2Operand? : JoltISA.Instr → Option JoltISA.Src
  | .BEQ _ src _ | .BNE _ src _ | .BLT _ src _ | .BGE _ src _ | .BLTU _ src _ | .BGEU _ src _
  | .ADD _ _ src | .ADDW _ _ src | .SUB _ _ src | .SUBW _ _ src | .MUL _ _ src
  | .MULW _ _ src | .MULHU _ _ src | .ANDN _ _ src | .VirtualSRL _ _ src
  | .VirtualSRA _ _ src | .VirtualSRLW _ _ src | .VirtualSRAW _ _ src
  | .VirtualXORROT32 _ _ src | .VirtualXORROT24 _ _ src | .VirtualXORROT16 _ _ src
  | .VirtualXORROT63 _ _ src
  | .VirtualXORROTL1 _ _ src | .VirtualXORROTW16 _ _ src | .VirtualXORROTW12 _ _ src
  | .VirtualXORROTW8 _ _ src | .VirtualXORROTW7 _ _ src | .VirtualXORROTW22 _ _ src
  | .VirtualXORROTW19 _ _ src | .VirtualXORROTW6 _ _ src | .OR _ _ src | .XOR _ _ src
  | .AND _ _ src | .SLT _ _ src | .SLTU _ _ src | .VirtualPext _ _ src
  | .VirtualPextSigned _ _ src | .VirtualShiftDataB _ _ src _ | .VirtualShiftDataH _ _ src _
  | .VirtualShiftDataW _ _ src _ | .SD _ src _ | .VirtualAssertEQ _ src _
  | .VirtualAssertValidDiv0 _ src _ | .VirtualNegateIf _ _ src
  | .VirtualAssertValidUnsignedRemainder _ src _ | .VirtualAssertMulUNoOverflow _ src _
  | .VirtualAssertLTE _ src _
  | .VirtualStoreB _ src _ _ | .VirtualStoreH _ src _ _ | .VirtualStoreW _ src _ _ => some src
  | .ADDI _ _ _ | .ADDIW _ _ _ | .ANDI _ _ _ | .ORI _ _ _ | .XORI _ _ _ | .SLTI _ _ _
  | .SLTIU _ _ _ | .JoltSuccess _ _ _ | .JoltPanic _ _ _ | .LUI _ _ | .AUIPC _ _ | .JAL _ _ | .JALR _ _ _ | .FENCE
  | .VirtualMULI _ _ _ | .VirtualMULIW _ _ _ | .VirtualPow2 _ _ _ | .VirtualPow2W _ _ _
  | .VirtualPow2I _ _ | .VirtualPow2IW _ _ | .VirtualShiftRightBitmask _ _ _
  | .VirtualShiftRightBitmaskI _ _ | .VirtualShiftRightBitmaskW _ _ _ | .VirtualSRLI _ _ _
  | .VirtualSRAI _ _ _ | .VirtualSRLIW _ _ _ | .VirtualSRAIW _ _ _ | .VirtualROTRI _ _ _
  | .VirtualROTRIW _ _ _ | .VirtualRev8W _ _ _
  | .VirtualWindowMaskB _ _ _ | .VirtualWindowMaskH _ _ _ | .VirtualWindowMaskW _ _ _
  | .VirtualSignExtendWord _ _ _ | .VirtualZeroExtendWord _ _ _ | .VirtualMovsign _ _ _
  | .LD _ _ _ _
  | .VirtualLoadB _ _ _ _ _ | .VirtualLoadH _ _ _ _ _ | .VirtualLoadW _ _ _ _ _
  | .VirtualAdvice _ _ _ | .VirtualAdviceLoad _ _
  | .VirtualHostIO => none

end JoltISA

namespace JoltISA.RegisterEncoding

/-- Decode a Rust register address using the existing ISA register map.
Rust has one address space: x0..x31 followed by virtual registers 32..127.
Rust: https://github.com/a16z/jolt/blob/ff6fc656813d950565c9f6e1258b78bdaf0e60e8/common/src/constants.rs -/
def source (address : JoltISA.VReg) : JoltISA.Src :=
  match JoltISA.joltRegisterSlot address with
  | .xreg index => .xreg index
  | _ => .vreg address

/-- Decode a destination address with the same map as source addresses. -/
def destination (address : JoltISA.VReg) : JoltISA.Dst :=
  match JoltISA.joltRegisterSlot address with
  | .xreg index => .xreg index
  | _ => .vreg address

/-- A source uses the storage selected by the ISA's register-address map.
The raw `.vreg` constructor must not bypass an architectural-register slot. -/
def sourceIsCanonical : JoltISA.Src → Bool
  | .xreg _ => true
  | .vreg address =>
      match JoltISA.joltRegisterSlot address with
      | .xreg _ => false
      | _ => true

/-- Destination storage must agree with the same register-address map.
This checks the register representation, not Rust's separate rd=x0 expansion. -/
def destinationIsCanonical : JoltISA.Dst → Bool
  | .xreg _ => true
  | .vreg address =>
      match JoltISA.joltRegisterSlot address with
      | .xreg _ => false
      | _ => true

/-- Whether every encoded register uses its canonical ISA storage slot,
including captured operands that execution ignores.
For example, a floor load checks its destination and base, while a floor
store checks its base and stored-value source.
Jolt's tracer: `tracer/src/instruction/format/format_{load,s,shift_data}.rs`
(`FormatLoad`, `FormatS`, `FormatShiftData`) at `ff6fc6568`. -/
def instructionIsCanonical (instruction : JoltISA.Instr) : Bool :=
  instruction.destination?.all destinationIsCanonical &&
    instruction.rs1Operand?.all sourceIsCanonical &&
    instruction.rs2Operand?.all sourceIsCanonical

end JoltISA.RegisterEncoding
