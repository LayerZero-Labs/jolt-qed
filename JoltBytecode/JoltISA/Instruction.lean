/-
Copyright (c) 2026 Ari. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ari 
-/

import JoltBytecode.JoltISA.VirtualRegisters
import JoltBytecode.JoltISA.SystemCSR

open LeanRV64D

/-!
# Jolt ISA syntax

This is the data layer for final Jolt trace-row instructions. Source
instructions that Rust lowers through `inline_sequence` belong in the expansion
layer, not as constructors here.
-/

open Sail Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail LeanRV64D LeanRV64D.Functions

namespace JoltISA

/-- An instruction source operand: either a virtual register or an
architectural Sail register. -/
inductive Src where
  | vreg : VReg → Src
  | xreg : regidx → Src
  deriving Repr

/-- An instruction destination operand: either a virtual register or an
architectural Sail register. -/
inductive Dst where
  | vreg : VReg → Dst
  | xreg : regidx → Dst
  deriving Repr

/-- Sail-facing fault classification for a Jolt `LD` row.

Rust/Jolt does not carry a separate opcode bit for normal loads versus the read
side of an AMO expansion. Sail does distinguish those pathways when classifying
memory exceptions. This marker is Lean proof metadata used to preserve the Rust
row shape while selecting the Sail exception class expected at that expansion
boundary. It does not change the successful load path.
-/
inductive LoadFaultClass where
  | normal
  | amo
  deriving Repr

-- To make sure the Sail Pipeline does not complain.
def LoadFaultClass.alignFault : LoadFaultClass → ExceptionType
  | .normal => ExceptionType.E_Load_Addr_Align ()
  | .amo => ExceptionType.E_SAMO_Addr_Align ()

-- Opcodes (Jolt ISA)
-- Preserve immediate fields even when execution ignores them: Rust's Imm witness
-- still records them. Zero defaults describe the existing generated expansions;
-- importing a Rust row must supply its actual immediate.
-- Rust: [instruction formats](/Users/ari.biswas/Work-with-A16z/jolt/tracer/src/instruction/format).
-- Final immediates are already decoded; inline expansion may emit full u64
-- operands (e.g. ADDI with 4096). Source encoding widths belong in Encoded below.
-- Rust: https://github.com/abiswas3/jolt/blob/e012da54c3bb26a6436b5ca74e86c19bb39695ad/crates/jolt-program/src/expand/inline.rs#L204-L245
-- Rust formats: https://github.com/abiswas3/jolt/blob/e012da54c3bb26a6436b5ca74e86c19bb39695ad/tracer/src/instruction/format/format_i.rs#L9-L14
-- FormatB retains a signed i128; proof-trace conversion separately bounds its magnitude.
-- Rust: https://github.com/abiswas3/jolt/blob/e012da54c3bb26a6436b5ca74e86c19bb39695ad/tracer/src/instruction/format/format_b.rs#L9-L14
inductive Instr where
  | ADDI (dst : Dst) (src : Src) (imm : BitVec 64)
  | ADDIW (dst : Dst) (src : Src) (imm : BitVec 64)
  | ANDI (dst : Dst) (src : Src) (imm : BitVec 64)
  | ORI  (dst : Dst) (src : Src) (imm : BitVec 64)
  | XORI (dst : Dst) (src : Src) (imm : BitVec 64)
  | SLTI (dst : Dst) (src : Src) (imm : BitVec 64)
  | SLTIU (dst : Dst) (src : Src) (imm : BitVec 64)
  | LUI  (dst : Dst) (imm : BitVec 64)
  | AUIPC (dst : Dst) (imm : BitVec 64)
  | JAL (dst : Dst) (imm : BitVec 64)
  | JALR (dst : Dst) (base : Src) (imm : BitVec 64)
  | BEQ (lhs rhs : Src) (imm : BitVec 128)
  | BNE (lhs rhs : Src) (imm : BitVec 128)
  | BLT (lhs rhs : Src) (imm : BitVec 128)
  | BGE (lhs rhs : Src) (imm : BitVec 128)
  | BLTU (lhs rhs : Src) (imm : BitVec 128)
  | BGEU (lhs rhs : Src) (imm : BitVec 128)
  | FENCE
  | JoltPanic (dst : Dst) (src : Src) (imm : BitVec 12)
  | JoltSuccess (dst : Dst) (src : Src) (imm : BitVec 12)
  | ADD  (dst : Dst) (lhs rhs : Src)
  | ADDW (dst : Dst) (lhs rhs : Src)
  | SUB  (dst : Dst) (lhs rhs : Src)
  | SUBW (dst : Dst) (lhs rhs : Src)
  | MUL  (dst : Dst) (lhs rhs : Src)
  | MULW (dst : Dst) (lhs rhs : Src)
  | MULHU (dst : Dst) (lhs rhs : Src)
  | ANDN (dst : Dst) (lhs rhs : Src)
  | VirtualMULI (dst : Dst) (src : Src) (imm : BitVec 64)
  | VirtualMULIW (dst : Dst) (src : Src) (imm : BitVec 64)
  | VirtualPow2 (dst : Dst) (src : Src) (imm : BitVec 64)
  | VirtualPow2W (dst : Dst) (src : Src) (imm : BitVec 64 := 0)
  | VirtualPow2I (dst : Dst) (imm : Nat)
  | VirtualPow2IW (dst : Dst) (imm : Nat)
  | VirtualShiftRightBitmask (dst : Dst) (src : Src) (imm : BitVec 64 := 0)
  | VirtualShiftRightBitmaskI (dst : Dst) (imm : Nat)
  | VirtualShiftRightBitmaskW (dst : Dst) (src : Src) (imm : BitVec 64 := 0)
  | VirtualSRLI (dst : Dst) (src : Src) (bitmask : Nat)
  | VirtualSRAI (dst : Dst) (src : Src) (bitmask : Nat)
  | VirtualSRLIW (dst : Dst) (src : Src) (bitmask : Nat)
  | VirtualSRAIW (dst : Dst) (src : Src) (bitmask : Nat)
  | VirtualSRL (dst : Dst) (value bitmask : Src)
  | VirtualSRA (dst : Dst) (value bitmask : Src)
  | VirtualSRLW (dst : Dst) (value bitmask : Src)
  | VirtualSRAW (dst : Dst) (value bitmask : Src)
  | VirtualROTRI (dst : Dst) (src : Src) (bitmask : Nat)
  | VirtualROTRIW (dst : Dst) (src : Src) (bitmask : Nat)
  | VirtualRev8W (dst : Dst) (src : Src) (imm : BitVec 64 := 0)
  -- Jolt's VirtualXORROT2 and VirtualXORROT61 are not here: Jolt's Keccak inline
  -- (`jolt-inlines/keccak256`) needs them, and inlines are out of scope.
  | VirtualXORROT32 (dst : Dst) (lhs rhs : Src)
  | VirtualXORROT24 (dst : Dst) (lhs rhs : Src)
  | VirtualXORROT16 (dst : Dst) (lhs rhs : Src)
  | VirtualXORROT63 (dst : Dst) (lhs rhs : Src)
  | VirtualXORROTL1 (dst : Dst) (lhs rhs : Src)
  | VirtualXORROTW16 (dst : Dst) (lhs rhs : Src)
  | VirtualXORROTW12 (dst : Dst) (lhs rhs : Src)
  | VirtualXORROTW8 (dst : Dst) (lhs rhs : Src)
  | VirtualXORROTW7 (dst : Dst) (lhs rhs : Src)
  | VirtualXORROTW22 (dst : Dst) (lhs rhs : Src)
  | VirtualXORROTW19 (dst : Dst) (lhs rhs : Src)
  | VirtualXORROTW6 (dst : Dst) (lhs rhs : Src)
  | OR   (dst : Dst) (lhs rhs : Src)
  | XOR  (dst : Dst) (lhs rhs : Src)
  | AND  (dst : Dst) (lhs rhs : Src)
  | SLT  (dst : Dst) (lhs rhs : Src)
  | SLTU (dst : Dst) (lhs rhs : Src)
  | VirtualWindowMaskB (dst : Dst) (base : Src) (imm : BitVec 64)
  | VirtualWindowMaskH (dst : Dst) (base : Src) (imm : BitVec 64)
  | VirtualWindowMaskW (dst : Dst) (base : Src) (imm : BitVec 64)
  | VirtualPext (dst : Dst) (value mask : Src)
  | VirtualPextSigned (dst : Dst) (value mask : Src)
  /-- Byte store-data shifter. `value` is the stored register, `address` the
  base register, and `imm` the store offset. The lane is chosen from
  `ea = address + imm`, so `(value & 0xFF) << (8 * (ea mod 8))` is the byte in
  its lane. Rust: `crates/jolt-riscv/src/instructions/virt/shift_data_b.rs`. -/
  | VirtualShiftDataB (dst : Dst) (value address : Src) (imm : BitVec 64)
  | VirtualShiftDataH (dst : Dst) (value address : Src) (imm : BitVec 64)
  | VirtualShiftDataW (dst : Dst) (value address : Src) (imm : BitVec 64)
  | VirtualSignExtendWord (dst : Dst) (src : Src) (imm : BitVec 64 := 0)
  | VirtualZeroExtendWord (dst : Dst) (src : Src) (imm : BitVec 64 := 0)
  | VirtualMovsign (dst : Dst) (src : Src) (imm : BitVec 64 := 0)
  /-- Floor-addressed doubleword load for byte accesses. `dst` receives the
  doubleword containing `ea = base + imm`, that is the word at `ea & ~7`.
  Example: with `base = 0x80000003` and `imm = 0`, the row loads the word at
  `0x80000000`. Rust: `crates/jolt-riscv/src/instructions/virt/load_b.rs` and
  `tracer/src/instruction/floor_access.rs` (`load`). The halfword and word rows
  (`VirtualLoadH`, `VirtualLoadW`) raise `fault` when `ea` is not a multiple of 2
  or 4 in the Lean model; Jolt's tracer panics there instead, so an honest trace
  has no such row. -/
  | VirtualLoadB (faultClass : LoadFaultClass) (dst : Dst) (base : Src) (imm : BitVec 64) (fault : ExceptionType)
  | VirtualLoadH (faultClass : LoadFaultClass) (dst : Dst) (base : Src) (imm : BitVec 64) (fault : ExceptionType)
  | VirtualLoadW (faultClass : LoadFaultClass) (dst : Dst) (base : Src) (imm : BitVec 64) (fault : ExceptionType)
  /-- Floor-addressed doubleword store, the write side of `VirtualLoadB`. `value`
  is written to the doubleword containing `ea = base + imm`. Rust:
  `crates/jolt-riscv/src/instructions/virt/store_b.rs` and
  `tracer/src/instruction/floor_access.rs` (`store`). -/
  | VirtualStoreB (base value : Src) (imm : BitVec 64) (fault : ExceptionType)
  | VirtualStoreH (base value : Src) (imm : BitVec 64) (fault : ExceptionType)
  | VirtualStoreW (base value : Src) (imm : BitVec 64) (fault : ExceptionType)
  | LD (faultClass : LoadFaultClass) (dst : Dst) (base : Src) (imm : BitVec 64)
  | SD (base value : Src) (imm : BitVec 64)
  | VirtualAdvice (dst : Dst) (value : BitVec 64) (imm : BitVec 64 := 0)
  | VirtualAdviceLoad (dst : Dst) (byteCount : BitVec 64)
  /-- A host call with no normalized register operands or immediate.
  For example, an advice-write call reads x10–x12 implicitly and writes no register.
  See jolt/tracer/src/instruction/virtual_host_io.rs:9-38 and
  jolt/tracer/src/instruction/format/format_no_operands.rs:6-29 at 5def437f. -/
  | VirtualHostIO
  | VirtualAssertEQ (lhs rhs : Src) (imm: BitVec 128)
  | VirtualAssertValidDiv0 (divisor quotient : Src) (imm : BitVec 128 := 0)
  | VirtualNegateIf (dst : Dst) (signSource value : Src)
  | VirtualAssertValidUnsignedRemainder (remainder divisor : Src) (imm : BitVec 128 := 0)
  | VirtualAssertMulUNoOverflow (lhs rhs : Src) (imm : BitVec 128 := 0)
  | VirtualAssertLTE (lhs rhs : Src) (imm : BitVec 128 := 0)
  deriving Repr

/-! Decode source operands before constructing final rows. These are abbreviations,
not extra execution rules: every resulting instruction runs through execInstr.
AUIPC's encoded upper immediate is shifted once here, just as in Rust's decoder.
Jolt: jolt/crates/jolt-program/src/image/decode.rs:253-256,513-520 at 5def437f.
-/
/-- Guest `LUI`'s 20-bit immediate, normalized to the 64-bit value written by
the native Jolt instruction. -/
def luiValue (imm : BitVec 20) : BitVec 64 :=
  sign_extend (m := 64) (imm +++ (0x000#12 : BitVec 12))

namespace Encoded

abbrev ADDI (dst : Dst) (src : Src) (imm : BitVec 12) : Instr :=
  .ADDI dst src (sign_extend (m := 64) imm)

abbrev ADDIW (dst : Dst) (src : Src) (imm : BitVec 12) : Instr :=
  .ADDIW dst src (sign_extend (m := 64) imm)

abbrev ANDI (dst : Dst) (src : Src) (imm : BitVec 12) : Instr :=
  .ANDI dst src (sign_extend (m := 64) imm)

abbrev ORI (dst : Dst) (src : Src) (imm : BitVec 12) : Instr :=
  .ORI dst src (sign_extend (m := 64) imm)

abbrev XORI (dst : Dst) (src : Src) (imm : BitVec 12) : Instr :=
  .XORI dst src (sign_extend (m := 64) imm)

abbrev SLTI (dst : Dst) (src : Src) (imm : BitVec 12) : Instr :=
  .SLTI dst src (sign_extend (m := 64) imm)

abbrev SLTIU (dst : Dst) (src : Src) (imm : BitVec 12) : Instr :=
  .SLTIU dst src (sign_extend (m := 64) imm)

abbrev JALR (dst : Dst) (src : Src) (imm : BitVec 12) : Instr :=
  .JALR dst src (sign_extend (m := 64) imm)

abbrev VirtualWindowMaskB (dst : Dst) (src : Src) (imm : BitVec 12) : Instr :=
  .VirtualWindowMaskB dst src (sign_extend (m := 64) imm)

abbrev VirtualWindowMaskH (dst : Dst) (src : Src) (imm : BitVec 12) : Instr :=
  .VirtualWindowMaskH dst src (sign_extend (m := 64) imm)

abbrev VirtualWindowMaskW (dst : Dst) (src : Src) (imm : BitVec 12) : Instr :=
  .VirtualWindowMaskW dst src (sign_extend (m := 64) imm)

abbrev LD (fault : LoadFaultClass) (dst : Dst) (base : Src) (imm : BitVec 12) : Instr :=
  .LD fault dst base (sign_extend (m := 64) imm)

abbrev SD (base value : Src) (imm : BitVec 12) : Instr :=
  .SD base value (sign_extend (m := 64) imm)

abbrev BEQ (lhs rhs : Src) (imm : BitVec 13) : Instr :=
  .BEQ lhs rhs (sign_extend (m := 128) imm)

abbrev BNE (lhs rhs : Src) (imm : BitVec 13) : Instr :=
  .BNE lhs rhs (sign_extend (m := 128) imm)

abbrev BLT (lhs rhs : Src) (imm : BitVec 13) : Instr :=
  .BLT lhs rhs (sign_extend (m := 128) imm)

abbrev BGE (lhs rhs : Src) (imm : BitVec 13) : Instr :=
  .BGE lhs rhs (sign_extend (m := 128) imm)

abbrev BLTU (lhs rhs : Src) (imm : BitVec 13) : Instr :=
  .BLTU lhs rhs (sign_extend (m := 128) imm)

abbrev BGEU (lhs rhs : Src) (imm : BitVec 13) : Instr :=
  .BGEU lhs rhs (sign_extend (m := 128) imm)

abbrev VirtualAssertEQ (lhs rhs : Src) (imm : BitVec 13) : Instr :=
  .VirtualAssertEQ lhs rhs (sign_extend (m := 128) imm)

abbrev VirtualLoadB (faultClass : LoadFaultClass) (dst : Dst) (base : Src) (imm : BitVec 12)
    (fault : ExceptionType) : Instr :=
  .VirtualLoadB faultClass dst base (sign_extend (m := 64) imm) fault

abbrev VirtualLoadH (faultClass : LoadFaultClass) (dst : Dst) (base : Src) (imm : BitVec 12)
    (fault : ExceptionType) : Instr :=
  .VirtualLoadH faultClass dst base (sign_extend (m := 64) imm) fault

abbrev VirtualLoadW (faultClass : LoadFaultClass) (dst : Dst) (base : Src) (imm : BitVec 12)
    (fault : ExceptionType) : Instr :=
  .VirtualLoadW faultClass dst base (sign_extend (m := 64) imm) fault

abbrev VirtualStoreB (base value : Src) (imm : BitVec 12) (fault : ExceptionType) : Instr :=
  .VirtualStoreB base value (sign_extend (m := 64) imm) fault

abbrev VirtualStoreH (base value : Src) (imm : BitVec 12) (fault : ExceptionType) : Instr :=
  .VirtualStoreH base value (sign_extend (m := 64) imm) fault

abbrev VirtualStoreW (base value : Src) (imm : BitVec 12) (fault : ExceptionType) : Instr :=
  .VirtualStoreW base value (sign_extend (m := 64) imm) fault

abbrev VirtualShiftDataB (dst : Dst) (value address : Src) (imm : BitVec 12) : Instr :=
  .VirtualShiftDataB dst value address (sign_extend (m := 64) imm)

abbrev VirtualShiftDataH (dst : Dst) (value address : Src) (imm : BitVec 12) : Instr :=
  .VirtualShiftDataH dst value address (sign_extend (m := 64) imm)

abbrev VirtualShiftDataW (dst : Dst) (value address : Src) (imm : BitVec 12) : Instr :=
  .VirtualShiftDataW dst value address (sign_extend (m := 64) imm)

abbrev AUIPC (dst : Dst) (imm : BitVec 20) : Instr :=
  .AUIPC dst (sign_extend (m := 64) (imm +++ (0 : BitVec 12)))

abbrev JAL (dst : Dst) (imm : BitVec 21) : Instr :=
  .JAL dst (sign_extend (m := 64) imm)

end Encoded

/-- Nat-valued helper parameters denote Rust u64 immediates. Keep Nat for the
arithmetic helper API, but reject values that Rust's final format cannot store.
Rust: https://github.com/abiswas3/jolt/blob/e012da54c3bb26a6436b5ca74e86c19bb39695ad/tracer/src/instruction/format/format_virtual_right_shift_i.rs#L9-L14
-/
def Instr.OperandsRepresentable : Instr → Prop
  | .VirtualPow2I _ imm | .VirtualPow2IW _ imm | .VirtualShiftRightBitmaskI _ imm
  | .VirtualSRLI _ _ imm | .VirtualSRAI _ _ imm | .VirtualSRLIW _ _ imm
  | .VirtualSRAIW _ _ imm | .VirtualROTRI _ _ imm | .VirtualROTRIW _ _ imm =>
      imm < 2 ^ 64
  | _ => True

/-- FormatB carries i128, but successful proof-trace conversion requires a u64
magnitude. Preserve the signed immediate, including values ignored by execution.
Rust: https://github.com/abiswas3/jolt/blob/e012da54c3bb26a6436b5ca74e86c19bb39695ad/crates/jolt-riscv/src/trace_row.rs#L279-L283
-/
def Instr.CompactImmediateFits : Instr → Prop
  | .BEQ _ _ imm | .BNE _ _ imm | .BLT _ _ imm | .BGE _ _ imm
  | .BLTU _ _ imm | .BGEU _ _ imm | .VirtualAssertEQ _ _ imm
  | .VirtualAssertValidDiv0 _ _ imm | .VirtualAssertValidUnsignedRemainder _ _ imm
  | .VirtualAssertMulUNoOverflow _ _ imm | .VirtualAssertLTE _ _ imm =>
      imm.toInt.natAbs < 2 ^ 64
  | _ => True


inductive Native where
  | LUI (rd : regidx) (imm : BitVec 20)
  | AUIPC (rd : regidx) (imm : BitVec 20)
  | JAL (rd : regidx) (imm : BitVec 21)
  | JALR (rd rs1 : regidx) (imm : BitVec 12)
  | BEQ (rs1 rs2 : regidx) (imm : BitVec 13)
  | BNE (rs1 rs2 : regidx) (imm : BitVec 13)
  | BLT (rs1 rs2 : regidx) (imm : BitVec 13)
  | BGE (rs1 rs2 : regidx) (imm : BitVec 13)
  | BLTU (rs1 rs2 : regidx) (imm : BitVec 13)
  | BGEU (rs1 rs2 : regidx) (imm : BitVec 13)
  | ADDI (rd rs1 : regidx) (imm : BitVec 12)
  | SLTI (rd rs1 : regidx) (imm : BitVec 12)
  | SLTIU (rd rs1 : regidx) (imm : BitVec 12)
  | XORI (rd rs1 : regidx) (imm : BitVec 12)
  | ORI (rd rs1 : regidx) (imm : BitVec 12)
  | ANDI (rd rs1 : regidx) (imm : BitVec 12)
  | ADD (rd rs1 rs2 : regidx)
  | SUB (rd rs1 rs2 : regidx)
  | SLT (rd rs1 rs2 : regidx)
  | SLTU (rd rs1 rs2 : regidx)
  | XOR (rd rs1 rs2 : regidx)
  | OR (rd rs1 rs2 : regidx)
  | AND (rd rs1 rs2 : regidx)
  | ANDN (rd rs1 rs2 : regidx)
  | FENCE
  | LD (rd rs1 : regidx) (imm : BitVec 12)
  | SD (rs2 rs1 : regidx) (imm : BitVec 12)
  | ADDIW (rd rs1 : regidx) (imm : BitVec 12)
  | ADDW (rd rs1 rs2 : regidx)
  | SUBW (rd rs1 rs2 : regidx)
  | MUL (rd rs1 rs2 : regidx)
  | MULHU (rd rs1 rs2 : regidx)
  | MULW (rd rs1 rs2 : regidx)
  | JoltSuccess
  | VirtualRev8W (rd rs1 : regidx)
  | VirtualAssertEQ (rs1 rs2 : regidx) (imm : BitVec 13)
  | VirtualHostIO
  deriving Repr

/-- Source instructions that Rust expands before final Jolt bytecode.

This mirrors the built-in `SourceInstructionKind` cases handled by
`/Users/ari.biswas/Work-with-A16z/jolt/crates/jolt-program/src/expand/mod.rs`
in `expand_source_only_instruction`. -/
inductive Expanded where
  | LB (rd rs1 : regidx) (imm : BitVec 12)
  | LH (rd rs1 : regidx) (imm : BitVec 12)
  | LW (rd rs1 : regidx) (imm : BitVec 12)
  | LBU (rd rs1 : regidx) (imm : BitVec 12)
  | LHU (rd rs1 : regidx) (imm : BitVec 12)
  | SB (rs2 rs1 : regidx) (imm : BitVec 12)
  | SH (rs2 rs1 : regidx) (imm : BitVec 12)
  | SW (rs2 rs1 : regidx) (imm : BitVec 12)
  | SLLI (rd rs1 : regidx) (shamt : BitVec 6)
  | SRLI (rd rs1 : regidx) (shamt : BitVec 6)
  | SRAI (rd rs1 : regidx) (shamt : BitVec 6)
  | SLL (rd rs1 rs2 : regidx)
  | SRL (rd rs1 rs2 : regidx)
  | SRA (rd rs1 rs2 : regidx)
  | ECALL
  | EBREAK
  | LWU (rd rs1 : regidx) (imm : BitVec 12)
  | SLLIW (rd rs1 : regidx) (shamt : BitVec 5)
  | SRLIW (rd rs1 : regidx) (shamt : BitVec 5)
  | SRAIW (rd rs1 : regidx) (shamt : BitVec 5)
  | SLLW (rd rs1 rs2 : regidx)
  | SRLW (rd rs1 rs2 : regidx)
  | SRAW (rd rs1 rs2 : regidx)
  | MULH (rd rs1 rs2 : regidx)
  | MULHSU (rd rs1 rs2 : regidx)
  | DIV (rd rs1 rs2 : regidx) (quotient : BitVec 64)
  | DIVU (rd rs1 rs2 : regidx) (quotient : BitVec 64)
  | REM (rd rs1 rs2 : regidx) (quotientMagnitude : BitVec 64)
  | REMU (rd rs1 rs2 : regidx) (quotient : BitVec 64)
  | DIVW (rd rs1 rs2 : regidx) (quotient : BitVec 64)
  | DIVUW (rd rs1 rs2 : regidx) (quotient : BitVec 64)
  | REMW (rd rs1 rs2 : regidx) (quotientMagnitude : BitVec 64)
  | REMUW (rd rs1 rs2 : regidx) (quotient : BitVec 64)
  | LRW (rd rs1 : regidx) (aq rl : Bool)
  | SCW (rd rs1 rs2 : regidx) (aq rl : Bool)
  | AMOSWAPW (rd rs1 rs2 : regidx) (aq rl : Bool)
  | AMOADDW (rd rs1 rs2 : regidx) (aq rl : Bool)
  | AMOXORW (rd rs1 rs2 : regidx) (aq rl : Bool)
  | AMOANDW (rd rs1 rs2 : regidx) (aq rl : Bool)
  | AMOORW (rd rs1 rs2 : regidx) (aq rl : Bool)
  | AMOMINW (rd rs1 rs2 : regidx) (aq rl : Bool)
  | AMOMAXW (rd rs1 rs2 : regidx) (aq rl : Bool)
  | AMOMINUW (rd rs1 rs2 : regidx) (aq rl : Bool)
  | AMOMAXUW (rd rs1 rs2 : regidx) (aq rl : Bool)
  | LRD (rd rs1 : regidx) (aq rl : Bool)
  | SCD (rd rs1 rs2 : regidx) (aq rl : Bool)
  | AMOSWAPD (rd rs1 rs2 : regidx) (aq rl : Bool)
  | AMOADDD (rd rs1 rs2 : regidx) (aq rl : Bool)
  | AMOXORD (rd rs1 rs2 : regidx) (aq rl : Bool)
  | AMOANDD (rd rs1 rs2 : regidx) (aq rl : Bool)
  | AMOORD (rd rs1 rs2 : regidx) (aq rl : Bool)
  | AMOMIND (rd rs1 rs2 : regidx) (aq rl : Bool)
  | AMOMAXD (rd rs1 rs2 : regidx) (aq rl : Bool)
  | AMOMINUD (rd rs1 rs2 : regidx) (aq rl : Bool)
  | AMOMAXUD (rd rs1 rs2 : regidx) (aq rl : Bool)
  | CSRRW (rd : regidx) (csr : JoltISA.SystemCSR) (rs1 : regidx)
  | CSRRS (rd : regidx) (csr : JoltISA.SystemCSR) (rs1 : regidx)
  | CSRRC (rd : regidx) (csr : JoltISA.SystemCSR) (rs1 : regidx)
  | CSRRWI (rd : regidx) (csr : JoltISA.SystemCSR) (uimm : BitVec 5)
  | CSRRSI (rd : regidx) (csr : JoltISA.SystemCSR) (uimm : BitVec 5)
  | CSRRCI (rd : regidx) (csr : JoltISA.SystemCSR) (uimm : BitVec 5)
  | MRET
  | AdviceLB (rd : regidx)
  | AdviceLH (rd : regidx)
  | AdviceLW (rd : regidx)
  | AdviceLD (rd : regidx)
  deriving Repr

/-- Structured Jolt bytecode programs.

`instr i next` means: execute `i`; if it retires successfully, continue with
`next`; otherwise return the non-retire result immediately. -/
inductive Program where
  | done (result : ExecutionResult)
  | instr (instr : Instr) (next : Program)
  deriving Repr

/-- Given a list of instructions build a straight-line "run every instruction, then retire"
program -/
def Program.seq (instrs : List Instr) : Program :=
  instrs.foldr Program.instr (.done RETIRE_SUCCESS)

/-- Append two Jolt programs. -/
def Program.append : Program → Program → Program
  | .done (.Retire_Success ()), second => second
  | .done result, _ => .done result
  | .instr instruction rest, second => .instr instruction (rest.append second)

def Program.instrs : Program → List Instr
  | .done _ => []
  | .instr instruction next => instruction :: next.instrs

/-- Rust's trace-dispatch replacement for pure writeback instructions whose
destination is architectural `x0`: emit a single no-op `ADDI x0, x0, 0` row. -/
def pureWritebackRdZeroProgram : Program :=
  .instr (JoltISA.Encoded.ADDI (.xreg (regidx.Regidx 0)) (.xreg (regidx.Regidx 0)) (0 : BitVec 12)) <|
  .done RETIRE_SUCCESS

/-- Boolean test for architectural register `x0`. -/
def isX0 (rd : regidx) : Bool :=
  match rd with
  | regidx.Regidx bits => decide (bits.toNat = 0)

/-- Rust's trace-dispatch rule for pure writeback instructions. -/
def pureWritebackTraceProgram (rd : regidx) (normal : Program) : Program :=
  if isX0 rd then pureWritebackRdZeroProgram else normal

/-- Rust replaces a native instruction with no side effects by `ADDI x0, x0, 0`
when its source destination is x0.
This selects the actual instruction and operands before execution. -/
def pureWritebackNativeInstr (rd : regidx) (normal : Instr) : Instr :=
  if isX0 rd then
    Encoded.ADDI (.xreg (regidx.Regidx 0)) (.xreg (regidx.Regidx 0)) (0 : BitVec 12)
  else normal

/-- The first virtual register Rust's `allocate()` returns for top-level
side-effecting `rd = x0` source rewrites. 
-/
abbrev rdZeroRewriteVReg : VReg := inlineTmp 0

/-- Rust's source-materialization rule for side-effecting instructions with
`rd = x0`: keep the side effect, but rewrite the destination to a temporary
virtual register so the final row never writes `x0`. -/
def sideEffectingRdZeroDst (rd : regidx) : Dst :=
  if isX0 rd then .vreg rdZeroRewriteVReg else .xreg rd

/-- Rust's native source LD dispatch: rewrite `rd = x0` to the first
temporary before executing the final LD instruction.
The top-level allocator starts with its instruction temporary pool free. -/
def ldNativeInstr (rd rs1 : regidx) (imm : BitVec 12) : Instr :=
  Encoded.LD .normal (sideEffectingRdZeroDst rd) (.xreg rs1) imm

/-- Rust applies the destination-zero rewrite to native JAL too. -/
def jalNativeInstr (rd : regidx) (imm : BitVec 21) : Instr :=
  Encoded.JAL (sideEffectingRdZeroDst rd) imm

/-- Rust applies the destination-zero rewrite to native JALR too. -/
def jalrNativeInstr (rd rs1 : regidx) (imm : BitVec 12) : Instr :=
  Encoded.JALR (sideEffectingRdZeroDst rd) (.xreg rs1) imm

/-- Lift Rust's source-materialization rule to an already-parsed destination. -/
def sideEffectingDst : Dst → Dst
  | .xreg rd => sideEffectingRdZeroDst rd
  | .vreg v => .vreg v

@[simp] theorem sideEffectingDst_vreg (v : VReg) :
    sideEffectingDst (.vreg v) = .vreg v := rfl

def Instr.destination? : Instr → Option Dst
  | .ADDI dst _ _ | .ADDIW dst _ _ | .ANDI dst _ _ | .ORI dst _ _ | .XORI dst _ _
  | .SLTI dst _ _ | .SLTIU dst _ _ | .LUI dst _ | .AUIPC dst _ | .JAL dst _ | .JALR dst _ _
  | .ADD dst _ _ | .ADDW dst _ _ | .SUB dst _ _ | .SUBW dst _ _ | .MUL dst _ _
  | .MULW dst _ _ | .MULHU dst _ _ | .ANDN dst _ _ | .VirtualMULI dst _ _
  | .VirtualMULIW dst _ _ | .VirtualPow2 dst _ _ | .VirtualPow2W dst _ _
  | .VirtualPow2I dst _ | .VirtualPow2IW dst _
  | .VirtualShiftRightBitmask dst _ _ | .VirtualShiftRightBitmaskI dst _
  | .VirtualShiftRightBitmaskW dst _ _ | .VirtualSRLI dst _ _ | .VirtualSRAI dst _ _
  | .VirtualSRLIW dst _ _ | .VirtualSRAIW dst _ _ | .VirtualSRL dst _ _
  | .VirtualSRA dst _ _ | .VirtualSRLW dst _ _ | .VirtualSRAW dst _ _
  | .VirtualROTRI dst _ _ | .VirtualROTRIW dst _ _ | .VirtualRev8W dst _ _
  | .VirtualXORROT32 dst _ _ | .VirtualXORROT24 dst _ _ | .VirtualXORROT16 dst _ _
  | .VirtualXORROT63 dst _ _ | .VirtualXORROTL1 dst _ _
  | .VirtualXORROTW16 dst _ _ | .VirtualXORROTW12 dst _ _ | .VirtualXORROTW8 dst _ _
  | .VirtualXORROTW7 dst _ _ | .VirtualXORROTW22 dst _ _ | .VirtualXORROTW19 dst _ _
  | .VirtualXORROTW6 dst _ _ | .OR dst _ _ | .XOR dst _ _ | .AND dst _ _
  | .SLT dst _ _ | .SLTU dst _ _
  | .VirtualWindowMaskB dst _ _ | .VirtualWindowMaskH dst _ _
  | .VirtualWindowMaskW dst _ _ | .VirtualPext dst _ _ | .VirtualPextSigned dst _ _
  | .VirtualShiftDataB dst _ _ _ | .VirtualShiftDataH dst _ _ _ | .VirtualShiftDataW dst _ _ _
  | .VirtualSignExtendWord dst _ _ | .VirtualZeroExtendWord dst _ _
  | .VirtualMovsign dst _ _ | .VirtualAdvice dst _ _ | .VirtualAdviceLoad dst _
  | .VirtualNegateIf dst _ _ =>
      some dst
  | .LD _ dst _ _ | .VirtualLoadB _ dst _ _ _ | .VirtualLoadH _ dst _ _ _
  | .VirtualLoadW _ dst _ _ _ => some dst
  | .JoltPanic dst _ _ | .JoltSuccess dst _ _ => some dst
  | .BEQ _ _ _ | .BNE _ _ _ | .BLT _ _ _ | .BGE _ _ _ | .BLTU _ _ _
  | .BGEU _ _ _ | .FENCE | .VirtualHostIO | .SD _ _ _ | .VirtualAssertEQ _ _ _
  | .VirtualStoreB _ _ _ _ | .VirtualStoreH _ _ _ _ | .VirtualStoreW _ _ _ _
  | .VirtualAssertValidDiv0 _ _ _ | .VirtualAssertValidUnsignedRemainder _ _ _
  | .VirtualAssertMulUNoOverflow _ _ _ | .VirtualAssertLTE _ _ _ => none

def Instr.canonicalNoOp : Instr :=
  .ADDI (.xreg (.Regidx 0)) (.xreg (.Regidx 0)) 0

def Instr.rewriteNative (instruction : Instr) : Instr :=
  match instruction with
  | .JAL dst imm => .JAL (sideEffectingDst dst) imm
  | .JALR dst base imm => .JALR (sideEffectingDst dst) base imm
  | .LD fault dst base imm => .LD fault (sideEffectingDst dst) base imm
  | .VirtualAdviceLoad dst byteCount =>
      .VirtualAdviceLoad (sideEffectingDst dst) byteCount
  | .VirtualLoadB faultClass dst base imm fault =>
      .VirtualLoadB faultClass (sideEffectingDst dst) base imm fault
  | .VirtualLoadH faultClass dst base imm fault =>
      .VirtualLoadH faultClass (sideEffectingDst dst) base imm fault
  | .VirtualLoadW faultClass dst base imm fault =>
      .VirtualLoadW faultClass (sideEffectingDst dst) base imm fault
  | .JoltPanic dst src imm => .JoltPanic (sideEffectingDst dst) src imm
  | .JoltSuccess dst src imm => .JoltSuccess (sideEffectingDst dst) src imm
  | instruction =>
      match instruction.destination? with
      | some (.xreg rd) =>
          if isX0 rd then Instr.canonicalNoOp else instruction
      | _ => instruction

end JoltISA

inductive SourceInstruction where
  | native (instruction : JoltISA.Native)
  | expanded (instruction : JoltISA.Expanded)
  deriving Repr

def SourceInstruction.isCustom : SourceInstruction → Bool
  | .native .JoltSuccess | .native (.ANDN ..) | .native (.VirtualRev8W ..)
  | .native (.VirtualAssertEQ ..) | .native .VirtualHostIO
  | .expanded (.AdviceLB ..) | .expanded (.AdviceLH ..)
  | .expanded (.AdviceLW ..) | .expanded (.AdviceLD ..) => true
  | _ => false
