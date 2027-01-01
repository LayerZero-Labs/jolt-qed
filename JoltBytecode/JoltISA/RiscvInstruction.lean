import JoltBytecode.JoltISA.Instruction

open LeanRV64D

/-- A CSR address is the 12-bit `csr` field used by Zicsr instructions. -/
abbrev CsrAddr := BitVec 12

/-- Guest RISC-V instruction constructors with operands.

Sources:
* Jolt accepted source instruction list:
  `/Users/ari.biswas/Work-with-A16z/jolt/crates/jolt-riscv/src/lib.rs`,
  `for_each_instruction_kind!`.
* Jolt source extension assignment:
  `/Users/ari.biswas/Work-with-A16z/jolt/crates/jolt-riscv/src/kind.rs`,
  `source_extension_for_marker`.
* RV32I base integer instructions:
  https://docs.riscv.org/reference/isa/v20260120/unpriv/rv32.html
* RV64I base integer additions:
  https://docs.riscv.org/reference/isa/v20260120/unpriv/rv64.html
* M extension:
  https://docs.riscv.org/reference/isa/v20260120/unpriv/m-st-ext.html
* A extension:
  https://docs.riscv.org/reference/isa/v20260120/unpriv/a-st-ext.html
* Zicsr extension:
  https://docs.riscv.org/reference/isa/v20260120/unpriv/zicsr.html
* MRET privileged instruction listing:
  https://docs.riscv.org/reference/isa/v20260120/priv/priv-insns.html
-/
inductive RiscvInstruction where
  /- RV32I base integer instruction set, inherited by RV64I.
     Source: https://docs.riscv.org/reference/isa/v20260120/unpriv/rv32.html -/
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
  | LB (rd rs1 : regidx) (imm : BitVec 12)
  | LH (rd rs1 : regidx) (imm : BitVec 12)
  | LW (rd rs1 : regidx) (imm : BitVec 12)
  | LBU (rd rs1 : regidx) (imm : BitVec 12)
  | LHU (rd rs1 : regidx) (imm : BitVec 12)
  | SB (rs2 rs1 : regidx) (imm : BitVec 12)
  | SH (rs2 rs1 : regidx) (imm : BitVec 12)
  | SW (rs2 rs1 : regidx) (imm : BitVec 12)
  | ADDI (rd rs1 : regidx) (imm : BitVec 12)
  | SLTI (rd rs1 : regidx) (imm : BitVec 12)
  | SLTIU (rd rs1 : regidx) (imm : BitVec 12)
  | XORI (rd rs1 : regidx) (imm : BitVec 12)
  | ORI (rd rs1 : regidx) (imm : BitVec 12)
  | ANDI (rd rs1 : regidx) (imm : BitVec 12)
  | SLLI (rd rs1 : regidx) (shamt : BitVec 6)
  | SRLI (rd rs1 : regidx) (shamt : BitVec 6)
  | SRAI (rd rs1 : regidx) (shamt : BitVec 6)
  | ADD (rd rs1 rs2 : regidx)
  | SUB (rd rs1 rs2 : regidx)
  | SLL (rd rs1 rs2 : regidx)
  | SLT (rd rs1 rs2 : regidx)
  | SLTU (rd rs1 rs2 : regidx)
  | XOR (rd rs1 rs2 : regidx)
  | SRL (rd rs1 rs2 : regidx)
  | SRA (rd rs1 rs2 : regidx)
  | OR (rd rs1 rs2 : regidx)
  | AND (rd rs1 rs2 : regidx)
  | ANDN (rd rs1 rs2 : regidx)
  | FENCE
  | ECALL
  | EBREAK

  /- RV64I base integer additions.
     Source: https://docs.riscv.org/reference/isa/v20260120/unpriv/rv64.html -/
  | LWU (rd rs1 : regidx) (imm : BitVec 12)
  | LD (rd rs1 : regidx) (imm : BitVec 12)
  | SD (rs2 rs1 : regidx) (imm : BitVec 12)
  | ADDIW (rd rs1 : regidx) (imm : BitVec 12)
  | SLLIW (rd rs1 : regidx) (shamt : BitVec 5)
  | SRLIW (rd rs1 : regidx) (shamt : BitVec 5)
  | SRAIW (rd rs1 : regidx) (shamt : BitVec 5)
  | ADDW (rd rs1 rs2 : regidx)
  | SUBW (rd rs1 rs2 : regidx)
  | SLLW (rd rs1 rs2 : regidx)
  | SRLW (rd rs1 rs2 : regidx)
  | SRAW (rd rs1 rs2 : regidx)

  /- M extension for integer multiplication and division.
     Source: https://docs.riscv.org/reference/isa/v20260120/unpriv/m-st-ext.html -/
  | MUL (rd rs1 rs2 : regidx)
  | MULH (rd rs1 rs2 : regidx)
  | MULHU (rd rs1 rs2 : regidx)
  | MULHSU (rd rs1 rs2 : regidx)
  | DIV (rd rs1 rs2 : regidx) (quotient : BitVec 64)
  | DIVU (rd rs1 rs2 : regidx) (quotient : BitVec 64)
  | REM (rd rs1 rs2 : regidx) (quotientMagnitude : BitVec 64)
  | REMU (rd rs1 rs2 : regidx) (quotient : BitVec 64)
  | MULW (rd rs1 rs2 : regidx)
  | DIVW (rd rs1 rs2 : regidx) (quotient : BitVec 64)
  | DIVUW (rd rs1 rs2 : regidx) (quotient : BitVec 64)
  | REMW (rd rs1 rs2 : regidx) (quotientMagnitude : BitVec 64)
  | REMUW (rd rs1 rs2 : regidx) (quotient : BitVec 64)

  /- A extension for atomic instructions. The `aq` and `rl` operands are the
     acquire and release bits in the atomic instruction encoding.
     Source: https://docs.riscv.org/reference/isa/v20260120/unpriv/a-st-ext.html -/
  | LR_W (rd rs1 : regidx) (aq rl : Bool)
  | SC_W (rd rs1 rs2 : regidx) (aq rl : Bool)
  | AMOSWAP_W (rd rs1 rs2 : regidx) (aq rl : Bool)
  | AMOADD_W (rd rs1 rs2 : regidx) (aq rl : Bool)
  | AMOXOR_W (rd rs1 rs2 : regidx) (aq rl : Bool)
  | AMOAND_W (rd rs1 rs2 : regidx) (aq rl : Bool)
  | AMOOR_W (rd rs1 rs2 : regidx) (aq rl : Bool)
  | AMOMIN_W (rd rs1 rs2 : regidx) (aq rl : Bool)
  | AMOMAX_W (rd rs1 rs2 : regidx) (aq rl : Bool)
  | AMOMINU_W (rd rs1 rs2 : regidx) (aq rl : Bool)
  | AMOMAXU_W (rd rs1 rs2 : regidx) (aq rl : Bool)
  | LR_D (rd rs1 : regidx) (aq rl : Bool)
  | SC_D (rd rs1 rs2 : regidx) (aq rl : Bool)
  | AMOSWAP_D (rd rs1 rs2 : regidx) (aq rl : Bool)
  | AMOADD_D (rd rs1 rs2 : regidx) (aq rl : Bool)
  | AMOXOR_D (rd rs1 rs2 : regidx) (aq rl : Bool)
  | AMOAND_D (rd rs1 rs2 : regidx) (aq rl : Bool)
  | AMOOR_D (rd rs1 rs2 : regidx) (aq rl : Bool)
  | AMOMIN_D (rd rs1 rs2 : regidx) (aq rl : Bool)
  | AMOMAX_D (rd rs1 rs2 : regidx) (aq rl : Bool)
  | AMOMINU_D (rd rs1 rs2 : regidx) (aq rl : Bool)
  | AMOMAXU_D (rd rs1 rs2 : regidx) (aq rl : Bool)

  /- Jolt-supported Zicsr source instructions.
     Source: https://docs.riscv.org/reference/isa/v20260120/unpriv/zicsr.html -/
  | CSRRW (rd : regidx) (csr : JoltISA.SystemCSR) (rs1 : regidx)
  | CSRRS (rd : regidx) (csr : JoltISA.SystemCSR) (rs1 : regidx)
  | CSRRC (rd : regidx) (csr : JoltISA.SystemCSR) (rs1 : regidx)
  | CSRRWI (rd : regidx) (csr : JoltISA.SystemCSR) (uimm : BitVec 5)
  | CSRRSI (rd : regidx) (csr : JoltISA.SystemCSR) (uimm : BitVec 5)
  | CSRRCI (rd : regidx) (csr : JoltISA.SystemCSR) (uimm : BitVec 5)

  /- Jolt-supported RvPrivileged source instruction.
     Source: https://docs.riscv.org/reference/isa/v20260120/priv/priv-insns.html -/
  | MRET
  deriving Repr

def SourceInstruction.riscv : RiscvInstruction → SourceInstruction
  | .LUI rd imm => .native (.LUI rd imm)
  | .AUIPC rd imm => .native (.AUIPC rd imm)
  | .JAL rd imm => .native (.JAL rd imm)
  | .JALR rd rs1 imm => .native (.JALR rd rs1 imm)
  | .BEQ rs1 rs2 imm => .native (.BEQ rs1 rs2 imm)
  | .BNE rs1 rs2 imm => .native (.BNE rs1 rs2 imm)
  | .BLT rs1 rs2 imm => .native (.BLT rs1 rs2 imm)
  | .BGE rs1 rs2 imm => .native (.BGE rs1 rs2 imm)
  | .BLTU rs1 rs2 imm => .native (.BLTU rs1 rs2 imm)
  | .BGEU rs1 rs2 imm => .native (.BGEU rs1 rs2 imm)
  | .LB rd rs1 imm => .expanded (.LB rd rs1 imm)
  | .LH rd rs1 imm => .expanded (.LH rd rs1 imm)
  | .LW rd rs1 imm => .expanded (.LW rd rs1 imm)
  | .LBU rd rs1 imm => .expanded (.LBU rd rs1 imm)
  | .LHU rd rs1 imm => .expanded (.LHU rd rs1 imm)
  | .SB rs2 rs1 imm => .expanded (.SB rs2 rs1 imm)
  | .SH rs2 rs1 imm => .expanded (.SH rs2 rs1 imm)
  | .SW rs2 rs1 imm => .expanded (.SW rs2 rs1 imm)
  | .ADDI rd rs1 imm => .native (.ADDI rd rs1 imm)
  | .SLTI rd rs1 imm => .native (.SLTI rd rs1 imm)
  | .SLTIU rd rs1 imm => .native (.SLTIU rd rs1 imm)
  | .XORI rd rs1 imm => .native (.XORI rd rs1 imm)
  | .ORI rd rs1 imm => .native (.ORI rd rs1 imm)
  | .ANDI rd rs1 imm => .native (.ANDI rd rs1 imm)
  | .SLLI rd rs1 shamt => .expanded (.SLLI rd rs1 shamt)
  | .SRLI rd rs1 shamt => .expanded (.SRLI rd rs1 shamt)
  | .SRAI rd rs1 shamt => .expanded (.SRAI rd rs1 shamt)
  | .ADD rd rs1 rs2 => .native (.ADD rd rs1 rs2)
  | .SUB rd rs1 rs2 => .native (.SUB rd rs1 rs2)
  | .SLL rd rs1 rs2 => .expanded (.SLL rd rs1 rs2)
  | .SLT rd rs1 rs2 => .native (.SLT rd rs1 rs2)
  | .SLTU rd rs1 rs2 => .native (.SLTU rd rs1 rs2)
  | .XOR rd rs1 rs2 => .native (.XOR rd rs1 rs2)
  | .SRL rd rs1 rs2 => .expanded (.SRL rd rs1 rs2)
  | .SRA rd rs1 rs2 => .expanded (.SRA rd rs1 rs2)
  | .OR rd rs1 rs2 => .native (.OR rd rs1 rs2)
  | .AND rd rs1 rs2 => .native (.AND rd rs1 rs2)
  | .ANDN rd rs1 rs2 => .native (.ANDN rd rs1 rs2)
  | .FENCE => .native (.FENCE)
  | .ECALL => .expanded (.ECALL)
  | .EBREAK => .expanded (.EBREAK)
  | .LWU rd rs1 imm => .expanded (.LWU rd rs1 imm)
  | .LD rd rs1 imm => .native (.LD rd rs1 imm)
  | .SD rs2 rs1 imm => .native (.SD rs2 rs1 imm)
  | .ADDIW rd rs1 imm => .native (.ADDIW rd rs1 imm)
  | .SLLIW rd rs1 shamt => .expanded (.SLLIW rd rs1 shamt)
  | .SRLIW rd rs1 shamt => .expanded (.SRLIW rd rs1 shamt)
  | .SRAIW rd rs1 shamt => .expanded (.SRAIW rd rs1 shamt)
  | .ADDW rd rs1 rs2 => .native (.ADDW rd rs1 rs2)
  | .SUBW rd rs1 rs2 => .native (.SUBW rd rs1 rs2)
  | .SLLW rd rs1 rs2 => .expanded (.SLLW rd rs1 rs2)
  | .SRLW rd rs1 rs2 => .expanded (.SRLW rd rs1 rs2)
  | .SRAW rd rs1 rs2 => .expanded (.SRAW rd rs1 rs2)
  | .MUL rd rs1 rs2 => .native (.MUL rd rs1 rs2)
  | .MULH rd rs1 rs2 => .expanded (.MULH rd rs1 rs2)
  | .MULHU rd rs1 rs2 => .native (.MULHU rd rs1 rs2)
  | .MULHSU rd rs1 rs2 => .expanded (.MULHSU rd rs1 rs2)
  | .DIV rd rs1 rs2 quotient => .expanded (.DIV rd rs1 rs2 quotient)
  | .DIVU rd rs1 rs2 quotient => .expanded (.DIVU rd rs1 rs2 quotient)
  | .REM rd rs1 rs2 quotientMagnitude => .expanded (.REM rd rs1 rs2 quotientMagnitude)
  | .REMU rd rs1 rs2 quotient => .expanded (.REMU rd rs1 rs2 quotient)
  | .MULW rd rs1 rs2 => .native (.MULW rd rs1 rs2)
  | .DIVW rd rs1 rs2 quotient => .expanded (.DIVW rd rs1 rs2 quotient)
  | .DIVUW rd rs1 rs2 quotient => .expanded (.DIVUW rd rs1 rs2 quotient)
  | .REMW rd rs1 rs2 quotientMagnitude => .expanded (.REMW rd rs1 rs2 quotientMagnitude)
  | .REMUW rd rs1 rs2 quotient => .expanded (.REMUW rd rs1 rs2 quotient)
  | .LR_W rd rs1 aq rl => .expanded (.LRW rd rs1 aq rl)
  | .SC_W rd rs1 rs2 aq rl => .expanded (.SCW rd rs1 rs2 aq rl)
  | .AMOSWAP_W rd rs1 rs2 aq rl => .expanded (.AMOSWAPW rd rs1 rs2 aq rl)
  | .AMOADD_W rd rs1 rs2 aq rl => .expanded (.AMOADDW rd rs1 rs2 aq rl)
  | .AMOXOR_W rd rs1 rs2 aq rl => .expanded (.AMOXORW rd rs1 rs2 aq rl)
  | .AMOAND_W rd rs1 rs2 aq rl => .expanded (.AMOANDW rd rs1 rs2 aq rl)
  | .AMOOR_W rd rs1 rs2 aq rl => .expanded (.AMOORW rd rs1 rs2 aq rl)
  | .AMOMIN_W rd rs1 rs2 aq rl => .expanded (.AMOMINW rd rs1 rs2 aq rl)
  | .AMOMAX_W rd rs1 rs2 aq rl => .expanded (.AMOMAXW rd rs1 rs2 aq rl)
  | .AMOMINU_W rd rs1 rs2 aq rl => .expanded (.AMOMINUW rd rs1 rs2 aq rl)
  | .AMOMAXU_W rd rs1 rs2 aq rl => .expanded (.AMOMAXUW rd rs1 rs2 aq rl)
  | .LR_D rd rs1 aq rl => .expanded (.LRD rd rs1 aq rl)
  | .SC_D rd rs1 rs2 aq rl => .expanded (.SCD rd rs1 rs2 aq rl)
  | .AMOSWAP_D rd rs1 rs2 aq rl => .expanded (.AMOSWAPD rd rs1 rs2 aq rl)
  | .AMOADD_D rd rs1 rs2 aq rl => .expanded (.AMOADDD rd rs1 rs2 aq rl)
  | .AMOXOR_D rd rs1 rs2 aq rl => .expanded (.AMOXORD rd rs1 rs2 aq rl)
  | .AMOAND_D rd rs1 rs2 aq rl => .expanded (.AMOANDD rd rs1 rs2 aq rl)
  | .AMOOR_D rd rs1 rs2 aq rl => .expanded (.AMOORD rd rs1 rs2 aq rl)
  | .AMOMIN_D rd rs1 rs2 aq rl => .expanded (.AMOMIND rd rs1 rs2 aq rl)
  | .AMOMAX_D rd rs1 rs2 aq rl => .expanded (.AMOMAXD rd rs1 rs2 aq rl)
  | .AMOMINU_D rd rs1 rs2 aq rl => .expanded (.AMOMINUD rd rs1 rs2 aq rl)
  | .AMOMAXU_D rd rs1 rs2 aq rl => .expanded (.AMOMAXUD rd rs1 rs2 aq rl)
  | .CSRRW rd csr rs1 => .expanded (.CSRRW rd csr rs1)
  | .CSRRS rd csr rs1 => .expanded (.CSRRS rd csr rs1)
  | .CSRRC rd csr rs1 => .expanded (.CSRRC rd csr rs1)
  | .CSRRWI rd csr uimm => .expanded (.CSRRWI rd csr uimm)
  | .CSRRSI rd csr uimm => .expanded (.CSRRSI rd csr uimm)
  | .CSRRCI rd csr uimm => .expanded (.CSRRCI rd csr uimm)
  | .MRET => .expanded (.MRET)
