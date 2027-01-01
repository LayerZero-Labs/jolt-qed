import JoltConstraints.translation.sail_language
import JoltBytecode.RiscvInstruction

open LeanRV64D LeanRV64D.Functions

set_option autoImplicit false

def RiscvInstruction.SailMatches : RiscvInstruction → instruction → Prop
  | .LUI rd imm, ast => ast = .UTYPE (imm, rd, uop.LUI)
  | .AUIPC rd imm, ast => ast = .UTYPE (imm, rd, uop.AUIPC)
  | .JAL rd imm, ast => ast = .JAL (imm, rd)
  | .JALR rd rs1 imm, ast => ast = .JALR (imm, rs1, rd)
  | .BEQ rs1 rs2 imm, ast => ast = .BTYPE (imm, rs2, rs1, bop.BEQ)
  | .BNE rs1 rs2 imm, ast => ast = .BTYPE (imm, rs2, rs1, bop.BNE)
  | .BLT rs1 rs2 imm, ast => ast = .BTYPE (imm, rs2, rs1, bop.BLT)
  | .BGE rs1 rs2 imm, ast => ast = .BTYPE (imm, rs2, rs1, bop.BGE)
  | .BLTU rs1 rs2 imm, ast => ast = .BTYPE (imm, rs2, rs1, bop.BLTU)
  | .BGEU rs1 rs2 imm, ast => ast = .BTYPE (imm, rs2, rs1, bop.BGEU)
  | .LB rd rs1 imm, ast => ast = .LOAD (imm, rs1, rd, false, 1)
  | .LH rd rs1 imm, ast => ast = .LOAD (imm, rs1, rd, false, 2)
  | .LW rd rs1 imm, ast => ast = .LOAD (imm, rs1, rd, false, 4)
  | .LBU rd rs1 imm, ast => ast = .LOAD (imm, rs1, rd, true, 1)
  | .LHU rd rs1 imm, ast => ast = .LOAD (imm, rs1, rd, true, 2)
  | .ADDI rd rs1 imm, ast => ast = .ITYPE (imm, rs1, rd, iop.ADDI)
  | .SLTI rd rs1 imm, ast => ast = .ITYPE (imm, rs1, rd, iop.SLTI)
  | .SLTIU rd rs1 imm, ast => ast = .ITYPE (imm, rs1, rd, iop.SLTIU)
  | .XORI rd rs1 imm, ast => ast = .ITYPE (imm, rs1, rd, iop.XORI)
  | .ORI rd rs1 imm, ast => ast = .ITYPE (imm, rs1, rd, iop.ORI)
  | .ANDI rd rs1 imm, ast => ast = .ITYPE (imm, rs1, rd, iop.ANDI)
  | .SLLI rd rs1 shamt, ast => ast = .SHIFTIOP (shamt, rs1, rd, sop.SLLI)
  | .SRLI rd rs1 shamt, ast => ast = .SHIFTIOP (shamt, rs1, rd, sop.SRLI)
  | .SRAI rd rs1 shamt, ast => ast = .SHIFTIOP (shamt, rs1, rd, sop.SRAI)
  | .ADD rd rs1 rs2, ast => ast = .RTYPE (rs2, rs1, rd, rop.ADD)
  | .SUB rd rs1 rs2, ast => ast = .RTYPE (rs2, rs1, rd, rop.SUB)
  | .SLL rd rs1 rs2, ast => ast = .RTYPE (rs2, rs1, rd, rop.SLL)
  | .SLT rd rs1 rs2, ast => ast = .RTYPE (rs2, rs1, rd, rop.SLT)
  | .SLTU rd rs1 rs2, ast => ast = .RTYPE (rs2, rs1, rd, rop.SLTU)
  | .XOR rd rs1 rs2, ast => ast = .RTYPE (rs2, rs1, rd, rop.XOR)
  | .SRL rd rs1 rs2, ast => ast = .RTYPE (rs2, rs1, rd, rop.SRL)
  | .SRA rd rs1 rs2, ast => ast = .RTYPE (rs2, rs1, rd, rop.SRA)
  | .OR rd rs1 rs2, ast => ast = .RTYPE (rs2, rs1, rd, rop.OR)
  | .AND rd rs1 rs2, ast => ast = .RTYPE (rs2, rs1, rd, rop.AND)
  | .ANDN rd rs1 rs2, ast => ast = .ZBB_RTYPE (rs2, rs1, rd, brop_zbb.ANDN)
  | .FENCE, ast => (∃ fm pred succ rs1 rd, ast = .FENCE (fm, pred, succ, rs1, rd)) ∨ ast = .FENCE_TSO ()
  | .ECALL, ast => ast = .ECALL ()
  | .EBREAK, ast => ast = .EBREAK ()
  | .LWU rd rs1 imm, ast => ast = .LOAD (imm, rs1, rd, true, 4)
  | .LD rd rs1 imm, ast => ast = .LOAD (imm, rs1, rd, false, 8)
  | .ADDIW rd rs1 imm, ast => ast = .ADDIW (imm, rs1, rd)
  | .SLLIW rd rs1 shamt, ast => ast = .SHIFTIWOP (shamt, rs1, rd, sopw.SLLIW)
  | .SRLIW rd rs1 shamt, ast => ast = .SHIFTIWOP (shamt, rs1, rd, sopw.SRLIW)
  | .SRAIW rd rs1 shamt, ast => ast = .SHIFTIWOP (shamt, rs1, rd, sopw.SRAIW)
  | .ADDW rd rs1 rs2, ast => ast = .RTYPEW (rs2, rs1, rd, ropw.ADDW)
  | .SUBW rd rs1 rs2, ast => ast = .RTYPEW (rs2, rs1, rd, ropw.SUBW)
  | .SLLW rd rs1 rs2, ast => ast = .RTYPEW (rs2, rs1, rd, ropw.SLLW)
  | .SRLW rd rs1 rs2, ast => ast = .RTYPEW (rs2, rs1, rd, ropw.SRLW)
  | .SRAW rd rs1 rs2, ast => ast = .RTYPEW (rs2, rs1, rd, ropw.SRAW)
  | .MUL rd rs1 rs2, ast => ast = .MUL (rs2, rs1, rd, Natives.sailMulOp)
  | .MULH rd rs1 rs2, ast => ast = .MUL (rs2, rs1, rd, mulhOp)
  | .MULHU rd rs1 rs2, ast => ast = .MUL (rs2, rs1, rd, Natives.sailMulhuOp)
  | .MULHSU rd rs1 rs2, ast => ast = .MUL (rs2, rs1, rd, mulhsuOp)
  | .DIV rd rs1 rs2 _, ast => ast = .DIV (rs2, rs1, rd, false)
  | .DIVU rd rs1 rs2 _, ast => ast = .DIV (rs2, rs1, rd, true)
  | .REM rd rs1 rs2 _, ast => ast = .REM (rs2, rs1, rd, false)
  | .REMU rd rs1 rs2 _, ast => ast = .REM (rs2, rs1, rd, true)
  | .MULW rd rs1 rs2, ast => ast = .MULW (rs2, rs1, rd)
  | .DIVW rd rs1 rs2 _, ast => ast = .DIVW (rs2, rs1, rd, false)
  | .DIVUW rd rs1 rs2 _, ast => ast = .DIVW (rs2, rs1, rd, true)
  | .REMW rd rs1 rs2 _, ast => ast = .REMW (rs2, rs1, rd, false)
  | .REMUW rd rs1 rs2 _, ast => ast = .REMW (rs2, rs1, rd, true)
  | .LR_W rd rs1 aq rl, ast => ast = .LOADRES (aq, rl, rs1, 4, rd)
  | .SC_W rd rs1 rs2 aq rl, ast => ast = .STORECON (aq, rl, rs2, rs1, 4, rd)
  | .SB rs2 rs1 imm, ast => ast = .STORE (imm, rs2, rs1, 1)
  | .SH rs2 rs1 imm, ast => ast = .STORE (imm, rs2, rs1, 2)
  | .SW rs2 rs1 imm, ast => ast = .STORE (imm, rs2, rs1, 4)
  | .SD rs2 rs1 imm, ast => ast = .STORE (imm, rs2, rs1, 8)
  | .AMOSWAP_W rd rs1 rs2 aq rl, ast => ast = .AMO (amoop.AMOSWAP, aq, rl, rs2, rs1, 4, rd)
  | .AMOADD_W rd rs1 rs2 aq rl, ast => ast = .AMO (amoop.AMOADD, aq, rl, rs2, rs1, 4, rd)
  | .AMOXOR_W rd rs1 rs2 aq rl, ast => ast = .AMO (amoop.AMOXOR, aq, rl, rs2, rs1, 4, rd)
  | .AMOAND_W rd rs1 rs2 aq rl, ast => ast = .AMO (amoop.AMOAND, aq, rl, rs2, rs1, 4, rd)
  | .AMOOR_W rd rs1 rs2 aq rl, ast => ast = .AMO (amoop.AMOOR, aq, rl, rs2, rs1, 4, rd)
  | .AMOMIN_W rd rs1 rs2 aq rl, ast => ast = .AMO (amoop.AMOMIN, aq, rl, rs2, rs1, 4, rd)
  | .AMOMAX_W rd rs1 rs2 aq rl, ast => ast = .AMO (amoop.AMOMAX, aq, rl, rs2, rs1, 4, rd)
  | .AMOMINU_W rd rs1 rs2 aq rl, ast => ast = .AMO (amoop.AMOMINU, aq, rl, rs2, rs1, 4, rd)
  | .AMOMAXU_W rd rs1 rs2 aq rl, ast => ast = .AMO (amoop.AMOMAXU, aq, rl, rs2, rs1, 4, rd)
  | .LR_D rd rs1 aq rl, ast => ast = .LOADRES (aq, rl, rs1, 8, rd)
  | .SC_D rd rs1 rs2 aq rl, ast => ast = .STORECON (aq, rl, rs2, rs1, 8, rd)
  | .AMOSWAP_D rd rs1 rs2 aq rl, ast => ast = .AMO (amoop.AMOSWAP, aq, rl, rs2, rs1, 8, rd)
  | .AMOADD_D rd rs1 rs2 aq rl, ast => ast = .AMO (amoop.AMOADD, aq, rl, rs2, rs1, 8, rd)
  | .AMOXOR_D rd rs1 rs2 aq rl, ast => ast = .AMO (amoop.AMOXOR, aq, rl, rs2, rs1, 8, rd)
  | .AMOAND_D rd rs1 rs2 aq rl, ast => ast = .AMO (amoop.AMOAND, aq, rl, rs2, rs1, 8, rd)
  | .AMOOR_D rd rs1 rs2 aq rl, ast => ast = .AMO (amoop.AMOOR, aq, rl, rs2, rs1, 8, rd)
  | .AMOMIN_D rd rs1 rs2 aq rl, ast => ast = .AMO (amoop.AMOMIN, aq, rl, rs2, rs1, 8, rd)
  | .AMOMAX_D rd rs1 rs2 aq rl, ast => ast = .AMO (amoop.AMOMAX, aq, rl, rs2, rs1, 8, rd)
  | .AMOMINU_D rd rs1 rs2 aq rl, ast => ast = .AMO (amoop.AMOMINU, aq, rl, rs2, rs1, 8, rd)
  | .AMOMAXU_D rd rs1 rs2 aq rl, ast => ast = .AMO (amoop.AMOMAXU, aq, rl, rs2, rs1, 8, rd)
  | .CSRRW rd csr rs1, ast => ast = .CSRReg ((JoltISA.SystemCSR.address csr), rs1, rd, csrop.CSRRW)
  | .CSRRS rd csr rs1, ast => ast = .CSRReg ((JoltISA.SystemCSR.address csr), rs1, rd, csrop.CSRRS)
  | .CSRRC rd csr rs1, ast => ast = .CSRReg ((JoltISA.SystemCSR.address csr), rs1, rd, csrop.CSRRC)
  | .CSRRWI rd csr uimm, ast => ast = .CSRImm ((JoltISA.SystemCSR.address csr), uimm, rd, csrop.CSRRW)
  | .CSRRSI rd csr uimm, ast => ast = .CSRImm ((JoltISA.SystemCSR.address csr), uimm, rd, csrop.CSRRS)
  | .CSRRCI rd csr uimm, ast => ast = .CSRImm ((JoltISA.SystemCSR.address csr), uimm, rd, csrop.CSRRC)
  | .MRET, ast => ast = .MRET ()

def JoltInstance.RiscvAndSuccessOnly (x : JoltInstance SourceInstruction) : Prop :=
  ∀ row ∈ x.program.instructions,
    (∃ i, row.instruction = .riscv i) ∨ row.instruction = .native .JoltSuccess

def joltSailRegisters : List Register :=
  [Register.PC, Register.nextPC, Register.x1, Register.x2, Register.x3, Register.x4, Register.x5,
    Register.x6, Register.x7, Register.x8, Register.x9, Register.x10, Register.x11, Register.x12,
    Register.x13, Register.x14, Register.x15, Register.x16, Register.x17, Register.x18,
    Register.x19, Register.x20, Register.x21, Register.x22, Register.x23, Register.x24,
    Register.x25, Register.x26, Register.x27, Register.x28, Register.x29, Register.x30,
    Register.x31]

def decodeFreeRegisters : List Register :=
  joltSailRegisters ++ [Register.minstret, Register.minstret_increment, Register.mtvec,
    Register.mscratch, Register.mepc, Register.mcause, Register.mtval, Register.mstatus,
    Register.reservation_valid, Register.reservation_addr, Register.reservation_width]

def SameDecodeContext (s t : SailState) : Prop :=
  (∀ r, r ∉ decodeFreeRegisters → t.regs.get? r = s.regs.get? r) ∧
  ∃ a b : BitVec 64, s.regs.get? Register.mstatus = some a ∧ t.regs.get? Register.mstatus = some b ∧
    a &&& ~~~0x88#64 = b &&& ~~~0x88#64

def SailDecodesRowAt (s : SailState) (row : SourceInstructionRow SourceInstruction)
    (i : RiscvInstruction) : Prop :=
  ∃ ast : instruction, i.SailMatches ast ∧
    ∃ b0 b1 : BitVec 8,
      s.mem.get? row.address.toNat = some b0 ∧ s.mem.get? (row.address.toNat + 1) = some b1 ∧
      isRVC (b1 ++ b0) = row.is_compressed ∧
      if row.is_compressed then
        ∃ cast : instruction,
          (∀ t, SameDecodeContext s t → ext_decode_compressed (b1 ++ b0) t = .ok cast t) ∧
          ∀ t, execute cast t = .ok (.ExecuteAs ast) t
      else
        ∃ b2 b3 : BitVec 8,
          s.mem.get? (row.address.toNat + 2) = some b2 ∧ s.mem.get? (row.address.toNat + 3) = some b3 ∧
          ∀ t, SameDecodeContext s t → ext_decode (b3 ++ b2 ++ b1 ++ b0) t = .ok ast t

def JoltInstance.SailDecodesProgram (x : JoltInstance SourceInstruction) : Prop :=
  ∀ (privateInputs : JoltPrivateInputs) (start : SailJoltState),
    x.initial_state privateInputs = some start →
      ∀ row ∈ x.program.instructions, ∀ i : RiscvInstruction, row.instruction = .riscv i →
        SailDecodesRowAt start.sail row i
