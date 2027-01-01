import JoltBytecode.JoltISA.RiscvInstruction
import JoltBytecode.JoltISA.Semantics
import JoltBytecode.JoltISA.ExpansionsAutomated
import JoltBytecode.JoltISA.ExpansionsHandwritten

namespace JoltISA

def Native.toInstr : Native → Instr
  | .LUI rd imm => .LUI (.xreg rd) (luiValue imm)
  | .AUIPC rd imm => Encoded.AUIPC (.xreg rd) imm
  | .JAL rd imm => Encoded.JAL (.xreg rd) imm
  | .JALR rd rs1 imm => Encoded.JALR (.xreg rd) (.xreg rs1) imm
  | .BEQ rs1 rs2 imm => Encoded.BEQ (.xreg rs1) (.xreg rs2) imm
  | .BNE rs1 rs2 imm => Encoded.BNE (.xreg rs1) (.xreg rs2) imm
  | .BLT rs1 rs2 imm => Encoded.BLT (.xreg rs1) (.xreg rs2) imm
  | .BGE rs1 rs2 imm => Encoded.BGE (.xreg rs1) (.xreg rs2) imm
  | .BLTU rs1 rs2 imm => Encoded.BLTU (.xreg rs1) (.xreg rs2) imm
  | .BGEU rs1 rs2 imm => Encoded.BGEU (.xreg rs1) (.xreg rs2) imm
  | .ADDI rd rs1 imm => Encoded.ADDI (.xreg rd) (.xreg rs1) imm
  | .SLTI rd rs1 imm => Encoded.SLTI (.xreg rd) (.xreg rs1) imm
  | .SLTIU rd rs1 imm => Encoded.SLTIU (.xreg rd) (.xreg rs1) imm
  | .XORI rd rs1 imm => Encoded.XORI (.xreg rd) (.xreg rs1) imm
  | .ORI rd rs1 imm => Encoded.ORI (.xreg rd) (.xreg rs1) imm
  | .ANDI rd rs1 imm => Encoded.ANDI (.xreg rd) (.xreg rs1) imm
  | .ADD rd rs1 rs2 => .ADD (.xreg rd) (.xreg rs1) (.xreg rs2)
  | .SUB rd rs1 rs2 => .SUB (.xreg rd) (.xreg rs1) (.xreg rs2)
  | .SLT rd rs1 rs2 => .SLT (.xreg rd) (.xreg rs1) (.xreg rs2)
  | .SLTU rd rs1 rs2 => .SLTU (.xreg rd) (.xreg rs1) (.xreg rs2)
  | .XOR rd rs1 rs2 => .XOR (.xreg rd) (.xreg rs1) (.xreg rs2)
  | .OR rd rs1 rs2 => .OR (.xreg rd) (.xreg rs1) (.xreg rs2)
  | .AND rd rs1 rs2 => .AND (.xreg rd) (.xreg rs1) (.xreg rs2)
  | .ANDN rd rs1 rs2 => .ANDN (.xreg rd) (.xreg rs1) (.xreg rs2)
  | .FENCE => .FENCE
  | .LD rd rs1 imm => Encoded.LD .normal (.xreg rd) (.xreg rs1) imm
  | .SD rs2 rs1 imm => Encoded.SD (.xreg rs1) (.xreg rs2) imm
  | .ADDIW rd rs1 imm => Encoded.ADDIW (.xreg rd) (.xreg rs1) imm
  | .ADDW rd rs1 rs2 => .ADDW (.xreg rd) (.xreg rs1) (.xreg rs2)
  | .SUBW rd rs1 rs2 => .SUBW (.xreg rd) (.xreg rs1) (.xreg rs2)
  | .MUL rd rs1 rs2 => .MUL (.xreg rd) (.xreg rs1) (.xreg rs2)
  | .MULHU rd rs1 rs2 => .MULHU (.xreg rd) (.xreg rs1) (.xreg rs2)
  | .MULW rd rs1 rs2 => .MULW (.xreg rd) (.xreg rs1) (.xreg rs2)
  | .VirtualRev8W rd rs1 => .VirtualRev8W (.xreg rd) (.xreg rs1)
  | .VirtualHostIO => .VirtualHostIO
  | .JoltSuccess => .JoltSuccess (.xreg (.Regidx 0)) (.xreg (.Regidx 0)) 0
  | .VirtualAssertEQ rs1 rs2 imm => Encoded.VirtualAssertEQ (.xreg rs1) (.xreg rs2) imm

def Expanded.expand : Expanded → JoltExecution
  | .LB rd rs1 imm => .ofProgram (lbProgramAuto rd rs1 imm)
  | .LH rd rs1 imm => .ofProgram (lhProgramAuto rd rs1 imm)
  | .LW rd rs1 imm => .ofProgram (lwProgramAuto rd rs1 imm)
  | .LBU rd rs1 imm => .ofProgram (lbuProgramAuto rd rs1 imm)
  | .LHU rd rs1 imm => .ofProgram (lhuProgramAuto rd rs1 imm)
  | .SB rs2 rs1 imm => .ofProgram (sbProgramAuto rs1 rs2 imm)
  | .SH rs2 rs1 imm => .ofProgram (shProgramAuto rs1 rs2 imm)
  | .SW rs2 rs1 imm => .ofProgram (swProgramAuto rs1 rs2 imm)
  | .SLLI rd rs1 shamt => .ofPureProgram rd (slliProgramAuto rd rs1 shamt)
  | .SRLI rd rs1 shamt => .ofPureProgram rd (srliProgramAuto rd rs1 shamt)
  | .SRAI rd rs1 shamt => .ofPureProgram rd (sraiProgramAuto rd rs1 shamt)
  | .SLL rd rs1 rs2 => .ofPureProgram rd (sllProgramAuto rd rs1 rs2)
  | .SRL rd rs1 rs2 => .ofPureProgram rd (srlProgramAuto rd rs1 rs2)
  | .SRA rd rs1 rs2 => .ofPureProgram rd (sraProgramAuto rd rs1 rs2)
  | .ECALL => .ofProgram ecallProgramAuto
  | .EBREAK => .ofProgram ebreakProgramAuto
  | .LWU rd rs1 imm => .ofProgram (lwuProgramAuto rd rs1 imm)
  | .SLLIW rd rs1 shamt => .ofPureProgram rd (slliwProgramAuto rd rs1 shamt)
  | .SRLIW rd rs1 shamt => .ofPureProgram rd (srliwProgramAuto rd rs1 shamt)
  | .SRAIW rd rs1 shamt => .ofPureProgram rd (sraiwProgramAuto rd rs1 shamt)
  | .SLLW rd rs1 rs2 => .ofPureProgram rd (sllwProgramAuto rd rs1 rs2)
  | .SRLW rd rs1 rs2 => .ofPureProgram rd (srlwProgramAuto rd rs1 rs2)
  | .SRAW rd rs1 rs2 => .ofPureProgram rd (srawProgramAuto rd rs1 rs2)
  | .MULH rd rs1 rs2 => .ofPureProgram rd (mulhProgramAuto rd rs1 rs2)
  | .MULHSU rd rs1 rs2 => .ofPureProgram rd (mulhsuProgramAuto rd rs1 rs2)
  | .DIV rd rs1 rs2 q => .ofPureProgram rd (divProgramAuto rd rs1 rs2 q)
  | .DIVU rd rs1 rs2 q => .ofPureProgram rd (divuProgramAuto rd rs1 rs2 q)
  | .REM rd rs1 rs2 q => .ofPureProgram rd (remProgramAuto rd rs1 rs2 q)
  | .REMU rd rs1 rs2 q => .ofPureProgram rd (remuProgramAuto rd rs1 rs2 q)
  | .DIVW rd rs1 rs2 q => .ofPureProgram rd (divwProgramAuto rd rs1 rs2 q)
  | .DIVUW rd rs1 rs2 q => .ofPureProgram rd (divuwProgramAuto rd rs1 rs2 q)
  | .REMW rd rs1 rs2 q => .ofPureProgram rd (remwProgramAuto rd rs1 rs2 q)
  | .REMUW rd rs1 rs2 q => .ofPureProgram rd (remuwProgramAuto rd rs1 rs2 q)
  | .LRW rd rs1 _ _ => .ofProgram (lrwProgramAuto rd rs1)
  | .SCW rd rs1 rs2 _ _ => .ofProgram (scwProgramAuto rd rs1 rs2)
  | .AMOSWAPW rd rs1 rs2 _ _ => .ofProgram (amoswapwProgramAuto rd rs1 rs2)
  | .AMOADDW rd rs1 rs2 _ _ => .ofProgram (amoaddwProgramAuto rd rs1 rs2)
  | .AMOXORW rd rs1 rs2 _ _ => .ofProgram (amoxorwProgramAuto rd rs1 rs2)
  | .AMOANDW rd rs1 rs2 _ _ => .ofProgram (amoandwProgramAuto rd rs1 rs2)
  | .AMOORW rd rs1 rs2 _ _ => .ofProgram (amoorwProgramAuto rd rs1 rs2)
  | .AMOMINW rd rs1 rs2 _ _ => .ofProgram (amominwProgramAuto rd rs1 rs2)
  | .AMOMAXW rd rs1 rs2 _ _ => .ofProgram (amomaxwProgramAuto rd rs1 rs2)
  | .AMOMINUW rd rs1 rs2 _ _ => .ofProgram (amominuwProgramAuto rd rs1 rs2)
  | .AMOMAXUW rd rs1 rs2 _ _ => .ofProgram (amomaxuwProgramAuto rd rs1 rs2)
  | .LRD rd rs1 _ _ => .ofProgram (lrdProgramAuto rd rs1)
  | .SCD rd rs1 rs2 _ _ => .ofProgram (scdProgramAuto rd rs1 rs2)
  | .AMOSWAPD rd rs1 rs2 _ _ => .ofProgram (amoswapdProgramAuto rd rs1 rs2)
  | .AMOADDD rd rs1 rs2 _ _ => .ofProgram (amoadddProgramAuto rd rs1 rs2)
  | .AMOXORD rd rs1 rs2 _ _ => .ofProgram (amoxordProgramAuto rd rs1 rs2)
  | .AMOANDD rd rs1 rs2 _ _ => .ofProgram (amoanddProgramAuto rd rs1 rs2)
  | .AMOORD rd rs1 rs2 _ _ => .ofProgram (amoordProgramAuto rd rs1 rs2)
  | .AMOMIND rd rs1 rs2 _ _ => .ofProgram (amomindProgramAuto rd rs1 rs2)
  | .AMOMAXD rd rs1 rs2 _ _ => .ofProgram (amomaxdProgramAuto rd rs1 rs2)
  | .AMOMINUD rd rs1 rs2 _ _ => .ofProgram (amominudProgramAuto rd rs1 rs2)
  | .AMOMAXUD rd rs1 rs2 _ _ => .ofProgram (amomaxudProgramAuto rd rs1 rs2)
  | .CSRRW rd csr rs1 => .ofProgram (csrrwProgramAuto csr rd rs1)
  | .CSRRS rd csr rs1 => .ofProgram (csrrsProgramAuto csr rd rs1)
  | .CSRRC rd csr rs1 => .ofProgram (csrrcProgramAuto csr rd rs1)
  | .CSRRWI rd csr uimm => .ofProgram (csrrwiProgram csr uimm rd)
  | .CSRRSI rd csr uimm => .ofProgram (csrrsiProgram csr uimm rd)
  | .CSRRCI rd csr uimm => .ofProgram (csrrciProgram csr uimm rd)
  | .MRET => .ofProgram mretProgramAuto
  | .AdviceLB rd => .ofProgram (advicelbProgramAuto rd)
  | .AdviceLH rd => .ofProgram (advicelhProgramAuto rd)
  | .AdviceLW rd => .ofProgram (advicelwProgramAuto rd)
  | .AdviceLD rd => .ofProgram (adviceldProgramAuto rd)

end JoltISA

def SourceInstruction.expand : SourceInstruction → JoltISA.JoltExecution
  | .native instruction => JoltISA.JoltExecution.ofNative instruction.toInstr
  | .expanded instruction => instruction.expand
