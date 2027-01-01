import JoltConstraints.theorems.SailSoundness.SourceBlock
import JoltConstraints.theorems.Soundness.Layer5.RuntimeAdvice
import JoltBytecode.InstructionEquivalence.ProofSupport.AmoFlags

open Sail Sail.ConcurrencyInterfaceV1 LeanRV64D LeanRV64D.Functions JoltISA

set_option autoImplicit false

namespace SailBridge

def isRetire : ExecutionResult → Bool
  | .Retire_Success () => true
  | _ => false

def noAdvice : Program → Bool
  | .done r => isRetire r
  | .instr i rest => i.adviceValue?.isNone && noAdvice rest

def oneAdvice : Program → Bool
  | .done r => isRetire r
  | .instr i rest => if i.adviceValue?.isNone then oneAdvice rest else noAdvice rest

def setAdvice (a : BitVec 64) : Instr → Instr
  | .VirtualAdvice dst _ imm => .VirtualAdvice dst a imm
  | i => i

def setProgramAdvice (a : BitVec 64) : Program → Program
  | .done r => .done r
  | .instr i rest => .instr (setAdvice a i) (setProgramAdvice a rest)

theorem setAdvice_of_none {i : Instr} (isNone : i.adviceValue?.isNone = true) (a : BitVec 64) :
    setAdvice a i = i := by
  cases i <;> first | rfl | cases isNone

theorem setProgramAdvice_of_noAdvice (a : BitVec 64) :
    ∀ {p : Program}, noAdvice p = true → setProgramAdvice a p = p
  | .done _, _ => rfl
  | .instr i rest, plain => by
    simp only [noAdvice, Bool.and_eq_true] at plain
    simp only [setProgramAdvice, setAdvice_of_none plain.1, setProgramAdvice_of_noAdvice a plain.2]

theorem withRuntimeAdvice_setAdvice (i : Instr) (advice : i.RuntimeAdvice) :
    ∃ a, i.withRuntimeAdvice advice = setAdvice a i := by
  cases i
  case VirtualAdvice => exact ⟨advice, rfl⟩
  all_goals exact ⟨0, rfl⟩

theorem execProgram_cons {i : Instr} {rest : Program} {Q M : SailJoltState}
    (ran : execInstr i Q = .ok RETIRE_SUCCESS M) :
    execProgram (.instr i rest) Q = execProgram rest M := by
  simp only [execProgram, bind, EStateM.bind, ran]
  rfl

theorem done_run {r : ExecutionResult} {Q Q' : SailJoltState} (retires : isRetire r = true)
    (runs : RowsRun [] Q Q') : execProgram (.done r) Q = .ok RETIRE_SUCCESS Q' := by
  have same : Q' = Q := runs
  subst same
  cases r <;> first | rfl | cases retires

theorem execProgram_of_rows :
    ∀ (p : Program) {Q Q' : SailJoltState}, noAdvice p = true → RowsRun p.instrs Q Q' →
      execProgram p Q = .ok RETIRE_SUCCESS Q'
  | .done _, _, _, plain, runs => done_run plain runs
  | .instr i rest, Q, Q', plain, runs => by
    obtain ⟨advice, middle, ran, restRuns⟩ := runs
    simp only [noAdvice, Bool.and_eq_true] at plain
    rw [JoltConstraints.Soundness.withRuntimeAdvice_eq_of_noAdvice i advice
      (Option.isNone_iff_eq_none.mp plain.1)] at ran
    rw [execProgram_cons ran]
    exact execProgram_of_rows rest plain.2 restRuns

theorem execProgram_of_advice_rows :
    ∀ (p : Program) {Q Q' : SailJoltState}, oneAdvice p = true → RowsRun p.instrs Q Q' →
      ∃ a, execProgram (setProgramAdvice a p) Q = .ok RETIRE_SUCCESS Q'
  | .done _, _, _, one, runs => ⟨0, done_run one runs⟩
  | .instr i rest, Q, Q', one, runs => by
    obtain ⟨advice, middle, ran, restRuns⟩ := runs
    obtain ⟨a, same⟩ := withRuntimeAdvice_setAdvice i advice
    rw [same] at ran
    simp only [oneAdvice] at one
    split at one
    · rename_i isNone
      rw [setAdvice_of_none isNone] at ran
      obtain ⟨b, restRun⟩ := execProgram_of_advice_rows rest one restRuns
      refine ⟨b, ?_⟩
      simp only [setProgramAdvice, setAdvice_of_none isNone]
      rw [execProgram_cons ran]
      exact restRun
    · refine ⟨a, ?_⟩
      simp only [setProgramAdvice, setProgramAdvice_of_noAdvice a one]
      rw [execProgram_cons ran]
      exact execProgram_of_rows rest one restRuns

theorem rewriteNative_isNone (X : Instr) (plain : X.adviceValue?.isNone = true) :
    X.rewriteNative.adviceValue?.isNone = true := by
  unfold JoltISA.Instr.rewriteNative
  split <;> (try split) <;> (try split) <;> first | rfl | exact plain

theorem native_run {X Y : Instr} {Q Q' : SailJoltState}
    (runs : RowsRun (JoltISA.JoltExecution.ofNative X).instrs Q Q') (same : X.rewriteNative = Y)
    (plain : X.adviceValue?.isNone = true) : execInstr Y Q = .ok RETIRE_SUCCESS Q' := by
  subst same
  obtain ⟨advice, middle, ran, rest⟩ := runs
  have done : Q' = middle := rest
  subst done
  rwa [JoltConstraints.Soundness.withRuntimeAdvice_eq_of_noAdvice _ advice
    (Option.isNone_iff_eq_none.mp (rewriteNative_isNone X plain))] at ran

theorem pure_rows {rd : regidx} {p : Program} {Q Q' : SailJoltState}
    (runs : RowsRun (JoltISA.JoltExecution.ofPureProgram rd p).instrs Q Q')
    (zero : isX0 rd = true → p.instrs = [Instr.canonicalNoOp]) : RowsRun p.instrs Q Q' := by
  unfold JoltISA.JoltExecution.ofPureProgram at runs
  split at runs
  · rename_i isZero
    rw [zero isZero]
    exact runs
  · exact runs

theorem program_run {p : Program} {Q Q' : SailJoltState}
    (runs : RowsRun (JoltISA.JoltExecution.ofProgram p).instrs Q Q') (plain : noAdvice p = true) :
    execProgram p Q = .ok RETIRE_SUCCESS Q' :=
  execProgram_of_rows p plain runs

theorem pure_run {rd : regidx} {p : Program} {Q Q' : SailJoltState}
    (runs : RowsRun (JoltISA.JoltExecution.ofPureProgram rd p).instrs Q Q')
    (zero : isX0 rd = true → p.instrs = [Instr.canonicalNoOp]) (plain : noAdvice p = true) :
    execProgram p Q = .ok RETIRE_SUCCESS Q' :=
  execProgram_of_rows p plain (pure_rows runs zero)

theorem result_of_run {X : JoltMonad ExecutionResult} {Q Q' : SailJoltState}
    {R : EStateM.Result (Error exception) SailState ExecutionResult}
    (stmt : System.systemProjectResult (X.run Q) = R) (run : X Q = .ok RETIRE_SUCCESS Q') :
    R = .ok RETIRE_SUCCESS (System.systemProject Q') := by
  rw [← stmt]
  show System.systemProjectResult (X Q) = _
  rw [run]
  rfl

structure AdviceShape (rd : regidx) (prog : BitVec 64 → Program) (q : BitVec 64) : Prop where
  zero : isX0 rd = true → (prog q).instrs = [Instr.canonicalNoOp]
  one : oneAdvice (prog q) = true
  set : ∀ a, setProgramAdvice a (prog q) = prog a
  same : isX0 rd = true → ∀ a b, prog a = prog b

theorem advice_result {prog : BitVec 64 → Program} {rd : regidx} {q honest : BitVec 64}
    {Q Q' : SailJoltState} {R : EStateM.Result (Error exception) SailState ExecutionResult}
    (runs : RowsRun (JoltISA.JoltExecution.ofPureProgram rd (prog q)).instrs Q Q')
    (shape : AdviceShape rd prog q)
    (complete : System.systemProjectResult ((execProgram (prog honest)).run Q) = R)
    (nonzero : ∀ a, rd ≠ regidx.Regidx 0 → execProgram (prog a) Q = .ok RETIRE_SUCCESS Q' →
      R = .ok RETIRE_SUCCESS (System.systemProject Q')) :
    R = .ok RETIRE_SUCCESS (System.systemProject Q') := by
  obtain ⟨a, run⟩ := execProgram_of_advice_rows (prog q) shape.one (pure_rows runs shape.zero)
  rw [shape.set a] at run
  by_cases zero : isX0 rd = true
  · rw [shape.same zero a honest] at run
    exact result_of_run complete run
  · refine nonzero a (fun isZero => zero ?_) run
    rw [isZero]
    exact JoltISA.isX0_regidx_zero

theorem div_style {prog : BitVec 64 → Program} {rd : regidx} {q honest : BitVec 64}
    {Q Q' : SailJoltState} {R : EStateM.Result (Error exception) SailState ExecutionResult}
    (runs : RowsRun (JoltISA.JoltExecution.ofPureProgram rd (prog q)).instrs Q Q')
    (shape : AdviceShape rd prog q)
    (stmt : ∀ b, (b = honest → System.systemProjectResult ((execProgram (prog b)).run Q) = R) ∧
      (rd ≠ regidx.Regidx 0 → ∀ Q', (execProgram (prog b)).run Q = .ok RETIRE_SUCCESS Q' →
        b = honest)) :
    R = .ok RETIRE_SUCCESS (System.systemProject Q') :=
  advice_result runs shape ((stmt honest).1 rfl) fun a nonzero run => by
    obtain rfl := (stmt a).2 nonzero Q' run
    exact result_of_run ((stmt a).1 rfl) run

theorem rem_style {prog : BitVec 64 → Program} {rd : regidx} {q honest v : BitVec 64}
    {Q Q' : SailJoltState} {R : EStateM.Result (Error exception) SailState ExecutionResult}
    (runs : RowsRun (JoltISA.JoltExecution.ofPureProgram rd (prog q)).instrs Q Q')
    (shape : AdviceShape rd prog q)
    (stmt : ∀ b, (b = honest → System.systemProjectResult ((execProgram (prog b)).run Q) = R) ∧
      (rd ≠ regidx.Regidx 0 → ∀ Q', (execProgram (prog b)).run Q = .ok RETIRE_SUCCESS Q' →
        Q'.sail = stateAfterWrite Q.sail rd v))
    (preserves : ∀ b Q', (execProgram (prog b)).run Q = .ok RETIRE_SUCCESS Q' →
      Projection.ProjectedVRegsPreserved Q Q')
    (reduces : R = .ok RETIRE_SUCCESS (stateAfterWrite Q.sail rd v))
    (linked : System.systemProject Q = Q.sail) :
    R = .ok RETIRE_SUCCESS (System.systemProject Q') :=
  advice_result runs shape ((stmt honest).1 rfl) fun a nonzero run => by
    rw [reduces, Projection.systemProject_stateAfterWrite_of_projected_vregs_preserved Q Q' rd v
      ((stmt a).2 nonzero Q' run) (preserves a Q' run), linked]

theorem fence_execute {ast : instruction} {Q Q' : SailJoltState}
    (hm : RiscvInstruction.SailMatches .FENCE ast) (run : execInstr .FENCE Q = .ok RETIRE_SUCCESS Q')
    (stmt : ∀ fm pred succ rs1 rd, System.systemProjectResult ((execInstr .FENCE).run Q) =
      (execute_FENCE fm pred succ rs1 rd).run Q.sail)
    (linked : System.systemProject Q = Q.sail) :
    execute ast (System.systemProject Q) = .ok RETIRE_SUCCESS (System.systemProject Q') := by
  rw [linked]
  rcases hm with ⟨fm, pred, succ, rs1, rd, rfl⟩ | rfl
  · exact result_of_run (stmt fm pred succ rs1 rd) run
  · cases run
    rw [linked]
    rfl

theorem execute_AMO_eq (op : amoop) (aq rl : Bool) (rs2 rs1 : regidx) (width : Int) (rd : regidx) :
    execute (.AMO (op, aq, rl, rs2, rs1, width, rd)) =
      execute (.AMO (op, false, false, rs2, rs1, width, rd)) :=
  Step.execute_AMO_flags op aq rl rs2 rs1 _ rd

macro "unfold_programs" : tactic => `(tactic| simp only [
  JoltISA.csrReadInto, JoltISA.csrImmediateBitUpdateProgram, JoltISA.amoadddProgramAuto,
  JoltISA.amoaddwProgramAuto, JoltISA.amoanddProgramAuto, JoltISA.amoandwProgramAuto,
  JoltISA.amomaxdProgramAuto, JoltISA.amomaxudProgramAuto, JoltISA.amomaxuwProgramAuto,
  JoltISA.amomaxwProgramAuto, JoltISA.amomindProgramAuto, JoltISA.amominudProgramAuto,
  JoltISA.amominuwProgramAuto, JoltISA.amominwProgramAuto, JoltISA.amoordProgramAuto,
  JoltISA.amoorwProgramAuto, JoltISA.amoswapdProgramAuto, JoltISA.amoswapwProgramAuto,
  JoltISA.amoxordProgramAuto, JoltISA.amoxorwProgramAuto, JoltISA.csrrcProgramAuto,
  JoltISA.csrrciProgram, JoltISA.csrrsProgramAuto, JoltISA.csrrsiProgram,
  JoltISA.csrrwProgramAuto, JoltISA.csrrwiProgram, JoltISA.divProgramAuto,
  JoltISA.divuProgramAuto, JoltISA.divuwProgramAuto, JoltISA.divwProgramAuto,
  JoltISA.lbProgramAuto, JoltISA.lbuProgramAuto,
  JoltISA.lhProgramAuto, JoltISA.lhuProgramAuto, JoltISA.lrdProgramAuto,
  JoltISA.lrwProgramAuto, JoltISA.lwProgramAuto, JoltISA.lwuProgramAuto,
  JoltISA.mretProgramAuto, JoltISA.mulhProgramAuto, JoltISA.mulhsuProgramAuto,
  JoltISA.remProgramAuto, JoltISA.remuProgramAuto, JoltISA.remuwProgramAuto,
  JoltISA.remwProgramAuto, JoltISA.sbProgramAuto, JoltISA.scdProgramAuto,
  JoltISA.scwProgramAuto, JoltISA.shProgramAuto, JoltISA.sllProgramAuto,
  JoltISA.slliProgramAuto, JoltISA.slliwProgramAuto, JoltISA.sllwProgramAuto,
  JoltISA.sraProgramAuto, JoltISA.sraiProgramAuto, JoltISA.sraiwProgramAuto,
  JoltISA.srawProgramAuto, JoltISA.srlProgramAuto, JoltISA.srliProgramAuto,
  JoltISA.srliwProgramAuto, JoltISA.srlwProgramAuto, JoltISA.swProgramAuto])

macro "plain_program" : tactic => `(tactic| ((try unfold_programs) <;> (repeat' split) <;> rfl))

macro "zero_program" : tactic =>
  `(tactic| (intro; unfold_programs; split <;> first | rfl | contradiction))

macro "advice_shape" : tactic => `(tactic| (
  refine ⟨fun _ => ?_, ?_, fun _ => ?_, fun _ _ _ => ?_⟩ <;> unfold_programs <;>
    split <;> first | rfl | contradiction))

theorem rows_execute (i : RiscvInstruction) (ast : instruction) (hm : i.SailMatches ast)
    (notEcall : i ≠ .ECALL) (notEbreak : i ≠ .EBREAK)
    (expanded : JoltISA.JoltExecution) (expands : (SourceInstruction.riscv i).expand = expanded)
    (Q Q' : SailJoltState) (linked : System.systemProject Q = Q.sail)
    (h : i.equivAssumptions Q) (runs : RowsRun expanded.instrs Q Q') :
    execute ast (System.systemProject Q) = .ok RETIRE_SUCCESS (System.systemProject Q') := by
  cases i <;> simp only [SourceInstruction.expand, SourceInstruction.riscv,
    JoltISA.Native.toInstr, JoltISA.Expanded.expand] at expands <;> subst expands
  all_goals try (simp only [RiscvInstruction.SailMatches] at hm; subst hm)
  case ECALL => exact absurd rfl notEcall
  case EBREAK => exact absurd rfl notEbreak
  case FENCE =>
    exact fence_execute hm (native_run runs rfl rfl)
      (RiscvInstruction.equivalenceStatement_holds .FENCE notEbreak Q h) linked
  case DIV rd rs1 rs2 q =>
    rw [linked]
    exact div_style (prog := JoltISA.divProgramAuto rd rs1 rs2) runs (by advice_shape)
      (fun b => RiscvInstruction.equivalenceStatement_holds (.DIV rd rs1 rs2 b) nofun Q h)
  case DIVU rd rs1 rs2 q =>
    rw [linked]
    exact div_style (prog := JoltISA.divuProgramAuto rd rs1 rs2) runs (by advice_shape)
      (fun b => RiscvInstruction.equivalenceStatement_holds (.DIVU rd rs1 rs2 b) nofun Q h)
  case DIVW rd rs1 rs2 q =>
    rw [linked]
    exact div_style (prog := JoltISA.divwProgramAuto rd rs1 rs2) runs (by advice_shape)
      (fun b => RiscvInstruction.equivalenceStatement_holds (.DIVW rd rs1 rs2 b) nofun Q h)
  case REM rd rs1 rs2 q =>
    rw [linked]
    exact rem_style (prog := JoltISA.remProgramAuto rd rs1 rs2) runs (by advice_shape)
      (fun b => RiscvInstruction.equivalenceStatement_holds (.REM rd rs1 rs2 b) nofun Q h)
      (fun b _ run => remProgram_preserves_projected_vregs rs2 rs1 rd b run)
      (JoltISA.execute_REM_reduces rs2 rs1 rd Q _ _ h.rs1_read h.rs2_read) linked
  case REMU rd rs1 rs2 q =>
    rw [linked]
    exact rem_style (prog := JoltISA.remuProgramAuto rd rs1 rs2) runs (by advice_shape)
      (fun b => RiscvInstruction.equivalenceStatement_holds (.REMU rd rs1 rs2 b) nofun Q h)
      (fun b _ run => remuProgram_preserves_projected_vregs rs2 rs1 rd b run)
      (JoltISA.execute_REMU_reduces rs2 rs1 rd Q _ _ h.rs1_read h.rs2_read) linked
  case DIVUW rd rs1 rs2 q =>
    rw [linked]
    exact rem_style (prog := JoltISA.divuwProgramAuto rd rs1 rs2) runs (by advice_shape)
      (fun b => RiscvInstruction.equivalenceStatement_holds (.DIVUW rd rs1 rs2 b) nofun Q h)
      (fun b _ run => divuwProgram_preserves_projected_vregs rs2 rs1 rd b run)
      (JoltISA.execute_DIVUW_reduces rs2 rs1 rd Q _ _ h.rs1_read h.rs2_read) linked
  case REMW rd rs1 rs2 q =>
    rw [linked]
    exact rem_style (prog := JoltISA.remwProgramAuto rd rs1 rs2) runs (by advice_shape)
      (fun b => RiscvInstruction.equivalenceStatement_holds (.REMW rd rs1 rs2 b) nofun Q h)
      (fun b _ run => remwProgram_preserves_projected_vregs rs2 rs1 rd b run)
      (JoltISA.execute_REMW_signed_reduces rs2 rs1 rd Q _ _ h.rs1_read h.rs2_read) linked
  case REMUW rd rs1 rs2 q =>
    rw [linked]
    exact rem_style (prog := JoltISA.remuwProgramAuto rd rs1 rs2) runs (by advice_shape)
      (fun b => RiscvInstruction.equivalenceStatement_holds (.REMUW rd rs1 rs2 b) nofun Q h)
      (fun b _ run => remuwProgram_preserves_projected_vregs rs2 rs1 rd b run)
      (JoltISA.execute_REMUW_reduces rs2 rs1 rd Q _ _ h.rs1_read h.rs2_read) linked
  all_goals try rw [execute_AMO_eq]
  all_goals
    have stmt : System.systemProjectResult _ = _ :=
      (RiscvInstruction.equivalenceStatement_holds _ notEbreak Q h :)
    try rw [← linked] at stmt
    first
      | exact result_of_run stmt (native_run runs (by rfl) (by rfl))
      | exact result_of_run stmt (program_run runs (by plain_program))
      | exact result_of_run stmt (pure_run runs (by zero_program) (by plain_program))

end SailBridge
