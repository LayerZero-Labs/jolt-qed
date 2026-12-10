import JoltConstraints.theorems.ProgramLayout
import JoltConstraints.theorems.SailSoundness.Hypotheses

open LeanRV64D LeanRV64D.Functions

set_option autoImplicit false

def Trace.stateBefore (trace : Trace) : Nat → SailJoltState
  | 0 => trace.initialState
  | n + 1 => (trace.rows[n]?.map (·.postState)).getD trace.initialState

def ExpandedSource.instrs : ExpandedSource → List JoltISA.Instr
  | .native instruction => [instruction]
  | .sequence instructions => instructions

theorem rewriteNative_no_halt (instruction : JoltISA.Instr)
    (notHalt : instruction.haltKind?.isNone = true) :
    instruction.rewriteNative.haltKind?.isNone = true := by
  unfold JoltISA.Instr.rewriteNative
  split <;> (try split) <;> (try split) <;>
    first | rfl | exact notHalt

theorem SourceInstruction.expand_no_halts (source : SourceInstruction) (expanded : ExpandedSource)
    (expands : source.expand = some expanded) (notHalt : source.haltKind? = none) :
    expanded.instrs.all (fun instruction => instruction.haltKind?.isNone) = true := by
  cases source with
  | riscv instruction =>
    cases instruction <;>
      simp only [SourceInstruction.expand, Option.some.injEq, SourceInstruction.haltKind?, reduceCtorEq]
        at expands notHalt <;>
      subst expands <;>
      simp only [
        ExpandedSource.ofNative, ExpandedSource.ofProgram, ExpandedSource.ofPureProgram,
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
        JoltISA.ecallProgramAuto, JoltISA.lbProgramAuto, JoltISA.lbuProgramAuto,
        JoltISA.lhProgramAuto, JoltISA.lhuProgramAuto, JoltISA.lrdProgramAuto,
        JoltISA.lrwProgramAuto, JoltISA.lwProgramAuto, JoltISA.lwuProgramAuto,
        JoltISA.mretProgramAuto, JoltISA.mulhProgramAuto, JoltISA.mulhsuProgramAuto,
        JoltISA.remProgramAuto, JoltISA.remuProgramAuto, JoltISA.remuwProgramAuto,
        JoltISA.remwProgramAuto, JoltISA.sbProgramAuto, JoltISA.scdProgramAuto,
        JoltISA.scwProgramAuto, JoltISA.shProgramAuto, JoltISA.sllProgramAuto,
        JoltISA.slliProgramAuto, JoltISA.slliwProgramAuto, JoltISA.sllwProgramAuto,
        JoltISA.sraProgramAuto, JoltISA.sraiProgramAuto, JoltISA.sraiwProgramAuto,
        JoltISA.srawProgramAuto, JoltISA.srlProgramAuto, JoltISA.srliProgramAuto,
        JoltISA.srliwProgramAuto, JoltISA.srlwProgramAuto, JoltISA.swProgramAuto] <;>
      repeat' split
    all_goals first
      | rfl
      | (simp only [ExpandedSource.instrs, List.all_cons, List.all_nil, Bool.and_true]
         apply rewriteNative_no_halt
         rfl)
  | jolt instruction =>
    cases instruction <;>
      simp only [SourceInstruction.expand, Option.some.injEq, SourceInstruction.haltKind?, reduceCtorEq]
        at expands notHalt <;>
      subst expands <;>
      simp only [
        ExpandedSource.ofNative, ExpandedSource.ofProgram, JoltISA.advicelbProgramAuto,
        JoltISA.adviceldProgramAuto, JoltISA.advicelhProgramAuto, JoltISA.advicelwProgramAuto] <;>
      repeat' split
    all_goals first
      | rfl
      | (simp only [ExpandedSource.instrs, List.all_cons, List.all_nil, Bool.and_true]
         apply rewriteNative_no_halt
         rfl)

def RowsRun : List JoltISA.Instr → SailJoltState → SailJoltState → Prop
  | [], js, js' => js' = js
  | instruction :: rest, js, js' => ∃ (advice : instruction.RuntimeAdvice) (middle : SailJoltState),
      JoltISA.execInstr (instruction.withRuntimeAdvice advice) js = .ok RETIRE_SUCCESS middle ∧
      RowsRun rest middle js'

theorem RowsRun.cons_of_stored {instruction stored : JoltISA.Instr} {rest : List JoltISA.Instr}
    {js middle js' : SailJoltState} (same : stored = instruction) (advice : stored.RuntimeAdvice)
    (runs : JoltISA.execInstr (stored.withRuntimeAdvice advice) js = .ok RETIRE_SUCCESS middle)
    (restRuns : RowsRun rest middle js') :
    RowsRun (instruction :: rest) js js' := by
  subst same
  exact ⟨advice, middle, runs, restRuns⟩

theorem rows_block (instructions : List (List JoltInstructionRow))
    (valid : ∀ rows ∈ instructions, ∃ address is_compressed, ExpandedRows address is_compressed rows)
    (p : Nat) (inRange : p < instructions.flatten.length)
    (starts : instructions.flatten[p].starts_source = true) :
    ∃ (j : Nat) (inJ : j < instructions.length), ∀ (k : Nat) (inK : k < instructions[j].length),
      instructions.flatten[p + k]? = some instructions[j][k] := by
  induction instructions generalizing p with
  | nil => simp at inRange
  | cons rows rest ih =>
    obtain ⟨_, _, first⟩ := valid rows List.mem_cons_self
    simp only [List.flatten_cons, List.length_append] at inRange starts
    by_cases inside : p < rows.length
    · rw [List.getElem_append_left inside, first.starts p inside] at starts
      have atStart : p = 0 := by simpa using starts
      subst atStart
      refine ⟨0, by simp, fun k inK => ?_⟩
      simp only [List.getElem_cons_zero] at inK ⊢
      rw [List.flatten_cons, Nat.zero_add, List.getElem?_append_left inK,
        List.getElem?_eq_getElem inK]
    · rw [List.getElem_append_right (by omega)] at starts
      obtain ⟨j, inJ, block⟩ := ih (fun other member => valid other (List.mem_cons_of_mem _ member))
        (p - rows.length) (by omega) starts
      refine ⟨j + 1, by simp only [List.length_cons]; omega, fun k inK => ?_⟩
      simp only [List.getElem_cons_succ] at inK ⊢
      rw [List.flatten_cons, List.getElem?_append_right (by omega),
        show p + k - rows.length = p - rows.length + k by omega]
      exact block k inK

theorem expand_program_block (image : Rv64ProgramImage SourceInstruction)
    (bytecode : Array JoltInstructionRow) (expanded : expand_program image = some bytecode)
    (p : Nat) (inRange : p < bytecode.size) (starts : bytecode[p].starts_source = true) :
    ∃ source ∈ image.instructions.toList, ∃ rows : List JoltInstructionRow,
      expand_instruction source = some rows ∧
      ∀ (k : Nat) (inK : k < rows.length), bytecode[p + k]? = some rows[k] := by
  unfold expand_program at expanded
  cases mapped : image.instructions.toList.mapM expand_instruction with
  | none =>
    rw [mapped] at expanded
    cases expanded
  | some instructions =>
    rw [mapped, Option.map_some, Option.some.injEq] at expanded
    subst expanded
    obtain ⟨lengths, steps⟩ := option_mapM_results expand_instruction _ instructions mapped
    have valid : ∀ rows ∈ instructions, ∃ address is_compressed,
        ExpandedRows address is_compressed rows := by
      intro rows member
      obtain ⟨j, inJ, atJ⟩ := List.mem_iff_getElem.mp member
      exact ⟨_, _, atJ ▸ expand_instruction_expandedRows _ _ (steps j (by omega) inJ)⟩
    simp only [List.getElem_toArray, List.size_toArray] at inRange starts
    obtain ⟨j, inJ, block⟩ := rows_block instructions valid p inRange starts
    refine ⟨image.instructions.toList[j]'(by omega), List.getElem_mem _, instructions[j],
      steps j (by omega) inJ, fun k inK => ?_⟩
    simpa only [List.getElem?_toArray] using block k inK

theorem expand_instruction_instrs (source : SourceInstructionRow SourceInstruction)
    (rows : List JoltInstructionRow) (expanded : expand_instruction source = some rows) :
    ∃ result, source.instruction.expand = some result ∧ rows.map (·.instruction) = result.instrs := by
  unfold expand_instruction at expanded
  cases expands : source.instruction.expand with
  | none =>
    rw [expands] at expanded
    cases expanded
  | some result =>
    refine ⟨result, rfl, ?_⟩
    rw [expands] at expanded
    cases result with
    | native instruction =>
      simp only [Option.some.injEq] at expanded
      subst expanded
      rfl
    | sequence instructions =>
      simp only at expanded
      split at expanded
      · cases expanded
      · simp only [Option.some.injEq] at expanded
        subst expanded
        simp [stamp_sequence, ExpandedSource.instrs, Function.comp_def]

theorem SourceInstruction.first_row_halts (source : SourceInstructionRow SourceInstruction)
    (rows : List JoltInstructionRow) (expanded : expand_instruction source = some rows)
    (kind : JoltHaltKind) (halts : source.instruction.haltKind? = some kind)
    (inRange : 0 < rows.length) :
    rows[0].instruction.haltKind? = some kind := by
  unfold SourceInstruction.haltKind? at halts
  unfold expand_instruction at expanded
  split at halts
  · rename_i isHalt
    rw [isHalt] at expanded
    simp only [SourceInstruction.expand, ExpandedSource.ofNative, Option.some.injEq] at expanded halts
    subst expanded halts
    rfl
  · rename_i isHalt
    rw [isHalt] at expanded
    simp only [SourceInstruction.expand, ExpandedSource.ofProgram, JoltISA.ebreakProgramAuto,
      JoltISA.Program.instrs, Option.some.injEq] at expanded halts
    simp [MAX_FINAL_ROWS_PER_SOURCE] at expanded
    subst expanded halts
    rfl
  · cases halts

theorem HonestTrace.block_walk {x : JoltInstance SourceInstruction}
    {privateInputs : JoltPrivateInputs} (trace : HonestTrace x privateInputs)
    (rows : List JoltInstructionRow) (p : Nat)
    (layout : ∀ (k : Nat) (inK : k < rows.length), trace.bytecode[p + k]? = some rows[k])
    (countdown : ∀ (k : Nat) (inK : k < rows.length),
      (rows[k].virtual_sequence_remaining.getD 0).toNat = rows.length - 1 - k)
    (noHalt : ∀ row ∈ rows, row.instruction.haltKind? = none) (n : Nat) :
    ∀ (d k : Nat), k + d + 1 = rows.length → ∀ (current : TraceRow trace.bytecode),
      trace.rows[n + k]? = some current → current.rowIndex.val = p + k →
      RowsRun ((rows.drop k).map (·.instruction)) current.preState
          (trace.stateBefore (n + rows.length)) ∧
        ∃ next : TraceRow trace.bytecode, trace.rows[n + rows.length]? = some next ∧
          trace.bytecode[next.rowIndex].starts_source := by
  have common : ∀ (k : Nat) (inK : k < rows.length) (current : TraceRow trace.bytecode),
      trace.rows[n + k]? = some current → current.rowIndex.val = p + k →
      trace.bytecode[current.rowIndex] = rows[k] ∧
        ∃ next : TraceRow trace.bytecode, trace.rows[n + k + 1]? = some next := by
    intro k inK current atK index
    have stored : trace.bytecode[current.rowIndex] = rows[k] := by
      have atLayout := layout k inK
      rw [← index, getElem?_pos trace.bytecode current.rowIndex.val current.rowIndex.isLt] at atLayout
      rw [Fin.getElem_fin]
      exact Option.some.inj atLayout
    refine ⟨stored, ?_⟩
    have inBounds : n + k < trace.rows.size := by
      by_contra outside
      rw [getElem?_neg trace.rows (n + k) outside] at atK
      cases atK
    by_cases more : n + k + 1 < trace.rows.size
    · exact ⟨_, getElem?_pos trace.rows (n + k + 1) more⟩
    · have last : trace.rows.back? = some current := by
        rw [Array.back?_eq_getElem?, show trace.rows.size - 1 = n + k by omega]
        exact atK
      have halts := trace.stops current last
      unfold TraceRow.Halts at halts
      rw [stored, noHalt rows[k] (List.getElem_mem inK)] at halts
      cases halts
  intro d
  induction d with
  | zero =>
    intro k sum current atK index
    have inK : k < rows.length := by omega
    obtain ⟨stored, next, atNext⟩ := common k inK current atK index
    have executes := trace.executes current (Array.mem_of_getElem? atK)
    have link := trace.linked (n + k) current next atK atNext
    have ends : trace.bytecode[current.rowIndex].virtual_sequence_remaining.getD 0 = 0 := by
      rw [stored]
      apply BitVec.eq_of_toNat_eq
      rw [countdown k inK]
      change rows.length - 1 - k = 0
      omega
    have position : n + rows.length = n + k + 1 := by omega
    have before : trace.stateBefore (n + k + 1) = current.postState := by
      simp only [Trace.stateBefore, atK, Option.map_some, Option.getD_some]
    split at link
    · rename_i continuing
      exact absurd ends continuing
    · obtain ⟨_, _, _, startsNext, _⟩ := link
      refine ⟨?_, next, position ▸ atNext, startsNext⟩
      rw [List.drop_eq_getElem_cons inK, List.map_cons,
        List.drop_eq_nil_of_le (by omega : rows.length ≤ k + 1), List.map_nil, position, before]
      exact RowsRun.cons_of_stored (congrArg (·.instruction) stored) current.runtimeAdvice
        executes rfl
  | succ d ih =>
    intro k sum current atK index
    have inK : k < rows.length := by omega
    obtain ⟨stored, next, atNext⟩ := common k inK current atK index
    have executes := trace.executes current (Array.mem_of_getElem? atK)
    have link := trace.linked (n + k) current next atK atNext
    have continues : trace.bytecode[current.rowIndex].virtual_sequence_remaining.getD 0 ≠ 0 := by
      rw [stored]
      intro zero
      have counted := countdown k inK
      rw [zero] at counted
      change 0 = rows.length - 1 - k at counted
      omega
    split at link
    · obtain ⟨nextIndex, nextPre⟩ := link
      obtain ⟨rest, after⟩ := ih (k + 1) (by omega) next (by rw [← Nat.add_assoc]; exact atNext)
        (by rw [nextIndex, index]; omega)
      refine ⟨?_, after⟩
      rw [nextPre] at rest
      rw [List.drop_eq_getElem_cons inK, List.map_cons]
      exact RowsRun.cons_of_stored (congrArg (·.instruction) stored) current.runtimeAdvice
        executes rest
    · contradiction

theorem HonestTrace.source_block {x : JoltInstance SourceInstruction}
    {privateInputs : JoltPrivateInputs} (trace : HonestTrace x privateInputs)
    (hprogram : x.RiscvAndSuccessOnly)
    (n : Nat) (row : TraceRow trace.bytecode) (atN : trace.rows[n]? = some row)
    (startsSource : trace.bytecode[row.rowIndex].starts_source) (notHalt : ¬ row.Halts) :
    ∃ (source : SourceInstructionRow SourceInstruction) (i : RiscvInstruction)
      (expanded : ExpandedSource) (m : Nat) (next : TraceRow trace.bytecode),
      source ∈ x.program.instructions.toList ∧ source.instruction = .riscv i ∧
      source.instruction.haltKind? = none ∧
      source.address = trace.bytecode[row.rowIndex].address ∧
      source.is_compressed = source_is_compressed trace.bytecode row.rowIndex ∧
      source.instruction.expand = some expanded ∧
      RowsRun expanded.instrs row.preState (trace.stateBefore m) ∧
      n < m ∧ trace.rows[m]? = some next ∧ trace.bytecode[next.rowIndex].starts_source := by
  obtain ⟨source, member, rows, expanded, block⟩ := expand_program_block x.program trace.bytecode
    trace.expands row.rowIndex.val row.rowIndex.isLt (by simpa [Fin.getElem_fin] using startsSource)
  have shape := expand_instruction_expandedRows source rows expanded
  have nonempty : 0 < rows.length := List.length_pos_iff.mpr shape.nonempty
  have first : trace.bytecode[row.rowIndex] = rows[0] := by
    have atFirst := block 0 nonempty
    rw [Nat.add_zero, getElem?_pos trace.bytecode row.rowIndex.val row.rowIndex.isLt] at atFirst
    rw [Fin.getElem_fin]
    exact Option.some.inj atFirst
  have sourceNoHalt : source.instruction.haltKind? = none := by
    cases sourceKind : source.instruction.haltKind? with
    | none => rfl
    | some kind =>
      exfalso
      apply notHalt
      unfold TraceRow.Halts
      rw [first, SourceInstruction.first_row_halts source rows expanded kind sourceKind nonempty]
      rfl
  obtain ⟨result, expands, sameInstrs⟩ := expand_instruction_instrs source rows expanded
  have rowsNoHalt : ∀ stored ∈ rows, stored.instruction.haltKind? = none := by
    intro stored member
    have inInstrs : stored.instruction ∈ result.instrs :=
      sameInstrs ▸ List.mem_map_of_mem member
    have noHalts := List.all_eq_true.mp
      (SourceInstruction.expand_no_halts _ _ expands sourceNoHalt) _ inInstrs
    simpa using noHalts
  obtain ⟨i, isRiscv⟩ : ∃ i, source.instruction = .riscv i := by
    rcases hprogram source (by simpa using member) with riscv | success
    · exact riscv
    · rw [success] at sourceNoHalt
      cases sourceNoHalt
  obtain ⟨runs, next, atNext, startsNext⟩ := trace.block_walk rows row.rowIndex.val block
    shape.countdown rowsNoHalt n (rows.length - 1) 0 (by omega) row (by simpa using atN) (by simp)
  refine ⟨source, i, result, n + rows.length, next, member, isRiscv, sourceNoHalt, ?_, ?_, expands,
    ?_, by omega, atNext, startsNext⟩
  · rw [first]
    exact (shape.same_address rows[0] (List.getElem_mem nonempty)).symm
  · unfold source_is_compressed
    simp only
    rw [first, shape.countdown 0 nonempty, Nat.sub_zero,
      block (rows.length - 1) (by omega), Option.map_some, Option.getD_some,
      shape.compressed _ (by omega)]
    simp
  · simpa only [List.drop_zero, sameInstrs] using runs

