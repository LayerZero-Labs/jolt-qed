import JoltConstraints.theorems.SailSoundness.Hypotheses
import JoltConstraints.theorems.SailSoundness.SourceBlock
import JoltConstraints.theorems.advice_inputs
import JoltConstraints.theorems.Completeness.Helpers.IOSetupFrame
import JoltConstraints.theorems.execution_facts
import JoltConstraints.theorems.execution_conditions
import JoltConstraints.theorems.ProgramLayout

open LeanRV64D LeanRV64D.Functions

set_option autoImplicit false

theorem JoltInstance.initial_state_empty_tape (x : JoltInstance SourceInstruction)
    (privateInputs : JoltPrivateInputs) (initial : SailJoltState)
    (built : x.initial_state privateInputs = some initial) :
    ∃ start : SailJoltState,
      x.initial_state { untrusted_advice := privateInputs.untrusted_advice, advice_tape := #[] } =
        some start ∧
      start.sail = initial.sail ∧
      start.jolt_device = initial.jolt_device := by
  have tape := x.initial_state_with_advice_tape privateInputs #[]
  rw [built] at tape
  exact ⟨_, tape, rfl, rfl⟩

theorem HonestTrace.last_jolt_device {x : JoltInstance SourceInstruction}
    {privateInputs : JoltPrivateInputs} (trace : HonestTrace x privateInputs)
    (last : TraceRow trace.bytecode) (isLast : trace.rows.back? = some last) :
    last.postState.jolt_device = trace.initialState.jolt_device := by
  have final := (JoltConstraints.HonestTrace.device_relation trace (· = ·) (fun _ => rfl)
    (fun _ _ _ ab bc => ab.trans bc)).2
  rw [TraceWitness.finalTraceState, dite_eq_left trace.nonempty] at final
  rw [Array.back?_eq_getElem?, getElem?_pos _ _ (by have := trace.nonempty; omega)] at isLast
  rw [← Option.some.inj isLast]
  exact final.symm

def SailTracksJolt (js : SailJoltState) (s : SailState) : Prop :=
  s.mem = js.sail.mem ∧
  s.regs.get? Register.PC = js.sail.regs.get? Register.nextPC ∧
  ∀ r, r ≠ Register.PC → r ≠ Register.minstret → r ≠ Register.minstret_increment →
    s.regs.get? r = (System.systemProject js).regs.get? r

theorem systemProject_regs_of_synced (js : SailJoltState)
    (mtvec : js.sail.regs.get? Register.mtvec = some (js.vregs JoltISA.trapHandlerVReg))
    (mscratch : js.sail.regs.get? Register.mscratch = some (js.vregs JoltISA.mscratchVReg))
    (mepc : js.sail.regs.get? Register.mepc = some (js.vregs JoltISA.mepcVReg))
    (mcause : js.sail.regs.get? Register.mcause = some (js.vregs JoltISA.mcauseVReg))
    (mtval : js.sail.regs.get? Register.mtval = some (js.vregs JoltISA.mtvalVReg))
    (mstatus : js.sail.regs.get? Register.mstatus = some (js.vregs JoltISA.mstatusVReg ||| 0x1800#64))
    (valid : js.sail.regs.get? Register.reservation_valid =
      some (js.vregs JoltISA.reservationWReg != 0#64))
    (addr : js.sail.regs.get? Register.reservation_addr = some (js.vregs JoltISA.reservationWReg))
    (width : js.sail.regs.get? Register.reservation_width =
      some (System.reservationWidth (js.vregs JoltISA.reservationWReg) (js.vregs JoltISA.reservationDReg))) :
    (System.systemProject js).regs = js.sail.regs := by
  simp only [System.systemProject]
  rw [System.extDHashMap_insert_eq_self_of_get? _ _ _ mtvec,
    System.extDHashMap_insert_eq_self_of_get? _ _ _ mscratch,
    System.extDHashMap_insert_eq_self_of_get? _ _ _ mepc,
    System.extDHashMap_insert_eq_self_of_get? _ _ _ mcause,
    System.extDHashMap_insert_eq_self_of_get? _ _ _ mtval,
    System.extDHashMap_insert_eq_self_of_get? _ _ _ mstatus,
    System.extDHashMap_insert_eq_self_of_get? _ _ _ valid,
    System.extDHashMap_insert_eq_self_of_get? _ _ _ addr,
    System.extDHashMap_insert_eq_self_of_get? _ _ _ width]

theorem init_state_reset_register (entryAddress : BitVec 64) (ram : Array (BitVec 8))
    (device : JoltDevice) (adviceTape : JoltAdviceTape) (hostIO : JoltHostIOConfig)
    (register : Register)
    (notJolt : register ∉ [Register.PC, Register.nextPC, Register.misa, Register.cur_privilege,
      Register.hart_state, Register.pma_regions]) :
    (init_state entryAddress ram device adviceTape hostIO).sail.regs.get? register =
      (SailInit.sailInitRegs ((Finset.univ.toList : List Register).foldl
        (fun regs r => regs.insert r (initialRegisterValue entryAddress ram.size device.memory_layout r))
          {})).get? register := by
  rw [init_state_regs, fold_insert_get, ite_eq_right notJolt]

macro "sail_init_get" : tactic => `(tactic| simp only [SailInit.sailInitRegs, SailInit.resetSysRegs,
  SailInit.modelInitRegs, Std.ExtDHashMap.get?_insert_self, ne_eq, reduceCtorEq, not_false_eq_true,
  SailInit.get?_insert_of_ne])

theorem HonestTrace.tracks_initial {x : JoltInstance SourceInstruction}
    {privateInputs : JoltPrivateInputs} (trace : HonestTrace x privateInputs) :
    SailTracksJolt trace.initialState trace.initialState.sail := by
  obtain ⟨layout, _, _, _, _, built⟩ := initial_state_build x privateInputs _ trace.initialized
  obtain ⟨_, _, shape⟩ := JoltConstraints.initialState_shape _ _ _ _ _ _ built
  rw [shape]
  refine ⟨rfl, ?_, ?_⟩
  · dsimp only
    rw [init_state_register _ _ _ _ _ Register.PC (Or.inl (by decide)),
      init_state_register _ _ _ _ _ Register.nextPC (Or.inl (by decide))]
    rfl
  · intro r _ _ _
    rw [systemProject_regs_of_synced]
    · rw [init_state_register _ _ _ _ _ _ (Or.inr (by decide))]
      rfl
    · rw [init_state_register _ _ _ _ _ _ (Or.inr (by decide))]
      rfl
    · rw [init_state_register _ _ _ _ _ _ (Or.inr (by decide))]
      rfl
    · rw [init_state_reset_register _ _ _ _ _ _ (by decide)]
      sail_init_get
      rfl
    · rw [init_state_register _ _ _ _ _ _ (Or.inr (by decide))]
      rfl
    · rw [init_state_reset_register _ _ _ _ _ _ (by decide)]
      sail_init_get
      change some 6144#64 = some (0#64 ||| 6144#64)
      simp
    · rw [init_state_reset_register _ _ _ _ _ _ (by decide)]
      sail_init_get
      rfl
    · rw [init_state_reset_register _ _ _ _ _ _ (by decide)]
      sail_init_get
      rfl
    · rw [init_state_reset_register _ _ _ _ _ _ (by decide)]
      sail_init_get
      rfl

theorem HonestTrace.boundary {x : JoltInstance SourceInstruction}
    {privateInputs : JoltPrivateInputs} (trace : HonestTrace x privateInputs)
    (n : Nat) (row : TraceRow trace.bytecode) (atN : trace.rows[n]? = some row)
    (startsSource : trace.bytecode[row.rowIndex].starts_source) :
    (trace.stateBefore n).sail.regs.get? Register.nextPC = some trace.bytecode[row.rowIndex].address ∧
    row.preState = advance_pc trace.bytecode[row.rowIndex].address
      (source_is_compressed trace.bytecode row.rowIndex) (trace.stateBefore n) := by
  cases n with
  | zero =>
    obtain ⟨entry, _, preState⟩ := trace.starts row atN
    rw [entry]
    refine ⟨?_, preState⟩
    obtain ⟨layout, _, _, _, _, built⟩ := initial_state_build x privateInputs _ trace.initialized
    obtain ⟨_, _, shape⟩ := JoltConstraints.initialState_shape _ _ _ _ _ _ built
    show trace.initialState.sail.regs.get? Register.nextPC = _
    rw [shape]
    exact init_state_register x.program.entry_address (initialRam layout x.program.memory_init)
      { panic := false, memory_layout := layout } { bytes := privateInputs.advice_tape, readPosition := 0 }
      {} Register.nextPC (Or.inl (by decide))
  | succ k =>
    have inBounds : k < trace.rows.size := by
      by_contra outside
      rw [getElem?_neg trace.rows (k + 1) (by omega)] at atN
      cases atN
    have before : trace.stateBefore (k + 1) = trace.rows[k].postState := by
      simp only [Trace.stateBefore, getElem?_pos trace.rows k inBounds, Option.map_some, Option.getD_some]
    rw [before]
    have link := trace.linked k _ row (getElem?_pos trace.rows k inBounds) atN
    split at link
    · rename_i continuing
      have next := trace.layout.next trace.rows[k].rowIndex row.rowIndex link.1
        (by simpa [JoltInstructionRow.continues] using continuing)
      have hasCount := next.2.1
      have notFirst := next.2.2.1
      unfold JoltInstructionRow.starts_source at startsSource
      simp only [Fin.getElem_fin] at hasCount notFirst startsSource
      rw [hasCount, notFirst] at startsSource
      simp at startsSource
    · obtain ⟨address, nextPC, sameAddress, _, preState⟩ := link
      rw [sameAddress]
      exact ⟨nextPC, preState⟩

theorem SourceInstruction.haltKind_of_row (source : SourceInstructionRow SourceInstruction)
    (rows : List JoltInstructionRow) (expanded : expand_instruction source = some rows)
    (row : JoltInstructionRow) (member : row ∈ rows) (kind : JoltHaltKind)
    (halts : row.instruction.haltKind? = some kind) :
    source.instruction.haltKind? = some kind := by
  unfold expand_instruction at expanded
  cases expands : source.instruction.expand with
  | none =>
    rw [expands] at expanded
    cases expanded
  | some result =>
    have inInstrs : row.instruction ∈ result.instrs := by
      rw [expands] at expanded
      cases result with
      | native instruction =>
        simp only [Option.some.injEq] at expanded
        subst expanded
        simp only [List.mem_singleton] at member
        subst member
        simp [ExpandedSource.instrs]
      | sequence instructions =>
        simp only at expanded
        split at expanded
        · cases expanded
        · simp only [Option.some.injEq] at expanded
          subst expanded
          simp only [stamp_sequence, List.mem_map] at member
          obtain ⟨_, inZip, rfl⟩ := member
          exact List.fst_mem_of_mem_zipIdx inZip
    cases sourceKind : source.instruction.haltKind? with
    | none =>
      have noHalt := List.all_eq_true.mp (expand_no_halts _ _ expands sourceKind) _ inInstrs
      rw [halts] at noHalt
      cases noHalt
    | some _ =>
      rw [← sourceKind]
      unfold SourceInstruction.haltKind? at sourceKind ⊢
      split at sourceKind
      · rename_i isHalt
        rw [isHalt] at expands
        simp only [SourceInstruction.expand, Option.some.injEq] at expands
        subst expands
        simp [ExpandedSource.ofNative, ExpandedSource.instrs, JoltISA.Instr.rewriteNative] at inInstrs
        rw [inInstrs] at halts
        exact halts
      · rename_i isHalt
        rw [isHalt] at expands
        simp only [SourceInstruction.expand, Option.some.injEq] at expands
        subst expands
        simp [ExpandedSource.ofProgram, ExpandedSource.instrs, JoltISA.ebreakProgramAuto,
          JoltISA.Program.instrs] at inInstrs
        rw [inInstrs] at halts
        exact halts
      · cases sourceKind

theorem JoltInstance.rowAt_eq {x : JoltInstance SourceInstruction}
    (bytecode : Array JoltInstructionRow) (expanded : expand_program x.program = some bytecode)
    (accepted : pc_map_ok bytecode = true) (s : SailState)
    (source : SourceInstructionRow SourceInstruction) (member : source ∈ x.program.instructions.toList)
    (pc : s.regs.get? Register.PC = some source.address) :
    x.rowAt s = some source := by
  have distinct := pc_map_ok_distinct_addresses x.program bytecode expanded accepted
  unfold JoltInstance.rowAt
  rw [← Array.find?_toList]
  cases found : x.program.instructions.toList.find?
      (fun row => s.regs.get? Register.PC == some row.address) with
  | none =>
    rw [List.find?_eq_none] at found
    exact absurd (by simp [pc]) (found source member)
  | some other =>
    have otherPc := List.find?_some found
    simp only [pc, beq_iff_eq, Option.some.injEq] at otherPc
    rw [List.inj_on_of_nodup_map distinct (List.mem_of_find?_eq_some found) member otherPc.symm]

theorem haltRow_keeps_mem (kind : JoltHaltKind) (dst : JoltISA.Dst) (src : JoltISA.Src)
    (imm : BitVec 12) (pre post : SailJoltState)
    (runs : JoltISA.execInstr (JoltISA.haltRow kind dst src imm) pre = .ok RETIRE_SUCCESS post) :
    post.sail.mem = pre.sail.mem := by
  obtain ⟨link, _, middle, _, _, written, shape⟩ :=
    JoltConstraints.execHalt_shape kind dst src imm pre post runs
  rw [shape]
  exact InstructionFrame.writeDst_rule (fun s t => t.sail.mem = s.sail.mem) (fun _ _ same => same)
    (fun _ _ _ => rfl) dst link pre middle () written

theorem HonestTrace.halt_block {x : JoltInstance SourceInstruction}
    {privateInputs : JoltPrivateInputs} (trace : HonestTrace x privateInputs)
    (n : Nat) (row : TraceRow trace.bytecode) (atN : trace.rows[n]? = some row)
    (startsSource : trace.bytecode[row.rowIndex].starts_source) (halts : row.Halts)
    (s : SailState) (tracks : SailTracksJolt (trace.stateBefore n) s) :
    ∃ haltKind : JoltHaltKind, x.haltAt s = some haltKind ∧ row.postState.halted = some haltKind ∧
      s.mem = row.postState.sail.mem := by
  have inBounds : n < trace.rows.size := by
    by_contra outside
    rw [getElem?_neg trace.rows n outside] at atN
    cases atN
  have rowIs : trace.rows[n] = row := Option.some.inj ((getElem?_pos trace.rows n inBounds).symm.trans atN)
  obtain ⟨_, _, kind, bytecodeKind, halted⟩ := trace.halt_row n inBounds (rowIs ▸ halts)
  simp only [rowIs] at bytecodeKind halted
  obtain ⟨nextPC, preState⟩ := trace.boundary n row atN startsSource
  obtain ⟨source, member, rows, expanded, inRows⟩ := expand_program_source_of_row x.program
    trace.bytecode trace.expands trace.bytecode[row.rowIndex] (by simp)
  have address := expand_instruction_address source rows expanded _ inRows
  have found := JoltInstance.rowAt_eq trace.bytecode trace.expands
    (accepted_pc_map_ok x trace.bytecode trace.expands trace.accepted) s source member
    (tracks.2.1.trans (nextPC.trans (by rw [address])))
  refine ⟨kind, ?_, halted, ?_⟩
  · simp only [JoltInstance.haltAt, found, Option.bind_eq_bind, Option.bind_some]
    exact SourceInstruction.haltKind_of_row source rows expanded _ inRows kind bytecodeKind
  · have executed : ∃ advice : trace.bytecode[row.rowIndex].instruction.RuntimeAdvice,
        JoltISA.execInstr (trace.bytecode[row.rowIndex].instruction.withRuntimeAdvice advice)
          row.preState = .ok RETIRE_SUCCESS row.postState :=
      ⟨row.runtimeAdvice, trace.executes row (Array.mem_of_getElem? atN)⟩
    have preMem : row.preState.sail.mem = (trace.stateBefore n).sail.mem := by
      rw [preState]
      rfl
    rw [tracks.1, ← preMem]
    unfold JoltISA.Instr.haltKind? at bytecodeKind
    split at bytecodeKind
    · rename_i dst src imm selected
      rw [selected] at executed
      obtain ⟨_, executed⟩ := executed
      simp only [JoltISA.Instr.withRuntimeAdvice] at executed
      exact (haltRow_keeps_mem .success dst src imm _ _ executed).symm
    · rename_i dst src imm selected
      rw [selected] at executed
      obtain ⟨_, executed⟩ := executed
      simp only [JoltISA.Instr.withRuntimeAdvice] at executed
      exact (haltRow_keeps_mem .panic dst src imm _ _ executed).symm
    · cases bytecodeKind

structure JoltRunInvariant (x : JoltInstance SourceInstruction) (init js : SailJoltState) : Prop where
  regs : ∀ r, r ∉ joltSailRegisters → js.sail.regs.get? r = init.sail.regs.get? r
  mstatus : Assumptions.MstatusVRegLegal js
  mtvec : Assumptions.MtvecVRegLegal js
  mepc : Assumptions.MepcVRegLegal js
  reservation : Assumptions.ReservationVRegsLegal js
  device : js.jolt_device = init.jolt_device
  guard : js.code_guard = init.code_guard
  code : ∀ source ∈ x.program.instructions.toList, ∀ k < (if source.is_compressed then 2 else 4),
    js.sail.mem.get? (source.address.toNat + k) = init.sail.mem.get? (source.address.toNat + k)

theorem JoltRunInvariant.initial {x : JoltInstance SourceInstruction}
    {privateInputs : JoltPrivateInputs} {init : SailJoltState}
    (initialized : x.initial_state privateInputs = some init) :
    JoltRunInvariant x init init := by
  obtain ⟨_, _, _, _, _, built⟩ := initial_state_build x privateInputs _ initialized
  obtain ⟨_, _, shape⟩ := JoltConstraints.initialState_shape _ _ _ _ _ _ built
  refine ⟨fun _ _ => rfl, ?_, ?_, ?_, ?_, rfl, rfl, fun _ _ _ _ => rfl⟩ <;> rw [shape] <;>
    constructor <;> simp [init_state]

theorem JoltRunInvariant.after_advance_pc {x : JoltInstance SourceInstruction} {init js : SailJoltState}
    (inv : JoltRunInvariant x init js) (address : BitVec 64) (compressed : Bool) :
    JoltRunInvariant x init (advance_pc address compressed js) := by
  refine ⟨fun r notJolt => ?_, ⟨inv.mstatus.mstatus_bits⟩, ⟨inv.mtvec.mtvec_mode⟩,
    ⟨inv.mepc.mepc_align⟩, ⟨inv.reservation.reservation_pair⟩, inv.device, inv.guard, inv.code⟩
  have notPC : Register.PC ≠ r := fun same => notJolt (same ▸ by simp [joltSailRegisters])
  have notNext : Register.nextPC ≠ r := fun same => notJolt (same ▸ by simp [joltSailRegisters])
  simp only [advance_pc]
  rw [System.extDHashMap_get?_insert_of_ne _ _ notNext, System.extDHashMap_get?_insert_of_ne _ _ notPC]
  exact inv.regs r notJolt

theorem JoltRunInvariant.source_rows {x : JoltInstance SourceInstruction}
    {privateInputs : JoltPrivateInputs} {init : SailJoltState}
    (initialized : x.initial_state privateInputs = some init) (accepted : x.bytecode.isSome)
    (source : SourceInstructionRow SourceInstruction) (member : source ∈ x.program.instructions.toList)
    (i : RiscvInstruction) (isRiscv : source.instruction = .riscv i)
    (noHalt : source.instruction.haltKind? = none)
    (expanded : ExpandedSource) (expands : source.instruction.expand = some expanded)
    {js js' : SailJoltState} (inv : JoltRunInvariant x init js) (runs : RowsRun expanded.instrs js js') :
    JoltRunInvariant x init js' := by
  sorry

theorem sail_block_step {x : JoltInstance SourceInstruction}
    {privateInputs : JoltPrivateInputs} {init : SailJoltState}
    (initialized : x.initial_state privateInputs = some init) (accepted : x.bytecode.isSome)
    (hdecode : x.SailDecodesProgram)
    (source : SourceInstructionRow SourceInstruction) (member : source ∈ x.program.instructions.toList)
    (i : RiscvInstruction) (isRiscv : source.instruction = .riscv i)
    (noHalt : source.instruction.haltKind? = none)
    (expanded : ExpandedSource) (expands : source.instruction.expand = some expanded)
    (js js' : SailJoltState) (inv : JoltRunInvariant x init js)
    (atSource : js.sail.regs.get? Register.nextPC = some source.address)
    (runs : RowsRun expanded.instrs (advance_pc source.address source.is_compressed js) js')
    (s : SailState) (tracks : SailTracksJolt js s) :
    ∃ (step : Nat) (b : Bool) (s' : SailState), try_step step false s = .ok b s' ∧
      SailTracksJolt js' s' := by
  sorry

theorem HonestTrace.block_step {x : JoltInstance SourceInstruction}
    {privateInputs : JoltPrivateInputs} (trace : HonestTrace x privateInputs)
    (hprogram : x.RiscvAndSuccessOnly) (hdecode : x.SailDecodesProgram)
    (n : Nat) (row : TraceRow trace.bytecode) (atN : trace.rows[n]? = some row)
    (startsSource : trace.bytecode[row.rowIndex].starts_source) (notHalt : ¬ row.Halts)
    (inv : JoltRunInvariant x trace.initialState (trace.stateBefore n))
    (s : SailState) (tracks : SailTracksJolt (trace.stateBefore n) s) :
    ∃ (m : Nat) (next : TraceRow trace.bytecode) (s' : SailState),
      n < m ∧ trace.rows[m]? = some next ∧ trace.bytecode[next.rowIndex].starts_source ∧
      x.SailStep s s' ∧ SailTracksJolt (trace.stateBefore m) s' ∧
      JoltRunInvariant x trace.initialState (trace.stateBefore m) := by
  obtain ⟨source, i, expanded, m, next, member, isRiscv, noHalt, address, compressed, expands, runs,
    later, atM, startsNext⟩ := trace.source_block hprogram n row atN startsSource notHalt
  obtain ⟨nextPC, preState⟩ := trace.boundary n row atN startsSource
  rw [preState, ← address, ← compressed] at runs
  rw [← address] at nextPC
  obtain ⟨step, b, s', stepped, tracksNext⟩ := sail_block_step trace.initialized trace.accepted
    hdecode source member i isRiscv noHalt expanded expands _ _ inv nextPC runs s tracks
  have found := JoltInstance.rowAt_eq trace.bytecode trace.expands
    (accepted_pc_map_ok x trace.bytecode trace.expands trace.accepted) s source member
    (tracks.2.1.trans nextPC)
  refine ⟨m, next, s', later, atM, startsNext, ⟨?_, step, b, stepped⟩, tracksNext,
    JoltRunInvariant.source_rows trace.initialized trace.accepted source member i isRiscv noHalt
      expanded expands (inv.after_advance_pc _ _) runs⟩
  simp only [JoltInstance.haltAt, found, Option.bind_eq_bind, Option.bind_some]
  exact noHalt

theorem HonestTrace.sail_run {x : JoltInstance SourceInstruction}
    {privateInputs : JoltPrivateInputs} (trace : HonestTrace x privateInputs)
    (hprogram : x.RiscvAndSuccessOnly) (hdecode : x.SailDecodesProgram) :
    ∃ (final : SailState) (last : TraceRow trace.bytecode) (haltKind : JoltHaltKind),
      trace.rows.back? = some last ∧
      Relation.ReflTransGen x.SailStep trace.initialState.sail final ∧
      x.haltAt final = some haltKind ∧
      last.postState.halted = some haltKind ∧
      final.mem = last.postState.sail.mem := by
  have reach : ∀ k n, trace.rows.size - n = k → ∀ row, trace.rows[n]? = some row →
      trace.bytecode[row.rowIndex].starts_source → ∀ s,
      Relation.ReflTransGen x.SailStep trace.initialState.sail s →
      SailTracksJolt (trace.stateBefore n) s →
      JoltRunInvariant x trace.initialState (trace.stateBefore n) →
      ∃ (final : SailState) (last : TraceRow trace.bytecode) (haltKind : JoltHaltKind),
        trace.rows.back? = some last ∧
        Relation.ReflTransGen x.SailStep trace.initialState.sail final ∧
        x.haltAt final = some haltKind ∧
        last.postState.halted = some haltKind ∧
        final.mem = last.postState.sail.mem := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro n remaining row atN startsSource s run tracks inv
      have inBounds : n < trace.rows.size := by
        by_contra outside
        rw [getElem?_neg trace.rows n outside] at atN
        cases atN
      by_cases halts : row.Halts
      · obtain ⟨haltKind, haltAt, halted, sameMem⟩ :=
          trace.halt_block n row atN startsSource halts s tracks
        have isLastIndex : n + 1 = trace.rows.size := by
          by_contra notLast
          exact trace.runs_until_stop n row _ atN (getElem?_pos _ _ (by omega)) halts
        refine ⟨s, row, haltKind, ?_, run, haltAt, halted, sameMem⟩
        rw [Array.back?_eq_getElem?, ← isLastIndex, Nat.add_sub_cancel]
        exact atN
      · obtain ⟨m, next, s', later, atM, startsNext, step, tracksNext, invNext⟩ :=
          trace.block_step hprogram hdecode n row atN startsSource halts inv s tracks
        have mInBounds : m < trace.rows.size := by
          by_contra outside
          rw [getElem?_neg trace.rows m outside] at atM
          cases atM
        exact ih (trace.rows.size - m) (by omega) m rfl next atM startsNext s' (run.tail step)
          tracksNext invNext
  have atZero := getElem?_pos trace.rows 0 trace.nonempty
  exact reach _ 0 rfl _ atZero (trace.starts _ atZero).2.1 _ .refl trace.tracks_initial
    (JoltRunInvariant.initial trace.initialized)
