import JoltConstraints.theorems.WholeRun.Top
import JoltConstraints.theorems.WholeRun.TraceOfBlocks
import JoltConstraints.theorems.Soundness.Layer5.MisaFrame
import JoltConstraints.theorems.Soundness.Layer5.TapeSemantics
import JoltConstraints.theorems.Soundness.Layer7.ProverAccepts
import JoltConstraints.theorems.Completeness.completeness

/-!
# Completeness from Sail: a Sail run that Jolt follows gives a satisfying witness

`JoltInstance.sail_soundness` goes from Jolt to Sail: a witness that satisfies Jolt's constraints
comes from an honest trace, and Sail runs the trace's blocks up to its explicit halt. This file
goes the other way. `JoltInstance.sail_completeness` takes a Sail run from `sailInit` of the
instance's initial state that reaches an explicit halt (`SailHalted`). If Jolt follows each step
of the run (`JoltFollows`), the run's rows fit the maximum trace length and the instance claims
the run's outputs and halt kind, then Jolt's tracer has an honest trace of the run, and the
witness Jolt's prover builds from it satisfies `AllConstraints`.

The proof has three parts.
* The backward step (`JoltStep.lands`): a block that Jolt runs from a state related to Sail's
  ends in a state related to Sail's next state. This follows from `BlockConforms.simulates` and
  the determinism of `try_step`.
* The chain (`blocks_of_run`): the blocks of the steps form a chain from the initial state. The
  halt block at the end always runs (`Block.halt_runs`), and `HonestTrace.ofBlocks` turns the
  chain into an honest trace.
* The composition: the trace has the run's outputs, its rows pass their assertions, the prover's
  sizing succeeds (`prover_config_some`, Jolt's `derive_from_dimensions`), and
  `JoltInstance.completeness` gives `AllConstraints`.

`docs/whole-run-theorem.md` lists every premise of the theorem and what it does not say.

Example: a guest that sums its input, writes the sum to the output region and ends in
`jolt.success` has a Sail run that stops at that halt, and Jolt's witness for that run satisfies
`AllConstraints`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
  LeanRV64D LeanRV64D.Functions
open JoltConstraints.Soundness

set_option autoImplicit false

noncomputable section

namespace WholeRun

/-! ## The start of the run -/

/-- **The run starts in the relation.** Sail's `sailInit` of Jolt's initial state is related to
it, and Jolt's initial state meets the run invariants.
Example: the initial state of any instance whose initial state is built. -/
theorem RunRel.ofInitialized {joltInstance : JoltInstance SourceInstruction}
    {privateInputs : JoltPrivateInputs} {init : SailJoltState}
    (initialized : joltInstance.initial_state privateInputs = some init) :
    RunRel joltInstance.program init (sailInit init) :=
  ⟨related_sailInit joltInstance privateInputs init initialized,
    RunInv.ofInitialized initialized, JoltCodeIntact.ofInitialized initialized⟩

/-- A related Jolt state has a `nextPC`, and it is Sail's `PC`.
Example: both name the address of the next source instruction. -/
theorem Related.nextPC_some {jt : SailJoltState} {s : SailState} (h : Related jt s) :
    ∃ pc, jt.sail.regs.get? Register.nextPC = some pc ∧ s.regs.get? Register.PC = some pc := by
  obtain ⟨pc, m, inc, hn, -⟩ := h.regs
  exact ⟨pc, hn, h.pc_eq_nextPC hn⟩

/-! ## The embedded `misa` -/

/-- Jolt's embedded `misa` holds a value with the C bit set. Jolt's initial state has one
(`MisaC.initial`), and Jolt's rows keep it (`MisaC.of_runs`).
Example: Jolt's initial state, whose `misa` is `0x800000008014312f`. -/
def MisaC (jt : SailJoltState) : Prop :=
  ∃ misa : RegisterType Register.misa,
    jt.sail.regs.get? Register.misa = some misa ∧ _get_Misa_C misa = 1#1

/-- A block that runs keeps `MisaC`: no Jolt row changes `misa`
(`execWithTapeAnswer_keeps_misa`).
Example: a CSRRW block that names `misa` keeps the embedded copy. -/
theorem MisaC.of_runs {program : Rv64ProgramImage SourceInstruction} {b : Block}
    (runs : b.Runs program) (h : MisaC b.pre) : MisaC b.post := by
  obtain ⟨instrs, -, executed⟩ := runs.executes
  obtain ⟨states, state0, stateLast, steps⟩ := exec_seq_states _ _ _ executed
  have keep : ∀ k ≤ instrs.length, (states k).sail.regs.get? Register.misa =
      b.start.sail.regs.get? Register.misa := by
    intro k hk
    induction k with
    | zero => rw [state0]
    | succ k ih =>
      have fixed := execWithTapeAnswer_of_fixed _ _ _ (steps k (by omega))
      exact (execWithTapeAnswer_keeps_misa _ _ _ _ _ fixed).symm.trans (ih (by omega))
  obtain ⟨misa, hmisa, hc⟩ := h
  refine ⟨misa, ?_, hc⟩
  rw [← stateLast, keep _ le_rfl, Block.start, advance_pc_misa]
  exact hmisa

/-- Jolt's initial state satisfies `MisaC`.
Example: every initialized instance. -/
theorem MisaC.initial {joltInstance : JoltInstance SourceInstruction}
    {privateInputs : JoltPrivateInputs} {init : SailJoltState}
    (initialized : joltInstance.initial_state privateInputs = some init) : MisaC init :=
  ⟨_, initial_state_misa joltInstance privateInputs init initialized, by decide⟩

/-! ## The backward step -/

/-- **What Jolt does at one step of a Sail run.** Jolt's block `b` starts at the Jolt state `jt`.
* `runs`: Jolt's tracer runs the block (`Block.Runs`).
* `accesses`: every RAM access of the block's rows lies in Jolt's memory map
  (`Block.AccessesInMap`): it is 0 or at least the layout's lowest address `lowest`.
* `conforms`, `not_ebreak`: the conditions of `BlockConforms.simulates`, the same as for
  soundness: the block's source is a RISC-V instruction other than EBREAK.

Example: an ADDI block has `JoltStep` from every state whose `nextPC` is the ADDI's address. -/
structure JoltStep (program : Rv64ProgramImage SourceInstruction) (lowest : Nat)
    (jt : SailJoltState) (b : Block) : Prop where
  pre : b.pre = jt
  runs : b.Runs program
  accesses : b.AccessesInMap lowest
  conforms : BlockConforms program b
  not_ebreak : b.row.instruction ≠ .riscv .EBREAK

/-- **The backward step.** If Sail steps from `s` to `s'`, Jolt's state `jt` is related to `s`,
and Jolt runs block `b` from `jt` (`JoltStep`), then `b`'s last state is related to `s'`:
`BlockConforms.simulates` gives a Sail step to a related state, and `try_step` is a function.
Example: Sail's step over an ADDI and Jolt's ADDI block end in related states. -/
theorem JoltStep.lands {program : Rv64ProgramImage SourceInstruction} {elf : ElfSections}
    (hdecoded : program.DecodedFrom elf) {lowest : Nat} {jt : SailJoltState} {s s' : SailState}
    {v : Bool} {b : Block} (step : try_step 0 false s = .ok v s')
    (hrel : RunRel program jt s) (h : JoltStep program lowest jt b) :
    RunRel program b.post s' := by
  have hR : RunRel program b.pre s := by rw [h.pre]; exact hrel
  obtain ⟨v', s'', step', hR'⟩ := h.conforms.simulates hdecoded h.runs h.not_ebreak s hR
  rw [step] at step'
  cases step'
  exact hR'

/-- **Jolt follows the Sail run.** At each of the first `n` steps of `run`, from every Jolt state
related to Sail's state (`RunRel`) whose embedded `misa` has the C bit set (`MisaC`), Jolt runs
a block that meets `JoltStep`.
Example: a run of RISC-V instructions whose RAM accesses stay at or above the lowest address. -/
def JoltFollows (program : Rv64ProgramImage SourceInstruction) (lowest : Nat)
    (run : Nat → SailState) (n : Nat) : Prop :=
  ∀ k < n, ∀ jt, RunRel program jt (run k) → MisaC jt → ∃ b, JoltStep program lowest jt b

/-- The properties of a block of a run that the composition uses.
Example: an ADDI block that runs, with no RAM access. -/
def RunBlock (program : Rv64ProgramImage SourceInstruction) (lowest : Nat) (b : Block) : Prop :=
  b.Runs program ∧ b.AccessesInMap lowest ∧ BlockConforms program b ∧
    b.row.instruction ≠ .riscv .EBREAK

/-- **The blocks of a Sail run.** If Jolt follows the first `n` steps of a run from a state
related to Jolt's `init`, then for every `m ≤ n` a chain of `m` blocks starts at `init`, block
`k` goes from a state related to Sail's state `k` to one related to Sail's state `k + 1`, and the
chain ends in a state related to Sail's state `m`.
Example: a run of two ADDI steps gives two ADDI blocks. -/
theorem blocks_of_run {program : Rv64ProgramImage SourceInstruction} {elf : ElfSections}
    (hdecoded : program.DecodedFrom elf) {lowest : Nat}
    {run : Nat → SailState} {n : Nat} {init : SailJoltState}
    (start : RunRel program init (run 0)) (startMisa : MisaC init)
    (steps : ∀ k < n, ∃ v, try_step 0 false (run k) = .ok v (run (k + 1)))
    (follows : JoltFollows program lowest run n) :
    ∀ m ≤ n, ∃ blocks : List Block, blocks.length = m ∧
      (∀ b ∈ blocks, RunBlock program lowest b) ∧
      blocks.IsChain (fun b c => b.post = c.pre) ∧
      (∀ f ∈ blocks.head?, f.pre = init) ∧
      RunRel program ((blocks.getLast?.map (·.post)).getD init) (run m) ∧
      MisaC ((blocks.getLast?.map (·.post)).getD init) ∧
      ∀ k (hk : k < blocks.length), RunRel program blocks[k].pre (run k) := by
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨[], rfl, by simp, List.isChain_nil, by simp, start, startMisa,
      fun k hk => absurd hk (by simp)⟩
  | succ m ih =>
    intro hm
    obtain ⟨blocks, len, props, chain, first, endRel, endMisa, each⟩ := ih (by omega)
    obtain ⟨b, hb⟩ := follows m (by omega) _ endRel endMisa
    obtain ⟨v, step⟩ := steps m (by omega)
    have post := hb.lands hdecoded step endRel
    refine ⟨blocks ++ [b], by simp [len], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact props c hc
      · rw [List.mem_singleton] at hc
        subst hc
        exact ⟨hb.runs, hb.accesses, hb.conforms, hb.not_ebreak⟩
    · refine List.IsChain.append chain (List.isChain_singleton b) ?_
      intro x hx y hy
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hy
      rw [hb.pre, hx]
      rfl
    · intro f hf
      cases blocks with
      | nil =>
        simp only [List.nil_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hf
        subst hf
        rw [hb.pre]
        rfl
      | cons x xs =>
        simp only [List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hf
        subst hf
        exact first _ rfl
    · simpa only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
        Option.map_some, Option.getD_some] using post
    · simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
        Option.map_some, Option.getD_some]
      exact MisaC.of_runs hb.runs (hb.pre ▸ endMisa)
    · intro k hk
      by_cases early : k < blocks.length
      · rw [List.getElem_append_left early]
        exact each k early
      · have last : k = blocks.length := by simp at hk; omega
        subst last
        rw [List.getElem_append_right (le_refl _)]
        simp only [Nat.sub_self, List.getElem_cons_zero]
        rw [hb.pre, len]
        exact endRel

/-! ## Halts -/

/-- A list of Jolt rows with no explicit halt.
Example: DIV's rows. -/
def noHaltRows (l : List JoltISA.Instr) : Bool := l.all (·.haltKind?.isNone)

/-- An expansion with no explicit halt row.
Example: ADDI's native row. -/
def expandedNoHalt : ExpandedSource → Bool
  | .native x => x.haltKind?.isNone
  | .sequence xs => noHaltRows xs

/-- Rewriting a native row's destination (`Instr.rewriteNative`) keeps whether it is a halt.
Example: `ADD x0, x1, x2` becomes the canonical no-op, and neither is a halt. -/
theorem rewriteNative_haltKind (x : JoltISA.Instr) :
    x.rewriteNative.haltKind? = x.haltKind? := by
  unfold JoltISA.Instr.rewriteNative
  split
  all_goals try rfl
  split
  all_goals try rfl
  split
  · cases x <;> simp_all [JoltISA.Instr.destination?, JoltISA.Instr.haltKind?,
      JoltISA.Instr.canonicalNoOp]
  · rfl

-- One tactic script serves every instruction's case, so each case leaves parts of it unused.
set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
/-- **Only EBREAK and `jolt.success` expand to a halt.** The expansion of every other RISC-V
instruction has no halt row.
Example: ECALL expands to rows that call the host, with no halt. -/
theorem riscv_expand_noHalt (i : RiscvInstruction) (hi : i ≠ .EBREAK) (e : ExpandedSource)
    (h : (SourceInstruction.riscv i).expand = some e) : expandedNoHalt e = true := by
  cases i <;> simp only [SourceInstruction.expand, Option.some.injEq] at h <;> subst h
  all_goals first
    | (simp only [ExpandedSource.ofNative, expandedNoHalt, rewriteNative_haltKind]; rfl)
    | (simp only [ExpandedSource.ofPureProgram, JoltISA.advicelbProgramAuto,
        JoltISA.adviceldProgramAuto, JoltISA.advicelhProgramAuto, JoltISA.advicelwProgramAuto,
        JoltISA.amoadddProgramAuto, JoltISA.amoaddwProgramAuto, JoltISA.amoanddProgramAuto,
        JoltISA.amoandwProgramAuto, JoltISA.amomaxdProgramAuto, JoltISA.amomaxudProgramAuto,
        JoltISA.amomaxuwProgramAuto, JoltISA.amomaxwProgramAuto, JoltISA.amomindProgramAuto,
        JoltISA.amominudProgramAuto, JoltISA.amominuwProgramAuto, JoltISA.amominwProgramAuto,
        JoltISA.amoordProgramAuto, JoltISA.amoorwProgramAuto, JoltISA.amoswapdProgramAuto,
        JoltISA.amoswapwProgramAuto, JoltISA.amoxordProgramAuto, JoltISA.amoxorwProgramAuto,
        JoltISA.csrrcProgram, JoltISA.csrrciProgram, JoltISA.csrrsProgram, JoltISA.csrrsiProgram,
        JoltISA.csrrwProgram, JoltISA.csrrwiProgram, JoltISA.divProgramAuto,
        JoltISA.divuProgramAuto, JoltISA.divuwProgramAuto, JoltISA.divwProgramAuto,
        JoltISA.ecallProgram, JoltISA.lbProgramAuto, JoltISA.lbuProgramAuto, JoltISA.lhProgramAuto,
        JoltISA.lhuProgramAuto, JoltISA.lrdProgramAuto, JoltISA.lrwProgramAuto,
        JoltISA.lwProgramAuto, JoltISA.lwuProgramAuto, JoltISA.mretProgram,
        JoltISA.mulhProgramAuto, JoltISA.mulhsuProgramAuto, JoltISA.remProgramAuto,
        JoltISA.remuProgramAuto, JoltISA.remuwProgramAuto, JoltISA.remwProgramAuto,
        JoltISA.sbProgramAuto, JoltISA.scdProgramAuto, JoltISA.scwProgramAuto,
        JoltISA.shProgramAuto, JoltISA.sllProgramAuto, JoltISA.slliProgramAuto,
        JoltISA.slliwProgramAuto, JoltISA.sllwProgramAuto, JoltISA.sraProgramAuto,
        JoltISA.sraiProgramAuto, JoltISA.sraiwProgramAuto, JoltISA.srawProgramAuto,
        JoltISA.srlProgramAuto, JoltISA.srliProgramAuto, JoltISA.srliwProgramAuto,
        JoltISA.srlwProgramAuto, JoltISA.swProgramAuto]
       (repeat' split) <;> rfl)
    | (simp only [ExpandedSource.ofProgram, expandedNoHalt, JoltISA.advicelbProgramAuto,
        JoltISA.adviceldProgramAuto, JoltISA.advicelhProgramAuto, JoltISA.advicelwProgramAuto,
        JoltISA.amoadddProgramAuto, JoltISA.amoaddwProgramAuto, JoltISA.amoanddProgramAuto,
        JoltISA.amoandwProgramAuto, JoltISA.amomaxdProgramAuto, JoltISA.amomaxudProgramAuto,
        JoltISA.amomaxuwProgramAuto, JoltISA.amomaxwProgramAuto, JoltISA.amomindProgramAuto,
        JoltISA.amominudProgramAuto, JoltISA.amominuwProgramAuto, JoltISA.amominwProgramAuto,
        JoltISA.amoordProgramAuto, JoltISA.amoorwProgramAuto, JoltISA.amoswapdProgramAuto,
        JoltISA.amoswapwProgramAuto, JoltISA.amoxordProgramAuto, JoltISA.amoxorwProgramAuto,
        JoltISA.csrrcProgram, JoltISA.csrrciProgram, JoltISA.csrrsProgram, JoltISA.csrrsiProgram,
        JoltISA.csrrwProgram, JoltISA.csrrwiProgram, JoltISA.divProgramAuto,
        JoltISA.divuProgramAuto, JoltISA.divuwProgramAuto, JoltISA.divwProgramAuto,
        JoltISA.ecallProgram, JoltISA.lbProgramAuto, JoltISA.lbuProgramAuto, JoltISA.lhProgramAuto,
        JoltISA.lhuProgramAuto, JoltISA.lrdProgramAuto, JoltISA.lrwProgramAuto,
        JoltISA.lwProgramAuto, JoltISA.lwuProgramAuto, JoltISA.mretProgram,
        JoltISA.mulhProgramAuto, JoltISA.mulhsuProgramAuto, JoltISA.remProgramAuto,
        JoltISA.remuProgramAuto, JoltISA.remuwProgramAuto, JoltISA.remwProgramAuto,
        JoltISA.sbProgramAuto, JoltISA.scdProgramAuto, JoltISA.scwProgramAuto,
        JoltISA.shProgramAuto, JoltISA.sllProgramAuto, JoltISA.slliProgramAuto,
        JoltISA.slliwProgramAuto, JoltISA.sllwProgramAuto, JoltISA.sraProgramAuto,
        JoltISA.sraiProgramAuto, JoltISA.sraiwProgramAuto, JoltISA.srawProgramAuto,
        JoltISA.srlProgramAuto, JoltISA.srliProgramAuto, JoltISA.srliwProgramAuto,
        JoltISA.srlwProgramAuto, JoltISA.swProgramAuto]
       first | rfl | (split <;> rfl) | (repeat' split) <;> rfl)
    | (rename_i csr _ _
       simp only [ExpandedSource.ofProgram, expandedNoHalt]
       cases csr <;> simp [noHaltRows, JoltISA.Program.instrs, JoltISA.Instr.haltKind?,
         JoltISA.csrrwProgram, JoltISA.csrrsProgram, JoltISA.csrrcProgram, JoltISA.csrrwiProgram,
         JoltISA.csrrsiProgram, JoltISA.csrrciProgram, JoltISA.csrReadInto, JoltISA.csrSwapWrite,
         JoltISA.csrBitUpdateProgram, JoltISA.csrImmediateBitUpdateProgram,
         JoltISA.pureWritebackRdZeroProgram] <;> (repeat' split) <;>
         simp [JoltISA.Program.instrs, JoltISA.Instr.haltKind?,
           JoltISA.pureWritebackRdZeroProgram])
    | (exact absurd rfl hi)

/-- A block that runs has an expansion.
Example: an ADDI block's expansion is its one ADDI row. -/
theorem Block.Runs.expands {program : Rv64ProgramImage SourceInstruction} {b : Block}
    (runs : b.Runs program) : ∃ segment, expand_instruction b.row = some segment := by
  obtain ⟨instrs, patched, -⟩ := runs.executes
  cases h : expand_instruction b.row with
  | none => simp [blockInstrs, h] at patched
  | some segment => exact ⟨segment, rfl⟩

/-- No row of a RISC-V source other than EBREAK is an explicit halt.
Example: none of DIV's rows is a halt. -/
theorem riscv_rows_noHalt (source : SourceInstructionRow SourceInstruction)
    (segment : List JoltInstructionRow) (emits : expand_instruction source = some segment)
    (i : RiscvInstruction) (hrow : source.instruction = .riscv i) (hi : i ≠ .EBREAK) :
    ∀ r ∈ segment, r.instruction.haltKind?.isNone = true := by
  have checks := ExpansionFacts.expand_instruction_checks source segment emits
  intro r hr
  have mapped : r.instruction ∈ segment.map (·.instruction) := List.mem_map_of_mem hr
  cases shape : source.instruction.expand with
  | none => simp only [shape] at checks
  | some e =>
    have clean := riscv_expand_noHalt i hi e (by rw [← hrow]; exact shape)
    cases e with
    | native x =>
      simp only [shape] at checks
      rw [checks.1, List.mem_singleton] at mapped
      rw [mapped]
      exact clean
    | sequence xs =>
      simp only [shape] at checks
      rw [checks.1] at mapped
      exact List.all_eq_true.mp clean _ mapped

/-- A block of a RISC-V source other than EBREAK does not end in a halt.
Example: an ADDI block. -/
theorem not_endsInHalt_of_riscv {program : Rv64ProgramImage SourceInstruction} {b : Block}
    (runs : b.Runs program) (i : RiscvInstruction) (hrow : b.row.instruction = .riscv i)
    (hi : i ≠ .EBREAK) : ¬ b.EndsInHalt := by
  obtain ⟨segment, emits⟩ := runs.expands
  intro ends
  obtain ⟨last, hlast⟩ : ∃ last, segment.getLast? = some last := by
    cases h : segment.getLast? with
    | none =>
      rw [List.getLast?_eq_none_iff] at h
      exact absurd h (expand_instruction_nonempty b.row segment emits)
    | some last => exact ⟨last, rfl⟩
  have halts := ends segment emits last hlast
  have clean := riscv_rows_noHalt b.row segment emits i hrow hi last (List.mem_of_getLast? hlast)
  rw [Option.isNone_iff_eq_none] at clean
  rw [clean] at halts
  cases halts

/-- The halt block at Sail's halt: at a state related to Sail's, with Sail at the halt of `kind`,
Jolt runs the halt's one row, and the block ends in a halt.
Example: Sail at an EBREAK gives the block of `Panic v40`. -/
theorem halt_block {program : Rv64ProgramImage SourceInstruction} {jt : SailJoltState}
    {s : SailState} (hrel : Related jt s) {kind : JoltHaltKind}
    (halted : SailHalted program s kind) :
    ∃ b : Block, b.pre = jt ∧ b.Runs program ∧ b.EndsInHalt ∧
      b.row.instruction = haltSource kind ∧
      ∃ r, expand_instruction b.row = some [r] ∧ r.instruction = haltInstr kind := by
  obtain ⟨row, hpc, atRow, source⟩ := halted
  obtain ⟨pc, hnext, hpc'⟩ := hrel.nextPC_some
  rw [hpc] at hpc'
  cases hpc'
  obtain ⟨post, runs⟩ := Block.halt_runs kind source atRow hnext
  obtain ⟨r, emits, instr⟩ := halt_expand row kind source
  refine ⟨⟨row, jt, post⟩, rfl, runs, ?_, source, r, emits, instr⟩
  intro rows hrows last hlast
  change expand_instruction row = some rows at hrows
  rw [emits] at hrows
  cases hrows
  simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hlast
  subst hlast
  rw [instr]
  cases kind <;> rfl

/-! ## Rows that pass their assertions -/

/-- An equality assertion with a nonzero immediate: Jolt's spoil assert, which a run reaching it
must satisfy.
Example: `VirtualAssertEQ x1 x2 1` is a spoil assert; `VirtualAssertEQ x1 x2 0` is not. -/
def isSpoilAssert : JoltISA.Instr → Bool
  | .VirtualAssertEQ _ _ imm => imm != 0
  | _ => false

/-- Rewriting a native row's destination (`Instr.rewriteNative`) keeps whether it is a spoil
assert.
Example: `ADD x0, x1, x2` becomes the canonical no-op, and neither is a spoil assert. -/
theorem rewriteNative_isSpoilAssert (x : JoltISA.Instr) :
    isSpoilAssert x.rewriteNative = isSpoilAssert x := by
  unfold JoltISA.Instr.rewriteNative
  split
  all_goals try rfl
  split
  all_goals try rfl
  split
  · cases x <;> simp_all [JoltISA.Instr.destination?, isSpoilAssert,
      JoltISA.Instr.canonicalNoOp]
  · rfl

/-- A RISC-V instruction's native row is not a spoil assert.
Example: ADDI's native row is an ADDI. -/
theorem riscv_native_not_spoil (i : RiscvInstruction) (x : JoltISA.Instr)
    (h : (SourceInstruction.riscv i).expand = some (.native x)) : isSpoilAssert x = false := by
  cases i <;> simp only [SourceInstruction.expand, ExpandedSource.ofNative,
    ExpandedSource.ofProgram, ExpandedSource.ofPureProgram, Option.some.injEq,
    ExpandedSource.native.injEq, reduceCtorEq] at h
  all_goals first
    | (subst h; rw [rewriteNative_isSpoilAssert]; rfl)
    | (split at h
       · cases h; rfl
       · cases h)

/-- **RISC-V instructions expand to no spoil assert.** Only Jolt's own `VirtualAssertEQ` source
instruction is one.
Example: DIV's rows contain zero-immediate assertions only. -/
theorem riscv_no_spoil (source : SourceInstructionRow SourceInstruction)
    (rows : List JoltInstructionRow) (expanded : expand_instruction source = some rows)
    (i : RiscvInstruction) (hrow : source.instruction = .riscv i) :
    ∀ row ∈ rows, isSpoilAssert row.instruction = false := by
  have checks := ExpansionFacts.expand_instruction_checks source rows expanded
  intro row hrow'
  have mapped : row.instruction ∈ rows.map (·.instruction) := List.mem_map_of_mem hrow'
  cases shape : source.instruction.expand with
  | none => simp only [shape] at checks
  | some result =>
    cases result with
    | native instruction =>
      simp only [shape] at checks
      rw [checks.1, List.mem_singleton] at mapped
      rw [mapped]
      rw [hrow] at shape
      exact riscv_native_not_spoil i _ shape
    | sequence instructions =>
      simp only [shape] at checks
      rw [checks.1] at mapped
      have none := ExpansionFacts.sequenceOk_noSpoilAsserts instructions checks.2.1
      have each := List.all_eq_true.mp
        (by simpa only [ExpansionFacts.noSpoilAsserts] using none) _ mapped
      revert each
      cases row.instruction <;> simp [isSpoilAssert]

/-! ## The prover's sizing -/

/-- **The prover's sizing succeeds** (`derive_from_dimensions`) for a trace that starts from the
instance's initial state, is nonempty, ends in an explicit halt, fits the maximum trace length,
records only RAM addresses in Jolt's memory map, and whose instance has ordered verifier RAM
bounds.
Example: a 300-row trace ending in `jolt.success` pads to 512 rows.
Jolt at ff6fc6568: `crates/jolt-prover/src/config.rs` (`ProverConfig::derive_from_dimensions`). -/
theorem prover_config_some (joltInstance : JoltInstance SourceInstruction)
    (privateInputs : JoltPrivateInputs) (trace : Trace)
    (initialized : joltInstance.initial_state privateInputs = some trace.initialState)
    (nonempty : trace.rows.size ≠ 0)
    (endsInHalt : ∀ last ∈ trace.rows.back?, last.Halts)
    (fits : ∃ padded, ProverConfig.checkedTraceLength trace.rows.size = some padded ∧
      padded ≤ joltInstance.max_padded_trace_length.toNat)
    (inMap : ∀ r ∈ trace.rows,
      RowInMap trace.initialState.jolt_device.memory_layout.get_lowest_address.toNat r)
    (ramBounds : ∃ minimum maximum,
      joltInstance.verifier_ram_bounds = some (minimum, maximum) ∧ minimum ≤ maximum) :
    ∃ config, trace.prover_config joltInstance = some config := by
  let layout := trace.initialState.jolt_device.memory_layout
  obtain ⟨padded, paddedComputed, paddedFits⟩ := fits
  obtain ⟨touched, touchedComputed, touchedBound⟩ := JoltInstance.checked_touched_of_address_bounds
    (trace.rows.toList.filterMap (·.ram_address)) layout (by
      intro address member
      obtain ⟨r, hr, haddress⟩ := List.mem_filterMap.mp member
      exact ⟨TraceRow.ram_address_lt r address haddress,
        inMap r (Array.mem_toList_iff.mp hr) address haddress⟩)
  obtain ⟨minimum, maximum, bounds, ordered⟩ := ramBounds
  have layoutBuilt := (initial_state_device joltInstance privateInputs trace.initialState
    initialized).1
  unfold JoltInstance.verifier_ram_bounds at bounds
  rw [layoutBuilt] at bounds
  simp only [bind_some_iff, Option.some.injEq] at bounds
  obtain ⟨_, rfl, minSize, minimumComputed, maxSize, maximumComputed, result⟩ := bounds
  have pairEq : (minSize, maxSize) = (minimum, maximum) := Option.some.inj result
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj pairEq
  obtain ⟨start, finish, remapped, added, finishBound⟩ :=
    JoltInstance.verifier_ram_image_end_bounded joltInstance.program layout minSize maxSize
      minimumComputed maximumComputed ordered
  have sentinelFits : finish + 1 < 2 ^ 64 := by omega
  have totalBound : max (touched + 1) (finish + 1) ≤ 2 ^ 62 := by omega
  have roundedBound : 2 ^ Nat.clog 2 (max (touched + 1) (finish + 1)) ≤ 2 ^ 62 :=
    Nat.pow_le_pow_right (by decide) (Nat.clog_le_of_le_pow totalBound)
  have roundedFits : 2 ^ Nat.clog 2 (max (touched + 1) (finish + 1)) < 2 ^ 64 := by omega
  have ramComputed : ProverConfig.checkedRamSize trace.execution_dimensions layout
      (min_bytecode_address joltInstance.program.memory_init)
      (program_image_len_words joltInstance.program.memory_init) =
      some (2 ^ Nat.clog 2 (max (touched + 1) (finish + 1))) := by
    simp only [ProverConfig.checkedRamSize, bind_some_iff]
    refine ⟨touched, touchedComputed, start, remapped, finish, added, finish + 1, ?_, ?_⟩
    · simp only [MemoryLayout.checkedAdd, ite_eq_left sentinelFits]
    · simp only [JoltConstraints.VerifierSizes.checkedNextPowerOfTwo, ite_eq_left roundedFits]
  have halt : trace.execution_dimensions.trace_length ≠ 0 ∧
      trace.execution_dimensions.ends_in_halt = true := by
    refine ⟨nonempty, ?_⟩
    obtain ⟨last, hlast⟩ : ∃ last, trace.rows.back? = some last :=
      ⟨_, by rw [Array.back?_eq_getElem?]; exact Array.getElem?_eq_getElem (by omega)⟩
    show trace.rows.back?.any _ = true
    rw [hlast]
    exact endsInHalt last hlast
  have lengthComputed : ProverConfig.checkedTraceLength trace.execution_dimensions.trace_length =
      some padded := paddedComputed
  refine ⟨{ trace_length := padded, ram_K := 2 ^ Nat.clog 2 (max (touched + 1) (finish + 1)) }, ?_⟩
  have guardHalt : (guard (trace.execution_dimensions.trace_length ≠ 0 ∧
      trace.execution_dimensions.ends_in_halt = true) : Option Unit) = some () := by
    unfold guard
    exact ite_eq_left_of_eq_true _ _ (eq_true halt)
  have guardFits : (guard (padded ≤ joltInstance.max_padded_trace_length.toNat) : Option Unit) =
      some () := by
    unfold guard
    exact ite_eq_left_of_eq_true _ _ (eq_true paddedFits)
  unfold Trace.prover_config ProverConfig.deriveFromDimensions
  rw [guardHalt]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [lengthComputed]
  simp only [Option.bind_some]
  rw [ramComputed]
  simp only [Option.bind_some]
  rw [guardFits]
  rfl

/-! ## The run's length -/

/-- The number of Jolt rows of the image row at Sail's `PC` (0 if there is none).
Example: at a DIV, the rows of DIV's expansion. -/
def rowCountAt (program : Rv64ProgramImage SourceInstruction) (s : SailState) : Nat :=
  match s.regs.get? Register.PC with
  | some pc => (((rowAt program pc).bind expand_instruction).map List.length).getD 0
  | none => 0

/-- **The number of Jolt rows of a Sail run**: the rows of the image rows at the states
`run 0, ..., run (n - 1)`. Jolt's trace of a run that halts at `run m` has
`sailRowCount program run (m + 1)` rows, before padding: the halt counts one row.
Example: a run of an ADDI that halts at `jolt.success` has two rows. -/
def sailRowCount (program : Rv64ProgramImage SourceInstruction) (run : Nat → SailState)
    (n : Nat) : Nat :=
  ((List.range n).map fun k => rowCountAt program (run k)).sum

/-- A block that runs from a state related to Sail's has as many rows as the image row at Sail's
`PC`.
Example: a DIV block at Sail's DIV. -/
theorem Block.rowCount_eq {program : Rv64ProgramImage SourceInstruction} {b : Block}
    (runs : b.Runs program) {s : SailState} (hpre : Related b.pre s) :
    b.rowCount = rowCountAt program s := by
  unfold rowCountAt Block.rowCount
  rw [hpre.pc_eq_nextPC runs.continues]
  simp only [runs.at_row, Option.bind_some]

/-- The output bytes depend on the device only through its memory layout.
Example: a device after a panic reads the same output bytes as the initial device. -/
theorem outputsOf_congr {d₁ d₂ : JoltDevice} (h : d₁.memory_layout = d₂.memory_layout)
    (mem : Std.ExtHashMap Nat (BitVec 8)) : d₁.outputsOf mem = d₂.outputsOf mem := by
  unfold JoltDevice.outputsOf
  rw [h]

end WholeRun

open WholeRun in
/-- **Completeness from Sail.** Let Sail run from `sailInit` of the instance's initial state
`init` through the states `run 0, ..., run n`, one `try_step` per step, and reach an explicit
halt of kind `kind` at `run n`. If Jolt follows every step of the run and the run fits Jolt's
limits, then Jolt's tracer has an honest trace from `init` with one row per Jolt row of the run
(the halt included) and the run's outputs and panic flag, its rows pass their assertions, the
prover's sizing succeeds (`derive_from_dimensions`), and the witness the prover builds from the
trace satisfies `AllConstraints`, with the untrusted-advice block of the initial RAM as the
committed advice.

Premises, by class:
* the instance: `initialized` (`init` is Jolt's initial state for `privateInputs`), `accepted`
  (Jolt's preprocessing builds the bytecode), `valid` (`validate_inputs`), `ramBounds` (the
  verifier's RAM bounds exist and are ordered), `setupSized` (the maximum padded trace length is
  at most `2^63`, as for `JoltInstance.completeness`);
* the platform, as for soundness: `hdecoded` (`DecodedFrom`, the program is decoded from the
  ELF's sections);
* the run: `start` and `steps` (a run of `try_step` from `sailInit init`);
* termination: `stops` (Sail is at an explicit halt of kind `kind` at `run n`, `SailHalted`).
  Jolt runs the halt itself (`Block.halt_runs`). No earlier step is at a halt, because every
  step before it is a RISC-V instruction other than EBREAK (`JoltStep.not_ebreak`);
* length: `fits` (the run's row count, padded, fits `max_padded_trace_length`);
* Jolt follows the run (`JoltFollows`): at every step before the halt, Jolt runs a block from the
  related state (`Block.Runs`), the block's RAM accesses lie in Jolt's memory map
  (`Block.AccessesInMap`), and the block's source is a RISC-V instruction other than EBREAK
  (`BlockConforms`). This premise covers Jolt's tracer not faulting where Sail does not;
* the claim: `claimsOutputs` (the instance claims the run's output bytes, trailing zero bytes
  dropped) and `claimsPanic` (the instance's panic flag is the halt kind's).

The conclusion inherits the gaps of `JoltInstance.completeness`.
`docs/whole-run-theorem.md` lists what the theorem does not say.

For example, a guest that writes its input's sum to the output region and ends in
`jolt.success` has a Sail run that stops at the halt, and Jolt's witness for that run satisfies
`AllConstraints`. -/
theorem JoltInstance.sail_completeness {F : Type} [Field F]
    (joltInstance : JoltInstance SourceInstruction)
    (privateInputs : JoltPrivateInputs) {init : SailJoltState}
    (initialized : joltInstance.initial_state privateInputs = some init)
    (accepted : joltInstance.bytecode.isSome) (valid : joltInstance.validate_inputs = true)
    (ramBounds : ∃ minimum maximum,
      joltInstance.verifier_ram_bounds = some (minimum, maximum) ∧ minimum ≤ maximum)
    (setupSized : joltInstance.max_padded_trace_length.toNat ≤ 2 ^ 63)
    {elf : ElfSections} (hdecoded : joltInstance.program.DecodedFrom elf)
    (run : Nat → SailState) (n : Nat) (start : run 0 = sailInit init)
    (steps : ∀ k < n, ∃ v, try_step 0 false (run k) = .ok v (run (k + 1)))
    (kind : JoltHaltKind) (stops : SailHalted joltInstance.program (run n) kind)
    (fits : ∃ padded,
      ProverConfig.checkedTraceLength (sailRowCount joltInstance.program run (n + 1)) =
        some padded ∧ padded ≤ joltInstance.max_padded_trace_length.toNat)
    (follows : JoltFollows joltInstance.program
      init.jolt_device.memory_layout.get_lowest_address.toNat run n)
    (claimsOutputs : trimTrailingZeros (init.jolt_device.outputsOf (run n).mem) =
      trimTrailingZeros joltInstance.outputs)
    (claimsPanic : joltInstance.panic = (kind == JoltHaltKind.panic)) :
    ∃ (trace : HonestTrace joltInstance privateInputs) (config : ProverConfig)
      (proverAccepts : trace.prover_config joltInstance = some config),
      trace.initialState = init ∧
      trace.rows.size = sailRowCount joltInstance.program run (n + 1) ∧
      trace.matches_outputs joltInstance ∧ trace.SpoilAssertsPass ∧
      JoltConstraints.AllConstraints joltInstance
        (JoltConstraints.adviceBlockWords trace.initialState.jolt_device.memory_layout
          (TraceWitness.initialRamWord trace))
        (HonestTrace.honestWitness (F := F) (trace.witness_params config proverAccepts) trace) := by
  let program := joltInstance.program
  let lowest := init.jolt_device.memory_layout.get_lowest_address.toNat
  have start' : RunRel program init (run 0) := by
    rw [start]
    exact RunRel.ofInitialized initialized
  obtain ⟨blocks, len, props, chain, first, endRel, -, each⟩ :=
    blocks_of_run hdecoded start' (MisaC.initial initialized) steps follows n le_rfl
  -- The halt block.
  obtain ⟨hb, hbPre, hbRuns, hbEnds, hbSource, r, hbExpand, hbInstr⟩ :=
    halt_block endRel.1 stops
  let all := blocks ++ [hb]
  have allRuns : ∀ b ∈ all, b.Runs program := by
    intro b hb'
    rcases List.mem_append.mp hb' with hb' | hb'
    · exact (props b hb').1
    · rw [List.mem_singleton] at hb'
      subst hb'
      exact hbRuns
  have allChain : all.IsChain (fun b c => b.post = c.pre) := by
    refine List.IsChain.append chain (List.isChain_singleton hb) ?_
    intro x hx y hy
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hy
    rw [hbPre]
    show x.post = (blocks.getLast?.map (·.post)).getD init
    rw [hx]
    rfl
  have allFirst : ∀ f ∈ all.head?, f.pre = init := by
    intro f hf
    cases blocks with
    | nil =>
      simp only [all, List.nil_append, List.head?_cons, Option.mem_def,
        Option.some.injEq] at hf
      subst hf
      rw [hbPre]
      rfl
    | cons x xs =>
      simp only [all, List.cons_append, List.head?_cons, Option.mem_def,
        Option.some.injEq] at hf
      subst hf
      exact first _ rfl
  have firstOk : ∀ f ∈ all.head?, f.row.address = program.entry_address ∧ f.pre = init := by
    intro f hf
    have pre := allFirst f hf
    refine ⟨?_, pre⟩
    have cont := (allRuns f (List.mem_of_mem_head? hf)).continues
    rw [pre, initialized_nextPC initialized] at cont
    exact (Option.some.inj cont).symm
  have lastAll : all.getLast? = some hb := by simp [all]
  have stopsOk : ∀ l ∈ all.getLast?, l.EndsInHalt := by
    intro l hl
    rw [lastAll] at hl
    cases hl
    exact hbEnds
  have noHaltOk : ∀ b ∈ all.dropLast, ¬ b.EndsInHalt := by
    intro b hb'
    simp only [all, List.dropLast_concat] at hb'
    obtain ⟨-, -, ⟨i, hrow⟩, notEbreak⟩ := props b hb'
    exact not_endsInHalt_of_riscv (props b hb').1 i hrow
      (fun ebreak => notEbreak (by rw [hrow, ebreak]))
  obtain ⟨bytecode, expanded⟩ : ∃ bytecode, expand_program program = some bytecode := by
    cases h : expand_program program with
    | none =>
      unfold JoltInstance.bytecode at accepted
      simp [program, h] at accepted
    | some value => exact ⟨value, rfl⟩
  obtain ⟨trace, initEq, size, lastFacts, members⟩ := HonestTrace.ofBlocks initialized
    accepted valid expanded all (by simp [all]) allRuns allChain firstOk stopsOk noHaltOk
  -- The final state.
  obtain ⟨lastRow, hlastRow⟩ : ∃ r, trace.rows.back? = some r :=
    ⟨_, by
      rw [Array.back?_eq_getElem?]
      exact Array.getElem?_eq_getElem (by have := trace.nonempty; omega)⟩
  obtain ⟨lastPost, -⟩ := lastFacts lastRow hlastRow hb lastAll
  have back : trace.rows.back?.map (·.postState) = some hb.post := by
    rw [hlastRow, Option.map_some, lastPost]
  obtain ⟨memEq, layoutEq, -, -, panicEq⟩ := Block.halt_post hbRuns kind hbSource
  have hbLayout := (chain_layout program all init allChain allRuns allFirst hb
    (by simp [all])).1
  have outputsMatch : trace.matches_outputs joltInstance := by
    rw [trace.matches_outputs_final hb.post back]
    refine ⟨?_, ?_⟩
    · have rel : Related hb.pre (run n) := by rw [hbPre]; exact endRel.1
      have finalOutputs : hb.post.jolt_device.outputsOf hb.post.sail.mem =
          init.jolt_device.outputsOf (run n).mem := by
        rw [outputsOf_congr (layoutEq.trans hbLayout), memEq,
          ← outputsOf_congr hbLayout, ← rel.outputs, outputsOf_congr hbLayout]
      rw [finalOutputs]
      exact claimsOutputs
    · rw [panicEq, claimsPanic]
  -- Assertions.
  have spoil : trace.SpoilAssertsPass := by
    intro row hrow lhs rhs imm hinstr himm
    exfalso
    obtain ⟨b, hb', ⟨segment, emits, member⟩, -⟩ := members row hrow
    have clean : isSpoilAssert trace.bytecode[row.rowIndex].instruction = false := by
      rcases List.mem_append.mp hb' with hb' | hb'
      · obtain ⟨-, -, ⟨i, hrowi⟩, -⟩ := props b hb'
        exact riscv_no_spoil b.row segment emits i hrowi _ member
      · rw [List.mem_singleton] at hb'
        subst hb'
        rw [hbExpand] at emits
        cases emits
        rw [List.mem_singleton] at member
        rw [member, hbInstr]
        cases kind <;> rfl
    rw [hinstr] at clean
    simp only [isSpoilAssert, bne_eq_false_iff_eq] at clean
    exact himm clean
  -- The run's length.
  have rowSum : (all.map Block.rowCount).sum = sailRowCount program run (n + 1) := by
    unfold sailRowCount
    rw [List.range_succ, List.map_append, List.sum_append, List.map_append, List.sum_append]
    congr 1
    · congr 1
      apply List.ext_getElem (by simp [len])
      intro k h1 h2
      simp only [List.getElem_map, List.getElem_range]
      simp only [List.length_map] at h1
      exact Block.rowCount_eq (props _ (List.getElem_mem h1)).1 (each k h1).1
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      rw [Block.rowCount_eq hbRuns (by rw [hbPre]; exact endRel.1)]
  -- RAM accesses.
  have inMap : ∀ row ∈ trace.rows,
      RowInMap trace.initialState.jolt_device.memory_layout.get_lowest_address.toNat row := by
    intro row hrow
    obtain ⟨b, hb', -, access⟩ := members row hrow
    have initEq' : trace.initialState = init := initEq
    rw [initEq']
    apply access
    rcases List.mem_append.mp hb' with hb' | hb'
    · exact (props b hb').2.1
    · rw [List.mem_singleton] at hb'
      subst hb'
      intro segment emits states _ _ k hk address haddress
      rw [hbExpand] at emits
      cases emits
      have k0 : k = 0 := by simp at hk; omega
      subst k0
      simp only [List.getElem_cons_zero, hbInstr] at haddress
      cases kind <;> simp [haltInstr, TraceWitness.ramAccessAddress] at haddress
  obtain ⟨config, proverAccepts⟩ := prover_config_some joltInstance privateInputs trace.toTrace
    trace.initialized (by have := trace.nonempty; omega) trace.stops (by
      have size' : trace.toTrace.rows.size = (all.map Block.rowCount).sum := size
      rw [size', rowSum]
      exact fits) inMap ramBounds
  exact ⟨trace, config, proverAccepts, initEq, size.trans rowSum, outputsMatch, spoil,
    JoltInstance.completeness joltInstance privateInputs trace outputsMatch spoil config
      proverAccepts setupSized⟩
