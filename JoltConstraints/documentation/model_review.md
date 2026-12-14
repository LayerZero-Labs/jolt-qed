---
title: Jolt model in Lean, open issues
updated: 2026-12-11
rust: 504dd78a2e99b1e2e641ab523e9258a45f086350
lean_head: b3928346
---

# Open issues

Quang Dao's re-pin of the constraints to Jolt `ff6fc6568` (PR #73) is in this branch at `85652fdb`, without its whole-run layer, adapted to this branch's bytecode model and checked against Jolt `504dd78a2`.
`lake build` succeeds, and `JoltInstance.soundness` and `JoltInstance.completeness` depend only on `propext`, `Classical.choice` and `Quot.sound`.
The soundness theorem takes no temporary program restriction: the three flag-word restrictions, `tracerAddressChecks` and `hostCallsSucceed` are all removed, and so is the `TemporaryRestrictions` structure.
`hostCallsSucceed` became unnecessary because the bytecode HostIO model is total, as Jolt's tracer is at this pin: an invalid event or a rejected guest read is ignored, and every call retires (`InstructionFrame.execHostIO_result`).
The selected RAM word's address and protected-value checks follow from the pinned constraints.
Both requested RAM-history completeness theorems are proved with unchanged statements.
The three #1949 obligations are proved since 2026-11-25: honest memory rows never wrap their effective address (`HonestTrace.access_noWrap`, `theorems/Completeness/Helpers/AddressWindow.lean`), and `JoltInstance.completeness` has no `sorry`.
Initialization uses the shared byte map.
The whole-run layer is in this branch as `JoltInstance.sail_soundness` (`theorems/SailSoundness/Statement.lean`).
Neither `JoltConstraints/` nor `JoltBytecode/` has a `sorry`.

This file lists what the theorems rest on that is not proved: Jolt issues, assumptions, owed proofs and gaps in the model.
Two earlier milestones keep their revisions: `JoltInstance.soundness` was first proved at Lean HEAD `7096dca`, under temporary restrictions that the re-pin removed ([2026-10-23 status](../../methods/soundness.md#top-level-status-on-2026-10-23)), and again after the Step 4 migration on top of `e299498` ([2026-11-03 state](../../methods/soundness.md#current-state-2026-11-03)).
The latest check of the soundness statement against Jolt's code is `reports/2026-10-29-soundness-statement-audit.md`.

**Jolt pin:** `504dd78a2e99b1e2e641ab523e9258a45f086350`, since 2026-11-27.
Between `ff6fc6568` and `504dd78a2` no modelled code changes, except the verifier's `entry_instruction`, whose new checks the model's entry guards already imply.
The pin before `ff6fc6568` was `c97e93004fbf804409f0374fe8457c8f1562ce71`, the merge of a16z/jolt#2250.
The earlier constraint migration targeted `c6703570`, then `c97e9300`.
The current migration also models the shared-memory and halt-end changes at `ff6fc6568`.
The previous pin was `5def437f`.
Older findings below keep the revision at which they were established.

The completeness theorem is `JoltInstance.completeness` (`theorems/Completeness/completeness.lean`): for every instance and every honest trace that meets the three conditions of `JoltInstance.InLanguage` (`language.lean`) with Jolt's prover config `config`, and whose maximum padded trace length is at most `2^63`, the honest witness at Jolt's own sizes (`HonestTrace.witness_params`) satisfies `AllConstraints`, with the words of the untrusted-advice block of the run's initial RAM as the committed words (`adviceBlockWords`).
The earlier existential form, some committed untrusted-advice words and some witness, is `JoltInstance.completeness_someWitness`, proved from it by unpacking `InLanguage`.
Its workhorse is `HonestTrace.allConstraintsOnBytes_prover_sizes` (`theorems/Completeness/All.lean`), and `allConstraints_of_onBytes` (`theorems/untrusted_advice_block.lean`) turns its byte relation into `AllConstraints`.
`Trace.prover_config` models Jolt's checked sizing policy, and `HonestTrace.witness_params` takes its trace length and RAM size.
The models of Jolt's prover RAM size (`ProverConfig.checkedRamSize`) and Jolt's verifier maximum (`VerifierSizes.maxRamSize`) follow [a16z/jolt#2250](https://github.com/a16z/jolt/pull/2250), which made the fix that #1951 item 4 proposes, `touched + 1` and `div_ceil(8)`, so `HonestTrace.prover_config_holds_highest_slot` is proved; see `reports/2026-11-03-ram-k-fix-experiment.md`.

**Source-language scope.** Completeness and soundness cover programs represented by `SourceInstruction`: the modeled RISC-V instructions and the listed Jolt custom instructions at opcode `0x5B`.
Jolt's inline/precompile opcodes `0x0B` and `0x2B`, including the SHA-256 and Keccak inlines, and its field-inline opcode `0x7B` are outside this type.
The SDK's `field_to_limbs!` and `field_from_limbs!` conversions emit `0x7B` instructions.
A guest containing these instructions is outside the theorems' scope by construction.
This restriction is recorded in [`expansion_helpers.lean`](../translation/expansion_helpers.lean); it is not an additional premise or a verifier check.

`AllConstraints joltInstance untrustedAdvice witness` binds the constraint data to the instance through `ConstraintContext` (`constraint_context.lean`).
Bytecode, initial RAM outside the untrusted-advice block, public I/O and the entry slot cannot be chosen independently of the instance.
Untrusted advice is prover-chosen, and Jolt's verifier holds only a commitment to it, so `untrustedAdvice index` is an arbitrary field element.
It is the initial value of word `index` of the untrusted-advice block (`committedInitialValue`), as in `ram_val_check_advice_block` (`crates/jolt-verifier/src/stages/stage4/ram_val_check.rs`).
The block starts at the remapped word of `untrusted_advice_start` and holds `max_untrusted_advice_size / 8` words.
Trusted advice is part of the instance.
Jolt's verifier also holds a commitment to it, and we model its contents as packed bytes.
Both contribute to initial RAM without being public I/O.
The soundness proof goes through the byte relation `AllConstraintsOnBytes`, where the untrusted advice is bytes as Jolt's tracer receives them.
`JoltConstraints.Soundness.UntrustedAdvice.allConstraintsOnBytes_of_allConstraints` reduces `AllConstraints` to it.
The context also checks the instance's input/output sizes and lowest address, the padded trace length, the bytecode domain, and the verifier's RAM bounds.
`ConstraintEquations` is the underlying equation bundle over those data.

## Upstream issues

Jolt issues that stop a completeness proof.
If one is still open when the main proofs pass, escalate it.

| Issue | What breaks | In our model |
|---|---|---|
| [#1949](https://github.com/a16z/jolt/issues/1949) | Address sums that wrap break (01), floor-row addition in (08), and ShiftData right-input equality in (11) | Not an issue for honest traces: the tracer accepts an address only in `[0x40000000, 2^63 + 2^31)` and every offset is a sign-extended 12-bit value, so no retired row wraps. (01) and the two honest-row address-bound lemmas are proved since 2026-11-25 (`HonestTrace.access_noWrap`, `HonestTrace.shiftData_store`) |
| [#1951](https://github.com/a16z/jolt/issues/1951) item 1 | The old device model synthesized a termination word in final RAM | The shared-memory pin removes that word; (38) is proved at `ce5f298` |
| [#1950](https://github.com/a16z/jolt/issues/1950), [#1951](https://github.com/a16z/jolt/issues/1951) item 2 | The old device ignored termination stores | Shared memory retains every accepted store; (37) is proved at `ce5f298`, and `Represents.finalRam` compares every word |
| [#1951](https://github.com/a16z/jolt/issues/1951) item 3 | A load from a nonzero address below the lowest address: at the earlier pin the tracer ran it and only the checked prover configuration rejected it | Resolved at `ff6fc6568`: the tracer's MMU panics on a load below the lowest address (`IoUnderflow`), on any other access below RAM outside the I/O region (`UnmappedDevice`), and on any access at or above the end of the padded RAM backing (`BeyondRamDomain`) (`tracer/src/emulator/mmu.rs:133-143, 269-283`). The checked prover configuration also rejects such runs |
| [#1951](https://github.com/a16z/jolt/issues/1951) item 4 | `ram_K` is one slot too small when the highest touched slot is a power of two (`bug-report/ram-k-off-by-one/`). The verifier's maximum is also one word short: `compute_max_ram_k` rounds `total_bytes / 8` down. When `heap_end` is not a multiple of 8 (`program_size` is not rounded), a program may access the word that straddles `heap_end`, and an honest run that does so gets no proof. The issue proposes `touched + 1` together with `div_ceil(8)` | Fixed in Jolt by [a16z/jolt#2250](https://github.com/a16z/jolt/pull/2250), merged at the pin `c97e9300`: `ProverConfig.checkedRamSize` rounds `touched + 1` and `VerifierSizes.maxRamSize` rounds `(totalBytes + 7) / 8`, as the issue proposes; completeness uses these sizes. `HonestTrace.prover_config_holds_highest_slot` (the highest touched word is below `ram_K`) and the verifier's RAM bounds (`HonestTrace.witness_params_ram_bounds`) are both proved, since every access starts below `heap_end`, so `touched + 1 ≤ ⌈(heap_end - lowest) / 8⌉` (`HonestTrace.highest_ram_slot_lt_heap_end`) |
| [#1951](https://github.com/a16z/jolt/issues/1951) item 5 | Jolt's tracer loads fewer ELF sections into RAM than preprocessing does | Open. Lean uses preprocessing's `memory_init` for both (`initialRam`, `program.lean`); see "ELF sections and `tohost`" under "Gaps in our model" and finding 3 of the 2026-10-29 report |

## Shared memory and halt claims

At `ff6fc6568`, input, advice, output and ordinary RAM bytes all belong to `sail.mem`.
`JoltDevice` retains the layout and the CPU's panic claim.
Protected stores succeed when the affected bytes preserve their old values, including stores into code, input, advice and canary words.
`Layer5/SharedMemoryChecks` derives the selected row's address and protected-value checks from the RAM constraints.
The soundness theorem therefore takes no `tracerAddressChecks` restriction, and the `TracerAddressChecks` predicate no longer exists.

A valid proof ends at an explicit success or panic halt row.
Row 21 binds the public panic claim to that kind.
`Layer7/Stopping` now checks this argument for either claim, without termination or panic memory words.
The three flag-word restriction fields and their definition modules have been removed.
The soundness assembly covers both claims.
The whole-run layer, `JoltInstance.sail_soundness`, relates Jolt's run to Sail's, and Sail's run stops at a halt whose kind matches the public panic claim.

## Assumptions

Premises or fields of the final theorems, with their source or reason.

| Assumption | Where | Why |
|---|---|---|
| The field's characteristic exceeds `2^128 - 2^64` | `JoltField F`, soundness premise `joltField` | Ari, 2026-10-10: the relation must distinguish full 128-bit lookup addresses. On 2026-11-10 the premise was weakened from `2^128` so Akita's `p = 2^128 - 1780711455` (Jolt's production field since a16z/jolt#2403) satisfies it; below characteristic `2^128` constraint (63), Akita's address guard, keeps identity-RAF addresses below `2^128 - 2^64`. BN254 also satisfies it. PCS security is outside this work |
| The maximum padded RAM region satisfies `lowest + 8 * maxRamSize ≤ 2^64` | No longer an assumption: `JoltInstance.ramRegionFits` (`theorems/Soundness/Layer3/Layout.lean`) proves it for every instance, because the verifier's maximum `MemoryLayout::max_ram_k` at `ff6fc6568` rejects any layout that breaks it. `JoltInstance.SoundnessAssumptions`, which held only this field, was removed on 2026-11-25 | Approved by Ari, 2026-10-10, as a premise |
| A program is never empty: its memory image loads at least one byte | No longer an assumption: `HonestTrace.prover_config_image_nonempty` derives `Rv64ProgramImage.ImageNonempty`. Jolt's prover at `ff6fc6568` rejects an empty trace (`TraceDoesNotEndInHalt` in `derive_from_dimensions`), and a program with an instruction loads that instruction's bytes (the image field `Rv64ProgramImage.instruction_loaded`) | a16z, by phone, 2026-10-08. At the earlier revision Jolt's prover traced an empty ELF, picked `ram_K = 4`, and only Jolt's verifier rejected that size (`bug-report/verifier-ram-minimum/`). `JoltInstance.CompletenessAssumptions`, which held only this field, was removed on 2026-11-25 |
| A program does not change its own code ([#1952](https://github.com/a16z/jolt/issues/1952)) | Proved. Jolt's tracer at `504dd78a2` rejects every store that changes a code byte (`assert_write_protected_store`), and the run invariant `JoltRunInvariant` (`theorems/SailSoundness/WholeRun.lean`) keeps every code byte of the initial state | a16z, 2026-10-07. The unused premise `codeUnchanged` was removed from soundness on 2026-11-03 with Ari's approval |
| A run uses no RAM 2 GiB or more above `RAM_START` (`bug-report/final-ram-over-2gib/`) | No longer an assumption: a16z/jolt#2509 (in `ff6fc6568`) removed the branch of `final_ram_state` that filed bytes 2 GiB or more above `RAM_START` at the wrong address, and `TraceWitness.finalRamWord` models the fixed code, which puts every byte at its own address | a16z, 2026-10-07 |
| The maximum padded trace length is at most `2^63` | Completeness premise `setupSized` (`JoltInstance.completeness`, `JoltInstance.completeness_someWitness`, `HonestTrace.allConstraintsOnBytes_prover_sizes`) | Added on 2026-11-25, when `VerifierSizes.dorySetupLogN` became `Option`. Jolt's default Dory setup (`setup_total_vars`, `crates/jolt-prover/src/dory/preprocessing.rs:196-210`) rounds the maximum with `next_power_of_two`, which overflows `usize` above `2^63`; there is then no setup, and `JoltInstance.one_hot_fits_setup` fails. Soundness needs no such premise |
| No spoil assert fails | `Trace.SpoilAssertsPass`, part of `JoltInstance.InLanguage` | Part of L, not a premise (Ari, 2026-10-15): a spoiled run is meant to have no proof (`jolt-platform/src/spoil.rs`) |
| The prover's sizing succeeds (`derive_from_dimensions`) | `(trace.prover_config joltInstance).isSome`, part of `JoltInstance.InLanguage` | Part of L, not a premise (Ari, 2026-10-15): Jolt's prover refuses other traces (`ProverConfig::derive_from_dimensions`). Jolt's prover can still refuse a trace that passes sizing: stage 0 returns `ProverError::Unsupported` when an advice grid is wider than the main commitment grid (`crates/jolt-prover/src/dory/stages/stage0.rs:134-156`). `InLanguage` does not include that guard. `JoltInstance.completeness` takes the accepted config `config` and uses Jolt's sizes, modeled with the fix of [#1951](https://github.com/a16z/jolt/issues/1951) item 4 from [a16z/jolt#2250](https://github.com/a16z/jolt/pull/2250) |

The SC.W and SC.D restriction `noStoreConditional`, which no proof used after a16z/jolt#2039, was removed on 2026-11-03 with Ari's approval.

The premise `pcNoWrap`, that no instruction's next PC passes 2^64, was removed from both theorems on 2026-11-05 with Ari's approval.
Since a16z/jolt#2129, Jolt's ELF decoder (`decode_elf` in `crates/jolt-program/src/image/elf.rs`) rejects any program that breaks it, so it is now the image field `Rv64ProgramImage.next_pc_no_wrap` in `program.lean`.

The premise `imageNonempty`, that the program's memory image loads at least one byte, was removed from completeness on 2026-11-25.
Jolt's prover rejects an empty trace, every trace row runs a row of the expanded bytecode, and `decode_elf` emits an instruction only from a nonzero halfword of a loaded section. `HonestTrace.prover_config_image_nonempty` combines the three, with the last as the image field `Rv64ProgramImage.instruction_loaded`.

## Proofs owed

**Soundness.** At Lean HEAD `7096dca`, `JoltInstance.soundness` (`theorems/Soundness/soundness.lean`) had no `sorry`.
On 2026-10-23, `lake build JoltBytecode JoltConstraints` passed (8,832 jobs) and `#print axioms JoltInstance.soundness` listed only `propext`, `sys_enable_experimental_extensions`, `Classical.choice` and `Quot.sound`.
On 2026-11-03, with the Step 4 changes on top of `e299498`, `lake build JoltConstraints` passed against the migrated model (8,837 jobs), and `#print axioms JoltInstance.soundness` lists the same four axioms and no `sorryAx`.
No soundness proof has a `sorry`, and no blocker lemma was staged.
Since 2026-12-11 `JoltInstance.soundness` takes the untrusted-advice words as field elements.
It is proved from `JoltInstance.soundness_onBytes` through `allConstraintsOnBytes_of_allConstraints` (`theorems/Soundness/UntrustedAdvice/Bytes.lean`), with no `sorry` and no `bv_decide`.
Since the Sail model was regenerated with the Jolt hart patch, `sys_enable_experimental_extensions` is a definition, not an axiom, and `#print axioms JoltInstance.soundness` lists only `propext`, `Classical.choice` and `Quot.sound`.
The proof's structure is in `methods/soundness.md`, "The argument in brief".
See the [Step 4 report](../../reports/2026-11-03-constraints-migration-soundness.md).

**Completeness.** On 2026-11-03 (Step 5), `JoltInstance.completeness` states that the honest witness at the sizes Jolt's prover picks satisfies `AllConstraints`; the earlier existential statement is `JoltInstance.completeness_someWitness`.
On that date `#print axioms` for both listed `propext`, `sorryAx`, `Classical.choice` and `Quot.sound`. Since 2026-11-25 neither theorem has a `sorry`. `sys_enable_experimental_extensions` has been a definition, not an axiom, since the Sail model was regenerated with the Jolt hart patch.
`lake build JoltConstraints.theorems.Completeness` and `lake build JoltConstraints.theorems.Completeness.completeness` pass.
The three #1949 completeness gaps recorded in the [Step 2 report](../../reports/2026-11-03-constraints-migration-completeness.md) and the [Step 5 report](../../reports/2026-11-03-completeness-jolt-prover.md) are proved since 2026-11-25, as the table below records.
The #1951 item 4 lemma `HonestTrace.prover_config_holds_highest_slot` is proved under the fix of [a16z/jolt#2250](https://github.com/a16z/jolt/pull/2250) ([experiment report](../../reports/2026-11-03-ram-k-fix-experiment.md)).
The verifier's RAM bounds at Jolt's sizes, `HonestTrace.witness_params_ram_bounds` (`theorems/Completeness/Helpers/VerifierSizes.lean`), are proved, including that both bounds compute.

| Theorem | What it needs |
|---|---|
| (01) `honestWitness_ramAddrEqRs1PlusImmMinusLookupIfLoadStore` (`theorems/Completeness/RamAddrEqRs1PlusImmMinusLookupIfLoadStore.lean`) | proved on 2026-11-25 from `HonestTrace.access_noWrap` |
| (08) `HonestTrace.floorAccess_address_nonneg` (`theorems/Completeness/RightLookupAdd.lean`) | proved on 2026-11-25 from `HonestTrace.access_noWrap` |
| (11) `HonestTrace.shiftData_address_noWrap` (`theorems/Completeness/RightLookupEqRightInputOtherwise.lean`) | proved on 2026-11-25: the floor store two rows later has the same base and offset (`HonestTrace.shiftData_store`) and does not wrap |

Both RAM-history completeness theorems, (37) and (38), are proved at the shared-memory pin; the flag-word bugs no longer apply.

No `bv_decide` remains in `JoltBytecode` or `JoltConstraints`; all 21 uses were replaced on 2026-10-23.

### Bytecode

`JoltBytecode/` has no `sorry`.
At Lean HEAD `7096dca` it had seven: ECALL, EBREAK, LR.W, SC.W, LR.D and SC.D in the dispatcher, and MRET's exception-handler postlude.
MRET, LR/SC and ECALL are now proved; ECALL is stated against Sail's `execute_ECALL` followed by the trap entry of `try_step` (`InstructionEquivalence/Instructions/System/Ecall.lean`).
EBREAK has no Sail counterpart, because Jolt halts where Sail traps.
The dispatcher `equivalenceStatement_holds` (`JoltBytecode/RiscvInstruction.lean`) excludes it, and the whole run stops at EBREAK as its panic halt without executing it.

Do not weaken a main statement to close a gap.

### Whole run

`JoltInstance.sail_soundness` (`theorems/SailSoundness/Statement.lean`) assumes `SailDecodesProgram` (`theorems/SailSoundness/Hypotheses.lean`).
It says that Sail decodes the bytes of each program row to that row's instruction.
It stays an assumption.
We are humans and AI translating Rust to Lean, so this is not a real theoretical guarantee.
Our Lean type-checks, but the translation from Rust to Lean is not principled.
So even if the theorems pass, a decoding proof would say that there is a decoder that is correct, not that Jolt's decoder is correct.
The same applies to the constraints, but we still need to prove as a mathematical fact that the constraints are enough.

### Existing tactic debt

These are source debt, not permission to add such tactics or raise limits during repair.
- The obsolete `DeviceMemoryObstruction.lean` and its root import are deleted during the re-pin.
  This removes its two pre-existing executable kernel-decision commands; the harness regex also matches those deleted diff lines, as recorded in the re-pin report.
- No raised limits remain in `JoltBytecode/` or `JoltConstraints/` (2026-11-09); the generated model's remaining declaration-local limits are listed in `reports/2026-11-24-pr71-trusted-model-changes.md`.
- No executable `bv_decide` use remains in `JoltBytecode/` or `JoltConstraints/`; the only textual match is a comment in `theorems/Soundness/Layer4/Interleave.lean:19`.

### Constraints migration (2026-11-03)

Steps 1–3 targeting `c6703570` are committed through `e299498`.
Completeness builds with its six listed gaps, including the two approved honest-row address-wrap obligations.
Step 3 extends `TracerAddressChecks` to floor loads and stores at their containing doubleword.
Step 4 repairs input routing, ShiftData, retired alignment helpers, plain-row classifiers, stall flags and replay-address preservation.
It classifies LD/SD and the floor rows once by width (`theorems/Soundness/Layer5/MemoryRows.lean`) and proves every memory step over that classification.
Ari approved on 2026-11-03 extending `PanicStoresOne`, `TerminationThenStall`, `StoresPanicAt` and `StoresTerminationAt` to the floor rows; no other restriction changed.
The main theorem, `InLanguage`, assumptions and completeness files are unchanged by Step 4.
The eleven migration items are in [constraints.md](constraints.md#migration-outline).
See the [Step 4 report](../../reports/2026-11-03-constraints-migration-soundness.md).
Step 5 restates `JoltInstance.completeness` at Jolt's own sizes and adapts every corrected-size helper to them; see the [Step 5 report](../../reports/2026-11-03-completeness-jolt-prover.md).

### Cleanup

- Speed up `expansion_facts.lean`: its declarations rose from about 11 s to 44 s after the step (c) checker extension (CSRRS 7.7 s, CSRRW 4.5 s, SLLI 1.7 s). Keep the shared expansion checker and avoid another per-instruction proof table.
- Split the Layer 6 proofs longer than about 60 lines: `division_replay_complete_transfer` (`DivisionAppend.lean`, about 315 lines), `division_candidate_first_pre`, `append_expansion_row`, `arithmetic_execution` and `arithmetic_plain_row_step` (`PlainRow.lean`), `arithmetic_advice_suffix_run` (`DivisionDefs.lean`), and `terminal_branch` and `terminal_branch_taken` (`TerminalNextPC.lean`).
- Unpack `JoltInstance.initial_state` once: `initial_state_device`, `initial_state_inputs` (`layout_facts.lean`), `initial_state_empty_outputs_and_input_bound` (`Layer6/BoundaryStart.lean`) and `initial_state_misa` (`Layer5/MisaFrame.lean`) each repeat it.
- `RawRowEntry` (`Layer6/PlainRow.lean`) repeats the entry and linkage clause of `UntrustedAnswerRun.NextStep` and `ExpansionState.next`; defining both from it changes approved definitions and waits for Ari.
- `source_expansion_split` and `expansion_block_eq` (`Layer6/DivisionLayout.lean`) repeat part of the private `expand_program_block` (`Layer6/PlainRow.lean`); generalize it and derive both.
- `source_advice_kind` (`Layer6/DivisionLayout.lean`) classifies every source instruction with a long `simp` list; a checker fact would be shorter.
- Delete the unused `fence_step` (`Layer5/Fence.lean`). The re-pin already deleted `HonestTrace.code_unchanged`.
- `append_load_row` and `append_store_row` (`Layer6/RowStepMemory.lean`) share their operand and append steps, as their LD/SD predecessors did; extract the shared part once both are reviewed.

## Gaps in our model

- **Advice words in initial RAM (untrusted advice resolved, trusted advice open).** Jolt's verifier takes the advice words from a committed polynomial and does not range-check them.
  Since 2026-12-11 (Quang Dao's PR #75, ported in `b3928346`), `AllConstraints` takes the untrusted-advice words as field elements, so a committed word may be `2^64` or more.
  The soundness proof shows that no satisfying witness reads or writes an untrusted-advice word outside the 64-bit range.
  A load reads a range-checked doubleword. LD carries `RightOperandIsRdWriteValue` (`crates/jolt-riscv/src/instructions/i/ld.rs`), so constraints (11) and (41) bound the loaded value below `2^64`.
  Every narrow virtual load writes a register that a later row of its expansion passes to a lookup operand (`loadWindowsOk` in `theorems/expansion_facts.lean`).
  A store to an advice word keeps its value (`RamWriteProtected`) and stores a register value, which is a 64-bit word (`UntrustedAdvice/RegisterWords.lean`).
  This also settles finding 1 of the 2026-10-29 report, which suggested that LD followed by MULHU could turn such a word into a false claim.
  Trusted advice keeps the gap, because Lean still models its contents as bytes.
  The theorems hold when the trusted party commits to the packed bytes of `JoltInstance.trusted_advice`.
- **Host allocation.** The model assumes every host allocation succeeds. In Jolt's tracer at `ff6fc6568`, `read_host_bytes` returns `HostReadError::Allocation` when `try_reserve` fails (`tracer/src/emulator/host_io.rs:72-75`), and `handle_advice_write` then logs the error and appends nothing (`tracer/src/emulator/cpu.rs:1185-1196`). The model appends the bytes to the advice tape. Host out-of-memory aborts, for example in memory-access bookkeeping or the tracing subscriber, are not modelled as guest outcomes (Quang Dao's host-call report in PR #73).
- **ELF sections and `tohost`.** Lean's initial RAM (`initialRam`, `program.lean`) zero-fills the RAM region and writes preprocessing's `memory_init`, which `decode_elf` fills from every section at or above `RAM_START_ADDRESS` (`crates/jolt-program/src/image/elf.rs:84-133`). Jolt's tracer differs in two ways (`setup_program`, `tracer/src/emulator/mod.rs:270-340`). The model cannot state either difference, because it records no section type, file offset or symbol (2026-10-29 report, findings 3 and 4).
  - **Section types and offsets.** The tracer loads only sections of type `SHT_PROGBITS`, `SHT_INIT_ARRAY`, `SHT_FINI_ARRAY` and `SHT_PREINIT_ARRAY` (1, 14, 15 and 16), and only when the section starts at or above `RAM_START_ADDRESS` and has a nonzero file offset and size. Any other section that `decode_elf` loads stays zero in the tracer.
  - **`tohost` cap.** When the ELF has a nonzero `tohost` symbol (`tohost_address`, `mod.rs:51-56`), the tracer treats it as a riscv-tests ELF and caps its RAM backing at the smaller of the layout's RAM size and `TEST_MEMORY_CAPACITY` (`DEFAULT_HEAP_SIZE`, `mod.rs:1`). Accesses past that cap fault in the tracer, while the model keeps the full layout.
- **Images Jolt never produces.** `Rv64ProgramImage` carries decoded instructions without a decoder certificate.
  It admits ANDN as a source instruction, odd branch and jump offsets, a quotient field on divisions, and instruction lists not tied to the text bytes.
  These only add instances to the theorems.
  A taken odd branch fails Sail's alignment assertion in `jump_to`, so a satisfying witness can never take one: its next unexpanded PC would be odd, but a real next row has an even address and padding or the last cycle forces zero.
- **Trusted base.** The semantics of each Jolt instruction are translated from Jolt's code by hand.
  Native RV64 instructions are proved against Sail (`JoltBytecode/InstructionEquivalence`); virtual instructions have nothing to prove against.
- **Trace representation.** Jolt's `JoltTraceRow` stores encoded operands, optional captures and a resolved bytecode PC.
  Lean's `TraceRow` derives observations from full pre- and post-states; this is a source-audited correspondence, not a formal equivalence with Jolt's packed representation.
  Lean does not represent missing captures or noncanonical NoOp rows; Jolt's row-constructor checks are producer checks, not verifier constraints or premises.
- **Not modeled.** The Akita build's prover configuration (see the Akita item below), program commitments (ProgramBytecode, ProgramImageInit), and the advice commitment protocols.
  Trusted advice contents are modeled directly as part of the instance; Lean has no flag for a trusted-advice commitment being absent.
  Lean has no flag for an absent untrusted-advice commitment either.
  `AllConstraints` quantifies over every choice of committed words, and an absent commitment is the choice of all zeros.
- **Akita.** The field premise and the constraint algebra cover Akita's field. The relation includes Akita's instruction-address canonicality guard as constraint (63), on exactly when the characteristic is below `2^128`, as Jolt's `akita` feature turns it on together with the fp128 field (`methods/soundness.md`, Layer 4).
  The prover configuration and sizing model is for the base Dory build only. `translation/prover_config.lean` pads to at least 256 rows, `WitnessParams.ProverChunkConfig` follows the base one-hot chunk policy, `ConstraintContext.traceLengthFloor` requires only 256 rows, and `oneHotFitsSetup` checks Dory's setup bound against the default setup (`dorySetupLogN`), which does not exist when the maximum padded trace length exceeds `2^63`.
  With the `akita` feature, pinned Jolt pads every trace to at least 4096 rows (`crates/jolt-verifier/src/config.rs:93-103`) and keeps 4/16-bit one-hot chunks at every trace length (`one_hot_config`, `crates/jolt-prover/src/config.rs:207-208`), where the base build switches to 8/32-bit chunks from `log_T = 25`.
  Completeness at Akita's own sizes is therefore not proved.
- **Expansions.** `SourceInstruction.expand` uses the bytecode project's programs.
  `JoltBytecode/JoltISA/ExpansionsAutomated.lean` is generated by `jolt-lean-gen` from Jolt's expander at `504dd78a2`, with the generator extended to ECALL, EBREAK, MRET, CSRRW, CSRRS and CSRRC.
  That extension is not yet in Jolt, so `jolt-lean-gen` at the pin cannot reproduce the file.
  CSRRWI, CSRRSI and CSRRCI are written by hand in `JoltBytecode/JoltISA/ExpansionsHandwritten.lean` and marked FIXME.
  Jolt computes a mask from their 5-bit immediate before it emits rows, so the generator cannot sample them.
  The LR/SC expansions are proved against Sail by `equivalenceStatement_holds` (`JoltBytecode/RiscvInstruction.lean`).
- **LR/SC reservations.** Jolt's native `SCW::exec` and `SCD::exec` consult `cpu.reservation_covers`, but the tracer does not use them at `ff6fc6568`: `SCW::trace` and `SCD::trace` run the expanded sequence, and untraced execution (`Instruction::execute`, `tracer/src/instruction/mod.rs:714-741`) dispatches to `trace(cpu, None)`.
  The expansions and this model both compute success from virtual registers 32 and 33. No correspondence with the native reservation remains to be proved.
- **Floating-point axioms.** `LeanRV64D/RiscvExtras.lean`, the Sail model's handwritten platform file, declares 67 floating-point primitives (for example `riscv_f16Add`) as Lean `axiom`s.
  They lie outside the headline closures: F and D are off in Jolt's hart, their instruction modules are not generated (`sail-import/PROVENANCE.toml`, `[modules]`), and `#print axioms` for the soundness and completeness theorems lists none of them.
- **To do.** Fix comments that cite an unpinned fork or the crate `jolt-trace`; answer the `metadata.lean` TODOs the 2026-10-29 report settled.
  Drop the unused `ramFits`, `traceFits` and `bytecodeDomain` arguments.

## Classifier call sites

Step 1 replaced `opcodeFlag_load_requiresLD` and `opcodeFlag_store_requiresSD` by `opcodeFlag_load_cases` and `opcodeFlag_store_cases`, covering LD/SD and the floor rows with unchanged hypotheses.
Step 2 migrated both completeness load callers through `theorems/Completeness/Helpers/MemoryValueFacts.lean` and the store caller in `theorems/Completeness/Rs2EqRamWriteIfStore.lean`.
These proofs use the shared classification and retain their original premises.
Step 4 migrates `plain_no_memory` (`theorems/Soundness/Layer6/PlainRow.lean`) and `stable_stall_source_no_store` (`theorems/Soundness/Layer7/StallSuffix.lean`) to the widened classifiers; the `ff6fc6568` re-pin later deleted `stable_stall_source_no_store` with the stall-based ending.
`loadRow_of_flag` and `storeRow_of_flag` (`theorems/Soundness/Layer5/MemoryRows.lean`) wrap them as the `LoadRow`/`StoreRow` classification used by `row_kind` (`theorems/Soundness/Layer6/RowStepKinds.lean`).
Before the `ff6fc6568` re-pin, `row_panic_of_no_store` (`Layer5/DeviceMemory.lean`) and `termination_effect_is_store` (`Layer7/TerminationStore.lean`) used it too; the re-pin deleted both files.
No call to the old SD-only or LD-only classifiers remains.

## Correspondence migration (2026-11-03)

- Step 1 migrated the seven instruction flags, AddressOffset tables, metadata, register selectors and floor-row observations; Ari reviewed those definitions.
- Step 2 migrates the completeness proofs with no new premises and only the approved (08) and (11) wrap gaps.
  Its AddressOffset dispatch and constraint (39) now build after the approved `Soundness.Layer4.WordEntry` repair.
- `TracerAddressChecks` (then at `theorems/Soundness/Layer5/MemoryAccessRestriction.lean:89`) covered native and floor loads/stores, as approved in Step 3.
  `PanicStoresOne`, `TerminationThenStall` and their completed-store predicates covered them too, as approved by Ari on 2026-11-03 (Step 4, work item 5).
  The `ff6fc6568` re-pin removed all three restrictions.
