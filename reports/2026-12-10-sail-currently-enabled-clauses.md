# Restoring three `currentlyEnabled` clauses in the trusted Sail model

Date: 2026-12-10.
Jolt commit checked: `504dd78a2`.
Lean commit checked: `51e5aca8` with the changes below uncommitted.
Ari approved the change on 2026-12-10.

## What changed

PR 71 dropped the Sail modules `Zicbom`, `Zicboz` and `Zkr`, and with them their `currentlyEnabled` clauses.
Kept code still asks `currentlyEnabled` about these three extensions, and the question now fails a Sail assertion (`LeanRV64D/Types.lean`, the `_` case of `currentlyEnabled`).
Sail's own start-up, `sail_model_init` then `init_model`, asks about them when it sets `senvcfg`, `menvcfg` and `mseccfg`, so it failed.

The three clauses are back, unchanged from upstream:

```
function clause currentlyEnabled(Ext_Zicbom) = hartSupports(Ext_Zicbom)
function clause currentlyEnabled(Ext_Zicboz) = hartSupports(Ext_Zicboz)
function clause currentlyEnabled(Ext_Zkr) = hartSupports(Ext_Zkr)
```

`hartSupports` is false for all three in `sail-import/rv64d_jolt.json`, so each clause answers false.
No module was added back.

Files changed:

- `sail-import/patches/sail-riscv-jolt-hart.patch`: each clause moves from its dropped file (`model/extensions/Zicbom/zicbom_insts.sail`, `model/extensions/Zicboz/zicboz_insts.sail`, `model/extensions/K/zkr_control.sail`) to `model/core/extensions.sail`, directly after the extension's `hartSupports` clause, where upstream already keeps the clauses of `Zic64b` and `Zkt`.
  Moving rather than copying keeps one clause per extension, so the patched source still builds with every module selected.
  The patch's existing sections are byte for byte unchanged; four new file sections are inserted in path order.
- `LeanRV64D/Types.lean`: the regenerated file gains exactly three match arms in `currentlyEnabled`; no other generated file changes.
- `sail-import/PROVENANCE.toml`: the second `patch_sha256` and `tree_sha256` are updated.

## Why

Jolt's tracer reads `mstatus` at the start of a run as `0x1800`, with MPP set to M (`crates/jolt-program/src/expand/control_flow/csr.rs`, `emit_csr_read` and `MSTATUS_READ_ONLY_ONES`).
Sail's reset gives the same value, through the Jolt hart patch's MPP reset.
Our `init_state` (`JoltConstraints/translation/program.lean`, `initialRegisterValue`) leaves Sail's `mstatus` at 0, which contradicts `Assumptions.MstatusVRegMatchesSail` at the start.
Starting Sail from its own start-up, then setting the values Jolt sets, fixes this for every Sail-only register at once; that needs the start-up to run.

## How to regenerate

These are the exact steps used, on macOS with opam 2.6.1, z3 4.16.0 and Python 3.14.
`scripts/check-sail-model.sh` needs Python 3.11 or later for `tomllib`; the system Python 3.9 fails.

1. Make an opam switch outside the repository and build the pinned Sail through the check script, which also confirms that the old tree reproduces:

   ```
   mkdir -p ~/Lean/sail-regen && cd ~/Lean/sail-regen
   opam switch create . ocaml-base-compiler.5.4.1 -y
   mkdir pybin && ln -s /opt/homebrew/bin/python3.14 pybin/python3
   OPAMSWITCH=$PWD PATH=$PWD/pybin:<z3 dir>:$PATH \
     <repo>/scripts/check-sail-model.sh $PWD/work
   ```

   It ends with `check-sail-model: LeanRV64D matches the pinned generator output (601f6075…)`.
   The pinned Sail is then `work/sail-install/bin/sail` (`Sail 0.20.3 (HEAD @ 2ae2199f)`).

2. Make the new patch.
   In a fresh copy of the pinned sail-riscv (`266473f8`), apply `sail-riscv-lean-handwritten.patch` and commit it, then apply the old `sail-riscv-jolt-hart.patch`.
   Make the three moves described above.
   Take `git diff -- model/core/extensions.sail model/extensions/K model/extensions/Zicbom model/extensions/Zicboz` and insert its four file sections into the old patch in path order.
   Do not regenerate the whole patch with `git diff`: the old patch's `RiscvExtras.lean` section was not produced that way and would change.

3. Regenerate into a scratch directory with the selected modules from `PROVENANCE.toml`:

   ```
   SAIL_CONFIG=<repo>/sail-import/rv64d_jolt.json PATH=$PWD/pybin:<z3 dir>:$PATH \
     <repo>/scripts/regen-sail-model.sh $PWD/work/sail-install/bin/sail \
     <patched sail-riscv> $PWD/out-new <selected modules>
   ```

   `diff -r -x LICENSE out-new/Lean_RV64D/LeanRV64D <repo>/LeanRV64D` shows only the three new lines of `Types.lean`; copy that file over.

4. Update the digests in `PROVENANCE.toml`: `shasum -a 256` of the new patch, and `tree_sha256` computed as `tree_sha256` in `scripts/check-sail-model.sh` does.

5. Check: `SAIL_BIN=$PWD/work/sail-install/bin/sail PATH=$PWD/pybin:<z3 dir>:$PATH <repo>/scripts/check-sail-model.sh $PWD/work2`.
   It must end with `matches the pinned generator output (6b09d904…)`.

## Documentation now out of date

The comment under `[modules]` in `sail-import/PROVENANCE.toml` still lists `Zicbom`, `Zicboz` and `Zkr` among the extensions whose `currentlyEnabled` fails, and still names `mseccfg` and `menvcfg` among the CSRs that reach them.
The comment under `[model]` describing the Jolt hart patch does not mention the three clauses.
