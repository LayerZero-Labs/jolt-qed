import Mathlib.Data.Nat.Log

set_option autoImplicit false

-- These are the things God gives you before we can begin Jolt.
-- Some are free params, some are derived from the users program.
-- Rust: crates/jolt-claims/src/protocols/jolt/geometry/dimensions.rs::JoltOneHotDimensions.
structure WitnessParams where
  -- Rust: crates/jolt-claims/src/protocols/jolt/geometry/dimensions.rs::TraceDimensions::log_t.
  -- Base-two logarithm of the padded witness length; actual execution may be shorter.
  logT : Nat
  -- Rust: crates/jolt-claims/src/protocols/jolt/geometry/dimensions.rs::ReadWriteDimensions::log_k.
  logRamK : Nat
  -- Rust: crates/jolt-claims/src/protocols/jolt/geometry/bytecode.rs::BytecodeReadRafDimensions::log_k.
  logBytecodeK : Nat
  -- Rust: crates/jolt-claims/src/protocols/jolt/geometry/dimensions.rs::JoltOneHotDimensions::committed_chunk_bits.
  chunkBits : Nat
  -- Rust: crates/jolt-claims/src/protocols/jolt/geometry/dimensions.rs::JoltOneHotDimensions::lookup_virtual_chunk_bits.
  virtualChunkBits : Nat
  -- these are constraints on the above parameters that must be satisfied.
  -- Rust: crates/jolt-claims/src/protocols/jolt/geometry/dimensions.rs::JoltFormulaDimensions::try_from.
  chunkBits_pos : 0 < chunkBits
  virtualChunkBits_pos : 0 < virtualChunkBits
  chunkBits_dvd_virtual : chunkBits ∣ virtualChunkBits
  virtualChunkBits_dvd_lookup : virtualChunkBits ∣ 128
  -- Rust's cycle, RAM, and bytecode domains are powers of two in `usize`.
  -- These bounds describe the 64-bit host used by the witness backend.
  logT_lt_usizeBits : logT < 64
  logRamK_lt_usizeBits : logRamK < 64
  logBytecodeK_lt_usizeBits : logBytecodeK < 64

-- The widths Rust's prover picks from the padded trace length: 4 and 16 below 2^25
-- cycles, else 8 and 32. The verifier does not check this choice; it accepts any
-- widths that pass the structural checks above (`JoltFormulaDimensions::try_from` in
-- crates/jolt-claims/src/protocols/jolt/geometry/dimensions.rs). So this is
-- a fact about the honest prover's sizes, used only by completeness.
-- Rust: crates/jolt-prover/src/config.rs::one_hot_config.
def WitnessParams.ProverChunkConfig (p : WitnessParams) : Prop :=
  (p.logT < 25 ∧ p.chunkBits = 4 ∧ p.virtualChunkBits = 16) ∨
    (25 ≤ p.logT ∧ p.chunkBits = 8 ∧ p.virtualChunkBits = 32)

/-- Number of witness positions, including padding, always a power of two.
`trace.rows.size` counts actual execution steps and may be smaller: for example,
six execution steps can occupy an eight-position witness, with two padding positions.
Rust: `crates/jolt-witness/src/backend/trace/cycle.rs` (`walk_cycles`).
-/
def WitnessParams.traceLength (p : WitnessParams) : Nat := 2 ^ p.logT

/-- Rust `ProverConfig::derive_from_dimensions` chooses the first power-of-two cycle
domain at least as large as the physical trace, subject to the compiled PCS
floor. The ordinary build has `minimumLogT = 8` (256 cycles); Akita has
`minimumLogT = 12` (4096 cycles). For zero rows the floor dominates. This mathematical formula describes successful
padding; `ProverConfig.checkedTraceLength` also models overflow rejection.
Rust: crates/jolt-prover/src/config.rs::derive_from_dimensions. -/
def WitnessParams.proverTraceLength (minimumLogT physicalRows : Nat) : Nat :=
  max (2 ^ minimumLogT) (2 ^ Nat.clog 2 physicalRows)

/-- The witness cycle domain is the length selected by either supported Rust
prover build, and contains every real row, possibly with no padding. The compiled
backend/profile itself is not yet part of `WitnessParams` (see issue #21). -/
def WitnessParams.ProverPaddedFor (p : WitnessParams) (physicalRows : Nat) : Prop :=
  (p.traceLength = WitnessParams.proverTraceLength 8 physicalRows ∨
    p.traceLength = WitnessParams.proverTraceLength 12 physicalRows) ∧
  physicalRows ≤ p.traceLength

theorem WitnessParams.ProverPaddedFor.traceFits {p : WitnessParams} {physicalRows : Nat}
    (padded : p.ProverPaddedFor physicalRows) : physicalRows ≤ p.traceLength :=
  padded.2

/-- Rust inserts a leading no-op before rounding the expanded bytecode length
up to a power of two, with a minimum of two rows.
Rust: crates/jolt-program/src/preprocess/bytecode.rs::BytecodePreprocessing::preprocess. -/
def WitnessParams.preprocessedBytecodeSize (expandedRows : Nat) : Nat :=
  max 2 (2 ^ Nat.clog 2 (expandedRows + 1))

/-- The bytecode witness domain is exactly the domain Rust preprocesses for
the expanded program, including its leading no-op and trailing no-op padding. -/
def WitnessParams.BytecodeDomainFor (p : WitnessParams) (expandedRows : Nat) : Prop :=
  2 ^ p.logBytecodeK = WitnessParams.preprocessedBytecodeSize expandedRows

theorem WitnessParams.BytecodeDomainFor.rowsFit {p : WitnessParams} {expandedRows : Nat}
    (domain : p.BytecodeDomainFor expandedRows) :
    expandedRows + 1 ≤ 2 ^ p.logBytecodeK := by
  rw [WitnessParams.BytecodeDomainFor, WitnessParams.preprocessedBytecodeSize] at domain
  rw [domain]
  exact (Nat.le_pow_clog (by decide) (expandedRows + 1)).trans (Nat.le_max_right _ _)

-- Rust: crates/jolt-witness/src/backend/trace/mod.rs::ram_log_k.
def WitnessParams.ramSize (p : WitnessParams) : Nat := 2 ^ p.logRamK

-- Rust: crates/jolt-claims/src/protocols/jolt/geometry/dimensions.rs::JoltFormulaDimensions::try_from (instruction_d).
-- Rust: crates/jolt-witness/src/backend/trace/mod.rs::RV64_LOOKUP_ADDRESS_BITS = 128.
def WitnessParams.instructionChunks (p : WitnessParams) : Nat :=
  (128 + p.chunkBits - 1) / p.chunkBits

-- Rust: crates/jolt-claims/src/protocols/jolt/geometry/dimensions.rs::JoltFormulaDimensions::try_from (bytecode_d).
def WitnessParams.bytecodeChunks (p : WitnessParams) : Nat :=
  (p.logBytecodeK + p.chunkBits - 1) / p.chunkBits

-- Rust: crates/jolt-claims/src/protocols/jolt/geometry/dimensions.rs::JoltFormulaDimensions::try_from (ram_d).
def WitnessParams.ramChunks (p : WitnessParams) : Nat :=
  (p.logRamK + p.chunkBits - 1) / p.chunkBits

-- Rust: crates/jolt-claims/src/protocols/jolt/geometry/dimensions.rs::JoltFormulaDimensions::try_from (virtual_instruction_ra_polys).
def WitnessParams.virtualInstructionChunks (p : WitnessParams) : Nat :=
  128 / p.virtualChunkBits
