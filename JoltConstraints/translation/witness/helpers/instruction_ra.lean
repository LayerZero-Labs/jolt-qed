import JoltConstraints.translation.witness.helpers.address_chunk
import JoltConstraints.translation.witness.helpers.lookup_index
import JoltConstraints.translation.witness.witness

open LeanRV64D

set_option autoImplicit false

namespace TraceWitness

-- Rust: `crates/jolt-witness/src/backend/trace/oracle.rs` (`oracle_table`, the `InstructionRa` case).
-- The same lookup address as InstructionRaChunk, split into wider virtual
-- chunks. "Virtual" refers to a witness family, not to virtual ISA instructions.
noncomputable def InstructionRa {F : Type} [Field F] (p : WitnessParams)
    (trace : Trace) :
    Fin p.virtualInstructionChunks → Fin (2 ^ p.virtualChunkBits) → Fin p.traceLength → F :=
  fun chunk entry t =>
    addressChunkEntry p.virtualChunkBits chunk (some (lookupIndex trace t.val).toNat) entry

end TraceWitness
