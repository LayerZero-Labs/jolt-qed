import JoltConstraints.translation.witness.helpers.ram_state
import JoltConstraints.translation.verifier_sizes

open LeanRV64D

set_option autoImplicit false

namespace JoltConstraints

structure ConstraintContext (joltInstance : JoltInstance SourceInstruction)
    (privateInputs : JoltPrivateInputs) (params : WitnessParams) where
  bytecode : Array JoltInstructionRow
  initialRam : Nat → BitVec 64
  io : JoltPublicIo
  entry : Fin (2 ^ params.logBytecodeK)
  expands : expand_program joltInstance.program = some bytecode
  initialized : ∃ state, joltInstance.initial_state privateInputs = some state ∧
    initialRam = TraceWitness.initialRamWordFromState state
  publicIo : joltInstance.public_io = some io
  validInputs : joltInstance.validate_inputs = true
  traceLengthBound : params.traceLength ≤ joltInstance.max_padded_trace_length.toNat
  -- Jolt's base verifier rejects a 128-cycle proof even if the instance maximum
  -- permits it; Akita's 4096-cycle floor is outside this model.
  -- See jolt/crates/jolt-verifier/src/verifier.rs:939-954 and
  -- jolt/crates/jolt-verifier/src/config.rs:92-103 at ff6fc6568.
  traceLengthFloor : 256 ≤ params.traceLength
  bytecodeDomain : params.BytecodeDomainFor bytecode.size
  ramSizeBounds : joltInstance.ram_size_in_bounds params.ramSize = true
  oneHotFitsSetup : joltInstance.one_hot_fits_setup params.logT params.chunkBits = true
  entryIsRust : ∃ slots, preprocess bytecode = some slots ∧
    get_first_pc slots joltInstance.program.entry_address = some entry.val

end JoltConstraints
