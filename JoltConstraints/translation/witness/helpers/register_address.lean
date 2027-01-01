import JoltBytecode.JoltISA.RegisterEncoding

open LeanRV64D

set_option autoImplicit false

namespace TraceWitness

-- Rust: register domain, `common/src/constants.rs` (`REGISTER_COUNT`).
-- Architectural and virtual operands use the same 128-address witness domain.
-- An explicit x0 is address zero; it is not an absent operand.
def sourceRegisterAddress : JoltISA.Src → Fin 128
  | .vreg r => r.toFin
  | .xreg (.Regidx r) => (r.setWidth 7).toFin

def destinationRegisterAddress : JoltISA.Dst → Fin 128
  | .vreg r => r.toFin
  | .xreg (.Regidx r) => (r.setWidth 7).toFin

def sourceOfRegisterAddress (address : Fin 128) : JoltISA.Src :=
  JoltISA.RegisterEncoding.source (BitVec.ofFin address)

end TraceWitness
