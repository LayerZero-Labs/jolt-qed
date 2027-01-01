import JoltBytecode.JoltISA.RegisterEncoding
import JoltConstraints.translation.witness.helpers.register_address
import Mathlib.Tactic.IntervalCases

open LeanRV64D

set_option autoImplicit false

namespace JoltConstraints.RegisterEncoding

private theorem slot_setWidth (bits : BitVec 5) :
    JoltISA.joltRegisterSlot (bits.setWidth 7) = .xreg (.Regidx bits) := by
  have bound : bits.toNat < 32 := bits.isLt
  interval_cases h : bits.toNat <;>
    simp [JoltISA.joltRegisterSlot, BitVec.toNat_setWidth, h] <;>
    apply BitVec.eq_of_toNat_eq <;> simpa using h.symm

/-- Decoding any table index and encoding the source returns that index. -/
theorem source_encode_decode (address : JoltISA.VReg) :
    TraceWitness.sourceRegisterAddress (JoltISA.RegisterEncoding.source address) =
      address.toFin := by
  unfold JoltISA.RegisterEncoding.source
  split
  · rename_i index slot
    unfold JoltISA.joltRegisterSlot at slot
    split at slot <;> cases slot <;>
      apply Fin.ext <;> simp_all [TraceWitness.sourceRegisterAddress] <;> rfl
  · rfl

/-- Decoding an encoded canonical source recovers that source. -/
theorem source_decode_encode (source : JoltISA.Src)
    (canonical : JoltISA.RegisterEncoding.sourceIsCanonical source = true) :
    JoltISA.RegisterEncoding.source
      (BitVec.ofFin (TraceWitness.sourceRegisterAddress source)) = source := by
  cases source with
  | xreg r =>
    cases r with
    | Regidx bits =>
      exact congrArg (fun slot => match slot with
        | .xreg index => JoltISA.Src.xreg index | _ => .vreg (bits.setWidth 7))
        (slot_setWidth bits)
  | vreg r =>
    change (match JoltISA.joltRegisterSlot r with
      | .xreg index => JoltISA.Src.xreg index | _ => .vreg r) = .vreg r
    cases slot : JoltISA.joltRegisterSlot r <;>
      simp_all [JoltISA.RegisterEncoding.sourceIsCanonical]

/-- Decoding an encoded canonical destination recovers that destination. -/
theorem destination_decode_encode (destination : JoltISA.Dst)
    (canonical : JoltISA.RegisterEncoding.destinationIsCanonical destination = true) :
    JoltISA.RegisterEncoding.destination
      (BitVec.ofFin (TraceWitness.destinationRegisterAddress destination)) = destination := by
  cases destination with
  | xreg r =>
    cases r with
    | Regidx bits =>
      exact congrArg (fun slot => match slot with
        | .xreg index => JoltISA.Dst.xreg index | _ => .vreg (bits.setWidth 7))
        (slot_setWidth bits)
  | vreg r =>
    change (match JoltISA.joltRegisterSlot r with
      | .xreg index => JoltISA.Dst.xreg index | _ => .vreg r) = .vreg r
    cases slot : JoltISA.joltRegisterSlot r <;>
      simp_all [JoltISA.RegisterEncoding.destinationIsCanonical]

/-- Distinct canonical destinations have distinct register-table indices. -/
theorem destinationRegisterAddress_injective
    {a b : JoltISA.Dst}
    (canonicalA : JoltISA.RegisterEncoding.destinationIsCanonical a = true)
    (canonicalB : JoltISA.RegisterEncoding.destinationIsCanonical b = true)
    (same : TraceWitness.destinationRegisterAddress a = TraceWitness.destinationRegisterAddress b) :
    a = b := by
  rw [← JoltConstraints.RegisterEncoding.destination_decode_encode a canonicalA,
    ← JoltConstraints.RegisterEncoding.destination_decode_encode b canonicalB, same]

/-- Canonicality of an instruction includes its destination, if present. -/
theorem instruction_destination_canonical (instruction : JoltISA.Instr)
    (destination : JoltISA.Dst)
    (canonical : JoltISA.RegisterEncoding.instructionIsCanonical instruction = true)
    (present : instruction.destination? = some destination) :
    JoltISA.RegisterEncoding.destinationIsCanonical destination = true := by
  simp only [JoltISA.RegisterEncoding.instructionIsCanonical, Bool.and_eq_true] at canonical
  simpa only [present, Option.all_some] using canonical.1.1

theorem rs1Operand_canonical
    (instr : JoltISA.Instr) (src : JoltISA.Src)
    (hcanon : JoltISA.RegisterEncoding.instructionIsCanonical instr = true)
    (hsrc : JoltISA.Instr.rs1Operand? instr = some src) :
    JoltISA.RegisterEncoding.sourceIsCanonical src = true := by
  simp only [JoltISA.RegisterEncoding.instructionIsCanonical, Bool.and_eq_true] at hcanon
  simpa only [hsrc, Option.all_some] using hcanon.1.2

theorem rs2Operand_canonical
    (instr : JoltISA.Instr) (src : JoltISA.Src)
    (hcanon : JoltISA.RegisterEncoding.instructionIsCanonical instr = true)
    (hsrc : JoltISA.Instr.rs2Operand? instr = some src) :
    JoltISA.RegisterEncoding.sourceIsCanonical src = true := by
  simp only [JoltISA.RegisterEncoding.instructionIsCanonical, Bool.and_eq_true] at hcanon
  simpa only [hsrc, Option.all_some] using hcanon.2

theorem sourceOfRegisterAddress_address (address : Fin 128) :
    TraceWitness.sourceRegisterAddress (TraceWitness.sourceOfRegisterAddress address) =
      address := by
  exact JoltConstraints.RegisterEncoding.source_encode_decode (BitVec.ofFin address)

theorem sourceOfRegisterAddress_sourceRegisterAddress (src : JoltISA.Src)
    (hcanon : JoltISA.RegisterEncoding.sourceIsCanonical src = true) :
    TraceWitness.sourceOfRegisterAddress (TraceWitness.sourceRegisterAddress src) = src := by
  exact JoltConstraints.RegisterEncoding.source_decode_encode src hcanon

end JoltConstraints.RegisterEncoding
