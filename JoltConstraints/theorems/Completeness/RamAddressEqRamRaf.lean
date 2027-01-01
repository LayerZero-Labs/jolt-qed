import JoltConstraints.theorems.Completeness.Helpers.RamReadSelection
import JoltConstraints.translation.Constraints.RamAddressEqRamRaf
import JoltConstraints.theorems.Completeness.Helpers.RamReadSelection
import JoltConstraints.translation.witness.honest_witness

open LeanRV64D

set_option autoImplicit false

namespace JoltConstraints

open scoped BigOperators

/-- Completeness target for the honest witness.
Alignment is required because Rust remaps byte addresses by integer division by eight. -/
theorem honestWitness_ramAddressEqRamRaf
    {F : Type} [Field F] (params : WitnessParams)
    {joltInstance : JoltInstance SourceInstruction} {privateInputs : JoltPrivateInputs} (trace : HonestTrace joltInstance privateInputs)
    (ramFits : params.RamFits trace)
    (_traceFits : params.ProverPaddedFor trace.rows.size)
    (_bytecodeDomain : params.BytecodeDomainFor trace.bytecode.size)
    (validAccesses : ramAccessesValid trace)
    : ramAddressEqRamRaf trace.initialState.jolt_device.memory_layout
      (HonestTrace.honestWitness (F := F) params trace) := by
  intro t
  change TraceWitness.RamAddress (F := F) params trace t =
    ∑ address : Fin params.ramSize,
      ((ramLowestAddress trace.initialState.jolt_device.memory_layout + 8 * address.val : Nat) : F) *
        TraceWitness.RamRa params trace address t
  have hswap :
      (∑ address : Fin params.ramSize,
        ((ramLowestAddress trace.initialState.jolt_device.memory_layout + 8 * address.val : Nat) : F) *
          TraceWitness.RamRa params trace address t) =
      ∑ address : Fin params.ramSize,
        TraceWitness.RamRa params trace address t *
          ((ramLowestAddress trace.initialState.jolt_device.memory_layout + 8 * address.val : Nat) : F) := by
    apply Finset.sum_congr rfl
    intro address _
    ring
  rw [hswap]
  cases hr : TraceWitness.remappedRamAddress trace t.val with
  | none =>
      rw [ramRa_sum_none params trace ramFits t hr]
      by_cases ht : t.val < trace.rows.size
      · cases ha : TraceWitness.ramAccessAddress
          (getElem trace.bytecode (getElem trace.rows t.val ht).rowIndex.val
            (getElem trace.rows t.val ht).rowIndex.isLt).instruction
          (getElem trace.rows t.val ht).preState with
        | none => simp [TraceWitness.RamAddress, ht, ha]
        | some raw =>
            by_cases zero : raw = 0
            · -- address 0 is recorded as 0
              subst zero
              simp [TraceWitness.RamAddress, ht, ha]
            · -- any other address has a hot selector
              obtain ⟨b, hb⟩ := ramAccess_remapped_some params trace ramFits t ht raw ha zero
              rw [hr] at hb
              contradiction
      · simp [TraceWitness.RamAddress, ht]
  | some b =>
      rw [ramRa_sum_some params trace ramFits t b hr]
      by_cases ht : t.val < trace.rows.size
      · cases ha : TraceWitness.ramAccessAddress
          (getElem trace.bytecode (getElem trace.rows t.val ht).rowIndex.val
            (getElem trace.rows t.val ht).rowIndex.isLt).instruction
          (getElem trace.rows t.val ht).preState with
        | none =>
            simp [TraceWitness.remappedRamAddress, ht, ha] at hr
        | some raw =>
            have hremap : TraceWitness.remapRamAddress
                trace.initialState.jolt_device.memory_layout raw = some b := by
              simpa [TraceWitness.remappedRamAddress, ht, ha] using hr
            have hv := validAccesses ⟨t.val, ht⟩
            change (match TraceWitness.ramAccessAddress
              (getElem trace.bytecode (getElem trace.rows t.val ht).rowIndex.val
                (getElem trace.rows t.val ht).rowIndex.isLt).instruction
              (getElem trace.rows t.val ht).preState with
              | none => True
              | some address =>
                  (address.toNat - ramLowestAddress trace.initialState.jolt_device.memory_layout) % 8 = 0) at hv
            simp only [ha] at hv
            unfold TraceWitness.remapRamAddress at hremap
            dsimp at hremap
            split_ifs at hremap with hfail
            have hb : (raw.toNat - ramLowestAddress trace.initialState.jolt_device.memory_layout) / 8 = b :=
              Option.some.inj hremap
            have hraw : raw.toNat =
                ramLowestAddress trace.initialState.jolt_device.memory_layout + 8 * b := by
              dsimp [ramLowestAddress] at hb hv hfail ⊢
              omega
            simp [TraceWitness.RamAddress, ht, ha, hraw]
      · simp [TraceWitness.remappedRamAddress, ht] at hr

end JoltConstraints
