import JoltConstraints.theorems.Soundness.Layer2.State
import JoltConstraints.theorems.Soundness.Layer2.ZeroRegister

open LeanRV64D

/-! Register agreement for the execution-prefix induction. Alongside the table
values, retain register presence: `sourceValue` alone defaults missing registers
to zero and would not justify a successful execution read. Initialization and
writes establish and preserve both facts without an honest-trace hypothesis.
The write lemma takes the instruction family's local execution and write-value
facts; these are proof obligations, not new soundness premises. -/

set_option autoImplicit false

namespace JoltConstraints.Soundness

open Sail Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail LeanRV64D LeanRV64D.Functions JoltISA

variable {F : Type} [Field F] {params : WitnessParams} {witness : WitnessType F params}

/-- The register table represents the state, and every Sail register is present
so instruction reads can use those values. This is the register part of `Agrees`. -/
structure RegisterAgreement (witness : WitnessType F params)
    (t : Fin params.traceLength) (state : SailJoltState) : Prop where
  present : AllRegistersPresent state.sail
  values : ∀ register : Fin 128,
    witness.RegistersVal register t =
      ((sourceValue (JoltISA.RegisterEncoding.source (BitVec.ofFin register)) state).toNat : F)

/-- The register table agrees with `state` on the registers satisfying `live`,
and every Sail register is present so execution reads can succeed.
For example, between source instructions `live` excludes instruction temporaries
40–47: a REM witness may retain quotient 5 there while the honest run retains 0.
The equation uses the same register decoding and field cast as `RegisterAgreement`.
See jolt/crates/jolt-program/src/expand/allocator.rs:133-143 at ff6fc6568. -/
structure RegisterAgreementOn (live : Fin 128 → Prop) (witness : WitnessType F params)
    (t : Fin params.traceLength) (state : SailJoltState) : Prop where
  present : AllRegistersPresent state.sail
  values : ∀ register : Fin 128, live register →
    witness.RegistersVal register t =
      ((sourceValue (JoltISA.RegisterEncoding.source (BitVec.ofFin register)) state).toNat : F)

/-- Agreement on `live` implies agreement on `smaller` when every register in
`smaller` belongs to `live`; all Sail registers remain present.
For example, agreement on registers x1 and x2 implies agreement on x1 alone. -/
theorem RegisterAgreementOn.mono {live smaller : Fin 128 → Prop}
    {t : Fin params.traceLength} {state : SailJoltState}
    (agrees : RegisterAgreementOn live witness t state)
    (subset : ∀ register, smaller register → live register) :
    RegisterAgreementOn smaller witness t state :=
  ⟨agrees.present, fun register member => agrees.values register (subset register member)⟩

/-- Full register agreement implies agreement on any chosen predicate `live`,
retaining the presence of all Sail registers.
For example, initial full agreement can be restricted to registers other than
instruction temporaries 40–47 at a source boundary. -/
theorem RegisterAgreement.toOn {t : Fin params.traceLength} {state : SailJoltState}
    (agrees : RegisterAgreement witness t state) (live : Fin 128 → Prop) :
    RegisterAgreementOn live witness t state :=
  (show RegisterAgreementOn (fun _ => True) witness t state from
    ⟨agrees.present, fun register _ => agrees.values register⟩).mono
      (fun _ _ => True.intro)

/-- Agreement on a live predicate containing every register gives full agreement.
For example, the predicate `fun _ => True` recovers the full-agreement API. -/
theorem RegisterAgreementOn.toFull {live : Fin 128 → Prop}
    {t : Fin params.traceLength} {state : SailJoltState}
    (agrees : RegisterAgreementOn live witness t state)
    (allLive : ∀ register, live register) : RegisterAgreement witness t state :=
  ⟨agrees.present, fun register => agrees.values register (allLive register)⟩

/-- The zero table and the instance's initialized state establish register
agreement, including successful-read availability. -/
theorem RegisterAgreement.initial
    (history : registersValEqPrefixRdInc witness)
    {joltInstance : JoltInstance SourceInstruction} {privateInputs : JoltPrivateInputs}
    {state : SailJoltState}
    (built : joltInstance.initial_state privateInputs = some state) :
    RegisterAgreement witness ⟨0, Nat.two_pow_pos _⟩ state :=
  ⟨initial_state_registers_present _ _ _ built, registersVal_initial_state history built⟩

/-- Preparing the next source instruction's PC preserves agreement on `live`.
For example, preparing a REM leaves agreement on architectural registers intact. -/
theorem RegisterAgreementOn.advance_pc {live : Fin 128 → Prop}
    {t : Fin params.traceLength} {state : SailJoltState}
    (agrees : RegisterAgreementOn live witness t state) (address : BitVec 64) (compressed : Bool) :
    RegisterAgreementOn live witness t (advance_pc address compressed state) := by
  refine ⟨advance_pc_keeps_registers _ _ _ agrees.present, ?_⟩
  intro register member
  rw [sourceValue_advance_pc]
  exact agrees.values register member

theorem readSrc_of_present (source : Src) (state : SailJoltState)
    (present : AllRegistersPresent state.sail) :
    readSrc source state = .ok (sourceValue source state) state := by
  cases source with
  | vreg register => rfl
  | xreg register =>
    obtain ⟨value, read⟩ := (readable_of_present state.sail present register).exists_value
    have lifted := readSrc_xreg_run_of_read register state value read
    rw [(lookup_readSrc_value _ _ _ _ lifted).2] at lifted
    exact lifted

/-- A canonical live operand reads successfully and agrees with its table entry.
For example, a live temporary 40 can supply a division assertion operand. -/
theorem RegisterAgreementOn.read {live : Fin 128 → Prop} {t : Fin params.traceLength} {state : SailJoltState}
    (agrees : RegisterAgreementOn live witness t state) (source : Src)
    (canonical : JoltISA.RegisterEncoding.sourceIsCanonical source = true)
    (sourceLive : live (TraceWitness.sourceRegisterAddress source)) :
    readSrc source state = .ok (sourceValue source state) state ∧
      witness.RegistersVal (TraceWitness.sourceRegisterAddress source) t =
        ((sourceValue source state).toNat : F) := by
  refine ⟨readSrc_of_present source state agrees.present, ?_⟩
  simpa only [JoltConstraints.RegisterEncoding.source_decode_encode source canonical] using
    agrees.values (TraceWitness.sourceRegisterAddress source) sourceLive

/-- A canonical operand reads successfully, and the value read is represented
by its register-table entry.
For example, a canonical x1 operand agrees with table address 1. -/
theorem RegisterAgreement.read {t : Fin params.traceLength} {state : SailJoltState}
    (agrees : RegisterAgreement witness t state) (source : Src)
    (canonical : JoltISA.RegisterEncoding.sourceIsCanonical source = true) :
    readSrc source state = .ok (sourceValue source state) state ∧
      witness.RegistersVal (TraceWitness.sourceRegisterAddress source) t =
        ((sourceValue source state).toNat : F) := by
  exact (agrees.toOn (fun _ => True)).read source canonical True.intro

def destinationSource : Dst → Src
  | .xreg register => .xreg register
  | .vreg register => .vreg register

theorem source_of_destination (destination : Dst)
    (canonical : JoltISA.RegisterEncoding.destinationIsCanonical destination = true) :
    JoltISA.RegisterEncoding.source
      (BitVec.ofFin (TraceWitness.destinationRegisterAddress destination)) =
        destinationSource destination := by
  cases destination with
  | xreg register => exact JoltConstraints.RegisterEncoding.source_decode_encode (.xreg register) canonical
  | vreg register => exact JoltConstraints.RegisterEncoding.source_decode_encode (.vreg register) canonical

theorem sourceValue_writeDst_other (destination : Dst) (source : Src)
    (value : BitVec 64) (pre post : SailJoltState)
    (different : TraceWitness.sourceRegisterAddress source ≠
      TraceWitness.destinationRegisterAddress destination)
    (present : AllRegistersPresent pre.sail)
    (written : writeDst destination value pre = .ok () post) :
    sourceValue source post = sourceValue source pre := by
  cases destination with
  | xreg rd =>
    simp only [writeDst_xreg, liftSail, wX_bits_stateAfterWrite] at written
    cases written
    cases source with
    | vreg register => rfl
    | xreg rs =>
      have distinct : rd ≠ rs := by
        intro same
        subst rd
        exact different rfl
      obtain ⟨old, read⟩ := (readable_of_present pre.sail present rs).exists_value
      have before := readSrc_xreg_run_of_read rs pre old read
      have after := readSrc_xreg_run_of_read rs
        { pre with sail := stateAfterWrite pre.sail rd value } old
        (rX_bits_stateAfterWrite_of_ne rd rs value old pre.sail distinct read)
      exact (lookup_readSrc_value _ _ _ _ after).2.symm.trans
        (lookup_readSrc_value _ _ _ _ before).2
  | vreg rd =>
    by_cases below32 : rd.toNat < 32
    · simp only [writeDst_vreg, writeVReg, below32, ↓reduceIte,
        throw, throwThe, MonadExceptOf.throw, EStateM.throw] at written
      cases written
    · simp only [writeDst_vreg, writeVReg, below32, ↓reduceIte,
        modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet] at written
      cases written
      cases source with
      | xreg register => rfl
      | vreg rs =>
        have distinct : rs ≠ rd := by
          intro same
          subst rs
          exact different rfl
        simp only [sourceValue, distinct, ↓reduceIte]

theorem sourceValue_writeDst_same (destination : Dst)
    (value : BitVec 64) (pre post : SailJoltState)
    (nonzero : TraceWitness.destinationRegisterAddress destination ≠ 0)
    (written : writeDst destination value pre = .ok () post) :
    sourceValue (destinationSource destination) post = value := by
  cases destination with
  | xreg rd =>
    simp only [writeDst_xreg, liftSail, wX_bits_stateAfterWrite] at written
    cases written
    have distinct : rd ≠ .Regidx 0 := by
      intro same
      subst rd
      exact nonzero rfl
    have read := readSrc_xreg_run_of_read rd
      { pre with sail := stateAfterWrite pre.sail rd value } value
      (rX_after_stateAfterWrite rd value pre.sail distinct)
    exact (lookup_readSrc_value _ _ _ _ read).2.symm
  | vreg rd =>
    by_cases below32 : rd.toNat < 32
    · simp only [writeDst_vreg, writeVReg, below32, ↓reduceIte,
        throw, throwThe, MonadExceptOf.throw, EStateM.throw] at written
      cases written
    · simp only [writeDst_vreg, writeVReg, below32, ↓reduceIte,
        modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet] at written
      cases written
      simp only [destinationSource, sourceValue, ↓reduceIte]

variable {joltInstance : JoltInstance SourceInstruction} {privateInputs : JoltPrivateInputs}

/-- A selected row without a destination leaves the register table unchanged.
This keeps the live set unchanged; for example, an assertion preserves
agreement on its live division temporaries. -/
theorem RegisterAgreementOn.noWrite {live : Fin 128 → Prop}
    (charAbove2pow127 : 2 ^ 127 < ringChar F)
    (context : ConstraintContext joltInstance privateInputs params)
    (equations : ConstraintEquations context.bytecode context.initialRam context.io context.entry witness)
    {t : Fin params.traceLength} (next : t.val + 1 < params.traceLength)
    (chosen : Fin (2 ^ params.logBytecodeK)) (selected : bytecodeRa witness chosen t = 1)
    {row : JoltInstructionRow} (rowIs : bytecodeRow context.bytecode chosen.val = some row)
    (destinationIs : row.instruction.destination? = none)
    {state : SailJoltState} (agrees : RegisterAgreementOn live witness t state) :
    RegisterAgreementOn live witness ⟨t.val + 1, next⟩ state := by
  refine ⟨agrees.present, ?_⟩
  intro register member
  rw [registersVal_succ_of_selected_bytecode charAbove2pow127
    context equations register t next chosen selected]
  simpa only [rowIs, Option.bind_some, bytecodeRdRegister_eq_destination,
    destinationIs, Option.map_none] using agrees.values register member

/-- A selected row without a destination leaves the register table unchanged.
This transports agreement when an instruction, such as an assertion, keeps the state. -/
theorem RegisterAgreement.noWrite
    (charAbove2pow127 : 2 ^ 127 < ringChar F)
    (context : ConstraintContext joltInstance privateInputs params)
    (equations : ConstraintEquations context.bytecode context.initialRam context.io context.entry witness)
    {t : Fin params.traceLength} (next : t.val + 1 < params.traceLength)
    (chosen : Fin (2 ^ params.logBytecodeK)) (selected : bytecodeRa witness chosen t = 1)
    {row : JoltInstructionRow} (rowIs : bytecodeRow context.bytecode chosen.val = some row)
    (destinationIs : row.instruction.destination? = none)
    {state : SailJoltState} (agrees : RegisterAgreement witness t state) :
    RegisterAgreement witness ⟨t.val + 1, next⟩ state := by
  exact ((agrees.toOn (fun _ => True)).noWrite charAbove2pow127 context equations
    next chosen selected rowIs destinationIs).toFull (fun _ => True.intro)

/-- A selected instruction's successful destination write extends register
agreement to the next cycle when its value matches `RdWriteValue`. Canonicality
comes from expansion. The x0 case uses the proved zero-table invariant, since
Sail discards that write. The destination becomes live; for example, REM's
advice write makes temporary 40 live without requiring its previous value.
The final cycle has no next register-table column. -/
theorem RegisterAgreementOn.write {live : Fin 128 → Prop}
    (charAbove2pow128Minus2pow64 : 2 ^ 128 - 2 ^ 64 < ringChar F)
    (context : ConstraintContext joltInstance privateInputs params)
    (equations : ConstraintEquations context.bytecode context.initialRam context.io context.entry witness)
    {t : Fin params.traceLength} (next : t.val + 1 < params.traceLength)
    (chosen : Fin (2 ^ params.logBytecodeK)) (selected : bytecodeRa witness chosen t = 1)
    {row : JoltInstructionRow} (rowIs : bytecodeRow context.bytecode chosen.val = some row)
    {destination : Dst} (destinationIs : row.instruction.destination? = some destination)
    {pre post : SailJoltState} (agrees : RegisterAgreementOn live witness t pre)
    (value : BitVec 64) (encoded : witness.RdWriteValue t = (value.toNat : F))
    (written : writeDst destination value pre = .ok () post) :
    RegisterAgreementOn
      (fun register => live register ∨ register = TraceWitness.destinationRegisterAddress destination)
      witness ⟨t.val + 1, next⟩ post := by
  refine ⟨RegistersKept.write_rule destination value pre post () written agrees.present, ?_⟩
  intro register member
  by_cases zero : register = 0
  · subst register
    rw [registersVal_x0 charAbove2pow128Minus2pow64 context equations]
    change (0 : F) = ((0 : BitVec 64).toNat : F)
    simp
  have canonical := JoltConstraints.RegisterEncoding.instruction_destination_canonical _ _
    (bytecodeRow_rowOk context rowIs).canonical destinationIs
  rw [registersVal_succ_of_selected_bytecode (two_pow_127_lt_char charAbove2pow128Minus2pow64)
    context equations register t next chosen selected]
  simp only [rowIs, Option.bind_some, bytecodeRdRegister_eq_destination,
    destinationIs, Option.map_some]
  by_cases same : register = TraceWitness.destinationRegisterAddress destination
  · subst register
    rw [ite_eq_left rfl, encoded, source_of_destination destination canonical,
      sourceValue_writeDst_same destination value pre post zero written]
  · rw [ite_eq_right same, agrees.values register (member.resolve_right same)]
    rw [sourceValue_writeDst_other destination _ value pre post
      (by simpa only [JoltConstraints.RegisterEncoding.source_encode_decode, BitVec.toFin_ofFin] using same)
      agrees.present written]

/-- A selected instruction's successful destination write extends register
agreement to the next cycle when its value matches `RdWriteValue`. Canonicality
comes from expansion. The x0 case uses the proved zero-table invariant, since
Sail discards that write. The final cycle has no next register-table column.
For example, an AND write preserves agreement on all other registers. -/
theorem RegisterAgreement.write
    (charAbove2pow128Minus2pow64 : 2 ^ 128 - 2 ^ 64 < ringChar F)
    (context : ConstraintContext joltInstance privateInputs params)
    (equations : ConstraintEquations context.bytecode context.initialRam context.io context.entry witness)
    {t : Fin params.traceLength} (next : t.val + 1 < params.traceLength)
    (chosen : Fin (2 ^ params.logBytecodeK)) (selected : bytecodeRa witness chosen t = 1)
    {row : JoltInstructionRow} (rowIs : bytecodeRow context.bytecode chosen.val = some row)
    {destination : Dst} (destinationIs : row.instruction.destination? = some destination)
    {pre post : SailJoltState} (agrees : RegisterAgreement witness t pre)
    (value : BitVec 64) (encoded : witness.RdWriteValue t = (value.toNat : F))
    (written : writeDst destination value pre = .ok () post) :
    RegisterAgreement witness ⟨t.val + 1, next⟩ post := by
  exact ((agrees.toOn (fun _ => True)).write charAbove2pow128Minus2pow64 context equations
    next chosen selected rowIs destinationIs value encoded written).toFull
      (fun _ => Or.inl True.intro)

end JoltConstraints.Soundness
