import JoltConstraints.theorems.Soundness.Layer5.RamStore
import JoltConstraints.theorems.Soundness.Layer5.SharedMemoryChecks
import JoltConstraints.theorems.Soundness.Layer3.Updates
import JoltConstraints.theorems.Soundness.Layer5.MemoryRows
import JoltConstraints.theorems.Soundness.Layer5.RegisterInputs

open LeanRV64D

/-! Connect a selected store row to an actual shared-memory write. The rows are
SD and the floor stores VirtualStoreB/H/W, classified by `StoreRow`. Register
agreement supplies both operands; the constraints force the accessed doubleword,
natural alignment, stored value and single-word table update. The address checks
are the local facts supplied by the verifier domain checks
through the access-count and protected-increment claims. The shared-memory case starts at
RAM_START_ADDRESS; I/O and RAM stores update the same map.
Jolt's tracer at ff6fc6568: `tracer/src/instruction/sd.rs` (`SD::exec`),
`tracer/src/instruction/floor_access.rs` (`store`) and
`tracer/src/emulator/mmu.rs` (`Mmu::store_doubleword`). -/

set_option autoImplicit false

namespace JoltConstraints.Soundness

open Sail Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail LeanRV64D LeanRV64D.Functions JoltISA

variable {F : Type} [Field F] {params : WitnessParams} {witness : WitnessType F params}
  {joltInstance : JoltInstance SourceInstruction} {privateInputs : JoltPrivateInputs}
  (charAbove2pow128Minus2pow64 : 2 ^ 128 - 2 ^ 64 < ringChar F)
  (context : ConstraintContext joltInstance privateInputs params)
  (equations : ConstraintEquations context.bytecode context.initialRam context.io context.entry witness)
  {t : Fin params.traceLength} {slot : Fin (2 ^ params.logBytecodeK)}
  (selected : bytecodeRa witness slot t = 1)
  {row : JoltInstructionRow} (rowIs : bytecodeRow context.bytecode slot.val = some row)
  {width : MemoryWidth} {base source : Src} {imm : BitVec 64}
  (storeRow : StoreRow row.instruction width base source imm)

include context rowIs storeRow in
/-- A selected store row has canonical base and value operands.
For example, a virtual source cannot alias architectural register x1.
See jolt/crates/jolt-program/src/expand/allocator.rs
(`RISCV_REGISTER_BASE`, `ExpansionAllocator::allocate`) at ff6fc6568. -/
theorem StoreRow.canonical :
    JoltISA.RegisterEncoding.sourceIsCanonical base = true ∧
    JoltISA.RegisterEncoding.sourceIsCanonical source = true := by
  have valid := (bytecodeRow_rowOk context rowIs).canonical
  rw [storeRow.metadata.canonical] at valid
  simpa only [Bool.and_eq_true] using valid

include charAbove2pow128Minus2pow64 context equations selected rowIs storeRow

/-- A selected store row writes its live value source to RamWriteValue.
For example, VirtualStoreB writes the merged doubleword in its second source. -/
theorem store_write_value {live : Fin 128 → Prop} {pre : SailJoltState}
    (agrees : RegisterAgreementOn live witness t pre)
    (sourceLive : live (TraceWitness.sourceRegisterAddress source)) :
    witness.RamWriteValue t = ((sourceValue source pre).toNat : F) := by
  have bound := two_pow_127_lt_char charAbove2pow128Minus2pow64
  have facts := storeRow.metadata
  have sourceIs := agrees.rs2Value bound context equations selected rowIs source
    (storeRow.canonical context rowIs).2 facts.rs2Register sourceLive
  have store : witness.OpFlags .Store t = 1 := by
    simpa only [bytecodeCircuitFlag, rowIs, JoltMetadata.circuitFlag, facts.store] using!
      opFlag_of_selected_bytecode bound context equations .Store t slot selected
  have relation := equations.rs2EqRamWriteIfStore t
  rw [store, one_mul, sourceIs] at relation
  exact (sub_eq_zero.mp relation).symm

/-- In the shared-memory case, a store row succeeds with the constrained value, and its
post-state changes only memory, which reads as the old memory with the accessed doubleword
written (an input or advice store keeps its bytes, as Jolt's tracer does). The selected table word
receives that value, all other words stay unchanged, and register agreement is
preserved. The final-cycle case updates RamValFinal rather than assuming a
following trace column exists.
Only the base and stored-value registers must be live; for example, both may
be temporaries initialized by earlier rows of the same expansion. -/
theorem store_shared_step (regionFits : joltInstance.RamRegionFits)
    {live : Fin 128 → Prop} {pre : SailJoltState}
    (agrees : RegisterAgreementOn live witness t pre)
    (baseLive : live (TraceWitness.sourceRegisterAddress base))
    (sourceLive : live (TraceWitness.sourceRegisterAddress source))
    (layoutIs : pre.jolt_device.memory_layout = context.io.memory_layout)
    (codeIs : pre.codeRegion = ramCodeRegion context.bytecode context.io.memory_layout)
    (ram : SharedRamAgreement context.io.memory_layout (fun index => witness.RamVal index t) pre)
    (answer : BitVec 64) (advice : row.instruction.RuntimeAdvice) :
    let address := width.accessed (sourceValue base pre + imm)
    let value := sourceValue source pre
    witness.RamWriteValue t = (value.toNat : F) ∧
    ∃ post : SailJoltState,
    post = { pre with sail := { pre.sail with mem := post.sail.mem } } ∧
    execWithTapeAnswer (row.instruction.withRuntimeAdvice advice) answer pre =
      .ok RETIRE_SUCCESS post ∧
    ∃ chosen : Fin params.ramSize,
      witness.RamRa chosen t = 1 ∧
      address.toNat = ramLowestAddress context.io.memory_layout + 8 * chosen.val ∧
      (∀ index : Fin params.ramSize,
        Mmu.ram_doubleword post.sail.mem
          (ramLowestAddress context.io.memory_layout + 8 * index.val) =
          if index = chosen then value else Mmu.ram_doubleword pre.sail.mem
            (ramLowestAddress context.io.memory_layout + 8 * index.val)) ∧
      (∀ next : t.val + 1 < params.traceLength,
        RegisterAgreementOn live witness ⟨t.val + 1, next⟩ post ∧
        ∀ index, witness.RamVal index ⟨t.val + 1, next⟩ =
          if index = chosen then (value.toNat : F) else witness.RamVal index t) ∧
      (∀ _last : t.val + 1 = params.traceLength, ∀ index,
        witness.RamValFinal index =
          if index = chosen then (value.toNat : F) else witness.RamVal index t) := by
  dsimp only
  have bound := two_pow_127_lt_char charAbove2pow128Minus2pow64
  have facts := storeRow.metadata
  have canonical := storeRow.canonical context rowIs
  have baseRead := (agrees.read base canonical.1 baseLive).1
  have sourceRead := (agrees.read source canonical.2 sourceLive).1
  have baseIs := agrees.rs1Value bound context equations selected rowIs base canonical.1
    facts.rs1Register baseLive
  obtain ⟨encoded, aligned, -⟩ := AccessRow.address_encoded charAbove2pow128Minus2pow64 context equations
    selected rowIs storeRow.access regionFits (sourceValue base pre) baseIs
  have wordAligned := ramAddress_mask_aligned bound context equations t _ encoded
  have stored := store_write_value charAbove2pow128Minus2pow64 context equations selected rowIs storeRow
    agrees sourceLive
  have memory : witness.OpFlags .Load t + witness.OpFlags .Store t = 1 := by
    rw [opFlag_of_selected_bytecode bound context equations .Load t slot selected,
      opFlag_of_selected_bytecode bound context equations .Store t slot selected]
    simp only [bytecodeCircuitFlag, rowIs, JoltMetadata.circuitFlag, facts.notLoad, facts.store]
    norm_num
  obtain ⟨chosen, one, _⟩ := ramRa_unique_of_memory bound context equations t memory
  have addressIs := ramAddress_eq_of_selected bound context equations t chosen one _ encoded
  have checked (k : Nat) (within : k < 8) : Mmu.effective_address_ok pre.jolt_device
      ((width.accessed (sourceValue base pre + imm)).toNat + k) true = true := by
    rw [addressIs]
    exact ram_word_address_checks context pre.jolt_device layoutIs chosen k within true
  have peripheral (k : Nat) (_within : k < 8) : Mmu.unsupported_store
      ((width.accessed (sourceValue base pre + imm)).toNat + k) = false := by
    rw [addressIs]
    exact (ram_word_peripheral_checks context pre.jolt_device layoutIs chosen k).2
  have preservesProtected := protected_store_of_constraints bound context equations t pre
    layoutIs codeIs ram chosen one _ (sourceValue source pre) encoded stored
  have regions : RegionsWordAligned pre.jolt_device.memory_layout := by
    have publicIo := context.publicIo
    unfold JoltInstance.public_io at publicIo
    obtain ⟨layout, built, ioIs⟩ := Option.bind_eq_some_iff.mp publicIo
    have ioLayout : context.io.memory_layout = layout := by
      rw [← Option.some.inj ioIs]
    rw [layoutIs, ioLayout]
    exact RegionsWordAligned.of_new built
  obtain ⟨post, write, postShape, postBytes⟩ := store_doubleword_of_checks pre
    (width.accessed (sourceValue base pre + imm)) (sourceValue source pre) wordAligned checked
    peripheral preservesProtected regions
  refine ⟨stored, post, postShape,
    storeRow.exec_rule pre _ baseRead sourceRead aligned _ write answer advice,
    chosen, one, addressIs, ?_, ?_, ?_⟩
  · intro index
    rw [postBytes.ram_doubleword]
    simpa only [Fin.val_inj] using ram_store_index pre.sail
      (width.accessed (sourceValue base pre + imm)) (sourceValue source pre)
      (ramLowestAddress context.io.memory_layout) chosen.val index.val addressIs
  · intro next
    have after : RegisterAgreementOn live witness t post := by
      rw [postShape]
      exact ⟨agrees.present, agrees.values⟩
    refine ⟨after.noWrite bound context equations next slot selected rowIs facts.noDestination, ?_⟩
    intro index
    rw [ramVal_succ_of_selected bound context equations index t next chosen one, stored]
  · intro last index
    rw [ramValFinal_of_selected bound context equations index t last chosen one, stored]

end JoltConstraints.Soundness
