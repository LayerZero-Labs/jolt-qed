import JoltConstraints.theorems.SailSoundness.AssumptionsSatisfied.MemoryFacts
import JoltConstraints.theorems.MemoryRowExecution
import JoltBytecode.InstructionEquivalence.Instructions.StoreFamily.ProgramBlocks

open Sail Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
  LeanRV64D LeanRV64D.Functions JoltISA JoltConstraints JoltConstraints.Soundness

set_option autoImplicit false

noncomputable section

namespace SailStores

local macro "storeRunHelper%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `JoltBytecode.InstructionEquivalence.Instructions.StoreFamily.ProgramBlocks
    (`StoreProgramBlocks ++ n.getId)))

theorem ramLoad_of_address {a : BitVec 64} {Q : SailJoltState}
    (h : Assumptions.JoltLoadAddressOk a Q) (inRam : RAM_START_ADDRESS ≤ a.toNat) :
    Assumptions.JoltRamLoadOk a Q := by
  have hin := h.in_ram_or_io
  rw [ite_eq_right (by omega)] at hin
  exact ⟨inRam, hin⟩

theorem ramStore_of_address {a v : BitVec 64} {Q : SailJoltState} {w : Nat}
    (h : Assumptions.JoltStoreAddressOk a Q v w) (inRam : RAM_START_ADDRESS ≤ a.toNat) :
    Assumptions.JoltRamStoreOk a Q v w := by
  have hin := h.in_ram_or_io
  rw [ite_eq_right (by omega)] at hin
  exact ⟨inRam, hin, h.preserves_protected⟩

private def floorWidth : AccessWidth → MemoryWidth
  | .byte => .byte
  | .halfword => .halfword
  | .word => .word

private theorem floorLoad_write (width : AccessWidth) (rs1 : regidx)
    (imm : BitVec 64) (pre post : SailJoltState)
    (runs : execInstr (LoadFamily.floorLoadRow width (.vreg 40) (.xreg rs1) imm
      .normal (.E_SAMO_Addr_Align ())) pre = .ok RETIRE_SUCCESS post) :
    (sourceValue (.xreg rs1) pre + imm) &&& LoadFamily.alignmentMask width = 0 ∧
      Assumptions.JoltLoadAddressOk ((sourceValue (.xreg rs1) pre + imm) &&& ~~~7) pre ∧
      post = stateAfterVRegWrite pre 40 (Mmu.ram_doubleword pre.sail.mem
        ((sourceValue (.xreg rs1) pre + imm) &&& ~~~7).toNat) := by
  let instruction := LoadFamily.floorLoadRow width (.vreg 40) (.xreg rs1) imm
    .normal (.E_SAMO_Addr_Align ())
  have row : LoadRow instruction (floorWidth width) (.vreg 40) (.xreg rs1) imm := by
    refine ⟨.normal, .E_SAMO_Addr_Align (), ?_⟩
    cases width <;> rfl
  let advice : instruction.RuntimeAdvice := by cases width <;> exact ()
  have runs' : execInstr (instruction.withRuntimeAdvice advice) pre = .ok RETIRE_SUCCESS post := by
    rw [withRuntimeAdvice_eq_of_noAdvice _ advice row.metadata.noAdvice]
    exact runs
  have aligned := (row.aligned_continuation_of_run advice pre post runs').1
  obtain ⟨result, middle, loaded⟩ := row.load_of_run advice pre post runs'
  have postEq := row.vreg_post_of_run (by unfold WritableVReg; decide) advice pre post runs'
  have address : (floorWidth width).accessed (sourceValue (.xreg rs1) pre + imm) =
      (sourceValue (.xreg rs1) pre + imm) &&& ~~~7 := by cases width <;> rfl
  rw [address] at postEq loaded
  refine ⟨?_, (SailMemory.load_ok_of_run _ pre middle result loaded).2, postEq⟩
  cases width <;> exact aligned

private theorem floorStore_store (width : AccessWidth) (rs1 : regidx)
    (imm : BitVec 64) (pre post : SailJoltState)
    (runs : execInstr ((storeRunHelper% floorStoreRow) width (.xreg rs1) 40 imm
      (.E_SAMO_Addr_Align ())) pre = .ok RETIRE_SUCCESS post) :
    ∃ result, Mmu.store_doubleword ((sourceValue (.xreg rs1) pre + imm) &&& ~~~7)
      (pre.vregs 40) pre = .ok result post := by
  let instruction := (storeRunHelper% floorStoreRow) width (.xreg rs1) 40 imm
    (.E_SAMO_Addr_Align ())
  have row : StoreRow instruction (floorWidth width) (.xreg rs1) (.vreg 40) imm := by
    refine ⟨.E_SAMO_Addr_Align (), ?_⟩
    cases width <;> rfl
  let advice : instruction.RuntimeAdvice := by cases width <;> exact ()
  have stored := row.store_of_run 0 advice pre post (by
    rw [withRuntimeAdvice_eq_of_noAdvice _ advice row.metadata.noAdvice,
      execWithTapeAnswer_of_ne _ 0 row.access.not_tape]
    exact runs)
  have address : (floorWidth width).accessed (sourceValue (.xreg rs1) pre + imm) =
      (sourceValue (.xreg rs1) pre + imm) &&& ~~~7 := by cases width <;> rfl
  rw [address] at stored
  simpa only [sourceValue] using stored

theorem laneStore_store_of_run (width : AccessWidth) (rs1 rs2 : regidx)
    (imm : BitVec 64) (pre post : SailJoltState)
    (baseRead : rX_bits rs1 pre.sail = .ok (sourceValue (.xreg rs1) pre) pre.sail)
    (valueRead : rX_bits rs2 pre.sail = .ok (sourceValue (.xreg rs2) pre) pre.sail)
    (runs : Program.Run (StoreProgramBlocks.laneStoreProgram width rs1 rs2 imm) pre post) :
    (sourceValue (.xreg rs1) pre + imm) &&& LoadFamily.alignmentMask width = 0 ∧
    Assumptions.JoltLoadAddressOk ((sourceValue (.xreg rs1) pre + imm) &&& ~~~7) pre ∧
    ∃ middle result,
      middle.sail = pre.sail ∧ middle.jolt_device = pre.jolt_device ∧
      middle.code_guard = pre.code_guard ∧
      Mmu.store_doubleword ((sourceValue (.xreg rs1) pre + imm) &&& ~~~7)
        (StoreProgramBlocks.fusedSpliceValue width
          (Mmu.ram_doubleword pre.sail.mem
            ((sourceValue (.xreg rs1) pre + imm) &&& ~~~7).toNat)
          (sourceValue (.xreg rs2) pre) (sourceValue (.xreg rs1) pre + imm)) middle =
        .ok result post := by
  rw [(storeRunHelper% laneStoreProgram_rows)] at runs
  obtain ⟨loaded, loadRun, restRun⟩ := execProgram_append_succeeds_inv _ _ pre post runs
  obtain ⟨loaded', rowRun, doneRun⟩ := execProgram_instr_run_retire_inv _ _ pre loaded loadRun
  have loadedEq : loaded' = loaded := by
    simpa only [execProgram_done, EStateM.run, pure, EStateM.pure,
      EStateM.Result.ok.injEq, true_and] using doneRun
  subst loaded'
  obtain ⟨aligned, loadOk, loadedShape⟩ := floorLoad_write width rs1 imm pre loaded rowRun
  subst loaded
  obtain ⟨middle, spliceRun, sailSame, value, deviceSame⟩ :=
    (storeRunHelper% fusedSpliceBlock) width 40 41 (by decide)
      (by unfold WritableVReg; decide) (by unfold WritableVReg; decide)
      rs1 rs2 imm _ _ (stateAfterVRegWrite pre 40 _)
      (by simpa only [stateAfterVRegWrite] using baseRead)
      (by simpa only [stateAfterVRegWrite] using valueRead)
  obtain ⟨actual, actualRun, storeRun⟩ := execProgram_append_succeeds_inv _ _ _ post restRun
  have actualEq : actual = middle := (EStateM.Result.ok.inj (actualRun.symm.trans spliceRun)).2
  subst actual
  obtain ⟨stored, rowStore, doneStore⟩ := execProgram_instr_run_retire_inv _ _ middle post storeRun
  have storedEq : stored = post := by
    simpa only [execProgram_done, EStateM.run, pure, EStateM.pure,
      EStateM.Result.ok.injEq, true_and] using doneStore
  subst stored
  obtain ⟨result, stored⟩ := floorStore_store width rs1 imm middle post rowStore
  have sailEq : middle.sail = pre.sail := sailSame
  have sourceEq : sourceValue (.xreg rs1) middle = sourceValue (.xreg rs1) pre := by
    cases rs1; simp only [sourceValue, sailEq]
  rw [sourceEq, value] at stored
  refine ⟨aligned, loadOk, middle, result, sailEq, deviceSame, ?_, ?_⟩
  · simpa only [stateAfterVRegWrite] using JoltIOSetupFrame.code_guard_of_program_run spliceRun
  · simpa only [stateAfterVRegWrite, ite_true] using stored

theorem laneStore_address_ok (width : AccessWidth) (rs1 rs2 : regidx)
    (imm : BitVec 12) (pre post : SailJoltState)
    (baseRead : rX_bits rs1 pre.sail = .ok (sourceValue (.xreg rs1) pre) pre.sail)
    (valueRead : rX_bits rs2 pre.sail = .ok (sourceValue (.xreg rs2) pre) pre.sail)
    (regions : RegionsWordAligned pre.jolt_device.memory_layout)
    (runs : Program.Run (StoreProgramBlocks.laneStoreProgram width rs1 rs2
      (sign_extend (m := 64) imm)) pre post) :
    Assumptions.JoltLoadAddressOk
      (compute_aligned_dword_base_address (sourceValue (.xreg rs1) pre) imm) pre ∧
    Assumptions.JoltStoreOk (load_effective_address (sourceValue (.xreg rs1) pre) imm)
      (sourceValue (.xreg rs2) pre) (StoreProgramBlocks.accessBytes width) pre := by
  obtain ⟨_, loadOk, middle, result, sailSame, deviceSame, codeSame, stored⟩ :=
    laneStore_store_of_run width rs1 rs2 (sign_extend (m := 64) imm) pre post
      baseRead valueRead runs
  have guard := (SailMemory.store_ok_of_run _ _ middle post result stored
    (by rw [deviceSame]; exact regions)).2
  have moved := guard.transfer (congrArg JoltDevice.memory_layout deviceSame).symm codeSame.symm
    (congrArg (fun s : SailState => s.mem) sailSame).symm
  refine ⟨loadOk, ⟨?_⟩⟩
  rw [StoreProgramBlocks.storeDwordValue_eq_fusedSpliceValue]
  exact moved

theorem nativeStore_address_ok (rs1 rs2 : regidx) (imm : BitVec 12)
    (pre post : SailJoltState) (regions : RegionsWordAligned pre.jolt_device.memory_layout)
    (runs : execInstr (.SD (.xreg rs1) (.xreg rs2) (sign_extend (m := 64) imm)) pre =
      .ok RETIRE_SUCCESS post) :
    (load_effective_address (sourceValue (.xreg rs1) pre) imm) &&& 7 = 0 ∧
    Assumptions.JoltStoreAddressOk
      (compute_aligned_dword_base_address (sourceValue (.xreg rs1) pre) imm) pre
      (sourceValue (.xreg rs2) pre) 8 := by
  let instruction := Instr.SD (.xreg rs1) (.xreg rs2) (sign_extend (m := 64) imm)
  have row : StoreRow instruction .double (.xreg rs1) (.xreg rs2)
      (sign_extend (m := 64) imm) := ⟨.E_SAMO_Addr_Align (), rfl⟩
  obtain ⟨aligned, result, stored⟩ := row.aligned_store_of_run 0 () pre post (by
    rw [withRuntimeAdvice_eq_of_noAdvice instruction () row.metadata.noAdvice,
      execWithTapeAnswer_of_ne _ 0 row.access.not_tape]
    exact runs)
  have cleared := BitVec.and_not_eq_self_of_and_eq_zero
    (sourceValue (.xreg rs1) pre + sign_extend (m := 64) imm) 7 aligned
  refine ⟨aligned, ?_⟩
  change Assumptions.JoltStoreAddressOk
    ((sourceValue (.xreg rs1) pre + sign_extend (m := 64) imm) &&& ~~~7) pre _ _
  rw [cleared]
  exact (SailMemory.store_ok_of_run _ _ pre post result stored regions).2

end SailStores
