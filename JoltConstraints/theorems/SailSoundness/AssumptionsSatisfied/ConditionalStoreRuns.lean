import JoltConstraints.theorems.SailSoundness.AssumptionsSatisfied.AtomicStoreRuns
import JoltBytecode.InstructionEquivalence.Instructions.System.Sc

open Sail Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
  LeanRV64D LeanRV64D.Functions JoltISA JoltConstraints JoltConstraints.Soundness

set_option autoImplicit false
noncomputable section

namespace SailStores

theorem floor_toNat (a : BitVec 64) : (a &&& -8#64).toNat = a.toNat / 8 * 8 := by
  rw [BitVec.toNat_and]
  have hneg8 : (-8#64 : BitVec 64).toNat = 18446744073709551608 := by decide
  rw [hneg8]
  have ha := a.isLt
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, show a.toNat / 8 * 8 = (a.toNat >>> 3) <<< 3 by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]]
  rw [Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases hlt : i < 3
  · have hmask : (18446744073709551608 : Nat).testBit i = false := by
      interval_cases i <;> decide
    rw [hmask, Bool.and_false, decide_eq_false (by omega), Bool.false_and]
  · rw [show 3 + (i - 3) = i by omega, decide_eq_true (by omega), Bool.true_and]
    by_cases hhi : i < 64
    · have hmask : (18446744073709551608 : Nat).testBit i = true := by
        interval_cases i <;> decide
      rw [hmask, Bool.and_true]
    · have hz : a.toNat.testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (by omega)))
      rw [hz, Bool.false_and]

theorem ram_floor (a : BitVec 64) (h : RAM_START_ADDRESS ≤ a.toNat) :
    RAM_START_ADDRESS ≤ (amoWordBase a).toNat := by
  have floor := floor_toNat a
  have base : amoWordBase a = a &&& -8#64 := rfl
  rw [base, floor]
  simp only [RAM_START_ADDRESS] at h ⊢
  omega

theorem ram_of_check (scratch : JoltISA.VReg) (writable : WritableVReg scratch) (rs1 : regidx)
    (pre post : SailJoltState) (address : BitVec 64) (tail : Program)
    (baseRead : rX_bits rs1 pre.sail = .ok address pre.sail)
    (runs : Program.Run ((SystemProofs.reservationRamCheck scratch rs1).append tail) pre post) :
    RAM_START_ADDRESS ≤ address.toNat := by
  unfold Program.Run SystemProofs.reservationRamCheck at runs
  obtain ⟨checked, luiRun, rest⟩ := execProgram_instr_run_retire_inv _ _ pre post runs
  obtain ⟨_, assertRun, _⟩ := execProgram_instr_run_retire_inv _ _ checked post rest
  rw [execInstr_lui_vreg_run scratch _ pre writable] at luiRun
  cases luiRun
  by_contra low
  have err := virtual_assert_lte_real_run_err scratch rs1
    { pre with vregs := fun r => if r = scratch then 2147483648#64 else pre.vregs r }
    address baseRead (by
      simp only [ite_true]
      simp only [RAM_START_ADDRESS] at low
      simp only [BitVec.toNat_ofNat]
      omega)
  have clash := assertRun.symm.trans err
  cases clash

theorem sc_dword_of_select {addr src : BitVec 64} {js : SailJoltState}
    (h : Assumptions.JoltRamStoreOk addr js
      (if addr == js.vregs 33#7 then src else Mmu.ram_doubleword js.sail.mem addr.toNat) 8) :
    Assumptions.JoltScDwordStoreOk addr src js := by
  refine ⟨?_⟩
  have hD : JoltISA.reservationDReg = 33#7 := rfl
  simp only [SystemProofs.sc_select_eq, hD]
  rw [← SystemProofs.ite_beq_symm]
  exact h

theorem sc_word_of_select {addr src : BitVec 64} {js : SailJoltState}
    (h : Assumptions.JoltRamStoreOk (amoWordBase addr) js
      (AtomicFamily.amoWordLaneMerged addr
        (Mmu.ram_doubleword js.sail.mem (amoWordBase addr).toNat)
        (if addr == js.vregs 32#7 then src else AtomicFamily.amoWordLaneOld addr
          (Mmu.ram_doubleword js.sail.mem (amoWordBase addr).toNat))) 8) :
    Assumptions.JoltScWordStoreOk addr src js := by
  refine ⟨?_⟩
  have hW : JoltISA.reservationWReg = 32#7 := rfl
  simp only [SystemProofs.sc_select_eq, hW]
  rw [← SystemProofs.ite_beq_symm]
  exact h

theorem scScratch_reserved (rd : regidx) :
    SystemProofs.scScratch rd ≠ 32#7 ∧ SystemProofs.scScratch rd ≠ 33#7 ∧
    SystemProofs.scScratch rd + 1#7 ≠ 32#7 ∧ SystemProofs.scScratch rd + 1#7 ≠ 33#7 ∧
    SystemProofs.scScratch rd + 2#7 ≠ 32#7 ∧ SystemProofs.scScratch rd + 2#7 ≠ 33#7 := by
  cases zero : isX0 rd <;> simp [SystemProofs.scScratch, zero]

theorem scPrefix_continue (rd rs1 : regidx) (reservation : JoltISA.VReg)
    (pre : SailJoltState) (address : BitVec 64)
    (baseRead : rX_bits rs1 pre.sail = .ok address pre.sail)
    (inRam : RAM_START_ADDRESS ≤ address.toNat)
    (disjoint : SystemProofs.scScratch rd ≠ reservation) (tail : Program) :
    (execProgram ((SystemProofs.reservationRamCheck (SystemProofs.scScratch rd) rs1).append
      ((SystemProofs.scCompareRows (SystemProofs.scScratch rd) reservation rs1).append tail))).run pre =
    (execProgram tail).run (stateAfterVRegWrite
      (stateAfterVRegWrite pre (SystemProofs.scScratch rd) 0x80000000#64)
      (SystemProofs.scScratch rd) (if address == pre.vregs reservation then 1#64 else 0#64)) := by
  let checked := stateAfterVRegWrite pre (SystemProofs.scScratch rd) 0x80000000#64
  have reserved : checked.vregs reservation = pre.vregs reservation := by
    simp only [checked, stateAfterVRegWrite, ite_eq_right (Ne.symm disjoint)]
  have checkRun := SystemProofs.reservationRamCheck_run (SystemProofs.scScratch rd)
    rs1 pre address (SystemProofs.scScratch_facts rd).1 baseRead inRam
  have compareRun := SystemProofs.scCompareRows_run (SystemProofs.scScratch rd)
    reservation rs1 checked address (SystemProofs.scScratch_facts rd).1 baseRead
  rw [reserved] at compareRun
  rw [execProgram_append_of_first_succeeds _ _ _ _ checkRun,
    execProgram_append_of_first_succeeds _ _ _ _ compareRun]

theorem scTemplates (rd rs1 rs2 : regidx) :
    (scdProgramAuto rd rs1 rs2 =
      (SystemProofs.reservationRamCheck (SystemProofs.scScratch rd) rs1).append
        ((SystemProofs.scCompareRows (SystemProofs.scScratch rd) 33#7 rs1).append
          (.instr (.LD .amo (.vreg (SystemProofs.scScratch rd + 1#7)) (.xreg rs1) 0#64)
            ((SystemProofs.scSelectRows (SystemProofs.scScratch rd + 2#7)
              (SystemProofs.scScratch rd + 1#7) (SystemProofs.scScratch rd) rs2).append
              (.instr (.SD (.xreg rs1) (.vreg (SystemProofs.scScratch rd + 2#7)) 0#64)
                ((SystemProofs.scClearRows true).append
                  (.instr (Encoded.XORI (sideEffectingRdZeroDst rd)
                    (.vreg (SystemProofs.scScratch rd)) 1#12) (.done RETIRE_SUCCESS)))))))) ∧
    (scwProgramAuto rd rs1 rs2 =
      (SystemProofs.reservationRamCheck (SystemProofs.scScratch rd) rs1).append
        ((SystemProofs.scCompareRows (SystemProofs.scScratch rd) 32#7 rs1).append
          (.instr (Encoded.ADDI (.vreg 32#7) (.vreg (SystemProofs.scScratch rd)) 0#12)
            ((amoPre64ProgramWithScratch rs1 (SystemProofs.scScratch rd)
              (SystemProofs.scScratch rd + 1#7) (SystemProofs.scScratch rd + 2#7)
              (.done RETIRE_SUCCESS)).append
              ((SystemProofs.scSelectRows (SystemProofs.scScratch rd + 1#7)
                (SystemProofs.scScratch rd) 32#7 rs2).append
                (.instr (Encoded.ADDI (.vreg 33#7) (.vreg (SystemProofs.scScratch rd + 1#7)) 0#12)
                  ((laneWindowOpen .word (.vreg (SystemProofs.scScratch rd))
                    (.vreg (SystemProofs.scScratch rd + 1#7)) (.xreg rs1) 0#64 .amo
                    (.E_SAMO_Addr_Align ()) (.done RETIRE_SUCCESS)).append
                    (laneWindowMerge .word (.vreg (SystemProofs.scScratch rd))
                      (.vreg (SystemProofs.scScratch rd + 1#7)) (.xreg rs1) 0#64 (.vreg 33#7)
                      (.E_SAMO_Addr_Align ())
                      (.instr (Encoded.XORI (sideEffectingRdZeroDst rd) (.vreg 32#7) 1#12)
                        (SystemProofs.scClearRows false)))))))))) := by
  cases zero : isX0 rd <;>
    simp [scdProgramAuto, scwProgramAuto, SystemProofs.reservationRamCheck,
      SystemProofs.scCompareRows, SystemProofs.scSelectRows, SystemProofs.scClearRows,
      SystemProofs.scScratch, zero, Program.append, RETIRE_SUCCESS,
      sideEffectingRdZeroDst, rdZeroRewriteVReg, inlineTmp, inlineRegisterBase,
      riscvRegisterBase, numReservedVirtualRegisters, riscvRegisterCount,
      amoPre64ProgramWithScratch, laneWindowOpen, laneWindowExtract, laneWindowMerge]
  all_goals exact ⟨rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, rfl, rfl⟩

theorem scdTemplate (rd rs1 rs2 : regidx) :
    scdProgramAuto rd rs1 rs2 =
      (SystemProofs.reservationRamCheck (SystemProofs.scScratch rd) rs1).append
        ((SystemProofs.scCompareRows (SystemProofs.scScratch rd) 33#7 rs1).append
          (.instr (.LD .amo (.vreg (SystemProofs.scScratch rd + 1#7)) (.xreg rs1) 0#64)
            ((SystemProofs.scSelectRows (SystemProofs.scScratch rd + 2#7)
              (SystemProofs.scScratch rd + 1#7) (SystemProofs.scScratch rd) rs2).append
              (.instr (.SD (.xreg rs1) (.vreg (SystemProofs.scScratch rd + 2#7)) 0#64)
                ((SystemProofs.scClearRows true).append
                  (.instr (Encoded.XORI (sideEffectingRdZeroDst rd)
                    (.vreg (SystemProofs.scScratch rd)) 1#12) (.done RETIRE_SUCCESS))))))) := (scTemplates rd rs1 rs2).1

private def scwWindowRows (rd rs1 rs2 : regidx) (tail : Program) : Program :=
  (amoPre64ProgramWithScratch rs1 (SystemProofs.scScratch rd)
    (SystemProofs.scScratch rd + 1#7) (SystemProofs.scScratch rd + 2#7)
    (.done RETIRE_SUCCESS)).append
    ((SystemProofs.scSelectRows (SystemProofs.scScratch rd + 1#7)
      (SystemProofs.scScratch rd) 32#7 rs2).append
      (.instr (Encoded.ADDI (.vreg 33#7) (.vreg (SystemProofs.scScratch rd + 1#7)) 0#12)
        ((laneWindowOpen .word (.vreg (SystemProofs.scScratch rd))
          (.vreg (SystemProofs.scScratch rd + 1#7)) (.xreg rs1) 0#64 .amo
          (.E_SAMO_Addr_Align ()) (.done RETIRE_SUCCESS)).append tail)))

theorem scwTemplate (rd rs1 rs2 : regidx) :
    scwProgramAuto rd rs1 rs2 =
      (SystemProofs.reservationRamCheck (SystemProofs.scScratch rd) rs1).append
        ((SystemProofs.scCompareRows (SystemProofs.scScratch rd) 32#7 rs1).append
          (.instr (Encoded.ADDI (.vreg 32#7) (.vreg (SystemProofs.scScratch rd)) 0#12)
            (scwWindowRows rd rs1 rs2
              (laneWindowMerge .word (.vreg (SystemProofs.scScratch rd))
                (.vreg (SystemProofs.scScratch rd + 1#7)) (.xreg rs1) 0#64 (.vreg 33#7)
                (.E_SAMO_Addr_Align ())
                (.instr (Encoded.XORI (sideEffectingRdZeroDst rd) (.vreg 32#7) 1#12)
                  (SystemProofs.scClearRows false)))))) := (scTemplates rd rs1 rs2).2

theorem scwWindow_continue (rd rs1 rs2 : regidx) (pre : SailJoltState)
    (address original source : BitVec 64) (success : Bool)
    (baseRead : rX_bits rs1 pre.sail = .ok address pre.sail)
    (valueRead : rX_bits rs2 pre.sail = .ok source pre.sail)
    (aligned : address &&& 3#64 = 0)
    (inRam : RAM_START_ADDRESS ≤ (amoWordBase address).toNat)
    (legal : Mmu.effective_address_ok pre.jolt_device (amoWordBase address).toNat false = true)
    (readWord : Mmu.load_doubleword (amoWordBase address) pre = .ok (.Ok original) pre)
    (originalEq : original = Mmu.ram_doubleword pre.sail.mem (amoWordBase address).toNat)
    (successEq : pre.vregs 32#7 = if success then 1#64 else 0#64) :
    ∃ opened,
      (∀ tail, (execProgram (scwWindowRows rd rs1 rs2 tail)).run pre =
        (execProgram tail).run opened) ∧
      opened.sail = pre.sail ∧
      opened.vregs (SystemProofs.scScratch rd) = original ∧
      opened.vregs (SystemProofs.scScratch rd + 1#7) = AtomicFamily.amoWordLaneMask address ∧
      (readSrc (.vreg 33#7)).run
        (stateAfterVRegWrite opened (SystemProofs.scScratch rd)
          (original &&& ~~~AtomicFamily.amoWordLaneMask address)) =
        .ok (if success then source else AtomicFamily.amoWordLaneOld address original)
          (stateAfterVRegWrite opened (SystemProofs.scScratch rd)
            (original &&& ~~~AtomicFamily.amoWordLaneMask address)) := by
  let flag := SystemProofs.scScratch rd
  let dword := flag + 1#7
  let lane := flag + 2#7
  let old := AtomicFamily.amoWordLaneOld address original
  let choice := if success then source else old
  let extracted := stateAfterVRegWrite
    (stateAfterVRegWrite (stateAfterVRegWrite pre dword original) lane
      (AtomicFamily.amoWordLaneMask address)) flag old
  let selected := stateAfterVRegWrite extracted dword choice
  let spilled := stateAfterVRegWrite selected 33#7 choice
  let opened := stateAfterVRegWrite (stateAfterVRegWrite spilled flag original) dword
    (AtomicFamily.amoWordLaneMask address)
  obtain ⟨fw, dw, lw, fd, fl, dl⟩ := SystemProofs.scScratch_facts rd
  obtain ⟨f32, f33, d32, d33, l32, l33⟩ := scScratch_reserved rd
  have extractRun := AtomicFamily.amo_word_lane_pre_run rs1 flag dword lane pre
    address original baseRead aligned readWord dw lw fw dl
  have oldEq : extracted.vregs flag = old := by simp only [extracted, stateAfterVRegWrite, ite_true]
  have bitsEq : extracted.vregs 32#7 = if success then 1#64 else 0#64 := by
    simp only [extracted, stateAfterVRegWrite, flag, dword, lane,
      ite_eq_right (Ne.symm f32), ite_eq_right (Ne.symm d32),
      ite_eq_right (Ne.symm l32), successEq]
  have selectRun : Program.Run (SystemProofs.scSelectRows dword flag 32#7 rs2) extracted selected := by
    have calculated := SystemProofs.scSelectRows_run dword flag 32#7 rs2 extracted source dw
      (Ne.symm fd) d32 valueRead
    simpa only [oldEq, bitsEq, SystemProofs.scSelect_value] using calculated
  have spillRun : (execInstr (Encoded.ADDI (.vreg 33#7) (.vreg dword) 0#12)).run selected =
      .ok RETIRE_SUCCESS spilled := by
    have choiceRead : selected.vregs dword = choice := by
      simp only [selected, stateAfterVRegWrite, ite_true]
    simpa only [choiceRead] using SystemProofs.reservationCopy_run 33#7 dword selected
      (by unfold WritableVReg; decide)
  have loadAgain : Mmu.load_doubleword (amoWordBase address) spilled = .ok (.Ok original) spilled := by
    have checked := Mmu.load_doubleword_ram spilled (amoWordBase address)
      (AtomicFamily.amo_word_base_aligned address) inRam legal
    simpa only [spilled, selected, extracted, stateAfterVRegWrite, originalEq] using checked
  have openRun := SystemProofs.scWordOpen_run rs1 flag dword spilled address original
    baseRead aligned loadAgain fw dw
  change flag ≠ dword at fd
  change Program.Run (laneWindowOpen .word (.vreg flag) (.vreg dword) (.xreg rs1) 0#64 .amo
    (.E_SAMO_Addr_Align ()) (.done RETIRE_SUCCESS)) spilled opened at openRun
  refine ⟨opened, ?_, rfl, ?_, ?_, ?_⟩
  · intro tail
    change (execProgram ((amoPre64ProgramWithScratch rs1 flag dword lane
      (.done RETIRE_SUCCESS)).append
      ((SystemProofs.scSelectRows dword flag 32#7 rs2).append
        (.instr (Encoded.ADDI (.vreg 33#7) (.vreg dword) 0#12)
          ((laneWindowOpen .word (.vreg flag) (.vreg dword) (.xreg rs1) 0#64 .amo
            (.E_SAMO_Addr_Align ()) (.done RETIRE_SUCCESS)).append tail))))).run pre = _
    rw [execProgram_append_of_first_succeeds _ _ _ _ extractRun,
      execProgram_append_of_first_succeeds _ _ _ _ selectRun,
      execProgram_instr_run_retire _ _ _ _ spillRun,
      execProgram_append_of_first_succeeds _ _ _ _ openRun]
  · change opened.vregs flag = original
    simp only [opened, stateAfterVRegWrite, ite_eq_right fd, ite_true]
  · change opened.vregs dword = AtomicFamily.amoWordLaneMask address
    simp only [opened, stateAfterVRegWrite, ite_true]
  · change (readSrc (.vreg 33#7)).run
      (stateAfterVRegWrite opened flag (original &&& ~~~AtomicFamily.amoWordLaneMask address)) =
      .ok choice (stateAfterVRegWrite opened flag (original &&& ~~~AtomicFamily.amoWordLaneMask address))
    simp only [EStateM.run, readSrc_vreg, readVReg_run, opened, spilled,
      stateAfterVRegWrite, flag, dword, ite_eq_right (Ne.symm f33),
      ite_eq_right (Ne.symm d33), ite_true]


theorem scd_facts (rd rs1 rs2 : regidx) (pre post : SailJoltState)
    (baseRead : rX_bits rs1 pre.sail = .ok (sourceValue (.xreg rs1) pre) pre.sail)
    (valueRead : rX_bits rs2 pre.sail = .ok (sourceValue (.xreg rs2) pre) pre.sail)
    (regions : RegionsWordAligned pre.jolt_device.memory_layout)
    (runs : Program.Run (scdProgramAuto rd rs1 rs2) pre post) :
    sourceValue (.xreg rs1) pre &&& 7 = 0 ∧
    Assumptions.JoltRamLoadOk (sourceValue (.xreg rs1) pre) pre ∧
    Assumptions.JoltScDwordStoreOk (sourceValue (.xreg rs1) pre) (sourceValue (.xreg rs2) pre) pre := by
  let flag := SystemProofs.scScratch rd
  let address := sourceValue (.xreg rs1) pre
  let success := address == pre.vregs 33#7
  let checked := stateAfterVRegWrite pre flag 0x80000000#64
  let compared := stateAfterVRegWrite checked flag (if success then 1#64 else 0#64)
  obtain ⟨flagWritable, oldWritable, resultWritable, flagOld, flagResult, oldResult⟩ :=
    SystemProofs.scScratch_facts rd
  change flag ≠ flag + 1#7 at flagOld
  rw [scdTemplate] at runs
  have inRam := ram_of_check flag flagWritable rs1 pre post address _ baseRead runs
  unfold Program.Run at runs
  rw [scPrefix_continue rd rs1 33#7 pre address baseRead inRam (scScratch_reserved rd).2.1] at runs
  have guards := dwordRmw_ram_guards_of_loaded (flag + 1#7) oldWritable rs1 rs2
    (.vreg (flag + 2#7))
    (fun rest => (SystemProofs.scSelectRows (flag + 2#7) (flag + 1#7) flag rs2).append rest)
    _ (fun source old => if success then source else old) compared post regions (by
      intro word loaded loadedEq
      have oldEq : loaded.vregs (flag + 1#7) = word := by
        simp only [loadedEq, stateAfterVRegWrite, ite_true]
      have flagEq : loaded.vregs flag = if success then 1#64 else 0#64 := by
        simp only [loadedEq, compared, checked, stateAfterVRegWrite,
          ite_eq_right flagOld, ite_true]
      have selectRun := SystemProofs.scSelectRows_run (flag + 2#7) (flag + 1#7) flag rs2
        loaded (sourceValue (.xreg rs2) pre) resultWritable (Ne.symm oldResult)
        (Ne.symm flagResult) (by rw [loadedEq]; exact valueRead)
      rw [oldEq, flagEq, SystemProofs.scSelect_value] at selectRun
      refine ⟨_, fun rest => execProgram_append_of_first_succeeds _ _ _ _ selectRun,
        ?_, ?_⟩
      · rw [loadedEq]; rfl
      · simp only [EStateM.run, readSrc_vreg, readVReg_run, stateAfterVRegWrite, ite_true]
        rfl) runs
  have loadOk : Assumptions.JoltLoadAddressOk address pre := ⟨guards.2.1.1⟩
  have storeOk : Assumptions.JoltStoreAddressOk address pre
      (if success then sourceValue (.xreg rs2) pre
        else Mmu.ram_doubleword pre.sail.mem address.toNat) 8 :=
    guards.2.2.transfer rfl rfl rfl
  exact ⟨guards.1, ramLoad_of_address loadOk inRam,
    sc_dword_of_select (ramStore_of_address storeOk inRam)⟩

private theorem wordOpen_prefix_conditions (rs1 : regidx) (old dword lane : JoltISA.VReg)
    (pre post : SailJoltState) (tail : Program)
    (runs : Program.Run
      ((amoPre64ProgramWithScratch rs1 old dword lane (.done RETIRE_SUCCESS)).append tail)
      pre post) :
    sourceValue (.xreg rs1) pre &&& 3#64 = 0 ∧
      Assumptions.JoltLoadAddressOk (amoWordBase (sourceValue (.xreg rs1) pre)) pre ∧
      Mmu.load_doubleword (amoWordBase (sourceValue (.xreg rs1) pre)) pre =
        .ok (.Ok (Mmu.ram_doubleword pre.sail.mem
          (amoWordBase (sourceValue (.xreg rs1) pre)).toNat)) pre := by
  change (execProgram (.instr (.VirtualLoadW .amo (.vreg dword) (.xreg rs1) 0#64
    (.E_SAMO_Addr_Align ())) _)).run pre = .ok RETIRE_SUCCESS post at runs
  obtain ⟨loaded, loadRun, _⟩ := execProgram_instr_run_retire_inv _ _ pre post runs
  exact wordOpen_conditions rs1 dword pre loaded loadRun

private theorem scwWindow_ram_guard (rd rs1 rs2 : regidx) (pre post : SailJoltState)
    (success : Bool) (tail : Program)
    (baseRead : rX_bits rs1 pre.sail = .ok (sourceValue (.xreg rs1) pre) pre.sail)
    (valueRead : rX_bits rs2 pre.sail = .ok (sourceValue (.xreg rs2) pre) pre.sail)
    (inRam : RAM_START_ADDRESS ≤ (amoWordBase (sourceValue (.xreg rs1) pre)).toNat)
    (regions : RegionsWordAligned pre.jolt_device.memory_layout)
    (successEq : pre.vregs 32#7 = if success then 1#64 else 0#64)
    (runs : Program.Run (scwWindowRows rd rs1 rs2
      (laneWindowMerge .word (.vreg (SystemProofs.scScratch rd))
        (.vreg (SystemProofs.scScratch rd + 1#7)) (.xreg rs1) 0#64 (.vreg 33#7)
        (.E_SAMO_Addr_Align ()) tail)) pre post) :
    sourceValue (.xreg rs1) pre &&& 3#64 = 0 ∧
    Assumptions.JoltLoadAddressOk (amoWordBase (sourceValue (.xreg rs1) pre)) pre ∧
    Assumptions.JoltStoreAddressOk (amoWordBase (sourceValue (.xreg rs1) pre)) pre
      (AtomicFamily.amoWordLaneMerged (sourceValue (.xreg rs1) pre)
        (Mmu.ram_doubleword pre.sail.mem (amoWordBase (sourceValue (.xreg rs1) pre)).toNat)
        (if success then sourceValue (.xreg rs2) pre else AtomicFamily.amoWordLaneOld
          (sourceValue (.xreg rs1) pre)
          (Mmu.ram_doubleword pre.sail.mem
            (amoWordBase (sourceValue (.xreg rs1) pre)).toNat))) 8 := by
  let flag := SystemProofs.scScratch rd
  let address := sourceValue (.xreg rs1) pre
  let original := Mmu.ram_doubleword pre.sail.mem (amoWordBase address).toNat
  let choice := if success then sourceValue (.xreg rs2) pre else
    AtomicFamily.amoWordLaneOld address original
  obtain ⟨aligned, loadGuard, readWord⟩ := wordOpen_prefix_conditions rs1 flag (flag + 1#7)
    (flag + 2#7) pre post _ runs
  obtain ⟨opened, continueRun, sailEq, originalEq, maskEq, valueEq⟩ :=
    scwWindow_continue rd rs1 rs2 pre address original (sourceValue (.xreg rs2) pre)
      success baseRead valueRead aligned inRam
      (Mmu.effective_address_ok_of_load loadGuard) readWord rfl successEq
  have setup := JoltIOSetupFrame.execProgram_setup _ pre opened RETIRE_SUCCESS
    ((continueRun (.done RETIRE_SUCCESS)).trans rfl)
  unfold Program.Run at runs
  rw [continueRun] at runs
  obtain ⟨flagWritable, dwordWritable, _, flagDword, _, _⟩ := SystemProofs.scScratch_facts rd
  have guard := wordLaneMerge_ram_guard rs1 flag (flag + 1#7) (.vreg 33#7) opened post
    address original choice (by rw [sailEq]; exact baseRead) originalEq maskEq valueEq
    flagWritable dwordWritable flagDword (by rw [setup.1]; exact regions) tail runs
  exact ⟨aligned, loadGuard, guard.transfer setup.1.symm setup.2.symm
    (congrArg (fun state : SailState => state.mem) sailEq.symm)⟩

private def scwPrefixState (rd : regidx) (pre : SailJoltState) (address : BitVec 64) :
    SailJoltState :=
  let flag := SystemProofs.scScratch rd
  let bits : BitVec 64 := if address == pre.vregs 32#7 then 1#64 else 0#64
  stateAfterVRegWrite
    (stateAfterVRegWrite (stateAfterVRegWrite pre flag 0x80000000#64) flag bits) 32#7 bits

private theorem scwPrefix_continue (rd rs1 : regidx) (pre : SailJoltState) (address : BitVec 64)
    (baseRead : rX_bits rs1 pre.sail = .ok address pre.sail)
    (inRam : RAM_START_ADDRESS ≤ address.toNat) (tail : Program) :
    (execProgram ((SystemProofs.reservationRamCheck (SystemProofs.scScratch rd) rs1).append
      ((SystemProofs.scCompareRows (SystemProofs.scScratch rd) 32#7 rs1).append
        (.instr (Encoded.ADDI (.vreg 32#7) (.vreg (SystemProofs.scScratch rd)) 0#12) tail)))).run pre =
      (execProgram tail).run (scwPrefixState rd pre address) := by
  let flag := SystemProofs.scScratch rd
  let bits : BitVec 64 := if address == pre.vregs 32#7 then 1#64 else 0#64
  let checked := stateAfterVRegWrite pre flag 0x80000000#64
  let compared := stateAfterVRegWrite checked flag bits
  have flagBits : compared.vregs flag = bits := by
    simp only [compared, stateAfterVRegWrite, ite_true]
  have copyRun : (execInstr (Encoded.ADDI (.vreg 32#7) (.vreg flag) 0#12)).run compared =
      .ok RETIRE_SUCCESS (scwPrefixState rd pre address) := by
    change (execInstr (Encoded.ADDI (.vreg 32#7) (.vreg flag) 0#12)).run compared =
      .ok RETIRE_SUCCESS (stateAfterVRegWrite compared 32#7 bits)
    simpa only [flagBits] using SystemProofs.reservationCopy_run 32#7 flag compared
      (by unfold WritableVReg; decide)
  rw [scPrefix_continue rd rs1 32#7 pre address baseRead inRam (scScratch_reserved rd).1]
  exact execProgram_instr_run_retire _ tail compared _ copyRun


theorem scw_facts (rd rs1 rs2 : regidx) (pre post : SailJoltState)
    (baseRead : rX_bits rs1 pre.sail = .ok (sourceValue (.xreg rs1) pre) pre.sail)
    (valueRead : rX_bits rs2 pre.sail = .ok (sourceValue (.xreg rs2) pre) pre.sail)
    (regions : RegionsWordAligned pre.jolt_device.memory_layout)
    (runs : Program.Run (scwProgramAuto rd rs1 rs2) pre post) :
    sourceValue (.xreg rs1) pre &&& 3 = 0 ∧
    Assumptions.JoltRamLoadOk (amoWordBase (sourceValue (.xreg rs1) pre)) pre ∧
    Assumptions.JoltScWordStoreOk (sourceValue (.xreg rs1) pre) (sourceValue (.xreg rs2) pre) pre := by
  let address := sourceValue (.xreg rs1) pre
  let success := address == pre.vregs 32#7
  let flagged := scwPrefixState rd pre address
  rw [scwTemplate] at runs
  have lower := ram_of_check (SystemProofs.scScratch rd) (SystemProofs.scScratch_facts rd).1
    rs1 pre post address _ baseRead runs
  have inRam := ram_floor address lower
  unfold Program.Run at runs
  rw [scwPrefix_continue rd rs1 pre address baseRead lower] at runs
  have saved : flagged.vregs 32#7 = if success then 1#64 else 0#64 := by
    simp only [flagged, scwPrefixState, stateAfterVRegWrite, ite_true]
    rfl
  have guard := scwWindow_ram_guard rd rs1 rs2 flagged post success _ baseRead valueRead
    inRam regions saved runs
  have sources (r : regidx) : sourceValue (.xreg r) flagged = sourceValue (.xreg r) pre := by
    cases r
    simp only [sourceValue, flagged, scwPrefixState, stateAfterVRegWrite]
  have memory : flagged.sail.mem = pre.sail.mem := rfl
  have loadOk : Assumptions.JoltLoadAddressOk (amoWordBase address) pre := ⟨guard.2.1.1⟩
  have restored := guard.2.2.transfer (t := pre) rfl rfl memory.symm
  simp only [sources, memory] at restored
  exact ⟨guard.1, ramLoad_of_address loadOk inRam,
    sc_word_of_select (ramStore_of_address restored inRam)⟩

end SailStores
