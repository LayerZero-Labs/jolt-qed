import JoltConstraints.theorems.SailSoundness.AssumptionsSatisfied.Platform
import JoltConstraints.theorems.SailSoundness.TryStep
import JoltConstraints.theorems.SailSoundness.Hypotheses
import JoltConstraints.theorems.memory_presence
import JoltConstraints.theorems.SharedMemoryInitialization

open Sail Sail.ConcurrencyInterfaceV1 LeanRV64D LeanRV64D.Functions

set_option autoImplicit false

theorem init_state_reset_register (entryAddress : BitVec 64) (ram : Array (BitVec 8))
    (device : JoltDevice) (adviceTape : JoltAdviceTape) (hostIO : JoltHostIOConfig)
    (register : Register)
    (notJolt : register ∉ [Register.PC, Register.nextPC, Register.misa, Register.cur_privilege,
      Register.hart_state, Register.pma_regions]) :
    (init_state entryAddress ram device adviceTape hostIO).sail.regs.get? register =
      (SailInit.sailInitRegs ((Finset.univ.toList : List Register).foldl
        (fun regs r => regs.insert r (initialRegisterValue entryAddress ram.size device.memory_layout r))
          {})).get? register := by
  rw [init_state_regs, fold_insert_get, ite_eq_right notJolt]

macro "sail_init_get" : tactic => `(tactic| simp only [SailInit.sailInitRegs, SailInit.resetSysRegs,
  SailInit.modelInitRegs, Std.ExtDHashMap.get?_insert_self, ne_eq, reduceCtorEq, not_false_eq_true,
  SailInit.get?_insert_of_ne])

namespace SailStepStart

structure InitRegs (layout : MemoryLayout) (s : SailState) : Prop where
  pma : s.regs.get? Register.pma_regions = some [ioPmaRegion layout, ramPmaRegion layout.ram_size]
  htif : s.regs.get? Register.htif_tohost_base = some none
  active : s.regs.get? Register.hart_state = some (HartState.HART_ACTIVE ())
  machine : s.regs.get? Register.cur_privilege = some Privilege.Machine
  mie : s.regs.get? Register.mie = some 0#64
  mideleg : s.regs.get? Register.mideleg = some 0#64
  misa : s.regs.get? Register.misa = some 0x800000008014312f#64
  elp : s.regs.get? Register.elp = some 0#1
  mstatus : s.regs.get? Register.mstatus = some 0x1800#64

theorem init_regs {x : JoltInstance SourceInstruction} {privateInputs : JoltPrivateInputs}
    {init : SailJoltState} (initialized : x.initial_state privateInputs = some init) :
    InitRegs init.jolt_device.memory_layout init.sail := by
  obtain ⟨layout, layoutBuilt, _, _, _, built⟩ := initial_state_build x privateInputs init initialized
  obtain ⟨_, _, shape⟩ := JoltConstraints.initialState_shape _ _ _ _ _ _ built
  have size := initialRam_size_eq_ram_size layout x.program.memory_init _ layoutBuilt
  subst shape
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [init_state_register _ _ _ _ _ Register.pma_regions (Or.inl (by decide))]
    exact congrArg (fun n => some [ioPmaRegion layout, ramPmaRegion n]) size
  · rw [init_state_reset_register _ _ _ _ _ _ (by decide)]
    sail_init_get
  · rw [init_state_register _ _ _ _ _ _ (Or.inl (by decide))]
    rfl
  · rw [init_state_register _ _ _ _ _ _ (Or.inl (by decide))]
    rfl
  · rw [init_state_register _ _ _ _ _ _ (Or.inr (by decide))]
    rfl
  · rw [init_state_register _ _ _ _ _ _ (Or.inr (by decide))]
    rfl
  · rw [init_state_register _ _ _ _ _ _ (Or.inl (by decide))]
    rfl
  · rw [init_state_reset_register _ _ _ _ _ _ (by decide)]
    sail_init_get
  · rw [init_state_reset_register _ _ _ _ _ _ (by decide)]
    sail_init_get

theorem init_layout {x : JoltInstance SourceInstruction} {privateInputs : JoltPrivateInputs}
    {init : SailJoltState} (initialized : x.initial_state privateInputs = some init) :
    SailPlatform.Layout init.jolt_device.memory_layout init.jolt_device.memory_layout.ram_size := by
  obtain ⟨built, _, _⟩ := initial_state_device x privateInputs init initialized
  obtain ⟨lowestBelow, inputOutput, outputs, ioEnd, ioBelow⟩ := new_io_ordered _ _ built
  have ioEndNat := congrArg BitVec.toNat ioEnd
  exact ⟨new_lowest_address_ge_half_ram _ _ built, by omega, new_lowest_address_aligned _ _ built,
    ram_backing_end_le_address_space init.jolt_device _ built⟩

theorem init_ram_present {x : JoltInstance SourceInstruction} {privateInputs : JoltPrivateInputs}
    {init : SailJoltState} (initialized : x.initial_state privateInputs = some init) (a : Nat)
    (lo : JoltISA.RAM_START_ADDRESS ≤ a) :
    (init.sail.mem.get? a).isSome ↔
      a < JoltISA.RAM_START_ADDRESS + init.jolt_device.memory_layout.ram_size := by
  obtain ⟨built, _, _⟩ := initial_state_device x privateInputs init initialized
  have size := initialRam_size_eq_ram_size _ x.program.memory_init _ built
  have h := JoltConstraints.initial_state_ram_get? x privateInputs init initialized (a - JoltISA.RAM_START_ADDRESS)
  rw [show JoltISA.RAM_START_ADDRESS + (a - JoltISA.RAM_START_ADDRESS) = a by omega] at h
  rw [h, Option.isSome_iff_ne_none, ne_eq, Array.getElem?_eq_none_iff, size]
  omega

theorem init_mem_present {x : JoltInstance SourceInstruction} {privateInputs : JoltPrivateInputs}
    {init : SailJoltState} (initialized : x.initial_state privateInputs = some init) (a : Nat)
    (lo : init.jolt_device.memory_layout.get_lowest_address.toNat ≤ a)
    (hi : a < JoltISA.RAM_START_ADDRESS + init.jolt_device.memory_layout.ram_size) :
    (init.sail.mem.get? a).isSome := by
  by_cases ram : JoltISA.RAM_START_ADDRESS ≤ a
  · exact (init_ram_present initialized a ram).mpr hi
  · obtain ⟨layout, _, _, _, _, built⟩ := initial_state_build x privateInputs init initialized
    obtain ⟨_, _, shape⟩ := JoltConstraints.initialState_shape _ _ _ _ _ _ built
    subst shape
    exact JoltConstraints.initial_ram_state_present _ _ _ _ _ a (Or.inr ⟨lo, by omega⟩)

structure Ready (layout : MemoryLayout) (s : SailState) : Prop where
  step : Step.StepInvariant s
  pma : s.regs.get? Register.pma_regions = some [ioPmaRegion layout, ramPmaRegion layout.ram_size]
  htif : s.regs.get? Register.htif_tohost_base = some none

def Fixed (init t : SailState) : Prop :=
  ∀ r, r ∉ decodeFreeRegisters → t.regs.get? r = init.regs.get? r

theorem ready {layout : MemoryLayout} {init t : SailState} (h : InitRegs layout init)
    (same : Fixed init t) (present : AllRegistersPresent t) : Ready layout t := by
  refine ⟨⟨fun r => ⟨Option.isSome_iff_exists.mp (present r)⟩, ?_, ?_, ?_, ?_,
    ⟨0x800000008014312f#64, ?_, rfl⟩, ?_⟩, ?_, ?_⟩
  · rw [same _ (by decide)]; exact h.active
  · rw [same _ (by decide)]; exact h.machine
  · rw [same _ (by decide)]; exact h.mie
  · rw [same _ (by decide)]; exact h.mideleg
  · rw [same _ (by decide)]; exact h.misa
  · rw [same _ (by decide)]; exact h.elp
  · rw [same _ (by decide)]; exact h.pma
  · rw [same _ (by decide)]; exact h.htif

theorem same_decode {layout : MemoryLayout} {init t : SailState} (h : InitRegs layout init)
    (same : Fixed init t) (b : BitVec 64) (mstatus : t.regs.get? Register.mstatus = some b)
    (legal : b &&& ~~~0x88#64 = 0x1800#64) : SameDecodeContext init t :=
  ⟨same, 0x1800#64, b, h.mstatus, mstatus, legal.symm⟩

theorem mstatus_legal (v : BitVec 64) (legal : v &&& ~~~0x88#64 = 0#64) :
    (v ||| 0x1800#64) &&& ~~~0x88#64 = 0x1800#64 := by
  rw [BitVec.and_or_distrib_right, legal, BitVec.zero_or]
  rfl

end SailStepStart
