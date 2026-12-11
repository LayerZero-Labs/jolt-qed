import JoltConstraints.theorems.SailSoundness.Prelude

open Sail Sail.ConcurrencyInterfaceV1 LeanRV64D LeanRV64D.Functions

set_option autoImplicit false

noncomputable section

namespace SailFinish

structure Finished (Y Y' : SailState) : Prop where
  mem : Y'.mem = Y.mem
  pc : Y'.regs.get? Register.PC = Y.regs.get? Register.nextPC
  regs : ∀ r, r ≠ Register.PC → r ≠ Register.minstret → Y'.regs.get? r = Y.regs.get? r
  present : AllRegistersPresent Y'

theorem pc_finished (Y : SailState) (present : AllRegistersPresent Y) (n : BitVec 64)
    (hn : Y.regs.get? Register.nextPC = some n) :
    Finished Y (Step.setReg Y Register.PC n) :=
  ⟨rfl, by rw [hn]; exact Std.ExtDHashMap.get?_insert_self,
    fun _ hr _ => Step.setReg_get?_ne _ _ (Ne.symm hr),
    SailPrelude.present_setReg present _ _⟩

theorem minstret_finished (Y : SailState) (present : AllRegistersPresent Y) (n : BitVec 64)
    (hn : Y.regs.get? Register.nextPC = some n) (m : BitVec 64) :
    Finished Y (Step.setReg (Step.setReg Y Register.PC n) Register.minstret m) := by
  have h := pc_finished Y present n hn
  refine ⟨h.mem, ?_, fun r hr hm => ?_, SailPrelude.present_setReg h.present _ _⟩
  · rw [Step.setReg_get?_ne _ _ (by decide)]
    exact h.pc
  · rw [Step.setReg_get?_ne _ _ (Ne.symm hm)]
    exact h.regs r hr hm

theorem tail (retired : Bool) (Y : SailState) (present : AllRegistersPresent Y)
    (active : Y.regs.get? Register.hart_state = some (HartState.HART_ACTIVE ())) :
    ∃ Y', (do
      match (← readReg Register.hart_state) with
      | HartState.HART_WAITING _ => (pure true)
      | HartState.HART_ACTIVE () =>
        (do
          (tick_pc ())
          if ((←((pure retired) <&&> (do readReg Register.minstret_increment))) : Bool)
          then writeReg Register.minstret (BitVec.addInt (← readReg Register.minstret) 1)
          else (pure ())
          if ((get_config_rvfi ()) : Bool)
          then
            writeReg Register.rvfi_pc_data (Sail.BitVec.updateSubrange (← readReg Register.rvfi_pc_data) 127 64
              (zero_extend (m := 64) (← (get_arch_pc ()))))
          else (pure ())
          let _ : Unit := (ext_post_step_hook ())
          (pure false)) : SailM Bool) Y = .ok false Y' ∧ Finished Y Y' := by
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp (present Register.nextPC)
  obtain ⟨inc, hinc⟩ := Option.isSome_iff_exists.mp (present Register.minstret_increment)
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (present Register.minstret)
  have hhart := readReg_eq_of_get? Register.hart_state Y _ active
  have hnext := readReg_eq_of_get? Register.nextPC Y _ hn
  have hpc1 := readReg_eq_of_get? Register.PC (Step.setReg Y Register.PC n) n
    Std.ExtDHashMap.get?_insert_self
  have hinc1 := readReg_eq_of_get? Register.minstret_increment (Step.setReg Y Register.PC n) inc
    (by rw [Step.setReg_get?_ne _ _ (by decide)]; exact hinc)
  have hm1 := readReg_eq_of_get? Register.minstret (Step.setReg Y Register.PC n) m
    (by rw [Step.setReg_get?_ne _ _ (by decide)]; exact hm)
  cases hboth : (retired && inc)
  · refine ⟨Step.setReg Y Register.PC n, ?_, pc_finished Y present n hn⟩
    cases retired <;> cases inc <;> simp at hboth <;>
      simp [bind, EStateM.bind, hhart, tick_pc, hnext, Step.writeReg_run, hpc1, hinc1,
        _root_.andM, toBool, get_config_rvfi, pure, EStateM.pure]
  · refine ⟨Step.setReg (Step.setReg Y Register.PC n) Register.minstret (BitVec.addInt m 1),
      ?_, minstret_finished Y present n hn _⟩
    simp only [Bool.and_eq_true] at hboth
    obtain ⟨rfl, rfl⟩ := hboth
    simp [bind, EStateM.bind, hhart, tick_pc, hnext, Step.writeReg_run, hpc1, hinc1, hm1,
      _root_.andM, toBool, get_config_rvfi, pure, EStateM.pure]

theorem retire (bits : BitVec 32) (Y : SailState) (present : AllRegistersPresent Y)
    (active : Y.regs.get? Register.hart_state = some (HartState.HART_ACTIVE ())) :
    ∃ Y', Step.stepFinish (.Step_Execute (.Retire_Success (), bits)) Y = .ok false Y' ∧
      Finished Y Y' := by
  obtain ⟨Y', run, fin⟩ := tail true Y present active
  refine ⟨Y', ?_, fin⟩
  have hhart := readReg_eq_of_get? Register.hart_state Y _ active
  unfold Step.stepFinish
  simp only [bind, EStateM.bind, hhart, LeanRV64D.sail_assert,
    Sail.ConcurrencyInterfaceV1.PreSail.sail_assert, hart_is_active]
  exact run

theorem trap (bits : BitVec 32) (priv : Privilege) (ctl : ctl_result) (pc : BitVec 64)
    (Y Z : SailState) (handler : (exception_handler priv ctl pc >>= set_next_pc) Y = .ok () Z)
    (present : AllRegistersPresent Z)
    (active : Z.regs.get? Register.hart_state = some (HartState.HART_ACTIVE ())) :
    ∃ Z', Step.stepFinish (.Step_Execute (.Trap (priv, ctl, pc), bits)) Y = .ok false Z' ∧
      Finished Z Z' := by
  obtain ⟨Z', run, fin⟩ := tail false Z present active
  refine ⟨Z', ?_, fin⟩
  unfold Step.stepFinish
  simp only [bind, EStateM.bind] at handler run ⊢
  cases hh : exception_handler priv ctl pc Y with
  | error e s => rw [hh] at handler; cases handler
  | ok v Y1 =>
    rw [hh] at handler
    simp only [handler]
    exact run

end SailFinish
