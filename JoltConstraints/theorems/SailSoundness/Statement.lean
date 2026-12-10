import JoltConstraints.theorems.SailSoundness.WholeRun
import JoltConstraints.theorems.Soundness.soundness

open LeanRV64D LeanRV64D.Functions

set_option autoImplicit false

theorem JoltInstance.inSailLanguage_of_inLanguage (x : JoltInstance SourceInstruction)
    (hprogram : x.RiscvAndSuccessOnly) (hdecode : x.SailDecodesProgram) (hL : x.InLanguage) :
    x.InSailLanguage := by
  obtain ⟨privateInputs, trace, outputs, -, -⟩ := hL
  obtain ⟨start, built, sameSail, sameDevice⟩ :=
    x.initial_state_empty_tape privateInputs trace.initialState trace.initialized
  obtain ⟨final, last, haltKind, isLast, run, halts, halted, sameMem⟩ := trace.sail_run hprogram hdecode
  simp only [Trace.matches_outputs, isLast, Option.map_some, Option.getD_some] at outputs
  refine ⟨privateInputs.untrusted_advice, start, final, haltKind, built, sameSail ▸ run, halts, ?_, ?_⟩
  · rw [sameDevice, ← trace.last_jolt_device last isLast, sameMem]
    exact outputs.1
  · rw [← outputs.2, halted]
    cases haltKind <;> rfl

theorem JoltInstance.sail_soundness
    -- JoltInstance.soundness
    {F : Type}
    {params : WitnessParams}
    [Field F]
    (joltField : JoltField F)
    (x : JoltInstance SourceInstruction)
    (privateInputs : JoltPrivateInputs)
    (witness : WitnessType F params)
    (satisfied : JoltConstraints.AllConstraints x privateInputs witness)
    ---- These are needed for SAIL soundness
    (hprogram : x.RiscvAndSuccessOnly)
    (hdecode : x.SailDecodesProgram) :
    x.InSailLanguage :=
  x.inSailLanguage_of_inLanguage hprogram hdecode (JoltInstance.soundness joltField x privateInputs witness satisfied)
