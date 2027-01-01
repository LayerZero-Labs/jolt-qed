import JoltConstraints.translation.language

open LeanRV64D LeanRV64D.Functions

set_option autoImplicit false

-- The Jolt Instructions that can end a program
def SourceInstruction.haltKind? : SourceInstruction → Option JoltHaltKind
  | .native .JoltSuccess => some .success
  | .expanded .EBREAK => some .panic
  | _ => none

-- Get the instruction at the current PC
abbrev JoltInstance.rowAt (x : JoltInstance SourceInstruction) (s : SailState) :
    Option (SourceInstructionRow SourceInstruction) :=
  x.program.instructions.find? fun row => s.regs.get? Register.PC == some row.address

-- If there is an instruction at the current PC then return if the instruction halts or not
-- succes of JoltSuccess, panic if EBREAK and none if any other instruction.
abbrev JoltInstance.haltAt (x : JoltInstance SourceInstruction) (s : SailState) : Option JoltHaltKind :=
  x.rowAt s >>= fun row => row.instruction.haltKind?

-- As long as `s` is not the halting state, then 
-- there exists some step number that allows us to step the cpu from state `s` to state `t`
def JoltInstance.SailStep (x : JoltInstance SourceInstruction) (s t : SailState) : Prop :=
  x.haltAt s = none ∧ ∃ (n : Nat) (b : Bool), try_step n false s = .ok b t

def JoltInstance.InSailLanguage (x : JoltInstance SourceInstruction) : Prop :=
  ∃ (untrustedAdvice : Array (BitVec 8)) (start : SailJoltState) (final : SailState)
      (haltKind : JoltHaltKind),
    -- The initial state of the instance is give by start and untrusted advice contains some bytes
    x.initial_state { untrusted_advice := untrustedAdvice, advice_tape := #[] } = some start ∧
    -- ReflTransGen r a b says you can get from a to b by applying r zero or more times. 
    -- This means there is a list a = s₀, s₁, …, sₖ = b 
    -- where each neighbouring pair satisfies r sᵢ sᵢ₊₁.
    Relation.ReflTransGen x.SailStep start.sail final ∧
    -- final is the halting state
    x.haltAt final = some haltKind ∧
    -- The claimed output matches the contents of the output region of `final` states outpyt region of the mamory
    trimTrailingZeros (start.jolt_device.outputsOf final.mem) = trimTrailingZeros x.outputs ∧ 
    -- The final panic value in the final state is equal to the claimed value
    (haltKind == .panic) = x.panic
