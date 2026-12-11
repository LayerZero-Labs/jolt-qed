import JoltConstraints.theorems.SailSoundness.RowFrame
import JoltConstraints.theorems.layout_facts
import JoltConstraints.theorems.program_facts

open LeanRV64D

set_option autoImplicit false

namespace SailCodeBytes

theorem fold_covers {g : Option (Nat × Nat) → Nat × Nat → Option (Nat × Nat)}
    (grows : ∀ w iv, ∃ l r, g w iv = some (l, r) ∧ l ≤ iv.1 ∧ iv.2 ≤ r ∧
      ∀ l0 r0, w = some (l0, r0) → l ≤ l0 ∧ r0 ≤ r) :
    ∀ (intervals : List (Nat × Nat)) (w : Option (Nat × Nat)),
      (∀ l0 r0, w = some (l0, r0) →
        ∃ l r, intervals.foldl g w = some (l, r) ∧ l ≤ l0 ∧ r0 ≤ r) ∧
      ∀ iv ∈ intervals, ∃ l r, intervals.foldl g w = some (l, r) ∧ l ≤ iv.1 ∧ iv.2 ≤ r
  | [], _ => ⟨fun l0 r0 h => ⟨l0, r0, h, le_refl _, le_refl _⟩, fun _ h => by simp at h⟩
  | iv :: rest, w => by
    obtain ⟨l1, r1, hg, hl1, hr1, hold⟩ := grows w iv
    obtain ⟨keep, covers⟩ := fold_covers grows rest (g w iv)
    obtain ⟨l, r, hfold, hl, hr⟩ := keep l1 r1 hg
    simp only [List.foldl_cons]
    refine ⟨fun l0 r0 h0 => ?_, fun iv' member => ?_⟩
    · obtain ⟨a, b⟩ := hold l0 r0 h0
      exact ⟨l, r, hfold, by omega, by omega⟩
    · rcases List.mem_cons.mp member with rfl | inRest
      · exact ⟨l, r, hfold, by omega, by omega⟩
      · exact covers iv' inRest

theorem fold_getD_covers {g : Option (Nat × Nat) → Nat × Nat → Option (Nat × Nat)}
    (grows : ∀ w iv, ∃ l r, g w iv = some (l, r) ∧ l ≤ iv.1 ∧ iv.2 ≤ r ∧
      ∀ l0 r0, w = some (l0, r0) → l ≤ l0 ∧ r0 ≤ r)
    {intervals : List (Nat × Nat)} {iv : Nat × Nat} (member : iv ∈ intervals)
    {idx : Nat} (lo : iv.1 ≤ idx) (hi : idx < iv.2) :
    ((intervals.foldl g none).getD (0, 0)).1 ≤ idx ∧
      idx < ((intervals.foldl g none).getD (0, 0)).2 := by
  obtain ⟨l, r, hfold, hl, hr⟩ := (fold_covers grows intervals none).2 iv member
  rw [hfold, Option.getD_some]
  exact ⟨by omega, by omega⟩

theorem mapM_mem {α β : Type} {f : α → Option β} {inputs : List α} {outputs : List β}
    (mapped : inputs.mapM f = some outputs) {x : α} (member : x ∈ inputs) :
    ∃ y ∈ outputs, f x = some y := by
  obtain ⟨lengths, steps⟩ := option_mapM_results f inputs outputs mapped
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem member
  exact ⟨outputs[j], List.getElem_mem _, steps j hj (by omega)⟩

theorem code_region_covers {sources : List (BitVec 64 × Bool)} {lowest : Nat}
    {region : Nat × Nat} (built : JoltISA.code_region sources lowest = some region)
    {address : BitVec 64} {compressed : Bool} (member : (address, compressed) ∈ sources)
    (nonzero : address ≠ 0) {a : Nat} (lo : address.toNat ≤ a)
    (hi : a < address.toNat + (if compressed then 2 else 4)) :
    region.1 ≤ (a / 8 * 8 - lowest) / 8 ∧ (a / 8 * 8 - lowest) / 8 < region.2 := by
  unfold JoltISA.code_region at built
  obtain ⟨intervals, hint, hbuilt⟩ := Option.bind_eq_some_iff.mp built
  cases hbuilt
  unfold JoltISA.source_word_intervals at hint
  obtain ⟨_, aligned, hmap⟩ := Option.bind_eq_some_iff.mp hint
  have aligned8 : lowest % 8 = 0 := by
    by_contra off
    simp [off] at aligned
  obtain ⟨iv, hiv, hstep⟩ := mapM_mem hmap (List.mem_filter.mpr ⟨member, by simpa using nonzero⟩)
  obtain ⟨stop, hstop, hstep⟩ := Option.bind_eq_some_iff.mp hstep
  obtain ⟨offset, hoffset, hstep⟩ := Option.bind_eq_some_iff.mp hstep
  obtain ⟨_, _, hstep⟩ := Option.bind_eq_some_iff.mp hstep
  cases hstep
  obtain ⟨rfl, _⟩ := checkedAdd_some hstop
  obtain ⟨rfl, below⟩ := checkedSub_some hoffset
  refine fold_getD_covers ?_ hiv (by dsimp only; omega) (by dsimp only; omega)
  intro w iv
  obtain ⟨s, t⟩ := iv
  cases w with
  | none => exact ⟨s, t, rfl, le_refl _, le_refl _, fun _ _ h => by cases h⟩
  | some p =>
    obtain ⟨l0, r0⟩ := p
    exact ⟨min l0 s, max r0 t, rfl, Nat.min_le_right _ _, Nat.le_max_right _ _,
      fun _ _ h => by cases h; exact ⟨Nat.min_le_left _ _, Nat.le_max_left _ _⟩⟩

theorem source_address_ok {x : JoltInstance SourceInstruction} (accepted : x.bytecode.isSome)
    (source : SourceInstructionRow SourceInstruction)
    (member : source ∈ x.program.instructions.toList) :
    bytecode_address_ok source.address = true := by
  obtain ⟨slots, hslots⟩ := Option.isSome_iff_exists.mp accepted
  unfold JoltInstance.bytecode at hslots
  obtain ⟨rows, hrows, _⟩ := Option.bind_eq_some_iff.mp hslots
  have ok := accepted_pc_map_ok x rows hrows accepted
  obtain ⟨instructions, same, lengths, steps⟩ := expand_program_rows x.program rows hrows
  obtain ⟨k, hk, hsource⟩ := List.getElem_of_mem member
  rw [Array.length_toList] at hk
  have er := steps k hk (by omega)
  obtain ⟨row, hrow⟩ := List.exists_mem_of_ne_nil _ er.nonempty
  have rowIn : row ∈ rows.toList := by
    rw [same, List.toList_toArray]
    exact List.mem_flatten.mpr ⟨_, List.getElem_mem _, hrow⟩
  obtain ⟨pos, hpos, hrowEq⟩ := List.getElem_of_mem rowIn
  rw [Array.length_toList] at hpos
  have addressOk := pc_map_ok_addresses rows ok pos hpos
  have rowEq : rows[pos] = row := by simpa using hrowEq
  have sourceEq : x.program.instructions[k] = source := by simpa using hsource
  rw [rowEq, er.same_address row hrow, sourceEq] at addressOk
  exact addressOk

theorem init_code_protected {x : JoltInstance SourceInstruction}
    {privateInputs : JoltPrivateInputs} {init : SailJoltState}
    (initialized : x.initial_state privateInputs = some init) (accepted : x.bytecode.isSome)
    (source : SourceInstructionRow SourceInstruction)
    (member : source ∈ x.program.instructions.toList)
    (k : Nat) (hk : k < (if source.is_compressed then 2 else 4)) :
    JoltISA.Mmu.protected_byte init (source.address.toNat + k) = true := by
  obtain ⟨layout, _, _, _, _, built⟩ := initial_state_build x privateInputs init initialized
  obtain ⟨guard, hguard, shape⟩ := JoltConstraints.initialState_shape _ _ _ _ _ _ built
  have nonzero : source.address ≠ 0 := by
    intro zero
    have addressOk := source_address_ok accepted source member
    rw [zero] at addressOk
    exact (by decide : bytecode_address_ok (0 : BitVec 64) ≠ true) addressOk
  have covers := code_region_covers (JoltConstraints.CodeGuard.new_region hguard)
    (List.mem_map_of_mem (f := fun row => (row.address, row.is_compressed)) member)
    nonzero (Nat.le_add_right _ k) (by omega)
  rw [shape]
  simp only [JoltISA.Mmu.protected_byte, Option.any_some, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq]
  exact Or.inl (Or.inl (Or.inl (Or.inl covers)))

end SailCodeBytes
