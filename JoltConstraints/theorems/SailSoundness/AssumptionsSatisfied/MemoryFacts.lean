import JoltConstraints.theorems.SailSoundness.AssumptionsSatisfied.Platform
import JoltBytecode.InstructionEquivalence.ProofSupport.Memory.MmuJolt
import JoltConstraints.theorems.Completeness.Helpers.AddressWindow
import JoltConstraints.theorems.SharedMemoryExecution
import JoltConstraints.theorems.memory_presence

open Sail Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
  LeanRV64D LeanRV64D.Functions JoltISA

set_option autoImplicit false

noncomputable section

namespace SailMemory

theorem doubleword_of_bytes (mem : Std.ExtHashMap Nat (BitVec 8)) (ea : Nat) (v : BitVec 64)
    (h : ∀ k < 8, Mmu.ram_byte mem (ea + k) = v.extractLsb' (8 * k) 8) :
    Mmu.ram_doubleword mem ea = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hk : i / 8 < 8 := by omega
  have hlt : i % 8 < 8 := Nat.mod_lt _ (by decide)
  have e1 := congrArg (fun b : BitVec 8 => b.getLsbD (i % 8))
    (Mmu.ram_doubleword_extract mem ea (i / 8) hk)
  have e2 := congrArg (fun b : BitVec 8 => b.getLsbD (i % 8)) (h (i / 8) hk)
  have hi' : 8 * (i / 8) + i % 8 = i := by omega
  simp only [BitVec.getLsbD_extractLsb', hlt, decide_true, Bool.true_and, hi'] at e1 e2
  rw [e1, e2]

theorem fold_none {σ : Type} (f : Nat → σ → Option σ) :
    ∀ l : List Nat, l.foldl (fun cur k => cur.bind (f k)) none = none
  | [] => rfl
  | _ :: rest => fold_none f rest

theorem fold_steps {σ : Type} (R : σ → σ → Prop) (refl : ∀ s, R s s)
    (trans : ∀ a b c, R a b → R b c → R a c) (f : Nat → σ → Option σ)
    (step : ∀ k u v, f k u = some v → R u v) :
    ∀ (l : List Nat) (s t : σ), l.foldl (fun cur k => cur.bind (f k)) (some s) = some t →
      ∀ k ∈ l, ∃ u, R s u ∧ ∃ v, f k u = some v
  | [], _, _, _, k, mem => absurd mem List.not_mem_nil
  | k0 :: rest, s, t, h, k, mem => by
    simp only [List.foldl_cons, Option.bind_some] at h
    cases h0 : f k0 s with
    | none => rw [h0, fold_none] at h; cases h
    | some s1 =>
      rw [h0] at h
      rcases List.mem_cons.mp mem with rfl | inRest
      · exact ⟨s, refl s, s1, h0⟩
      · obtain ⟨u, hu, rest'⟩ := fold_steps R refl trans f step rest s1 t h k inRest
        exact ⟨u, trans _ _ _ (step k0 s s1 h0) hu, rest'⟩

theorem read_bytes {byte : Nat → Option (BitVec 8)} {a : Nat} {v : BitVec 64}
    (h : read_doubleword? byte a = some v) (k : Nat) (hk : k < 8) : (byte (a + k)).isSome := by
  unfold read_doubleword? at h
  split at h
  · rename_i b0 b1 b2 b3 b4 b5 b6 b7 h0 h1 h2 h3 h4 h5 h6 h7
    interval_cases k <;> simp_all
  · cases h

theorem load_raw_io {Q : SailJoltState} {e : Nat} (below : e < RAM_START_ADDRESS)
    (h : (Mmu.load_raw? Q e).isSome) :
    Q.jolt_device.readable e = true ∧ Mmu.unsupported_load e = false := by
  have notRam : ¬ RAM_START_ADDRESS ≤ e := by omega
  cases hr : Q.jolt_device.readable e <;> cases hu : Mmu.unsupported_load e <;>
    simp_all [Mmu.load_raw?, Mmu.effective_address_ok, JoltDevice.load?]

theorem load_ok_of_run (a : BitVec 64) (Q Q' : SailJoltState)
    (r : Result (BitVec 64) ExecutionResult) (loaded : Mmu.load_doubleword a Q = .ok r Q') :
    a.toNat % 8 = 0 ∧ Assumptions.JoltLoadAddressOk a Q := by
  unfold Mmu.load_doubleword at loaded
  dsimp only at loaded
  split at loaded
  · cases loaded
  · rename_i aligned
    refine ⟨by omega, ⟨?_⟩⟩
    split at loaded
    · rename_i ram
      rw [ite_eq_right (by omega)]
      split at loaded
      · rename_i ok
        simpa [Mmu.effective_address_ok, Nat.not_lt.mpr ram] using ok
      · cases loaded
    · rename_i io
      rw [ite_eq_left (by omega)]
      split at loaded
      · rename_i v hv
        intro k hk
        exact load_raw_io (by simp only [RAM_START_ADDRESS] at io ⊢; omega) (read_bytes hv k hk)
      · cases loaded

theorem store_raw_io {u w : SailJoltState} {e : Nat} {b : BitVec 8} (below : e < RAM_START_ADDRESS)
    (h : Mmu.store_raw? u e b = some w) :
    u.jolt_device.readable e = true ∧ Mmu.unsupported_store e = false ∧
      Mmu.assert_write_protected_store u e (b.zeroExtend 64) 1 = true := by
  have notRam : ¬ RAM_START_ADDRESS ≤ e := by omega
  cases hr : u.jolt_device.readable e <;> cases hu : Mmu.unsupported_store e <;>
    cases hp : Mmu.assert_write_protected_store u e (b.zeroExtend 64) 1 <;>
    simp_all [Mmu.store_raw?, Mmu.effective_address_ok]

theorem readable_congr {s t : SailJoltState}
    (h : t.jolt_device.memory_layout = s.jolt_device.memory_layout) (e : Nat) :
    t.jolt_device.readable e = s.jolt_device.readable e := by
  simp only [JoltDevice.readable, JoltDevice.is_input, JoltDevice.is_trusted_advice,
    JoltDevice.is_untrusted_advice, JoltDevice.is_output, JoltDevice.is_io_gap, h]

theorem store_ok_of_run (a v : BitVec 64) (Q Q' : SailJoltState)
    (r : Result Bool ExecutionResult) (stored : Mmu.store_doubleword a v Q = .ok r Q')
    (regions : RegionsWordAligned Q.jolt_device.memory_layout) :
    a.toNat % 8 = 0 ∧ Assumptions.JoltStoreAddressOk a Q v 8 := by
  unfold Mmu.store_doubleword at stored
  dsimp only at stored
  split at stored
  · cases stored
  · rename_i aligned
    have hmod : a.toNat % 8 = 0 := by omega
    refine ⟨hmod, ?_⟩
    split at stored
    · rename_i ram
      split at stored
      · rename_i ok
        simp only [Bool.and_eq_true] at ok
        refine ⟨?_, ok.2⟩
        rw [ite_eq_right (by omega)]
        simpa [Mmu.effective_address_ok, Nat.not_lt.mpr ram] using ok.1
      · cases stored
    · rename_i io
      split at stored
      · rename_i t ht
        have steps := fold_steps (fun s u => Mmu.ProtectedMemory s u) Mmu.ProtectedMemory.refl
          (fun _ _ _ h k => h.trans k)
          (fun k s => Mmu.store_raw? s (a.toNat + k) (v.extractLsb' (8 * k) 8))
          (fun _ _ _ h => Mmu.store_raw_protected h) (List.range 8) Q t ht
        have byte : ∀ k < 8, Q.jolt_device.readable (a.toNat + k) = true ∧
            Mmu.unsupported_store (a.toNat + k) = false ∧
            (Mmu.protected_byte Q a.toNat = true →
              Mmu.ram_byte Q.sail.mem (a.toNat + k) = v.extractLsb' (8 * k) 8) := by
          intro k hk
          obtain ⟨u, pm, w, hw⟩ := steps k (List.mem_range.mpr hk)
          obtain ⟨hr, hu, hp⟩ := store_raw_io
            (by simp only [RAM_START_ADDRESS] at io ⊢; omega) hw
          refine ⟨by rw [← readable_congr pm.layout]; exact hr, hu, fun prot => ?_⟩
          have prot' : Mmu.protected_byte Q (a.toNat + k) = true := by
            rw [Mmu.protected_byte_aligned Q _ k hmod hk]; exact prot
          rw [← pm.bytes _ prot']
          apply (Mmu.assert_write_protected_store_byte_iff u _ _).mp hp
          rw [Mmu.protected_byte_congr _ pm.layout pm.code]
          exact prot'
        refine ⟨?_, ?_⟩
        · rw [ite_eq_left (by omega)]
          exact ⟨fun k hk => ⟨(byte k hk).1, (byte k hk).2.1⟩, regions⟩
        · apply (Mmu.assert_write_protected_store_aligned_iff Q _ v hmod).mpr
          intro prot
          exact doubleword_of_bytes _ _ v fun k hk => (byte k hk).2.2 prot
      · cases stored

theorem below_ram_of_readable (config : MemoryConfig) (device : JoltDevice)
    (built : MemoryLayout.new config = some device.memory_layout) (low : 0x40000000 ≤
      device.memory_layout.get_lowest_address.toNat) (e : Nat)
    (readable : device.readable e = true) :
    Mmu.unsupported_load e = false ∧ Mmu.unsupported_store e = false := by
  have lower := JoltConstraints.JoltDevice.lowest_le_of_readable device config built e readable
  constructor <;> simp only [Mmu.unsupported_load, Mmu.unsupported_store, Bool.or_eq_false_iff,
    Bool.and_eq_false_iff, decide_eq_false_iff_not] <;> omega

theorem load_of_store (config : MemoryConfig) (Q : SailJoltState)
    (built : MemoryLayout.new config = some Q.jolt_device.memory_layout)
    (low : 0x40000000 ≤ Q.jolt_device.memory_layout.get_lowest_address.toNat)
    {a v : BitVec 64} {w : Nat} (h : Assumptions.JoltStoreAddressOk a Q v w) :
    Assumptions.JoltLoadAddressOk a Q := by
  have hin := h.in_ram_or_io
  refine ⟨?_⟩
  split
  · rename_i io
    rw [ite_eq_left io] at hin
    intro k hk
    exact ⟨(hin.1 k hk).1,
      (below_ram_of_readable config _ built low _ (hin.1 k hk).1).1⟩
  · rename_i ram
    rwa [ite_eq_right ram] at hin

theorem region (config : MemoryConfig) (Q : SailJoltState)
    (built : MemoryLayout.new config = some Q.jolt_device.memory_layout)
    (a : BitVec 64) (aligned : a.toNat % 8 = 0) (h : Assumptions.JoltLoadAddressOk a Q) :
    SailPlatform.InIo Q.jolt_device.memory_layout a.toNat 8 ∨
      SailPlatform.InRam Q.jolt_device.memory_layout.ram_size a.toNat 8 := by
  have hin := h.in_ram_or_io
  by_cases io : a.toNat < RAM_START_ADDRESS
  · rw [ite_eq_left io] at hin
    have r0 := (hin 0 (by decide)).1
    have lower := JoltConstraints.JoltDevice.lowest_le_of_readable _ config built _ r0
    left
    refine ⟨by simpa using lower, ?_⟩
    simp only [RAM_START_ADDRESS] at io ⊢
    omega
  · rw [ite_eq_right io] at hin
    have endAligned := ram_backing_end_aligned Q.jolt_device
      (new_lowest_address_aligned config _ built)
    right
    simp only [Mmu.ram_backing_end] at hin endAligned
    refine ⟨by omega, ?_⟩
    simp only [RAM_START_ADDRESS] at io hin endAligned ⊢
    omega

theorem dword_facts (s : SailState) (layout : MemoryLayout)
    (hl : SailPlatform.Layout layout layout.ram_size)
    (hpma : s.regs.get? Register.pma_regions = some [ioPmaRegion layout, ramPmaRegion layout.ram_size])
    (hhtif : s.regs.get? Register.htif_tohost_base = some none)
    (present : ∀ a, layout.get_lowest_address.toNat ≤ a →
      a < RAM_START_ADDRESS + layout.ram_size → (s.mem.get? a).isSome)
    (base : BitVec 64) (aligned : base.toNat % 8 = 0)
    (hin : SailPlatform.InIo layout base.toNat 8 ∨ SailPlatform.InRam layout.ram_size base.toNat 8) :
    Assumptions.DwordPresent base s ∧ SailPlatform.Windows base s := by
  refine ⟨⟨?_⟩, SailPlatform.windows s layout layout.ram_size hl hpma hhtif base aligned hin⟩
  have each : ∀ k : Fin 8, ∃ b, s.mem.get? (base.toNat + k.val) = some b := fun k =>
    Option.isSome_iff_exists.mp (present _ (by
      have := hl.below
      rcases hin with ⟨lo, _⟩ | ⟨lo, _⟩ <;> omega) (by
      rcases hin with ⟨_, hi⟩ | ⟨_, hi⟩ <;> omega))
  exact ⟨fun k => (each k).choose, fun k => (each k).choose_spec⟩

end SailMemory
