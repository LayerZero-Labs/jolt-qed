import JoltConstraints.translation.program
import JoltBytecode.InstructionEquivalence.ProofSupport.BundleLemmas
import JoltBytecode.InstructionEquivalence.ProofSupport.HartConfig
import JoltBytecode.InstructionEquivalence.ProofSupport.Memory.Windows

open Sail Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
  LeanRV64D LeanRV64D.Functions

set_option autoImplicit false

noncomputable section

namespace SailPlatform

open MemoryAccessType mem_payload

theorem range_subset_nat (addr base size : BitVec 64) (n : Nat)
    (hbase : base.toNat ≤ addr.toNat) (hn : n < 2 ^ 64)
    (hsum : addr.toNat - base.toNat + n < 2 ^ 64) :
    range_subset addr (BitVec.ofNat 64 n) base size =
      decide (addr.toNat - base.toNat + n ≤ size.toNat) := by
  have hsub : (addr - base).toNat = addr.toNat - base.toNat :=
    BitVec.toNat_sub_of_le (by simpa [BitVec.le_def] using hbase)
  have hadd : addr + BitVec.ofNat 64 n - base = (addr - base) + BitVec.ofNat 64 n := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 n)]
  have hsize : base + size - base = size := by
    rw [BitVec.add_comm]
    exact BitVec.add_sub_cancel _ _
  have hnat : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hn
  have hsum' : (addr - base).toNat + (BitVec.ofNat 64 n).toNat < 2 ^ 64 := by
    simpa only [hsub, hnat] using hsum
  simp only [range_subset, hadd, hsize, zopz0zIzJ_u, Sail.BitVec.toNatInt,
    BitVec.toNat_add_of_lt hsum', hsub, hnat]
  simp only [Int.ofNat_eq_natCast, Int.ofNat_le]
  by_cases h : addr.toNat - base.toNat + n ≤ size.toNat
  · simp [h, show addr.toNat - base.toNat ≤ size.toNat by omega]
  · simp [h]

theorem aligned_paddr (addr : BitVec 64) (n : Nat) (h : addr.toNat % n = 0) :
    is_aligned_paddr (.Physaddr addr) n = true := by
  unfold is_aligned_paddr Sail.BitVec.toNatInt
  simp only [Int.tmod]
  change ((Int.ofNat (addr.toNat % n)) == (0 : Int)) = true
  rw [h]
  rfl

theorem zero_extend_self (addr : BitVec 64) : zero_extend (m := 64) addr = addr := by
  simpa only [zero_extend, Sail.BitVec.zeroExtend, BitVec.zeroExtend_eq_setWidth]
    using BitVec.setWidth_eq addr

theorem to_bits_nat (n : Nat) : to_bits (l := 64) n = BitVec.ofNat 64 n := by
  change (BitVec.ofInt 65 (n : Int)).extractLsb' 0 64 = _
  rw [← BitVec.setWidth_eq_extractLsb' (by decide)]
  simp

structure Layout (layout : MemoryLayout) (ramSize : Nat) : Prop where
  low : 0x40000000 ≤ layout.get_lowest_address.toNat
  below : layout.get_lowest_address.toNat ≤ JoltISA.RAM_START_ADDRESS
  aligned : layout.get_lowest_address.toNat % 8 = 0
  fits : JoltISA.RAM_START_ADDRESS + ramSize ≤ 2 ^ 64

def InIo (layout : MemoryLayout) (addr n : Nat) : Prop :=
  layout.get_lowest_address.toNat ≤ addr ∧ addr + n ≤ JoltISA.RAM_START_ADDRESS

def InRam (ramSize addr n : Nat) : Prop :=
  JoltISA.RAM_START_ADDRESS ≤ addr ∧ addr + n ≤ JoltISA.RAM_START_ADDRESS + ramSize

theorem io_size (layout : MemoryLayout) (ramSize : Nat) (hl : Layout layout ramSize) :
    (ioPmaRegion layout).size.toNat =
      JoltISA.RAM_START_ADDRESS - layout.get_lowest_address.toNat := by
  simp only [ioPmaRegion, BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have := hl.below
  simp only [JoltISA.RAM_START_ADDRESS] at this ⊢
  omega

theorem ram_base : (ramPmaRegion 0).base.toNat = JoltISA.RAM_START_ADDRESS := by
  simp [ramPmaRegion, JoltISA.RAM_START_ADDRESS]

theorem ram_size (ramSize : Nat) (layout : MemoryLayout) (hl : Layout layout ramSize) :
    (ramPmaRegion ramSize).size.toNat = ramSize := by
  simp only [ramPmaRegion, BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have := hl.fits
  simp only [JoltISA.RAM_START_ADDRESS] at this ⊢
  omega

theorem matching_io (layout : MemoryLayout) (ramSize : Nat) (hl : Layout layout ramSize)
    (addr : BitVec 64) (n : Nat) (hin : InIo layout addr.toNat n) :
    matching_pma [ioPmaRegion layout, ramPmaRegion ramSize] (.Physaddr addr) n =
      some (ioPmaRegion layout) := by
  obtain ⟨hlo, hhi⟩ := hin
  have hio := range_subset_nat addr (ioPmaRegion layout).base (ioPmaRegion layout).size n hlo
    (by simp only [JoltISA.RAM_START_ADDRESS] at hhi; omega)
    (by simp only [JoltISA.RAM_START_ADDRESS] at hhi; omega)
  have hle : addr.toNat - (ioPmaRegion layout).base.toNat + n ≤ (ioPmaRegion layout).size.toNat := by
    rw [io_size layout ramSize hl]
    change addr.toNat - layout.get_lowest_address.toNat + n ≤ _
    omega
  rw [decide_eq_true hle] at hio
  simp only [matching_pma, matching_pma_bits_range, bits_of_physaddr, zero_extend_self, to_bits_nat,
    hio, ite_true]

theorem matching_ram (layout : MemoryLayout) (ramSize : Nat) (hl : Layout layout ramSize)
    (addr : BitVec 64) (n : Nat) (hn : 0 < n) (hin : InRam ramSize addr.toNat n) :
    matching_pma [ioPmaRegion layout, ramPmaRegion ramSize] (.Physaddr addr) n =
      some (ramPmaRegion ramSize) := by
  obtain ⟨hlo, hhi⟩ := hin
  have hlow := hl.low
  have hbelow := hl.below
  have hfits := hl.fits
  have haddr := addr.isLt
  simp only [JoltISA.RAM_START_ADDRESS] at hlo hhi hbelow hfits
  have hio := range_subset_nat addr (ioPmaRegion layout).base (ioPmaRegion layout).size n
    (by change layout.get_lowest_address.toNat ≤ _; omega) (by omega)
    (by change addr.toNat - layout.get_lowest_address.toNat + n < _; omega)
  have hnot : ¬ addr.toNat - (ioPmaRegion layout).base.toNat + n ≤
      (ioPmaRegion layout).size.toNat := by
    rw [io_size layout ramSize hl]
    change ¬ addr.toNat - layout.get_lowest_address.toNat + n ≤ _
    simp only [JoltISA.RAM_START_ADDRESS]
    omega
  rw [decide_eq_false hnot] at hio
  have hbase : (ramPmaRegion ramSize).base.toNat = JoltISA.RAM_START_ADDRESS := ram_base
  have hram := range_subset_nat addr (ramPmaRegion ramSize).base (ramPmaRegion ramSize).size n
    (by rw [hbase]; simp only [JoltISA.RAM_START_ADDRESS]; omega) (by omega)
    (by rw [hbase]; simp only [JoltISA.RAM_START_ADDRESS]; omega)
  have hle : addr.toNat - (ramPmaRegion ramSize).base.toNat + n ≤
      (ramPmaRegion ramSize).size.toNat := by
    rw [hbase, ram_size ramSize layout hl]
    simp only [JoltISA.RAM_START_ADDRESS]
    omega
  rw [decide_eq_true hle] at hram
  simp only [matching_pma, matching_pma_bits_range, bits_of_physaddr, zero_extend_self, to_bits_nat,
    hio, hram, Bool.false_eq_true, ite_false, ite_true]

theorem matching_regions (layout : MemoryLayout) (ramSize : Nat) (hl : Layout layout ramSize)
    (addr : BitVec 64) (n : Nat) (hn : 0 < n)
    (hin : InIo layout addr.toNat n ∨ InRam ramSize addr.toNat n) :
    ∃ region, matching_pma [ioPmaRegion layout, ramPmaRegion ramSize] (.Physaddr addr) n =
      some region ∧ region.attributes.readable = true ∧ region.attributes.writable = true ∧
      region.attributes.atomic_support = .AMOArithmetic ∧
      (region.attributes.misaligned_fault = .NoFault ∨
        region.attributes.misaligned_fault = .AlignmentFault) := by
  rcases hin with hio | hram
  · exact ⟨_, matching_io layout ramSize hl addr n hio, rfl, rfl, rfl, Or.inr rfl⟩
  · exact ⟨_, matching_ram layout ramSize hl addr n hn hram, rfl, rfl, rfl, Or.inl rfl⟩

theorem access_ok (s : SailState) (layout : MemoryLayout) (ramSize : Nat)
    (hl : Layout layout ramSize)
    (hpma : s.regs.get? Register.pma_regions = some [ioPmaRegion layout, ramPmaRegion ramSize])
    (addr : BitVec 64) (n : Nat) (hn : 0 < n)
    (hin : InIo layout addr.toNat n ∨ InRam ramSize addr.toNat n)
    (halign : addr.toNat % n = 0) :
    Assumptions.LoadPmpOk addr n s ∧ Assumptions.StorePmpOk addr n s ∧
      ∀ op, op ≠ amoop.AMOCAS → Assumptions.AtomicPmpOk op addr n s := by
  have hread := readReg_eq_of_get? Register.pma_regions s _ hpma
  obtain ⟨region, hmatch, hr, hw, hatomic, hfault⟩ :=
    matching_regions layout ramSize hl addr n hn hin
  have hal := aligned_paddr addr n halign
  refine ⟨?_, ?_, fun op hop => ?_⟩ <;> rcases hfault with hfault | hfault
  all_goals simp [Assumptions.LoadPmpOk, Assumptions.StorePmpOk, Assumptions.AtomicPmpOk,
      phys_access_check, HartConfig.pmpCheck_run, pmaCheck, hread, hmatch, hal, hr, hw, hatomic,
      hfault, pma_allows_atomic_op, LeanRV64D.sail_assert,
      Sail.ConcurrencyInterfaceV1.PreSail.sail_assert, LeanRV64D.Functions.not, bind,
      EStateM.bind, pure, EStateM.pure]
  all_goals (cases op <;> simp_all (config := { decide := true }) [EStateM.pure])

theorem reservation_ok (s : SailState) (layout : MemoryLayout) (ramSize : Nat)
    (hl : Layout layout ramSize)
    (hpma : s.regs.get? Register.pma_regions = some [ioPmaRegion layout, ramPmaRegion ramSize])
    (addr : BitVec 64) (n : Nat) (hn : 0 < n) (hin : InRam ramSize addr.toNat n)
    (halign : addr.toNat % n = 0) :
    Assumptions.LoadReservedPmpOk addr n s ∧ Assumptions.StoreConditionalPmpOk addr n s := by
  have hread := readReg_eq_of_get? Register.pma_regions s _ hpma
  have hmatch := matching_ram layout ramSize hl addr n hn hin
  have hal := aligned_paddr addr n halign
  refine ⟨?_, ?_⟩
  all_goals
    simp [Assumptions.LoadReservedPmpOk, Assumptions.StoreConditionalPmpOk,
      phys_access_check, HartConfig.pmpCheck_run, pmaCheck, hread, hmatch, hal,
      LeanRV64D.sail_assert, Sail.ConcurrencyInterfaceV1.PreSail.sail_assert,
      LeanRV64D.Functions.not, bind, EStateM.bind, pure]
    simp [ramPmaRegion, EStateM.bind, EStateM.pure,
      show (Reservability.RsrvEventual != Reservability.RsrvNone) = true by decide]

theorem not_mmio (s : SailState) (addr : BitVec 64) (n : Nat)
    (hlow : 0x40000000 ≤ addr.toNat)
    (hhtif : s.regs.get? Register.htif_tohost_base = some none) :
    within_mmio_readable (.Physaddr addr) n s = .ok false s ∧
      within_mmio_writable (.Physaddr addr) n s = .ok false s := by
  have hread := readReg_eq_of_get? Register.htif_tohost_base s _ hhtif
  have hclint : within_clint (.Physaddr addr) n s = .ok false s := by
    have hb : plat_clint_base = (0x2000000 : BitVec 64) := by rfl
    have hs : plat_clint_size = (0xc0000 : BitVec 64) := by rfl
    simp [within_clint, hb, hs, Sail.BitVec.toNatInt, pure, EStateM.pure]
    omega
  simp [within_mmio_readable, within_mmio_writable, get_config_rvfi, hclint,
    within_htif_readable, within_htif_writable, hread, orM, toBool,
    bind, EStateM.bind, pure, EStateM.pure]

theorem sub_toNat (base : BitVec 64) (offset : Nat) (hfits : base.toNat + offset < 2 ^ 64) :
    (base + BitVec.ofNat 64 offset).toNat = base.toNat + offset := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := offset) (by omega),
    Nat.mod_eq_of_lt hfits]

structure Windows (base : BitVec 64) (s : SailState) : Prop where
  load : Assumptions.LoadPmpOkWindow base 8 s
  store : Assumptions.StorePmpOkWindow base 8 s
  atomic : ∀ op, op ≠ amoop.AMOCAS → Assumptions.AtomicPmpOkWindow op base 8 s
  readable : Assumptions.NotReadableMmioWindow base 8 s
  writable : Assumptions.NotWritableMmioWindow base 8 s

theorem windows (s : SailState) (layout : MemoryLayout) (ramSize : Nat)
    (hl : Layout layout ramSize)
    (hpma : s.regs.get? Register.pma_regions = some [ioPmaRegion layout, ramPmaRegion ramSize])
    (hhtif : s.regs.get? Register.htif_tohost_base = some none)
    (base : BitVec 64) (haligned : base.toNat % 8 = 0)
    (hin : InIo layout base.toNat 8 ∨ InRam ramSize base.toNat 8) :
    Windows base s := by
  have hlow := hl.low
  have hfits := hl.fits
  have hramv : JoltISA.RAM_START_ADDRESS = 2147483648 := rfl
  have hbound : base.toNat + 8 ≤ 2 ^ 64 := by
    rcases hin with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hbaseLow : 0x40000000 ≤ base.toNat := by
    rcases hin with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have sub : ∀ offset w, 0 < w → offset + w ≤ 8 →
      (base + BitVec.ofNat 64 offset).toNat = base.toNat + offset ∧
      (InIo layout (base + BitVec.ofNat 64 offset).toNat w ∨
        InRam ramSize (base + BitVec.ofNat 64 offset).toNat w) := by
    intro offset w hw hfit
    have heq := sub_toNat base offset (by omega)
    refine ⟨heq, ?_⟩
    rw [heq]
    rcases hin with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
  have checks : ∀ offset w, 0 < w → offset + w ≤ 8 → w ∣ 8 → offset % w = 0 →
      Assumptions.LoadPmpOk (base + BitVec.ofNat 64 offset) w s ∧
      Assumptions.StorePmpOk (base + BitVec.ofNat 64 offset) w s ∧
      ∀ op, op ≠ amoop.AMOCAS → Assumptions.AtomicPmpOk op (base + BitVec.ofNat 64 offset) w s := by
    intro offset w hw hfit hdvd hmod
    obtain ⟨heq, hregion⟩ := sub offset w hw hfit
    refine access_ok s layout ramSize hl hpma _ w hw hregion ?_
    rw [heq]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add (Nat.dvd_trans hdvd (Nat.dvd_of_mod_eq_zero haligned))
      (Nat.dvd_of_mod_eq_zero hmod))
  have mmio : ∀ offset w, 0 < w → offset + w ≤ 8 →
      Assumptions.NotReadableMmio (base + BitVec.ofNat 64 offset) w s ∧
      Assumptions.NotWritableMmio (base + BitVec.ofNat 64 offset) w s := by
    intro offset w hw hfit
    obtain ⟨heq, _⟩ := sub offset w hw hfit
    have h := not_mmio s (base + BitVec.ofNat 64 offset) w (by rw [heq]; omega) hhtif
    exact ⟨⟨h.1⟩, ⟨h.2⟩⟩
  exact
    { load := ⟨fun o w hw hf hd hm => (checks o w hw hf hd hm).1⟩
      store := ⟨fun o w hw hf hd hm => (checks o w hw hf hd hm).2.1⟩
      atomic := fun op hop => ⟨fun o w hw hf hd hm => (checks o w hw hf hd hm).2.2 op hop⟩
      readable := ⟨fun o w hw hf => (mmio o w hw hf).1⟩
      writable := ⟨fun o w hw hf => (mmio o w hw hf).2⟩ }

end SailPlatform

end
