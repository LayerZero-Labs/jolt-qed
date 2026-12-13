import JoltConstraints.theorems.SailSoundness.StepStart

open Sail Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
  LeanRV64D LeanRV64D.Functions

set_option autoImplicit false

noncomputable section

namespace SailFetch

def memByte (s : SailState) (a : Nat) : BitVec 8 := (s.mem.get? a).getD 0

def memParcel (s : SailState) (a : Nat) : BitVec 16 := memByte s (a + 1) ++ memByte s a

def fetchedAt (s : SailState) (a : Nat) : FetchResult :=
  let lo := memParcel s a
  if lo.extractLsb 1 0 = 0b11#2 then .F_Base (memParcel s (a + 2) ++ lo) else .F_RVC lo

theorem translateAddr_fetch_of_machine (addr : BitVec 64) (s : SailState)
    (hmachine : s.regs.get? Register.cur_privilege = some Privilege.Machine)
    (hmstatus : Assumptions.SailRegReadable Register.mstatus s) :
    translateAddr (.Virtaddr addr) (.InstructionFetch ()) s =
      .ok (.Ok (.Physaddr addr, init_ext_ptw)) s := by
  obtain ⟨ms, hms⟩ := Step.readReg_present Register.mstatus s hmstatus
  have hpriv := readReg_eq_of_get? Register.cur_privilege s _ hmachine
  unfold translateAddr SailME.run Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.run
  simp (config := { decide := true }) [bind, EStateM.bind, pure, EStateM.pure, EStateM.map,
    ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
    ExceptT.pure, ExceptT.lift, MonadLift.monadLift, liftM, monadLift, Functor.map,
    effectivePrivilege, translationMode, is_shadow_stack_access,
    hms, hpriv, bits_of_virtaddr, BEq.beq]
  rfl

theorem read_ram_parcel (s : SailState) (a : BitVec 64)
    (hbytes : ∀ i < 2, ∃ b, s.mem.get? (a.toNat + i) = some b) :
    read_ram .Read_plain (.Physaddr a) 2 false s = .ok (memParcel s a.toNat, default_meta) s := by
  obtain ⟨b0, hb0⟩ := hbytes 0 (by omega)
  obtain ⟨b1, hb1⟩ := hbytes 1 (by omega)
  simp only [Nat.add_zero] at hb0
  dsimp [LeanRV64D.Functions.read_ram, LeanRV64D.ConcurrencyInterfaceV1.sail_mem_read,
    Sail.ConcurrencyInterfaceV1.PreSail.sail_mem_read, default_meta]
  simp only [bind, EStateM.bind, pure, EStateM.pure,
    readBytes, readByte, MonadStateOf.get, EStateM.get, getThe, get, hb0, hb1,
    memParcel, memByte, Option.getD_some]
  rfl

theorem mem_read_fetch_parcel (s : SailState) (layout : MemoryLayout)
    (hl : SailPlatform.Layout layout layout.ram_size) (ready : SailStepStart.Ready layout s)
    (addr : BitVec 64) (hram : SailPlatform.InRam layout.ram_size addr.toNat 2)
    (hbytes : ∀ i < 2, ∃ b, s.mem.get? (addr.toNat + i) = some b) :
    mem_read (.InstructionFetch ()) (.Physaddr addr) 2 false false false s =
      .ok (.Ok (memParcel s addr.toNat)) s := by
  obtain ⟨ms, hms⟩ := Step.readReg_present Register.mstatus s (ready.step.present _)
  have hpriv := readReg_eq_of_get? Register.cur_privilege s _ ready.step.machine
  have hpma_read := readReg_eq_of_get? Register.pma_regions s _ ready.pma
  have hmatch := SailPlatform.matching_ram layout layout.ram_size hl addr 2 (by decide) hram
  have hpma_check : pmaCheck (.Physaddr addr) 2 (.InstructionFetch ()) false s = .ok none s := by
    simp only [pmaCheck, hpma_read, hmatch, bind, EStateM.bind]
    simp [ramPmaRegion, pure, EStateM.pure, EStateM.bind]
  have hphys : phys_access_check (.InstructionFetch ()) .Machine (.Physaddr addr) 2 false s =
      .ok none s := by
    simp [phys_access_check, HartConfig.pmpCheck_run, hpma_check,
      bind, EStateM.bind, pure, EStateM.pure]
  have heff : effectivePrivilege (.InstructionFetch ()) ms .Machine s = .ok .Machine s := by
    rfl
  have hlow := hl.low
  have hramv : JoltISA.RAM_START_ADDRESS = 2147483648 := rfl
  have hmmio := (SailPlatform.not_mmio s addr 2 (by have := hram.1; omega) ready.htif).1
  simp [mem_read, heff, hms, hpriv, mem_read_priv, mem_read_priv_meta,
    checked_mem_read, hphys, hmmio, read_kind_of_flags,
    read_ram_parcel s addr hbytes, MemoryOpResult_drop_meta,
    bind, EStateM.bind, pure, EStateM.pure]

theorem fetch_regions (s : SailState) (layout : MemoryLayout)
    (hl : SailPlatform.Layout layout layout.ram_size) (ready : SailStepStart.Ready layout s)
    (pc : BitVec 64) (hpc : s.regs.get? Register.PC = some pc)
    (halign : pc.getLsbD 0 = false)
    (hram : SailPlatform.InRam layout.ram_size pc.toNat 2)
    (hparcel : ∀ i < 2, ∃ b, s.mem.get? (pc.toNat + i) = some b)
    (hbase : (memParcel s pc.toNat).extractLsb 1 0 = 0b11#2 →
      SailPlatform.InRam layout.ram_size pc.toNat 4 ∧
        ∀ i < 2, ∃ b, s.mem.get? (pc.toNat + 2 + i) = some b) :
    fetch () s = .ok (fetchedAt s pc.toNat) s := by
  have hinv := ready.step
  have hpc_read := readReg_eq_of_get? Register.PC s _ hpc
  have hfits := hl.fits
  have hlo_read := mem_read_fetch_parcel s layout hl ready pc hram hparcel
  have hhi_read : (memParcel s pc.toNat).extractLsb 1 0 = 0b11#2 →
      mem_read (.InstructionFetch ()) (.Physaddr (pc + 2#64)) 2 false false false s =
        .ok (.Ok (memParcel s (pc.toNat + 2))) s := by
    intro hbits
    obtain ⟨h4, hb⟩ := hbase hbits
    have hhi_nat : (pc + 2#64).toNat = pc.toNat + 2 := by
      apply BitVec.toNat_add_of_lt
      change pc.toNat + 2 < 2 ^ 64
      have := h4.2
      omega
    have := mem_read_fetch_parcel s layout hl ready (pc + 2#64)
      (by rw [hhi_nat]; exact ⟨by have := h4.1; omega, by have := h4.2; omega⟩) (by
        intro i hi
        simpa only [hhi_nat, Nat.add_assoc] using hb i hi)
    simpa only [hhi_nat] using this
  unfold fetch SailME.run Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.run
  by_cases hbits : (memParcel s pc.toNat).extractLsb 1 0 = 0b11#2 <;>
    cases hbit : pc.getLsbD 1 <;>
    simp [hbits, hbit, get_config_rvfi, hpc_read, ext_fetch_check_pc,
    Step.currentlyEnabled_Zca_run s hinv,
    BitVec.access, ← BitVec.getLsbD_eq_getElem, halign,
    translateAddr_fetch_of_machine _ s hinv.machine (hinv.present _),
    hlo_read, hhi_read, BitVec.addInt, isRVC, fetchedAt,
    Sail.BitVec.extractLsb, bind, EStateM.bind, pure, EStateM.pure, EStateM.map,
    ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift,
    MonadLift.monadLift, liftM, monadLift, Functor.map, orM, andM, toBool, bne, BEq.beq,
    LeanRV64D.Functions.not]

theorem memParcel_of (s : SailState) (a : Nat) (b0 b1 : BitVec 8)
    (h0 : s.mem.get? a = some b0) (h1 : s.mem.get? (a + 1) = some b1) :
    memParcel s a = b1 ++ b0 := by
  simp only [memParcel, memByte, h0, h1, Option.getD_some]

theorem fetch_compressed (s : SailState) (layout : MemoryLayout)
    (hl : SailPlatform.Layout layout layout.ram_size) (ready : SailStepStart.Ready layout s)
    (pc : BitVec 64) (hpc : s.regs.get? Register.PC = some pc)
    (halign : pc.getLsbD 0 = false)
    (hram : SailPlatform.InRam layout.ram_size pc.toNat 2)
    (b0 b1 : BitVec 8) (h0 : s.mem.get? pc.toNat = some b0)
    (h1 : s.mem.get? (pc.toNat + 1) = some b1) (rvc : isRVC (b1 ++ b0) = true) :
    fetch () s = .ok (.F_RVC (b1 ++ b0)) s := by
  have parcel := memParcel_of s pc.toNat b0 b1 h0 h1
  have bits : ¬ (b1 ++ b0).extractLsb 1 0 = 0b11#2 := by
    simpa [isRVC, Sail.BitVec.extractLsb, LeanRV64D.Functions.not] using rvc
  rw [fetch_regions s layout hl ready pc hpc halign hram
    (fun i hi => by interval_cases i; exacts [⟨b0, h0⟩, ⟨b1, h1⟩])
    (fun h => absurd (parcel ▸ h) bits)]
  simp only [fetchedAt, parcel, bits, ↓reduceIte]

theorem fetch_base (s : SailState) (layout : MemoryLayout)
    (hl : SailPlatform.Layout layout layout.ram_size) (ready : SailStepStart.Ready layout s)
    (pc : BitVec 64) (hpc : s.regs.get? Register.PC = some pc)
    (halign : pc.getLsbD 0 = false)
    (hram : SailPlatform.InRam layout.ram_size pc.toNat 4)
    (b0 b1 b2 b3 : BitVec 8) (h0 : s.mem.get? pc.toNat = some b0)
    (h1 : s.mem.get? (pc.toNat + 1) = some b1) (h2 : s.mem.get? (pc.toNat + 2) = some b2)
    (h3 : s.mem.get? (pc.toNat + 3) = some b3) (rvc : isRVC (b1 ++ b0) = false) :
    fetch () s = .ok (.F_Base (b3 ++ b2 ++ b1 ++ b0)) s := by
  have parcel := memParcel_of s pc.toNat b0 b1 h0 h1
  have parcel2 := memParcel_of s (pc.toNat + 2) b2 b3 h2 (by rw [Nat.add_assoc]; exact h3)
  have bits : (b1 ++ b0).extractLsb 1 0 = 0b11#2 := by
    simpa [isRVC, Sail.BitVec.extractLsb, LeanRV64D.Functions.not] using rvc
  rw [fetch_regions s layout hl ready pc hpc halign ⟨hram.1, by have := hram.2; omega⟩
    (fun i hi => by interval_cases i; exacts [⟨b0, h0⟩, ⟨b1, h1⟩])
    (fun _ => ⟨hram, fun i hi => by
      interval_cases i
      · exact ⟨b2, h2⟩
      · exact ⟨b3, by rw [Nat.add_assoc]; exact h3⟩⟩)]
  simp only [fetchedAt, parcel, parcel2, bits, ↓reduceIte]
  rw [BitVec.append_assoc (x₁ := b3 ++ b2)]
  rfl

end SailFetch
