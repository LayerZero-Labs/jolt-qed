import JoltConstraints.theorems.SailSoundness.AssumptionsSatisfied.ConditionalStoreRuns
import JoltConstraints.theorems.SailSoundness.Legal
import JoltConstraints.theorems.SailSoundness.Bridge
import JoltConstraints.theorems.SailSoundness.TryStep

open Sail Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
  LeanRV64D LeanRV64D.Functions JoltISA JoltConstraints JoltConstraints.Soundness

set_option autoImplicit false

noncomputable section

namespace SailBundles

structure Ctx (Q : SailJoltState) : Prop where
  step : Step.StepInvariant Q.sail
  linked : System.systemProject Q = Q.sail
  legal : SailLegal.Legal Q
  layout : SailPlatform.Layout Q.jolt_device.memory_layout Q.jolt_device.memory_layout.ram_size
  config : ∃ config, MemoryLayout.new config = some Q.jolt_device.memory_layout
  pma : Q.sail.regs.get? Register.pma_regions =
    some [ioPmaRegion Q.jolt_device.memory_layout, ramPmaRegion Q.jolt_device.memory_layout.ram_size]
  htif : Q.sail.regs.get? Register.htif_tohost_base = some none
  mem : ∀ a, Q.jolt_device.memory_layout.get_lowest_address.toNat ≤ a →
    a < RAM_START_ADDRESS + Q.jolt_device.memory_layout.ram_size → (Q.sail.mem.get? a).isSome

variable {Q : SailJoltState}

theorem Ctx.read (ctx : Ctx Q) (r : regidx) :
    rX_bits r Q.sail = .ok (sourceValue (.xreg r) Q) Q.sail := by
  have hp : AllRegistersPresent Q.sail := fun r =>
    Option.isSome_iff_exists.mpr (ctx.step.present r).exists_value
  obtain ⟨v, hv⟩ := (readable_of_present Q.sail hp r).exists_value
  have hr : readSrc (.xreg r) Q = .ok v Q := by
    simp only [readSrc, liftSail, hv]
  have he := (lookup_readSrc_value (.xreg r) Q Q v hr).2
  exact he ▸ hv

theorem Ctx.regions (ctx : Ctx Q) : RegionsWordAligned Q.jolt_device.memory_layout := by
  obtain ⟨_, built⟩ := ctx.config
  exact RegionsWordAligned.of_new built

theorem Ctx.machine (ctx : Ctx Q) : Assumptions.CurPrivilegeMachine Q.sail := ⟨ctx.step.machine⟩

def noSource (ctx : Ctx Q) : NoSourceReadWithLinkedCSRs Q := by
  refine
    { mstatus_matches := ⟨?_⟩
      mtvec_matches := ⟨?_⟩
      mscratch_matches := ⟨?_⟩
      mepc_matches := ⟨?_⟩
      mcause_matches := ⟨?_⟩
      mtval_matches := ⟨?_⟩
      reservation_matches := ⟨?_, ?_, ?_⟩ }
  all_goals
    rw [← ctx.linked]
    simp [System.systemProject, Std.ExtDHashMap.get?_insert]

def unarySource (ctx : Ctx Q) (r : regidx) : UnarySourceReadWithLinkedCSRs r Q :=
  { noSource ctx with
    rs1_val := sourceValue (.xreg r) Q
    rs1_read := ctx.read r }

def binarySource (ctx : Ctx Q) (r2 r1 : regidx) : BinarySourceReadWithLinkedCSRs r2 r1 Q :=
  { noSource ctx with
    rs1_val := sourceValue (.xreg r1) Q
    rs1_read := ctx.read r1
    rs2_val := sourceValue (.xreg r2) Q
    rs2_read := ctx.read r2 }

theorem Ctx.mprv (ctx : Ctx Q) : Assumptions.MstatusMprvZero Q.sail := by
  refine ⟨Q.vregs JoltISA.mstatusVReg ||| 0x1800#64,
    (noSource ctx).linkedCSRs.1.value_eq, ?_⟩
  change (Q.vregs JoltISA.mstatusVReg ||| 0x1800#64).extractLsb' 17 1 = 0
  have hb := congrArg (fun v : BitVec 64 => v.extractLsb' 17 1) ctx.legal.mstatus_bits
  simp only [BitVec.extractLsb'_and, BitVec.reduceNot, BitVec.reduceExtractLsb'] at hb
  change (Q.vregs JoltISA.mstatusVReg).extractLsb' 17 1 &&& BitVec.allOnes 1 = 0 at hb
  simpa only [BitVec.and_allOnes, BitVec.extractLsb'_or, BitVec.reduceExtractLsb',
    BitVec.or_zero] using hb

theorem clear_bit_zero (x : BitVec 64) :
    BitVec.update x 0 0#1 = x &&& ~~~(1#64) := by
  simp [BitVec.update, Sail.BitVec.updateSubrange', BitVec.and_comm]

theorem Ctx.aligned (ctx : Ctx Q) (x : BitVec 64) (hx : x.getLsbD 0 = false) :
    Assumptions.MepcReadAligned x Q.sail := by
  have hlow : x &&& (1#64) = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    by_cases hz : k = 0
    · subst k
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_one, decide_true, Bool.and_true, hx]
      rfl
    · simp [hz]
  have hc : BitVec.update x 0 0#1 = x := by
    rw [clear_bit_zero]
    exact BitVec.and_not_eq_self_of_and_eq_zero x 1 hlow
  constructor
  simp [align_pc, Step.currentlyEnabled_Zca_run Q.sail ctx.step, hc,
    bind, EStateM.bind, pure, EStateM.pure]

theorem Ctx.mepc (ctx : Ctx Q) : Assumptions.MepcReadAligned (Q.vregs JoltISA.mepcVReg) Q.sail :=
  ctx.aligned _ ctx.legal.mepc_align

theorem Ctx.window (ctx : Ctx Q) (base : BitVec 64) (aligned : base.toNat % 8 = 0)
    (ok : Assumptions.JoltLoadAddressOk base Q) :
    Assumptions.DwordPresent base Q.sail ∧ SailPlatform.Windows base Q.sail := by
  obtain ⟨config, built⟩ := ctx.config
  exact SailMemory.dword_facts Q.sail _ ctx.layout ctx.pma ctx.htif ctx.mem base aligned
    (SailMemory.region config Q built base aligned ok)

theorem mod_eight {a : BitVec 64} (h : a &&& 7 = 0) : a.toNat % 8 = 0 := by
  rw [← SailStores.low_three, h]
  rfl

theorem base_mod (v : BitVec 64) (imm : BitVec 12) :
    (compute_aligned_dword_base_address v imm).toNat % 8 = 0 :=
  mod_eight (align_down_8_and_7_eq_zero (load_effective_address v imm))

def auipcBundle (ctx : Ctx Q) : AuipcInstrEqSailAssumptions Q :=
  { noSource ctx with pc_readable := ctx.step.present _ }

def fenceBundle (ctx : Ctx Q) : FenceProgramEqSailAssumptions Q :=
  { noSource ctx with cur_privilege := ctx.machine }

def jalBundle (ctx : Ctx Q) (imm : BitVec 21)
    (target : ∀ pc, Q.sail.regs.get? Register.PC = some pc →
      (pc + sign_extend (m := 64) imm).getLsbD 0 = false) :
    JalInstrEqSailAssumptions imm Q :=
  { noSource ctx with
    nextPC_readable := ctx.step.present _
    pc_readable := ctx.step.present _
    target_aligned := ctx.aligned _
      (target _ (ctx.step.present Register.PC).exists_value.choose_spec) }

def jalrBundle (ctx : Ctx Q) (imm : BitVec 12) (rs1 : regidx) :
    JalrInstrEqSailAssumptions imm rs1 Q :=
  { unarySource ctx rs1 with
    nextPC_readable := ctx.step.present _
    target_aligned := ctx.aligned _ (by rw [clear_bit_zero]; simp) }

def mretBundle (ctx : Ctx Q) : System.MretProgramEqSailAssumptions Q :=
  { nextPC_readable := ctx.step.present _
    cur_privilege_machine := ctx.machine
    pc_readable := ctx.step.present _
    misa_readable := ctx.step.present _
    mepc_read_aligned := ctx.mepc
    mstatus_legal := ⟨ctx.legal.mstatus_bits⟩
    mepc_legal := ⟨ctx.legal.mepc_align⟩ }

def ecallBundle (ctx : Ctx Q) : System.EcallProgramEqSailAssumptions Q :=
  { cur_privilege_machine := ctx.machine
    pc_readable := ctx.step.present _
    nextPC_readable := ctx.step.present _
    medeleg_readable := ctx.step.present _
    mstatus_legal := ⟨ctx.legal.mstatus_bits⟩
    mtvec_legal := ⟨ctx.legal.mtvec_mode⟩ }

def csrrwBundle (ctx : Ctx Q) (csr : JoltISA.SystemCSR) (rs1 rd : regidx) :
    System.CsrrwSystemAssumptions Q csr rs1 rd :=
  { rs1_val := sourceValue (.xreg rs1) Q
    rs1_read := ctx.read rs1
    mepc_read_aligned := fun _ => ctx.mepc
    cur_privilege_machine := ctx.machine
    linked_csrs := (noSource ctx).linkedCSRs
    mstatus_legal := ⟨ctx.legal.mstatus_bits⟩
    mtvec_legal := ⟨ctx.legal.mtvec_mode⟩
    mepc_legal := ⟨ctx.legal.mepc_align⟩ }

def csrrsBundle (ctx : Ctx Q) (csr : JoltISA.SystemCSR) (rs1 rd : regidx) :
    System.CsrrsSystemAssumptions Q csr rs1 rd :=
  { rs1_val := sourceValue (.xreg rs1) Q
    rs1_read := ctx.read rs1
    mepc_read_aligned := fun _ => ctx.mepc
    cur_privilege_machine := ctx.machine
    linked_csrs := (noSource ctx).linkedCSRs
    mstatus_legal := ⟨ctx.legal.mstatus_bits⟩
    mtvec_legal := ⟨ctx.legal.mtvec_mode⟩
    mepc_legal := ⟨ctx.legal.mepc_align⟩ }

def csrrcBundle (ctx : Ctx Q) (csr : JoltISA.SystemCSR) (rs1 rd : regidx) :
    System.CsrrcSystemAssumptions Q csr rs1 rd :=
  { rs1_val := sourceValue (.xreg rs1) Q
    rs1_read := ctx.read rs1
    mepc_read_aligned := fun _ => ctx.mepc
    cur_privilege_machine := ctx.machine
    linked_csrs := (noSource ctx).linkedCSRs
    mstatus_legal := ⟨ctx.legal.mstatus_bits⟩
    mtvec_legal := ⟨ctx.legal.mtvec_mode⟩
    mepc_legal := ⟨ctx.legal.mepc_align⟩ }

def csrImmBundle (ctx : Ctx Q) (csr : JoltISA.SystemCSR) :
    System.CsrImmSystemAssumptions Q csr :=
  { mepc_read_aligned := fun _ => ctx.mepc
    cur_privilege_machine := ctx.machine
    mstatus_legal := ⟨ctx.legal.mstatus_bits⟩
    mtvec_legal := ⟨ctx.legal.mtvec_mode⟩
    mepc_legal := ⟨ctx.legal.mepc_align⟩ }

def loadBundle (ctx : Ctx Q) (imm : BitVec 12) (rs1 : regidx)
    (ok : Assumptions.JoltLoadAddressOk
      (compute_aligned_dword_base_address (sourceValue (.xreg rs1) Q) imm) Q) :
    LoadProgramEqSailAssumptions imm rs1 Q :=
  { unarySource ctx rs1 with
    dword_present := (ctx.window _ (base_mod _ imm) ok).1
    load_pmp := (ctx.window _ (base_mod _ imm) ok).2.load
    not_readable_mmio := (ctx.window _ (base_mod _ imm) ok).2.readable
    cur_privilege := ctx.machine
    mstatus_mprv := ctx.mprv
    jolt_ram := ok }

def storeBundle (ctx : Ctx Q) (imm : BitVec 12) (rs2 rs1 : regidx) (width : Nat)
    (ok : Assumptions.JoltLoadAddressOk
      (compute_aligned_dword_base_address (sourceValue (.xreg rs1) Q) imm) Q)
    (store : Assumptions.JoltStoreOk (load_effective_address (sourceValue (.xreg rs1) Q) imm)
      (sourceValue (.xreg rs2) Q) width Q) :
    StoreProgramEqSailAssumptions imm rs2 rs1 Q width :=
  { loadBundle ctx imm rs1 ok with
    rs2_val := sourceValue (.xreg rs2) Q
    rs2_read := ctx.read rs2
    store_pmp := (ctx.window _ (base_mod _ imm) ok).2.store
    not_writable_mmio := (ctx.window _ (base_mod _ imm) ok).2.writable
    jolt_store := store }

def amoDwordBundle (ctx : Ctx Q) (op : amoop) (hop : op ≠ amoop.AMOCAS) (rs2 rs1 rd : regidx)
    (aligned : sourceValue (.xreg rs1) Q &&& 7 = 0)
    (ok : Assumptions.JoltLoadAddressOk (sourceValue (.xreg rs1) Q) Q)
    (store : Assumptions.JoltStoreAddressOk (sourceValue (.xreg rs1) Q) Q
      (amoDwordStoreValue op (Mmu.ram_doubleword Q.sail.mem (sourceValue (.xreg rs1) Q).toNat)
        (sourceValue (.xreg rs2) Q)) 8) :
    AmoDwordProgramEqSailAssumptions op rs2 rs1 rd Q :=
  { binarySource ctx rs2 rs1 with
    rd_readable := ⟨⟨_, ctx.read rd⟩⟩
    dword_present := (ctx.window _ (mod_eight aligned) ok).1
    load_pmp := (ctx.window _ (mod_eight aligned) ok).2.load
    not_readable_mmio := (ctx.window _ (mod_eight aligned) ok).2.readable
    store_pmp := (ctx.window _ (mod_eight aligned) ok).2.store
    not_writable_mmio := (ctx.window _ (mod_eight aligned) ok).2.writable
    atomic_pmp := (ctx.window _ (mod_eight aligned) ok).2.atomic op hop
    cur_privilege := ctx.machine
    mstatus_mprv := ctx.mprv
    jolt_ram_load := ok
    jolt_store := ⟨store⟩ }

def amoWordBundle (ctx : Ctx Q) (op : amoop) (hop : op ≠ amoop.AMOCAS) (rs2 rs1 rd : regidx)
    (ok : Assumptions.JoltLoadAddressOk (amoWordBase (sourceValue (.xreg rs1) Q)) Q)
    (store : Assumptions.JoltStoreAddressOk (amoWordBase (sourceValue (.xreg rs1) Q)) Q
      (amoWordStoreValue op (sourceValue (.xreg rs1) Q)
        (Mmu.ram_doubleword Q.sail.mem (amoWordBase (sourceValue (.xreg rs1) Q)).toNat)
        (sourceValue (.xreg rs2) Q)) 8) :
    AmoWordProgramEqSailAssumptions op rs2 rs1 rd Q :=
  have aligned := mod_eight (AtomicFamily.amo_word_base_aligned (sourceValue (.xreg rs1) Q))
  { binarySource ctx rs2 rs1 with
    rd_readable := ⟨⟨_, ctx.read rd⟩⟩
    dword_present := (ctx.window _ aligned ok).1
    load_pmp := (ctx.window _ aligned ok).2.load
    not_readable_mmio := (ctx.window _ aligned ok).2.readable
    store_pmp := (ctx.window _ aligned ok).2.store
    not_writable_mmio := (ctx.window _ aligned ok).2.writable
    atomic_pmp := (ctx.window _ aligned ok).2.atomic op hop
    cur_privilege := ctx.machine
    mstatus_mprv := ctx.mprv
    jolt_ram_load := ok
    jolt_store := ⟨store⟩ }

theorem Ctx.ram (ctx : Ctx Q) (base : BitVec 64) (aligned : base.toNat % 8 = 0)
    (ok : Assumptions.JoltRamLoadOk base Q) :
    SailPlatform.InRam Q.jolt_device.memory_layout.ram_size base.toNat 8 := by
  obtain ⟨config, built⟩ := ctx.config
  rcases SailMemory.region config Q built base aligned ok.toLoadAddressOk with io | ram
  · have low := ok.ram
    have high := io.2
    omega
  · exact ram

theorem low_two (a : BitVec 64) : (a &&& 3).toNat = a.toNat % 4 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod a.toNat 2

theorem Ctx.reservation (ctx : Ctx Q) (double : Bool) (addr : BitVec 64)
    (aligned : Assumptions.LrScAligned double addr)
    (ok : Assumptions.JoltRamLoadOk (reservationBase double addr) Q) :
    (reservationBase double addr).toNat % 8 = 0 ∧
    SailPlatform.InRam Q.jolt_device.memory_layout.ram_size addr.toNat (if double then 8 else 4) ∧
    addr.toNat % (if double then 8 else 4) = 0 := by
  have hal := aligned.aligned
  cases double
  · simp only [Bool.false_eq_true, ite_false] at hal
    have base := mod_eight (AtomicFamily.amo_word_base_aligned addr)
    have inRam := ctx.ram _ base ok
    have floor : (amoWordBase addr).toNat = addr.toNat / 8 * 8 := SailStores.floor_toNat addr
    have four : addr.toNat % 4 = 0 := by
      rw [← low_two]
      exact congrArg BitVec.toNat hal
    show (amoWordBase addr).toNat % 8 = 0 ∧
      SailPlatform.InRam Q.jolt_device.memory_layout.ram_size addr.toNat 4 ∧ addr.toNat % 4 = 0
    rw [floor] at inRam ⊢
    obtain ⟨lo, hi⟩ := inRam
    exact ⟨by omega, ⟨by omega, by omega⟩, four⟩
  · have base : addr.toNat % 8 = 0 := mod_eight (by simpa using hal)
    have inRam := ctx.ram _ base ok
    exact ⟨base, inRam, base⟩

def lrBundle (ctx : Ctx Q) (double : Bool) (rs1 : regidx)
    (aligned : Assumptions.LrScAligned double (sourceValue (.xreg rs1) Q))
    (ok : Assumptions.JoltRamLoadOk (reservationBase double (sourceValue (.xreg rs1) Q)) Q) :
    ReservationReadEqAssumptions double rs1 Q :=
  have facts := ctx.reservation double _ aligned ok
  { unarySource ctx rs1 with
    cur_privilege := ctx.machine
    mstatus_mprv := ctx.mprv
    aligned := aligned
    dword_present := (ctx.window _ facts.1 ok.toLoadAddressOk).1
    not_readable_mmio := (ctx.window _ facts.1 ok.toLoadAddressOk).2.readable
    jolt_ram := ok
    reserved_access := (SailPlatform.reservation_ok Q.sail _ _ ctx.layout ctx.pma _ _
      (by cases double <;> decide) facts.2.1 facts.2.2).1 }

def scBundle (ctx : Ctx Q) (double : Bool) (rs2 rs1 : regidx)
    (aligned : Assumptions.LrScAligned double (sourceValue (.xreg rs1) Q))
    (ok : Assumptions.JoltRamLoadOk (reservationBase double (sourceValue (.xreg rs1) Q)) Q)
    (store : if double then
        Assumptions.JoltScDwordStoreOk (sourceValue (.xreg rs1) Q) (sourceValue (.xreg rs2) Q) Q
      else Assumptions.JoltScWordStoreOk (sourceValue (.xreg rs1) Q) (sourceValue (.xreg rs2) Q) Q) :
    ReservationStoreEqAssumptions double rs2 rs1 Q :=
  have facts := ctx.reservation double _ aligned ok
  { binarySource ctx rs2 rs1 with
    cur_privilege := ctx.machine
    mstatus_mprv := ctx.mprv
    aligned := aligned
    dword_present := (ctx.window _ facts.1 ok.toLoadAddressOk).1
    not_readable_mmio := (ctx.window _ facts.1 ok.toLoadAddressOk).2.readable
    not_writable_mmio := (ctx.window _ facts.1 ok.toLoadAddressOk).2.writable
    jolt_ram := ok
    conditional_access := (SailPlatform.reservation_ok Q.sail _ _ ctx.layout ctx.pma _ _
      (by cases double <;> decide) facts.2.1 facts.2.2).2
    jolt_store := store
    reservation_legal := ⟨ctx.legal.reservation_pair⟩ }

theorem load_head {X : Instr} {w : MemoryWidth} {dst : Dst} {rs1 : regidx} {imm : BitVec 64}
    (row : LoadRow X w dst (.xreg rs1) imm) {rest : List Instr} {Q' : SailJoltState}
    (runs : RowsRun (X :: rest) Q Q') :
    (sourceValue (.xreg rs1) Q + imm) &&& w.alignMask = 0 ∧
    Assumptions.JoltLoadAddressOk (w.accessed (sourceValue (.xreg rs1) Q + imm)) Q := by
  obtain ⟨advice, middle, ran, _⟩ := runs
  obtain ⟨result, mid, loaded⟩ := row.load_of_run advice Q middle ran
  exact ⟨(row.aligned_continuation_of_run advice Q middle ran).1,
    (SailMemory.load_ok_of_run _ Q mid result loaded).2⟩

theorem load_head_program {X : Instr} {w : MemoryWidth} {dst : Dst} {rs1 : regidx}
    {imm : BitVec 64} (row : LoadRow X w dst (.xreg rs1) imm) {rest : Program}
    {Q' : SailJoltState} (runs : Program.Run (.instr X rest) Q Q') :
    (sourceValue (.xreg rs1) Q + imm) &&& w.alignMask = 0 ∧
    Assumptions.JoltLoadAddressOk (w.accessed (sourceValue (.xreg rs1) Q + imm)) Q := by
  obtain ⟨middle, ran, _⟩ := execProgram_instr_run_retire_inv _ _ Q Q' runs
  obtain ⟨fc, fault, rfl⟩ := row
  have advice : (w.load fc dst (.xreg rs1) imm fault).RuntimeAdvice := by
    cases w <;> exact ()
  have row : LoadRow (w.load fc dst (.xreg rs1) imm fault) w dst (.xreg rs1) imm := ⟨fc, fault, rfl⟩
  exact load_head row (rest := []) ⟨advice, middle, by
    rw [withRuntimeAdvice_eq_of_noAdvice _ advice row.metadata.noAdvice]
    exact ran, rfl⟩

theorem lr_shape (double : Bool) (rd rs1 : regidx) :
    SystemProofs.lrRows double rd rs1 =
      (SystemProofs.reservationRamCheck (if isX0 rd then 41#7 else 40#7) rs1).append
        ((SystemProofs.lrReserveRows double rs1).append (SystemProofs.lrReadRows double rd rs1)) := by
  cases hd : isX0 rd <;> cases double <;>
    simp [SystemProofs.lrRows, SystemProofs.reservationRamCheck, SystemProofs.lrReserveRows,
      SystemProofs.lrReadRows, hd, lrwProgramAuto, lrdProgramAuto, Program.append,
      RETIRE_SUCCESS, sideEffectingRdZeroDst, rdZeroRewriteVReg, inlineTmp, inlineRegisterBase,
      riscvRegisterBase, riscvRegisterCount, numReservedVirtualRegisters]

theorem sourceValue_xreg_of_sail {S T : SailJoltState} (h : S.sail = T.sail) (r : regidx) :
    sourceValue (.xreg r) S = sourceValue (.xreg r) T := by
  obtain ⟨rs⟩ := r
  simp only [sourceValue, h]

theorem lr_facts (ctx : Ctx Q) (double : Bool) (rd rs1 : regidx) {Q' : SailJoltState}
    (runs : Program.Run (SystemProofs.lrRows double rd rs1) Q Q') :
    Assumptions.LrScAligned double (sourceValue (.xreg rs1) Q) ∧
    Assumptions.JoltRamLoadOk (reservationBase double (sourceValue (.xreg rs1) Q)) Q := by
  let scratch : JoltISA.VReg := if isX0 rd then 41#7 else 40#7
  have hw : WritableVReg scratch := by
    dsimp only [scratch]
    cases h : isX0 rd <;> simp [WritableVReg]
  have baseRead := ctx.read rs1
  rw [lr_shape] at runs
  have inRam := SailStores.ram_of_check scratch hw rs1 Q Q' _ _ baseRead runs
  unfold Program.Run at runs
  rw [execProgram_append_of_first_succeeds _ _ _ _
    (SystemProofs.reservationRamCheck_run scratch rs1 Q _ hw baseRead inRam),
    execProgram_append_of_first_succeeds _ _ _ _
    (SystemProofs.lrReserveRows_run double rs1 (stateAfterVRegWrite Q scratch 0x80000000#64) _
      baseRead)] at runs
  have zero : sourceValue (.xreg rs1) Q + sign_extend (m := 64) (0#12) = sourceValue (.xreg rs1) Q :=
    AtomicFamily.amo_word_zero_offset_addr _
  have hv : sourceValue (.xreg rs1) (SystemProofs.lrReserved double
      (stateAfterVRegWrite Q scratch 0x80000000#64) (sourceValue (.xreg rs1) Q)) =
      sourceValue (.xreg rs1) Q :=
    sourceValue_xreg_of_sail (by cases double <;> rfl) rs1
  cases double
  · simp only [SystemProofs.lrReadRows, Bool.false_eq_true, ite_false] at runs
    have raw := load_head_program (w := .word) ⟨.amo, _, rfl⟩ runs
    rw [hv, zero] at raw
    exact ⟨⟨raw.1⟩, SailStores.ramLoad_of_address ⟨raw.2.1⟩ (SailStores.ram_floor _ inRam)⟩
  · simp only [SystemProofs.lrReadRows, ite_true] at runs
    have raw := load_head_program (w := .double) ⟨.amo, ExceptionType.E_Load_Addr_Align (), rfl⟩ runs
    rw [hv, zero] at raw
    exact ⟨⟨raw.1⟩, SailStores.ramLoad_of_address ⟨raw.2.1⟩ inRam⟩

theorem jal_target (ctx : Ctx Q) (rd : regidx) (imm : BitVec 21) {Q' : SailJoltState}
    (runs : RowsRun (JoltISA.JoltExecution.ofNative (Encoded.JAL (.xreg rd) imm)).instrs Q Q')
    (pc : BitVec 64) (hpc : Q.sail.regs.get? Register.PC = some pc) :
    Q'.sail.regs.get? Register.nextPC = some (pc + sign_extend (m := 64) imm) := by
  have run := SailBridge.native_run (Y := jalNativeInstr rd imm) runs rfl rfl
  obtain ⟨next, hnext⟩ := (ctx.step.present Register.nextPC).exists_value
  have jal := Natives.jalNative_run imm rd Q next pc hnext hpc
  rw [← NativeDispatch.afterDst_setNextPC] at jal
  have same := run.symm.trans jal
  injection same with _ hQ
  subst hQ
  simp [System.setNextPCState]

theorem dword_templates (rd rs1 rs2 : regidx) :
    amoadddProgramAuto rd rs1 rs2 = amoDoubleBinopProgram Instr.ADD rs2 rs1 rd ∧
    amoxordProgramAuto rd rs1 rs2 = amoDoubleBinopProgram Instr.XOR rs2 rs1 rd ∧
    amoanddProgramAuto rd rs1 rs2 = amoDoubleBinopProgram Instr.AND rs2 rs1 rd ∧
    amoordProgramAuto rd rs1 rs2 = amoDoubleBinopProgram Instr.OR rs2 rs1 rd ∧
    amomindProgramAuto rd rs1 rs2 =
      amoDoubleSelectProgram Instr.SLT (.xreg rs2) (.vreg (amoOldVRegFor rd)) rs2 rs1 rd ∧
    amomaxdProgramAuto rd rs1 rs2 =
      amoDoubleSelectProgram Instr.SLT (.vreg (amoOldVRegFor rd)) (.xreg rs2) rs2 rs1 rd ∧
    amominudProgramAuto rd rs1 rs2 =
      amoDoubleSelectProgram Instr.SLTU (.xreg rs2) (.vreg (amoOldVRegFor rd)) rs2 rs1 rd ∧
    amomaxudProgramAuto rd rs1 rs2 =
      amoDoubleSelectProgram Instr.SLTU (.vreg (amoOldVRegFor rd)) (.xreg rs2) rs2 rs1 rd ∧
    amoswapdProgramAuto rd rs1 rs2 =
      .instr (Encoded.LD .amo (.vreg (amoOldVRegFor rd)) (.xreg rs1) 0)
        (.instr (Encoded.SD (.xreg rs1) (.xreg rs2) 0)
          (.instr (Encoded.ADDI (amoDstFor rd) (.vreg (amoOldVRegFor rd)) 0)
            (.done RETIRE_SUCCESS))) := by
  cases hrd : isX0 rd <;>
    simp only [amoadddProgramAuto, amoxordProgramAuto, amoanddProgramAuto, amoordProgramAuto,
      amomindProgramAuto, amomaxdProgramAuto, amominudProgramAuto, amomaxudProgramAuto,
      amoswapdProgramAuto, amoDoubleBinopProgram, amoDoubleSelectProgram,
      amoDoubleBinopOldVRegFor, amoDoubleBinopNewVRegFor, amoOldVRegFor, amoNewVRegFor,
      amoTmpVRegFor, amoVRegFor, amoDstFor, sideEffectingRdZeroDst, rdZeroRewriteVReg, hrd,
      Bool.false_eq_true, ite_false, ite_true] <;>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem dwordBinop_facts (ctx : Ctx Q) (op : amoop) (hop : op ≠ amoop.AMOCAS)
    (binop : Dst → Src → Src → Instr) (value : BitVec 64 → BitVec 64 → BitVec 64)
    (rs2 rs1 rd : regidx) {Q' : SailJoltState}
    (middle : ∀ (rs2 : regidx) (js : SailJoltState) (_addr rs2Val old : BitVec 64),
      rX_bits rs2 js.sail = .ok rs2Val js.sail →
      ∀ oldReg newReg : JoltISA.VReg, WritableVReg newReg → oldReg ≠ newReg →
      ∀ loaded : SailJoltState, loaded.sail = js.sail → loaded.vregs oldReg = old →
      ∃ after, AtomicFamily.AmoDwordMiddleStepInto newReg oldReg
        (binop (.vreg newReg) (.vreg oldReg) (.xreg rs2)) old (value rs2Val old) loaded after)
    (stored : ∀ old, amoDwordStoreValue op old (sourceValue (.xreg rs2) Q) =
      value (sourceValue (.xreg rs2) Q) old)
    (runs : Program.Run (amoDoubleBinopProgram binop rs2 rs1 rd) Q Q') :
    Nonempty (AmoDwordProgramEqSailAssumptions op rs2 rs1 rd Q) := by
  have g := SailStores.dwordBinop_ram_guards binop value rs2 rs1 rd Q Q' ctx.regions
    (fun word loaded sailEq oldEq => middle rs2 Q 0 _ word (ctx.read rs2) _ _
      (SailStores.dwordBinop_registers rd).2.1 (SailStores.dwordBinop_registers rd).2.2
      loaded sailEq oldEq) runs
  rw [← stored] at g
  exact ⟨amoDwordBundle ctx op hop rs2 rs1 rd g.1 g.2.1 g.2.2⟩

theorem dwordSelect_facts (ctx : Ctx Q) (op : amoop) (hop : op ≠ amoop.AMOCAS)
    (compare : Dst → Src → Src → Instr) (left right : Src)
    (value : BitVec 64 → BitVec 64 → BitVec 64) (rs2 rs1 rd : regidx) {Q' : SailJoltState}
    (middle : ∀ (js : SailJoltState) (_addr rs2Val old : BitVec 64),
      rX_bits rs2 js.sail = .ok rs2Val js.sail →
      ∀ loaded : SailJoltState, loaded.sail = js.sail → loaded.vregs (amoOldVRegFor rd) = old →
      ∃ after, AtomicFamily.AmoDwordSelectMiddleStepInto (amoNewVRegFor rd) (amoTmpVRegFor rd)
        (amoOldVRegFor rd) compare left right rs2 old (value rs2Val old) loaded after)
    (stored : ∀ old, amoDwordStoreValue op old (sourceValue (.xreg rs2) Q) =
      value (sourceValue (.xreg rs2) Q) old)
    (runs : Program.Run (amoDoubleSelectProgram compare left right rs2 rs1 rd) Q Q') :
    Nonempty (AmoDwordProgramEqSailAssumptions op rs2 rs1 rd Q) := by
  have g := SailStores.dwordSelect_ram_guards compare left right value rs2 rs1 rd Q Q' ctx.regions
    (fun word loaded sailEq oldEq => middle Q 0 _ word (ctx.read rs2) loaded sailEq oldEq) runs
  rw [← stored] at g
  exact ⟨amoDwordBundle ctx op hop rs2 rs1 rd g.1 g.2.1 g.2.2⟩

theorem wordBinop_facts (ctx : Ctx Q) (op : amoop) (hop : op ≠ amoop.AMOCAS)
    (binop : Dst → Src → Src → Instr) (value : BitVec 64 → BitVec 64 → BitVec 64)
    (rs2 rs1 rd : regidx) {Q' : SailJoltState}
    (middle : ∀ (newReg oldReg dwordReg shiftReg : JoltISA.VReg) (rs2 : regidx) (js : SailJoltState)
      (rs2Val old dword shift : BitVec 64),
      rX_bits rs2 js.sail = .ok rs2Val js.sail → js.vregs oldReg = old →
      js.vregs dwordReg = dword → js.vregs shiftReg = shift → WritableVReg newReg →
      oldReg ≠ newReg → dwordReg ≠ newReg → shiftReg ≠ newReg →
      ∃ after, AtomicFamily.AmoWordMiddleStepInto newReg oldReg dwordReg shiftReg
        (binop (.vreg newReg) (.vreg oldReg) (.xreg rs2)) old dword shift (value rs2Val old)
        js after)
    (lowWord : ∀ (source : BitVec 64) (old : BitVec 32),
      (Sail.BitVec.extractLsb (value source (sign_extend (m := 64) old)) 31 0 : BitVec 32) =
        AtomicFamily.amoWordSailResult op (Sail.BitVec.extractLsb source 31 0) old)
    (runs : Program.Run (amoWordBinopProgram binop rs2 rs1 rd) Q Q') :
    Nonempty (AmoWordProgramEqSailAssumptions op rs2 rs1 rd Q) := by
  have g := SailStores.wordBinop_ram_guard op binop value rs2 rs1 rd Q Q' (ctx.read rs1)
    ctx.regions
    (fun opened old original mask sailEq oldEq dwordEq laneEq =>
      middle _ _ _ _ rs2 opened _ old original mask (by rw [sailEq]; exact ctx.read rs2)
        oldEq dwordEq laneEq
        (AtomicFamily.amo_word_register_writable rd 3)
        (AtomicFamily.amo_word_register_ne rd 2 3 (by decide))
        (AtomicFamily.amo_word_register_ne rd 0 3 (by decide))
        (AtomicFamily.amo_word_register_ne rd 1 3 (by decide))) lowWord runs
  exact ⟨amoWordBundle ctx op hop rs2 rs1 rd g.1 g.2⟩

theorem wordSelect_facts (ctx : Ctx Q) (signed reverse : Bool) (rs2 rs1 rd : regidx)
    {Q' : SailJoltState}
    (runs : Program.Run (AtomicFamily.amoWordWindowProgram
      (AtomicFamily.amoWordSelectLaneMiddle (if signed then Instr.SLT else Instr.SLTU) reverse rs2 rd)
      (.vreg (amoWordNewVRegFor rd)) rs1 rd) Q Q') :
    Nonempty (AmoWordProgramEqSailAssumptions
      (if signed then (if reverse then .AMOMAX else .AMOMIN)
        else (if reverse then .AMOMAXU else .AMOMINU)) rs2 rs1 rd Q) := by
  have g := SailStores.wordSelect_ram_guard _ (if signed then Instr.SLT else Instr.SLTU)
    (if signed then zopz0zI_s else zopz0zI_u) reverse
    (by cases signed
        · exact AtomicFamily.amo_word_sltu_run_vreg_vreg_vreg
        · exact AtomicFamily.amo_word_slt_run_vreg_vreg_vreg)
    (SailStores.wordSelect_result signed reverse) rs2 rs1 rd Q Q' (ctx.read rs1) (ctx.read rs2)
    ctx.regions runs
  exact ⟨amoWordBundle ctx _ (by cases signed <;> cases reverse <;> simp) rs2 rs1 rd g.1 g.2⟩

theorem bundle (i : RiscvInstruction) (expanded : JoltISA.JoltExecution)
    (expands : (SourceInstruction.riscv i).expand = expanded) (ctx : Ctx Q)
    {Q' : SailJoltState}
    (nextEven : ∀ a, Q'.sail.regs.get? Register.nextPC = some a → a.getLsbD 0 = false)
    (runs : RowsRun expanded.instrs Q Q') : Nonempty (i.equivAssumptions Q) := by
  cases i <;> simp only [SourceInstruction.expand, SourceInstruction.riscv,
    JoltISA.Native.toInstr, JoltISA.Expanded.expand] at expands <;> subst expands
  case JAL rd imm =>
    exact ⟨jalBundle ctx imm fun pc hpc => nextEven _ (jal_target ctx rd imm runs pc hpc)⟩
  case LB rd rs1 imm =>
    have run := SailBridge.program_run runs (by plain_program)
    simp only [lbProgramAuto] at run
    split at run <;>
      exact ⟨loadBundle ctx imm rs1 (load_head_program (w := .byte) ⟨.normal, _, rfl⟩ run).2⟩
  case LBU rd rs1 imm =>
    have run := SailBridge.program_run runs (by plain_program)
    simp only [lbuProgramAuto] at run
    split at run <;>
      exact ⟨loadBundle ctx imm rs1 (load_head_program (w := .byte) ⟨.normal, _, rfl⟩ run).2⟩
  case LH rd rs1 imm =>
    have run := SailBridge.program_run runs (by plain_program)
    simp only [lhProgramAuto] at run
    split at run <;>
      exact ⟨loadBundle ctx imm rs1 (load_head_program (w := .halfword) ⟨.normal, _, rfl⟩ run).2⟩
  case LHU rd rs1 imm =>
    have run := SailBridge.program_run runs (by plain_program)
    simp only [lhuProgramAuto] at run
    split at run <;>
      exact ⟨loadBundle ctx imm rs1 (load_head_program (w := .halfword) ⟨.normal, _, rfl⟩ run).2⟩
  case LW rd rs1 imm =>
    have run := SailBridge.program_run runs (by plain_program)
    simp only [lwProgramAuto] at run
    split at run <;>
      exact ⟨loadBundle ctx imm rs1 (load_head_program (w := .word) ⟨.normal, _, rfl⟩ run).2⟩
  case LWU rd rs1 imm =>
    have run := SailBridge.program_run runs (by plain_program)
    simp only [lwuProgramAuto] at run
    split at run <;>
      exact ⟨loadBundle ctx imm rs1 (load_head_program (w := .word) ⟨.normal, _, rfl⟩ run).2⟩
  case LD rd rs1 imm =>
    have h := load_head (w := .double) (rest := [])
      ⟨.normal, ExceptionType.E_Load_Addr_Align (), rfl⟩ runs
    have cleared := BitVec.and_not_eq_self_of_and_eq_zero _ 7 h.1
    refine ⟨loadBundle ctx imm rs1 ?_⟩
    change Assumptions.JoltLoadAddressOk
      ((sourceValue (.xreg rs1) Q + sign_extend (m := 64) imm) &&& ~~~7) Q
    rw [cleared]
    exact h.2
  case SB rs2 rs1 imm =>
    have g := SailStores.laneStore_address_ok .byte rs1 rs2 imm Q Q' (ctx.read rs1) (ctx.read rs2)
      ctx.regions (SailBridge.program_run runs (by plain_program))
    exact ⟨storeBundle ctx imm rs2 rs1 1 g.1 g.2⟩
  case SH rs2 rs1 imm =>
    have g := SailStores.laneStore_address_ok .halfword rs1 rs2 imm Q Q' (ctx.read rs1)
      (ctx.read rs2) ctx.regions (SailBridge.program_run runs (by plain_program))
    exact ⟨storeBundle ctx imm rs2 rs1 2 g.1 g.2⟩
  case SW rs2 rs1 imm =>
    have g := SailStores.laneStore_address_ok .word rs1 rs2 imm Q Q' (ctx.read rs1) (ctx.read rs2)
      ctx.regions (SailBridge.program_run runs (by plain_program))
    exact ⟨storeBundle ctx imm rs2 rs1 4 g.1 g.2⟩
  case SD rs2 rs1 imm =>
    have g := SailStores.nativeStore_address_ok rs1 rs2 imm Q Q' ctx.regions
      (SailBridge.native_run (Y := .SD (.xreg rs1) (.xreg rs2) (sign_extend (m := 64) imm))
        runs rfl rfl)
    obtain ⟨config, built⟩ := ctx.config
    exact ⟨storeBundle ctx imm rs2 rs1 8
      (SailMemory.load_of_store config Q built ctx.layout.low g.2) ⟨g.2⟩⟩
  case LR_W rd rs1 aq rl =>
    have run := SailBridge.program_run runs (by plain_program)
    have f := lr_facts ctx false rd rs1 run
    exact ⟨lrBundle ctx false rs1 f.1 f.2⟩
  case LR_D rd rs1 aq rl =>
    have run := SailBridge.program_run runs (by plain_program)
    have f := lr_facts ctx true rd rs1 run
    exact ⟨lrBundle ctx true rs1 f.1 f.2⟩
  case SC_W rd rs1 rs2 aq rl =>
    have f := SailStores.scw_facts rd rs1 rs2 Q Q' (ctx.read rs1) (ctx.read rs2) ctx.regions
      (SailBridge.program_run runs (by plain_program))
    exact ⟨scBundle ctx false rs2 rs1 ⟨f.1⟩ f.2.1 f.2.2⟩
  case SC_D rd rs1 rs2 aq rl =>
    have f := SailStores.scd_facts rd rs1 rs2 Q Q' (ctx.read rs1) (ctx.read rs2) ctx.regions
      (SailBridge.program_run runs (by plain_program))
    exact ⟨scBundle ctx true rs2 rs1 ⟨f.1⟩ f.2.1 f.2.2⟩
  case AMOSWAP_W rd rs1 rs2 aq rl =>
    have run := SailBridge.program_run runs (by plain_program)
    rw [(SailStores.wordTemplates rd rs1 rs2).2.2.2.2] at run
    have g := SailStores.wordSwap_ram_guard rs2 rs1 rd Q Q' (ctx.read rs1) (ctx.read rs2)
      ctx.regions run
    exact ⟨amoWordBundle ctx _ (by simp) rs2 rs1 rd g.1 g.2⟩
  case AMOADD_W rd rs1 rs2 aq rl =>
    have run := SailBridge.program_run runs (by plain_program)
    rw [(SailStores.wordTemplates rd rs1 rs2).1] at run
    refine wordBinop_facts ctx .AMOADD (by simp) Instr.ADD (fun source old => source + old)
      rs2 rs1 rd AtomicFamily.amo_word_add_middle_run_into ?_ run
    intro source old
    rw [AtomicFamily.amo_word_extract_add_low]
    exact congrArg (fun word => (Sail.BitVec.extractLsb source 31 0 : BitVec 32) + word)
      (AtomicFamily.sign_extend_64_setWidth_32 old)
  case AMOXOR_W rd rs1 rs2 aq rl =>
    have run := SailBridge.program_run runs (by plain_program)
    rw [(SailStores.wordTemplates rd rs1 rs2).2.1] at run
    refine wordBinop_facts ctx .AMOXOR (by simp) Instr.XOR (fun source old => source ^^^ old)
      rs2 rs1 rd AtomicFamily.amo_word_xor_middle_run_into ?_ run
    intro source old
    rw [AtomicFamily.amo_word_extract_xor_low]
    exact congrArg (fun word => (Sail.BitVec.extractLsb source 31 0 : BitVec 32) ^^^ word)
      (AtomicFamily.sign_extend_64_setWidth_32 old)
  case AMOAND_W rd rs1 rs2 aq rl =>
    have run := SailBridge.program_run runs (by plain_program)
    rw [(SailStores.wordTemplates rd rs1 rs2).2.2.1] at run
    refine wordBinop_facts ctx .AMOAND (by simp) Instr.AND (fun source old => source &&& old)
      rs2 rs1 rd AtomicFamily.amo_word_and_middle_run_into ?_ run
    intro source old
    rw [AtomicFamily.amo_word_extract_and_low]
    exact congrArg (fun word => (Sail.BitVec.extractLsb source 31 0 : BitVec 32) &&& word)
      (AtomicFamily.sign_extend_64_setWidth_32 old)
  case AMOOR_W rd rs1 rs2 aq rl =>
    have run := SailBridge.program_run runs (by plain_program)
    rw [(SailStores.wordTemplates rd rs1 rs2).2.2.2.1] at run
    refine wordBinop_facts ctx .AMOOR (by simp) Instr.OR (fun source old => source ||| old)
      rs2 rs1 rd AtomicFamily.amo_word_or_middle_run_into ?_ run
    intro source old
    rw [AtomicFamily.amo_word_extract_or_low]
    exact congrArg (fun word => (Sail.BitVec.extractLsb source 31 0 : BitVec 32) ||| word)
      (AtomicFamily.sign_extend_64_setWidth_32 old)
  case AMOMIN_W rd rs1 rs2 aq rl =>
    have run := SailBridge.program_run runs (by plain_program)
    rw [(SailStores.wordSelectTemplates rd rs1 rs2).1] at run
    exact wordSelect_facts ctx true false rs2 rs1 rd run
  case AMOMAX_W rd rs1 rs2 aq rl =>
    have run := SailBridge.program_run runs (by plain_program)
    rw [(SailStores.wordSelectTemplates rd rs1 rs2).2.1] at run
    exact wordSelect_facts ctx true true rs2 rs1 rd run
  case AMOMINU_W rd rs1 rs2 aq rl =>
    have run := SailBridge.program_run runs (by plain_program)
    rw [(SailStores.wordSelectTemplates rd rs1 rs2).2.2.1] at run
    exact wordSelect_facts ctx false false rs2 rs1 rd run
  case AMOMAXU_W rd rs1 rs2 aq rl =>
    have run := SailBridge.program_run runs (by plain_program)
    rw [(SailStores.wordSelectTemplates rd rs1 rs2).2.2.2] at run
    exact wordSelect_facts ctx false true rs2 rs1 rd run
  case AMOSWAP_D rd rs1 rs2 aq rl =>
    have run := SailBridge.program_run runs (by plain_program)
    rw [(dword_templates rd rs1 rs2).2.2.2.2.2.2.2.2] at run
    have g := SailStores.dwordSwap_ram_guards rs2 rs1 rd Q Q' (ctx.read rs2) ctx.regions run
    exact ⟨amoDwordBundle ctx _ (by simp) rs2 rs1 rd g.1 g.2.1 g.2.2⟩
  case AMOADD_D rd rs1 rs2 aq rl =>
    have run := SailBridge.program_run runs (by plain_program)
    rw [(dword_templates rd rs1 rs2).1] at run
    exact dwordBinop_facts ctx .AMOADD (by simp) Instr.ADD (fun source word => source + word)
      rs2 rs1 rd AtomicFamily.amo_dword_add_middle_after_load_into
      (fun old => BitVec.add_comm _ _) run
  case AMOXOR_D rd rs1 rs2 aq rl =>
    have run := SailBridge.program_run runs (by plain_program)
    rw [(dword_templates rd rs1 rs2).2.1] at run
    exact dwordBinop_facts ctx .AMOXOR (by simp) Instr.XOR (fun source word => source ^^^ word)
      rs2 rs1 rd AtomicFamily.amo_dword_xor_middle_after_load_into
      (fun old => BitVec.xor_comm _ _) run
  case AMOAND_D rd rs1 rs2 aq rl =>
    have run := SailBridge.program_run runs (by plain_program)
    rw [(dword_templates rd rs1 rs2).2.2.1] at run
    exact dwordBinop_facts ctx .AMOAND (by simp) Instr.AND (fun source word => source &&& word)
      rs2 rs1 rd AtomicFamily.amo_dword_and_middle_after_load_into
      (fun old => BitVec.and_comm _ _) run
  case AMOOR_D rd rs1 rs2 aq rl =>
    have run := SailBridge.program_run runs (by plain_program)
    rw [(dword_templates rd rs1 rs2).2.2.2.1] at run
    exact dwordBinop_facts ctx .AMOOR (by simp) Instr.OR (fun source word => source ||| word)
      rs2 rs1 rd AtomicFamily.amo_dword_or_middle_after_load_into
      (fun old => BitVec.or_comm _ _) run
  case AMOMIN_D rd rs1 rs2 aq rl =>
    have run := SailBridge.program_run runs (by plain_program)
    rw [(dword_templates rd rs1 rs2).2.2.2.2.1] at run
    exact dwordSelect_facts ctx .AMOMIN (by simp) _ _ _
      (fun source word => if (zopz0zI_s source word : Bool) then source else word) rs2 rs1 rd
      (AtomicFamily.amo_dword_min_middle_after_load_for rd rs2)
      (fun old => by simp only [amoDwordStoreValue, select_by_mul, slt_eq_zopz0zI_s]) run
  case AMOMAX_D rd rs1 rs2 aq rl =>
    have run := SailBridge.program_run runs (by plain_program)
    rw [(dword_templates rd rs1 rs2).2.2.2.2.2.1] at run
    exact dwordSelect_facts ctx .AMOMAX (by simp) _ _ _
      (fun source word => if (zopz0zK_s source word : Bool) then source else word) rs2 rs1 rd
      (AtomicFamily.amo_dword_max_middle_after_load_for rd rs2)
      (fun old => by simp only [amoDwordStoreValue, select_by_mul, slt_eq_zopz0zK_s]) run
  case AMOMINU_D rd rs1 rs2 aq rl =>
    have run := SailBridge.program_run runs (by plain_program)
    rw [(dword_templates rd rs1 rs2).2.2.2.2.2.2.1] at run
    exact dwordSelect_facts ctx .AMOMINU (by simp) _ _ _
      (fun source word => if (zopz0zI_u source word : Bool) then source else word) rs2 rs1 rd
      (AtomicFamily.amo_dword_minu_middle_after_load_for rd rs2)
      (fun old => by simp only [amoDwordStoreValue, select_by_mul, ult_eq_zopz0zI_u]) run
  case AMOMAXU_D rd rs1 rs2 aq rl =>
    have run := SailBridge.program_run runs (by plain_program)
    rw [(dword_templates rd rs1 rs2).2.2.2.2.2.2.2.1] at run
    exact dwordSelect_facts ctx .AMOMAXU (by simp) _ _ _
      (fun source word => if (zopz0zK_u source word : Bool) then source else word) rs2 rs1 rd
      (AtomicFamily.amo_dword_maxu_middle_after_load_for rd rs2)
      (fun old => by simp only [amoDwordStoreValue, select_by_mul, ult_eq_zopz0zK_u]) run
  case ECALL => exact ⟨ecallBundle ctx⟩
  case MRET => exact ⟨mretBundle ctx⟩
  case CSRRW rd csr rs1 => exact ⟨csrrwBundle ctx csr rs1 rd⟩
  case CSRRS rd csr rs1 => exact ⟨csrrsBundle ctx csr rs1 rd⟩
  case CSRRC rd csr rs1 => exact ⟨csrrcBundle ctx csr rs1 rd⟩
  case CSRRWI rd csr uimm => exact ⟨csrImmBundle ctx csr⟩
  case CSRRSI rd csr uimm => exact ⟨csrImmBundle ctx csr⟩
  case CSRRCI rd csr uimm => exact ⟨csrImmBundle ctx csr⟩
  case AUIPC rd imm => exact ⟨auipcBundle ctx⟩
  case FENCE => exact ⟨fenceBundle ctx⟩
  case JALR rd rs1 imm => exact ⟨jalrBundle ctx imm rs1⟩
  all_goals first
    | exact ⟨noSource ctx⟩
    | exact ⟨unarySource ctx _⟩
    | exact ⟨binarySource ctx _ _⟩
    | exact ⟨()⟩

end SailBundles
