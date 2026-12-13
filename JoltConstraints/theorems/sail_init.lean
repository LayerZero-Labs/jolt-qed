import JoltConstraints.translation.program
import JoltBytecode.InstructionEquivalence.Instructions.System.Common

open LeanRV64D LeanRV64D.Functions

set_option autoImplicit false

namespace SailInit

theorem insert_insert (m : Std.ExtDHashMap Register RegisterType) (k : Register) (a b : RegisterType k) :
    (m.insert k a).insert k b = m.insert k b := by
  apply Std.ExtDHashMap.ext_get?
  intro r
  simp only [Std.ExtDHashMap.get?_insert]
  split <;> rfl

theorem get?_insert_of_ne (m : Std.ExtDHashMap Register RegisterType) (k a : Register) (v : RegisterType k)
    (h : k ≠ a) : (m.insert k v).get? a = m.get? a := by
  rw [Std.ExtDHashMap.get?_insert]
  simp [h]

theorem forIn_loop_id (r : IntRange) (s : SailState) (f : (i : Int) → i ∈ r → Unit → SailM (ForInStep Unit))
    (hf : ∀ i h, (f i h ()).run s = .ok (.yield ()) s) (i : Int) (hs) :
    (IntRange.forIn'.loop r f () i hs).run s = .ok () s := by
  fun_induction IntRange.forIn'.loop r f () i hs with
  | case1 b j _ hj ih =>
    have h1 := hf j hj
    have h2 := ih ()
    cases b
    simp only [EStateM.run, bind, EStateM.bind] at h1 h2 ⊢
    simp [h1, h2]
  | case2 => rfl

theorem reset_pmp_ok (s : SailState)
    (h : s.regs.get? Register.pmpcfg_n = some (default : Vector (BitVec 8) 64)) :
    (reset_pmp ()).run s = .ok () s := by
  unfold reset_pmp
  simp only [forIn, ForIn'.forIn', IntRange.forIn']
  have hd : ∀ j (hj : j < 64), (default : Vector (BitVec 8) 64)[j] = 0#8 := by
    intro j hj
    show (Vector.replicate 64 (default : BitVec 8))[j] = 0#8
    rw [Vector.getElem_replicate]
    rfl
  have hbody : ∀ (a : Int), (default : Vector (BitVec 8) 64).set! a.toNat
      (_update_Pmpcfg_ent_L (_update_Pmpcfg_ent_A (default : Vector (BitVec 8) 64)[a]!
        (pmpAddrMatchType_encdec_forwards PmpAddrMatchType.OFF)) 0#1) = default := by
    intro a
    have h0 : (default : Vector (BitVec 8) 64)[a]! = 0#8 := by
      show (default : Vector (BitVec 8) 64)[a.toNat]! = 0#8
      by_cases ha : a.toNat < 64
      · simp [getElem!_pos, ha]
        exact hd _ ha
      · simp [getElem!_neg, ha]
        rfl
    rw [h0, show _update_Pmpcfg_ent_L (_update_Pmpcfg_ent_A 0#8
        (pmpAddrMatchType_encdec_forwards PmpAddrMatchType.OFF)) 0#1 = 0#8 by decide]
    apply Vector.ext
    intro j hj
    by_cases hn : a.toNat = j
    · subst hn
      simp [hd _ hj]
    · simp [Vector.getElem_set!_ne, hn]
  simp only [bind_pure]
  apply forIn_loop_id
  intro a _
  have hins := System.extDHashMap_insert_eq_self_of_get? s.regs Register.pmpcfg_n _ h
  simp [simp_sail, h, Sail.vectorUpdate, hbody a, modify, modifyGet, MonadStateOf.modifyGet, Functor.map]
  simp only [EStateM.run, EStateM.map, EStateM.modifyGet, hins]

theorem misa_callback (v : BitVec 64) : csr_name_write_callback "misa" v = pure () := by
  rfl

theorem mcause_callback (v : BitVec 64) : csr_name_write_callback "mcause" v = pure () := by
  rfl

theorem mstatus_callback (v : BitVec 64) : long_csr_write_callback "mstatus" "mstatush" v = pure () := by
  rfl

theorem reset_misa_ok (s : SailState) (h : s.regs.get? Register.misa = some 0x8000000000000000#64) :
    (reset_misa ()).run s =
      .ok () { s with regs := s.regs.insert Register.misa 0x8000000000001105#64 } := by
  simp [reset_misa, simp_sail, h, insert_insert, hartSupports, bool_to_bit, misa_callback,
    Std.ExtDHashMap.get?_insert_self]
  congr 2

def resetSysRegs (m : Std.ExtDHashMap Register RegisterType) : Std.ExtDHashMap Register RegisterType :=
  m |>.insert Register.cur_privilege Privilege.Machine |>.insert Register.mstatus 0x1800#64
    |>.insert Register.misa 0x8000000000001105#64 |>.insert Register.reservation_valid false
    |>.insert Register.reservation_addr 0#64 |>.insert Register.reservation_width 0
    |>.insert Register.PC 0#64 |>.insert Register.nextPC 0#64 |>.insert Register.mcause 0#64
    |>.insert Register.mseccfg 0#64 |>.insert Register.mstateen0 0#64 |>.insert Register.mstateen1 0#64
    |>.insert Register.mstateen2 0#64 |>.insert Register.mstateen3 0#64 |>.insert Register.vstart 0#64
    |>.insert Register.vl 0#64 |>.insert Register.vcsr 0#3 |>.insert Register.vtype 0x8000000000000000#64

theorem reset_sys_ok (s : SailState) (hm : s.regs.get? Register.mstatus = some 0x1800#64)
    (hmi : s.regs.get? Register.misa = some 0x8000000000000000#64)
    (hpc : s.regs.get? Register.pc_reset_address = some 0#64)
    (hp : s.regs.get? Register.pmpcfg_n = some (default : Vector (BitVec 8) 64))
    (hsec : s.regs.get? Register.mseccfg = some 0#64) (hvc : s.regs.get? Register.vcsr = some 0#3)
    (hvt : s.regs.get? Register.vtype = some 0#64) :
    (reset_sys ()).run s = .ok () { s with regs := resetSysRegs s.regs } := by
  simp [reset_sys, simp_sail, hm, hmi, hp, hsec, hvc, hvt, hpc, mstatus_callback, mcause_callback,
    Std.ExtDHashMap.get?_insert, insert_insert, reset_misa_ok, cancel_reservation, reset_pmp_ok,
    hartSupports, reset_stateen, resetSysRegs]
  rfl

theorem check_privs_ok : check_privs () = true := by
  simp [check_privs, hartSupports]

theorem check_vlen_elen_ok : check_vlen_elen () = true := by
  decide

theorem check_vext_config_ok : check_vext_config () = true := by
  simp [check_vext_config, hartSupports, Functions.not, vector_support_ge, vector_support_level,
    Functions.elen_exp, num_of_vector_support]

theorem check_pmp_ok : check_pmp () = true := by
  decide

theorem check_misc_extension_dependencies_ok : check_misc_extension_dependencies () = true := by
  simp [check_misc_extension_dependencies, hartSupports]

theorem check_extension_param_constraints_ok : check_extension_param_constraints () = true := by
  simp [check_extension_param_constraints, hartSupports, Functions.log2_xlen, plat_reservation_set_size_exp]

theorem check_stateen_config_ok : check_stateen_config () = true := by
  simp [check_stateen_config, hartSupports]

theorem check_mmu_config_ok (s : SailState) : (check_mmu_config ()).run s = .ok true s := by
  simp [check_mmu_config, hartSupports, simp_sail, Functions.not]

theorem check_mem_layout_ok (s : SailState) (pmas : List PMA_Region)
    (h : s.regs.get? Register.pma_regions = some pmas) (hne : pmas ≠ [])
    (hp : check_pma_regions pmas zeros zeros true false true false = true) :
    (check_mem_layout ()).run s = .ok true s := by
  simp [check_mem_layout, simp_sail, h, hne, hp]

theorem config_is_valid_ok (s : SailState) (pmas : List PMA_Region)
    (h : s.regs.get? Register.pma_regions = some pmas) (hne : pmas ≠ [])
    (hp : check_pma_regions pmas zeros zeros true false true false = true) :
    (config_is_valid ()).run s = .ok true s := by
  simp [config_is_valid, andM, toBool, check_privs_ok, check_vlen_elen_ok, check_vext_config_ok, check_pmp_ok,
    check_misc_extension_dependencies_ok, check_extension_param_constraints_ok, check_stateen_config_ok]
  simp [check_mmu_config_ok s, check_mem_layout_ok s pmas h hne hp]

def ioPma : PMA := { cacheable := false, coherent := true, executable := false, readable := true, writable := true, read_idempotent := true, write_idempotent := true, misaligned_fault := .AlignmentFault, atomic_support := .AMOArithmetic, reservability := .RsrvNone, supports_cbo_zero := false, supports_pte_read := false, supports_pte_write := false }

def ramPma : PMA := { cacheable := true, coherent := true, executable := true, readable := true, writable := true, read_idempotent := true, write_idempotent := true, misaligned_fault := .NoFault, atomic_support := .AMOArithmetic, reservability := .RsrvEventual, supports_cbo_zero := false, supports_pte_read := false, supports_pte_write := false }

def sailPmaRegions : List PMA_Region :=
  [{ base := 0x40000000#64, size := 0x40000000#64, attributes := ioPma, include_in_device_tree := false },
   { base := 0x80000000#64, size := 0xFFFFFFFF80000000#64, attributes := ramPma,
     include_in_device_tree := true }]

theorem sail_pma_regions_ok : check_pma_regions sailPmaRegions zeros zeros true false true false = true := by
  decide

def modelInitRegs (m : Std.ExtDHashMap Register RegisterType) : Std.ExtDHashMap Register RegisterType :=
  m |>.insert Register.fp_rounding_global fp_rounding_default |>.insert Register.misa 0x8000000000000000#64
    |>.insert Register.mstatus 0x1800#64
    |>.insert Register.hstateen0 0#64 |>.insert Register.hstateen1 0#64 |>.insert Register.hstateen2 0#64
    |>.insert Register.hstateen3 0#64 |>.insert Register.mstateen0 0#64 |>.insert Register.mstateen1 0#64
    |>.insert Register.mstateen2 0#64 |>.insert Register.mstateen3 0#64 |>.insert Register.sstateen0 0#32
    |>.insert Register.sstateen1 0#32 |>.insert Register.sstateen2 0#32 |>.insert Register.sstateen3 0#32
    |>.insert Register.senvcfg 0#64 |>.insert Register.mseccfg 0#64 |>.insert Register.menvcfg 0#64
    |>.insert Register.mvendorid 0#32 |>.insert Register.mimpid 0#64 |>.insert Register.marchid 0#64
    |>.insert Register.mhartid 0#64 |>.insert Register.mconfigptr 0#64
    |>.insert Register.reservation_valid false |>.insert Register.reservation_addr 0#64
    |>.insert Register.reservation_width 0 |>.insert Register.pc_reset_address 0#64
    |>.insert Register.htif_tohost_base none |>.insert Register.htif_tohost 0#64
    |>.insert Register.htif_done false |>.insert Register.htif_exit_code 0#64
    |>.insert Register.htif_cmd_write 0#1 |>.insert Register.htif_payload_writes 0#4
    |>.insert Register.pma_regions sailPmaRegions |>.insert Register.tlb (Sail.vectorInit none)
    |>.insert Register.hart_state (HartState.HART_ACTIVE ())

theorem model_init_ok (s : SailState) :
    (sail_model_init ()).run s = .ok () { s with regs := modelInitRegs s.regs } := by
  simp [sail_model_init, simp_sail, legalize_senvcfg, legalize_menvcfg, legalize_mseccfg, currentlyEnabled,
    hartSupports, architecture_bits_forwards, privLevel_to_bits, andM, orM, Functions.not, toBool, to_bits_checked, Sail.get_slice_int, Sail.BitVec.toNatInt, sail_assert,
    modelInitRegs, sys_enable_writable_fiom]
  rfl

def sailInitRegs (m : Std.ExtDHashMap Register RegisterType) : Std.ExtDHashMap Register RegisterType :=
  (resetSysRegs (modelInitRegs m)).insert Register.tlb (Sail.vectorInit none) |>.insert Register.elp 0#1

macro "model_init_get" : tactic => `(tactic| simp only [modelInitRegs, Std.ExtDHashMap.get?_insert_self,
  ne_eq, reduceCtorEq, not_false_eq_true, get?_insert_of_ne])

theorem sail_init_ok (s : SailState)
    (hp : s.regs.get? Register.pmpcfg_n = some (default : Vector (BitVec 8) 64))
    (hvc : s.regs.get? Register.vcsr = some 0#3) (hvt : s.regs.get? Register.vtype = some 0#64) :
    ((do sail_model_init (); init_model "") : SailM Unit).run s =
      .ok () { s with regs := sailInitRegs s.regs } := by
  have hpma : (modelInitRegs s.regs).get? Register.pma_regions = some sailPmaRegions := by
    model_init_get
  have hconfig := config_is_valid_ok { s with regs := modelInitRegs s.regs } sailPmaRegions hpma
    (by simp [sailPmaRegions]) sail_pma_regions_ok
  have hreset := reset_sys_ok { s with regs := modelInitRegs s.regs } (by model_init_get) (by model_init_get)
    (by model_init_get) (by model_init_get; exact hp) (by model_init_get) (by model_init_get; exact hvc)
    (by model_init_get; exact hvt)
  have hhart : (modelInitRegs s.regs).insert Register.hart_state (HartState.HART_ACTIVE ()) =
      modelInitRegs s.regs :=
    System.extDHashMap_insert_eq_self_of_get? _ _ _ (by model_init_get)
  simp [init_model, reset, simp_sail, model_init_ok, hconfig, hhart, hreset, reset_vmem, reset_TLB, reset_elp,
    landing_pad_bits_backwards, ext_reset, sailInitRegs]

def sailInitRegisters : List Register :=
  [Register.fp_rounding_global, Register.misa, Register.mstatus, Register.hstateen0, Register.hstateen1,
    Register.hstateen2, Register.hstateen3, Register.mstateen0, Register.mstateen1, Register.mstateen2,
    Register.mstateen3, Register.sstateen0, Register.sstateen1, Register.sstateen2, Register.sstateen3,
    Register.senvcfg, Register.mseccfg, Register.menvcfg, Register.mvendorid, Register.mimpid, Register.marchid,
    Register.mhartid, Register.mconfigptr, Register.reservation_valid, Register.reservation_addr,
    Register.reservation_width, Register.pc_reset_address, Register.htif_tohost_base, Register.htif_tohost,
    Register.htif_done, Register.htif_exit_code, Register.htif_cmd_write, Register.htif_payload_writes,
    Register.pma_regions, Register.tlb, Register.hart_state, Register.cur_privilege, Register.PC,
    Register.nextPC, Register.mcause, Register.vstart, Register.vl, Register.vcsr, Register.vtype,
    Register.elp]

theorem sailInitRegs_get_of_not_mem (m : Std.ExtDHashMap Register RegisterType) (r : Register)
    (h : r ∉ sailInitRegisters) : (sailInitRegs m).get? r = m.get? r := by
  have ne : ∀ k, k ∈ sailInitRegisters → k ≠ r := fun k hk heq => h (heq ▸ hk)
  simp only [sailInitRegs, resetSysRegs, modelInitRegs]
  simp (disch := exact ne _ (by simp [sailInitRegisters])) only [get?_insert_of_ne]

theorem sailInitRegs_contains (m : Std.ExtDHashMap Register RegisterType) (r : Register)
    (h : m.contains r = true) : (sailInitRegs m).contains r = true := by
  simp [sailInitRegs, resetSysRegs, modelInitRegs, Std.ExtDHashMap.contains_insert, h]

end SailInit
