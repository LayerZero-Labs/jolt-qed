/-
Copyright (c) 2026 Ari. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ari 
-/

import JoltBytecode.Assumptions
import JoltBytecode.JoltISA.MemoryAccess
import JoltBytecode.JoltISA.SystemCSR

open LeanRV64D

/-!
# Jolt proof bundles

A bundle is just a subset of assumptions from Assumptions.lean.
Each main equivalence theorem gets a bundle, which states everything 
we must assume to prove the theorem. 
A bundle should NEVER invent assumptions, it can only import them from 
Assumptions.lean.

Thus, the entire assumption surface lives in Assumption.lean.
We could have passed the entire list of assumptions to every theorem, 
but then it is not clear which theorems use which assumptions.
The bundles are a clean way to show that memory equivalence proofs 
require far more assumptions than ALU expansions.

TODO: (Ari) Eventually clean up the CSRRW assumptions. 
They are fine for now.
-/

set_option linter.unusedVariables false

open Sail Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail LeanRV64D LeanRV64D.Functions
open virtaddr MemoryAccessType mem_payload

set_option autoImplicit true

noncomputable section

-- ============================================================================
-- Source-register bundles
-- ============================================================================

/-- Assumptions for an instruction that reads one architectural source register. -/
abbrev UnarySourceReadAssumptions (rs1 : regidx) (js : SailJoltState) :=
  Assumptions.UnarySourceReadAssumptions rs1 js.sail

/-- Assumptions for an instruction that reads two architectural source registers. -/
abbrev BinarySourceReadAssumptions
    (rs2 rs1 : regidx) (js : SailJoltState) :=
  Assumptions.BinarySourceReadAssumptions rs2 rs1 js.sail

-- ============================================================================
-- CSR-link bundles
-- ============================================================================

/-- Persistent CSR virtual registers agree with Sail's architectural CSR state. -/
abbrev LinkedCSRs (js : SailJoltState) : Prop :=
  Assumptions.MstatusVRegMatchesSail js ∧
  Assumptions.MtvecVRegMatchesSail js ∧
  Assumptions.MscratchVRegMatchesSail js ∧
  Assumptions.MepcVRegMatchesSail js ∧
  Assumptions.McauseVRegMatchesSail js ∧
  Assumptions.MtvalVRegMatchesSail js ∧
  Assumptions.ReservationVRegsMatchSail js

/-- Fieldwise carrier for the public linked-CSR invariant. -/
private structure LinkedCSRRegisterAssumptions (js : SailJoltState) where
  mstatus_matches : Assumptions.MstatusVRegMatchesSail js
  mtvec_matches : Assumptions.MtvecVRegMatchesSail js
  mscratch_matches : Assumptions.MscratchVRegMatchesSail js
  mepc_matches : Assumptions.MepcVRegMatchesSail js
  mcause_matches : Assumptions.McauseVRegMatchesSail js
  mtval_matches : Assumptions.MtvalVRegMatchesSail js
  reservation_matches : Assumptions.ReservationVRegsMatchSail js

/-- No source-register reads, plus persistent CSR virtual-register agreement. -/
structure NoSourceReadWithLinkedCSRs
    (js : SailJoltState) : Type
    extends LinkedCSRRegisterAssumptions js

/-- One source-register read plus persistent CSR virtual-register agreement. -/
structure UnarySourceReadWithLinkedCSRs
    (rs1 : regidx) (js : SailJoltState)
    extends UnarySourceReadAssumptions rs1 js,
      LinkedCSRRegisterAssumptions js

/-- Two source-register reads plus persistent CSR virtual-register agreement. -/
structure BinarySourceReadWithLinkedCSRs
    (rs2 rs1 : regidx) (js : SailJoltState)
    extends BinarySourceReadAssumptions rs2 rs1 js,
      LinkedCSRRegisterAssumptions js

theorem LinkedCSRRegisterAssumptions.linkedCSRs
    {js : SailJoltState}
    (h : LinkedCSRRegisterAssumptions js) :
    LinkedCSRs js :=
  ⟨h.mstatus_matches, h.mtvec_matches, h.mscratch_matches, h.mepc_matches,
    h.mcause_matches, h.mtval_matches, h.reservation_matches⟩

theorem NoSourceReadWithLinkedCSRs.linkedCSRs
    {js : SailJoltState}
    (h : NoSourceReadWithLinkedCSRs js) :
    LinkedCSRs js :=
  h.toLinkedCSRRegisterAssumptions.linkedCSRs

theorem UnarySourceReadWithLinkedCSRs.linkedCSRs
    {rs1 : regidx} {js : SailJoltState}
    (h : UnarySourceReadWithLinkedCSRs rs1 js) :
    LinkedCSRs js :=
  h.toLinkedCSRRegisterAssumptions.linkedCSRs

theorem BinarySourceReadWithLinkedCSRs.linkedCSRs
    {rs2 rs1 : regidx} {js : SailJoltState}
    (h : BinarySourceReadWithLinkedCSRs rs2 rs1 js) :
    LinkedCSRs js :=
  h.toLinkedCSRRegisterAssumptions.linkedCSRs

-- ============================================================================
-- Native control-flow theorem bundles
-- ============================================================================

/-- AUIPC reads PC in Sail even when Rust replaces destination x0 with a no-op. -/
structure AuipcInstrEqSailAssumptions (js : SailJoltState)
    extends NoSourceReadWithLinkedCSRs js where
  pc_readable : Assumptions.SailRegReadable Register.PC js.sail

theorem AuipcInstrEqSailAssumptions.linkedCSRs
    {js : SailJoltState} (h : AuipcInstrEqSailAssumptions js) : LinkedCSRs js :=
  h.toNoSourceReadWithLinkedCSRs.linkedCSRs

/-- Public assumptions for native JAL equivalence.

`MepcReadAligned` is a predicate on any address: Sail's `align_pc` succeeds
without changing that address or the state. Applied to the JAL target, it
supplies both the alignment condition and the successful configuration read.
The target is computed from the PC value supplied by `pc_readable`.
-/
structure JalInstrEqSailAssumptions (imm : BitVec 21) (js : SailJoltState)
    extends NoSourceReadWithLinkedCSRs js where
  -- We assume all Sail registers are readable in the modeled machine state.
  -- Record the nextPC and PC instances explicitly for this proof.
  nextPC_readable : Assumptions.SailRegReadable Register.nextPC js.sail
  pc_readable : Assumptions.SailRegReadable Register.PC js.sail
  target_aligned : Assumptions.MepcReadAligned
    (pc_readable.exists_value.choose + sign_extend (m := 64) imm) js.sail

theorem JalInstrEqSailAssumptions.linkedCSRs
    {imm : BitVec 21} {js : SailJoltState}
    (h : JalInstrEqSailAssumptions imm js) :
    LinkedCSRs js :=
  h.toNoSourceReadWithLinkedCSRs.linkedCSRs

/-- Public assumptions for native JALR equivalence.

Generated Sail runs `update_elp_state rs1` before the ordinary JALR body.
Rust reads the old cpu.pc and writes the target without an alignment check.
The existing readability and alignment predicates ensure Sail can match this.
-/
structure JalrInstrEqSailAssumptions (imm : BitVec 12) (rs1 : regidx) (js : SailJoltState)
    extends UnarySourceReadWithLinkedCSRs rs1 js where
  nextPC_readable : Assumptions.SailRegReadable Register.nextPC js.sail
  -- Rust clears bit 0 but does not check Sail's remaining alignment requirement.
  target_aligned : Assumptions.MepcReadAligned
    (BitVec.update (rs1_val + sign_extend (m := 64) imm) 0 0#1) js.sail

theorem JalrInstrEqSailAssumptions.linkedCSRs
    {imm : BitVec 12} {rs1 : regidx} {js : SailJoltState}
    (h : JalrInstrEqSailAssumptions imm rs1 js) :
    LinkedCSRs js :=
  h.toUnarySourceReadWithLinkedCSRs.linkedCSRs

-- ============================================================================
-- Memory-window bundles
-- ============================================================================

/-- Primitive assumptions for a Jolt dword-backed memory read window. -/
structure DwordReadWindowAssumptions (base : BitVec 64) (s : SailState) : Prop where
  dword_present : Assumptions.DwordPresent base s
  load_pmp : Assumptions.LoadPmpOkWindow base 8 s
  not_readable_mmio : Assumptions.NotReadableMmioWindow base 8 s

/-- Primitive assumptions for a Jolt dword-backed memory write window. -/
structure DwordWriteWindowAssumptions (base : BitVec 64) (s : SailState) : Prop where
  store_pmp : Assumptions.StorePmpOkWindow base 8 s
  not_writable_mmio : Assumptions.NotWritableMmioWindow base 8 s

/-- Primitive assumptions for a Jolt dword-backed read-modify-write window. -/
structure DwordReadWriteWindowAssumptions (base : BitVec 64) (s : SailState) : Prop
    extends DwordReadWindowAssumptions base s,
      DwordWriteWindowAssumptions base s

/-- Primitive assumptions for a Jolt dword-backed AMO window. -/
structure DwordAtomicWindowAssumptions
    (op : amoop) (base : BitVec 64) (s : SailState) : Prop
    extends DwordReadWriteWindowAssumptions base s where
  atomic_pmp : Assumptions.AtomicPmpOkWindow op base 8 s

-- ============================================================================
-- Load/store theorem bundles
-- ============================================================================

/-- Public assumptions for load-family equivalence theorems.

Load expansions read the enclosing Jolt dword. Native Sail's narrower access is
derived from this same read window in the instruction proof. -/
structure LoadProgramEqSailAssumptions (imm : BitVec 12) (rs1 : regidx)
    (js : SailJoltState)
    extends UnarySourceReadWithLinkedCSRs rs1 js,
      DwordReadWindowAssumptions
        (compute_aligned_dword_base_address rs1_val imm) js.sail where
  cur_privilege : Assumptions.CurPrivilegeMachine js.sail
  mstatus_mprv : Assumptions.MstatusMprvZero js.sail
  jolt_ram : Assumptions.JoltLoadAddressOk (compute_aligned_dword_base_address rs1_val imm) js

theorem LoadProgramEqSailAssumptions.linkedCSRs
    {imm : BitVec 12} {rs1 : regidx} {js : SailJoltState}
    (h : LoadProgramEqSailAssumptions imm rs1 js) :
    LinkedCSRs js :=
  h.toUnarySourceReadWithLinkedCSRs.linkedCSRs

/-- Public assumptions for store-family equivalence theorems.

Stores reuse the load-family enclosing-dword read assumptions, then add the
second source register and write-side memory window. -/
structure StoreProgramEqSailAssumptions
    (imm : BitVec 12) (rs2 rs1 : regidx) (js : SailJoltState) (storeWidth : Nat := 8)
    extends LoadProgramEqSailAssumptions imm rs1 js,
      Assumptions.BinarySourceReadAssumptions rs2 rs1 js.sail,
      DwordWriteWindowAssumptions
        (compute_aligned_dword_base_address rs1_val imm) js.sail where
  jolt_store : Assumptions.JoltStoreOk (load_effective_address rs1_val imm) rs2_val storeWidth js

theorem StoreProgramEqSailAssumptions.linkedCSRs
    {imm : BitVec 12} {rs2 rs1 : regidx} {js : SailJoltState} {storeWidth : Nat}
    (h : StoreProgramEqSailAssumptions imm rs2 rs1 js storeWidth) :
    LinkedCSRs js :=
  h.toLoadProgramEqSailAssumptions.linkedCSRs

-- ============================================================================
-- Fence theorem bundles
-- ============================================================================

/-- Public assumptions for native FENCE equivalence.

Machine mode makes Sail's FIOM check reduce without reading environment CSRs;
the remaining Sail barrier is pure in the generated Lean backend. -/
structure FenceProgramEqSailAssumptions (js : SailJoltState)
    extends NoSourceReadWithLinkedCSRs js where
  cur_privilege : Assumptions.CurPrivilegeMachine js.sail

-- ============================================================================
-- Atomic theorem bundles
-- ============================================================================

/-- The enclosing dword used by `.W` AMO expansions. -/
abbrev amoWordBase (addr : BitVec 64) : BitVec 64 :=
  addr &&& (-8 : BitVec 64)

/-- Register assumptions shared by dword and word AMO equivalence theorems. -/
private structure AmoRegisterAssumptions
    (rs2 rs1 rd : regidx) (js : SailJoltState)
    extends BinarySourceReadWithLinkedCSRs rs2 rs1 js where
  rd_readable : Assumptions.XRegReadable rd js.sail

/-- Public assumptions for dword AMO equivalence theorems. -/
structure AmoDwordProgramEqSailAssumptions
    (op : amoop) (rs2 rs1 rd : regidx) (js : SailJoltState)
    extends AmoRegisterAssumptions rs2 rs1 rd js,
      DwordAtomicWindowAssumptions op rs1_val js.sail where
  cur_privilege : Assumptions.CurPrivilegeMachine js.sail
  mstatus_mprv : Assumptions.MstatusMprvZero js.sail
  jolt_ram_load : Assumptions.JoltLoadAddressOk rs1_val js
  jolt_store : Assumptions.JoltAmoDwordStoreOk op rs1_val rs2_val js

theorem AmoDwordProgramEqSailAssumptions.rdReadable
    {op : amoop} {rs2 rs1 rd : regidx} {js : SailJoltState}
    (h : AmoDwordProgramEqSailAssumptions op rs2 rs1 rd js) :
    Assumptions.XRegReadable rd js.sail :=
  h.toAmoRegisterAssumptions.rd_readable

/-- TODO: Docs -/
theorem AmoDwordProgramEqSailAssumptions.linkedCSRs
    {op : amoop} {rs2 rs1 rd : regidx} {js : SailJoltState}
    (h : AmoDwordProgramEqSailAssumptions op rs2 rs1 rd js) :
    LinkedCSRs js :=
  h.toAmoRegisterAssumptions.toBinarySourceReadWithLinkedCSRs.linkedCSRs

/-- Public assumptions for word AMO equivalence theorems. -/
structure AmoWordProgramEqSailAssumptions
    (op : amoop) (rs2 rs1 rd : regidx) (js : SailJoltState)
    extends AmoRegisterAssumptions rs2 rs1 rd js,
      DwordAtomicWindowAssumptions op (amoWordBase rs1_val) js.sail where
  cur_privilege : Assumptions.CurPrivilegeMachine js.sail
  mstatus_mprv : Assumptions.MstatusMprvZero js.sail
  jolt_ram_load : Assumptions.JoltLoadAddressOk (amoWordBase rs1_val) js
  jolt_store : Assumptions.JoltAmoWordStoreOk op rs1_val rs2_val js

theorem AmoWordProgramEqSailAssumptions.rdReadable
    {op : amoop} {rs2 rs1 rd : regidx} {js : SailJoltState}
    (h : AmoWordProgramEqSailAssumptions op rs2 rs1 rd js) :
    Assumptions.XRegReadable rd js.sail :=
  h.toAmoRegisterAssumptions.rd_readable

/-- TODO: Docs -/
theorem AmoWordProgramEqSailAssumptions.linkedCSRs
    {op : amoop} {rs2 rs1 rd : regidx} {js : SailJoltState}
    (h : AmoWordProgramEqSailAssumptions op rs2 rs1 rd js) :
    LinkedCSRs js :=
  h.toAmoRegisterAssumptions.toBinarySourceReadWithLinkedCSRs.linkedCSRs

-- ============================================================================
-- System theorem bundles
-- ============================================================================

namespace System

/-- Public assumptions for MRET equivalence while the proof shape is being
validated.

The bundle records the generated-Sail register lookups needed by MRET together
with the machine-mode precondition required by Sail's `execute_MRET` path. -/
structure MretProgramEqSailAssumptions (js : SailJoltState) : Type where
  nextPC_readable : Assumptions.SailRegReadable Register.nextPC js.sail
  cur_privilege_machine : Assumptions.CurPrivilegeMachine js.sail
  pc_readable : Assumptions.SailRegReadable Register.PC js.sail
  misa_readable : Assumptions.SailRegReadable Register.misa js.sail
  mepc_read_aligned :
    Assumptions.MepcReadAligned (js.vregs JoltISA.mepcVReg) js.sail
  mstatus_legal : Assumptions.MstatusVRegLegal js
  mepc_legal : Assumptions.MepcVRegLegal js

/-- Public assumptions for ECALL equivalence.

Jolt's ECALL rows read PC (AUIPC) and nextPC (JALR's link value).
Sail's `execute_ECALL` reads the privilege and PC; its trap entry reads `medeleg`
and the projected `mstatus` and `mtvec`. -/
structure EcallProgramEqSailAssumptions (js : SailJoltState) : Type where
  cur_privilege_machine : Assumptions.CurPrivilegeMachine js.sail
  pc_readable : Assumptions.SailRegReadable Register.PC js.sail
  nextPC_readable : Assumptions.SailRegReadable Register.nextPC js.sail
  medeleg_readable : Assumptions.SailRegReadable Register.medeleg js.sail
  mstatus_legal : Assumptions.MstatusVRegLegal js
  mtvec_legal : Assumptions.MtvecVRegLegal js

/-- Public assumptions for CSRRW equivalence over the supported System CSR
whitelist.

This bundle keeps only the real public inputs: the source register value, the
machine-mode execution envelope, and the decoded six-CSR whitelist carried by
`csr : JoltISA.SystemCSR`. Register non-aliasing, CSR permission checks,
callback neutrality, and projected `rd` writeback are derived in the CSRRW proof
file. -/
structure CsrrwSystemAssumptions
    (js : SailJoltState) (csr : JoltISA.SystemCSR) (rs1 rd : regidx)
    extends Assumptions.UnarySourceReadAssumptions rs1 js.sail where
  mepc_read_aligned :
    csr = JoltISA.SystemCSR.mepc →
      Assumptions.MepcReadAligned (js.vregs JoltISA.mepcVReg) js.sail
  cur_privilege_machine : Assumptions.CurPrivilegeMachine js.sail
  linked_csrs :
    Assumptions.MstatusVRegMatchesSail js ∧
    Assumptions.MtvecVRegMatchesSail js ∧
    Assumptions.MscratchVRegMatchesSail js ∧
    Assumptions.MepcVRegMatchesSail js ∧
    Assumptions.McauseVRegMatchesSail js ∧
    Assumptions.MtvalVRegMatchesSail js ∧
    Assumptions.ReservationVRegsMatchSail js
  mstatus_legal : Assumptions.MstatusVRegLegal js
  mtvec_legal : Assumptions.MtvecVRegLegal js
  mepc_legal : Assumptions.MepcVRegLegal js

/-- Public assumptions for CSRRS equivalence over the supported System CSR
whitelist.

This has the same envelope as `CsrrwSystemAssumptions`. -/
structure CsrrsSystemAssumptions
    (js : SailJoltState) (csr : JoltISA.SystemCSR) (rs1 rd : regidx)
    extends Assumptions.UnarySourceReadAssumptions rs1 js.sail where
  mepc_read_aligned :
    csr = JoltISA.SystemCSR.mepc →
      Assumptions.MepcReadAligned (js.vregs JoltISA.mepcVReg) js.sail
  cur_privilege_machine : Assumptions.CurPrivilegeMachine js.sail
  linked_csrs :
    Assumptions.MstatusVRegMatchesSail js ∧
    Assumptions.MtvecVRegMatchesSail js ∧
    Assumptions.MscratchVRegMatchesSail js ∧
    Assumptions.MepcVRegMatchesSail js ∧
    Assumptions.McauseVRegMatchesSail js ∧
    Assumptions.MtvalVRegMatchesSail js ∧
    Assumptions.ReservationVRegsMatchSail js
  mstatus_legal : Assumptions.MstatusVRegLegal js
  mtvec_legal : Assumptions.MtvecVRegLegal js
  mepc_legal : Assumptions.MepcVRegLegal js

/-- Public assumptions for CSRRC equivalence over the supported System CSR
whitelist.

This has the same envelope as `CsrrsSystemAssumptions`. -/
structure CsrrcSystemAssumptions
    (js : SailJoltState) (csr : JoltISA.SystemCSR) (rs1 rd : regidx)
    extends Assumptions.UnarySourceReadAssumptions rs1 js.sail where
  mepc_read_aligned :
    csr = JoltISA.SystemCSR.mepc →
      Assumptions.MepcReadAligned (js.vregs JoltISA.mepcVReg) js.sail
  cur_privilege_machine : Assumptions.CurPrivilegeMachine js.sail
  linked_csrs :
    Assumptions.MstatusVRegMatchesSail js ∧
    Assumptions.MtvecVRegMatchesSail js ∧
    Assumptions.MscratchVRegMatchesSail js ∧
    Assumptions.MepcVRegMatchesSail js ∧
    Assumptions.McauseVRegMatchesSail js ∧
    Assumptions.MtvalVRegMatchesSail js ∧
    Assumptions.ReservationVRegsMatchSail js
  mstatus_legal : Assumptions.MstatusVRegLegal js
  mtvec_legal : Assumptions.MtvecVRegLegal js
  mepc_legal : Assumptions.MepcVRegLegal js

/-- Public assumptions for CSRRWI, CSRRSI and CSRRCI equivalence over the
supported System CSR whitelist.
These instructions read no architectural register, so they need no source read
and no CSR link: the Sail side runs on the projected state. -/
structure CsrImmSystemAssumptions (js : SailJoltState) (csr : JoltISA.SystemCSR) : Type where
  mepc_read_aligned :
    csr = JoltISA.SystemCSR.mepc →
      Assumptions.MepcReadAligned (js.vregs JoltISA.mepcVReg) js.sail
  cur_privilege_machine : Assumptions.CurPrivilegeMachine js.sail
  mstatus_legal : Assumptions.MstatusVRegLegal js
  mtvec_legal : Assumptions.MtvecVRegLegal js
  mepc_legal : Assumptions.MepcVRegLegal js

end System

-- ============================================================================
-- LR/SC theorem bundles
-- ============================================================================

/-- The doubleword containing an LR/SC address: the address itself for `.D`,
and the address rounded down to a multiple of 8 for `.W`.
For example, LR.W at 12 uses the doubleword at 8. -/
abbrev reservationBase (double : Bool) (addr : BitVec 64) : BitVec 64 :=
  if double then addr else amoWordBase addr

/-- Public assumptions for LR.W (`double = false`) and LR.D (`double = true`). -/
structure ReservationReadEqAssumptions (double : Bool) (rs1 : regidx) (js : SailJoltState) : Type
    extends UnarySourceReadWithLinkedCSRs rs1 js where
  cur_privilege : Assumptions.CurPrivilegeMachine js.sail
  mstatus_mprv : Assumptions.MstatusMprvZero js.sail
  aligned : Assumptions.LrScAligned double rs1_val
  dword_present : Assumptions.DwordPresent (reservationBase double rs1_val) js.sail
  not_readable_mmio : Assumptions.NotReadableMmioWindow (reservationBase double rs1_val) 8 js.sail
  jolt_ram : Assumptions.JoltRamLoadOk (reservationBase double rs1_val) js
  reserved_access : Assumptions.LoadReservedPmpOk rs1_val (if double then 8 else 4) js.sail

theorem ReservationReadEqAssumptions.linkedCSRs {double : Bool} {rs1 : regidx}
    {js : SailJoltState} (h : ReservationReadEqAssumptions double rs1 js) : LinkedCSRs js :=
  h.toUnarySourceReadWithLinkedCSRs.linkedCSRs

/-- Public assumptions for SC.W (`double = false`) and SC.D (`double = true`).
Jolt's SC rows load the old doubleword before storing, so the bundle covers both. -/
structure ReservationStoreEqAssumptions (double : Bool) (rs2 rs1 : regidx) (js : SailJoltState) : Type
    extends BinarySourceReadWithLinkedCSRs rs2 rs1 js where
  cur_privilege : Assumptions.CurPrivilegeMachine js.sail
  mstatus_mprv : Assumptions.MstatusMprvZero js.sail
  aligned : Assumptions.LrScAligned double rs1_val
  dword_present : Assumptions.DwordPresent (reservationBase double rs1_val) js.sail
  not_readable_mmio : Assumptions.NotReadableMmioWindow (reservationBase double rs1_val) 8 js.sail
  not_writable_mmio : Assumptions.NotWritableMmioWindow (reservationBase double rs1_val) 8 js.sail
  jolt_ram : Assumptions.JoltRamLoadOk (reservationBase double rs1_val) js
  conditional_access : Assumptions.StoreConditionalPmpOk rs1_val (if double then 8 else 4) js.sail
  jolt_store : if double then Assumptions.JoltScDwordStoreOk rs1_val rs2_val js
    else Assumptions.JoltScWordStoreOk rs1_val rs2_val js
  reservation_legal : Assumptions.ReservationVRegsLegal js

theorem ReservationStoreEqAssumptions.linkedCSRs {double : Bool} {rs2 rs1 : regidx}
    {js : SailJoltState} (h : ReservationStoreEqAssumptions double rs2 rs1 js) : LinkedCSRs js :=
  h.toBinarySourceReadWithLinkedCSRs.linkedCSRs

end
