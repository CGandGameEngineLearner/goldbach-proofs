import Conjectures.Bsd.ClosureExportRadcomProviders2
import Conjectures.Bsd.ClosureC07KernelTheory.SlotTape

/-!
Unconditional proof of `Conjectures.Bsd.RadcomProviders2.PhaseRF.KernelTheory`
(`L-bsd-closure-c07-kernel-theory`).

Ported from `openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2` (Apache-2.0):
- `OAI/NumberTheory/BSD/RADCOM/C07/E/Cost.lean`
- `OAI/NumberTheory/BSD/RADCOM/C07/E/KernelProof.lean`
-/

noncomputable section

namespace Conjectures.Bsd.ClosureC07KernelAux

open Filter Topology Set
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Table
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04
open Conjectures.Bsd.SeedC07
open Conjectures.Bsd.SeedC08
open Conjectures.Bsd.RadcomProviders1
open Conjectures.Bsd.RadcomProviders2.PhaseRF

section CostAndKernel

variable {W : Coh} [W.Here] {S : GoodSet} {G : QGroup} {F : SeedC07.PhaseRF W S G}

/-! ### Regularity laws (`C07/E/Cost.lean`) -/

private theorem basis_regular_zero (h : PhaseBasis F) : F.Regular 0 := by
  refine ⟨fun B w => ?_⟩
  rw [valid_slotKer_zero h.toValid]
  exact bundle_reg_full (h.rf.bundle_S B w)

private theorem basis_regular_sup (h : PhaseBasis F) {P Q : Profile G}
    (hp : F.Regular P) (hq : F.Regular Q) : F.Regular (P ⊔ Q) := by
  refine ⟨fun B w => ?_⟩
  rw [(valid_slotSplit h.toValid B w).sup]
  exact reg_inf (hp.reg B w) (hq.reg B w)

private theorem basis_regular_inf (h : PhaseBasis F) {P Q : Profile G}
    (hp : F.Regular P) (hq : F.Regular Q) : F.Regular (P ⊓ Q) := by
  refine ⟨fun B w => ?_⟩
  rw [(valid_slotSplit h.toValid B w).inf]
  exact reg_sup (hp.reg B w) (hq.reg B w)

private theorem basis_reg_slot (h : PhaseBasis F) {B : Box} {w : ℝ} {P : Profile G}
    (hr : W.Reg (F.fam.S B w) (F.slotKer B w P)) (u : ℝ) :
    W.Reg (F.fam.S B u) (F.slotKer B u P) := by
  obtain ⟨q, hq⟩ := S.exists_mem
  rcases le_total w u with hw | hw
  · rw [← basis_map_slotKer_rad h B hq hw]
    exact reg_map hr (h.rf.bundle_S B u) ((h.rf.valid.slot B).rad q w u)
  · rw [← basis_comap_slotKer_rad h B hq hw]
    exact reg_comap hr (h.rf.bundle_S B u) ((h.rf.valid.slot B).rad q u w)

private theorem basis_regular_of_slot (h : PhaseBasis F) {B : Box} {P : Profile G}
    (hp : P ≤ B.profile) {w : ℝ} (hr : W.Reg (F.fam.S B w) (F.slotKer B w P)) :
    F.Regular P := by
  refine ⟨fun A u => ?_⟩
  rw [← valid_slotKer_clip]
  have e : P ⊓ A.profile = P ⊓ (B.profile ⊓ A.profile) := by
    rw [← inf_assoc, inf_of_le_left hp]
  rw [e]
  rcases box_exists_or_disjoint_profile (G := G) B A with hd | ⟨C, hb, ha, he⟩
  · rw [hd.eq_bot, inf_bot_eq, show (⊥ : Profile G) = 0 from rfl, valid_slotKer_zero h.toValid]
    exact bundle_reg_full (h.rf.bundle_S A u)
  · rw [he, ← basis_slotKer_res h ha, ← basis_map_slotKer_res h hb]
    exact reg_comap (reg_map (basis_reg_slot h hr u) (h.rf.bundle_S C u)
      (h.rf.valid.res B C u)) (h.rf.bundle_S A u) (h.rf.valid.res A C u)

private theorem basis_regular_box (h : PhaseBasis F) (B : Box) : F.Regular B.profile := by
  refine basis_regular_of_slot h (w := 0) le_rfl ?_
  rw [valid_slotKer_box h.toValid]
  exact bundle_reg_bot (h.rf.bundle_S B 0)

private theorem basis_reg_ker (h : PhaseBasis F) {P : Profile G}
    (hp : F.Regular P) (w : ℝ) : W.Reg (F.fam.T w) (F.ker w P) := by
  refine profile_of_clip P zero_lt_one (C := fun Q => W.Reg (F.fam.T w) (F.ker w Q)) ?_ ?_ ?_
  · rw [valid_ker_zero h.toValid]
    exact bundle_reg_full (h.rf.bundle_T w)
  · intro _ _ hs ht
    rw [valid_ker_sup h.toValid]; exact reg_inf hs ht
  · intro B _
    rw [basis_ker_clip h]
    exact reg_comap (hp.reg B w) (h.rf.bundle_T w) (h.rf.valid.eval B w)

omit [W.Here] in
private theorem phase_interp (hi : F.Interpolates) {w : ℝ} {P : Profile G} (hw : P.mass ≤ w) :
    len (F.ker w P) = F.fam.ρ * (w - P.mass) := by
  rw [hi, max_eq_left (sub_nonneg.mpr hw)]

private theorem basis_ker_inf (h : PhaseBasis F) (hi : F.Interpolates)
    {w : ℝ} {P Q : Profile G} (hw : P.mass + Q.mass ≤ w) :
    F.ker w (P ⊓ Q) = F.ker w P ⊔ F.ker w Q := by
  refine (eq_of_len_eq (sup_le (valid_ker_anti h.toValid w inf_le_left)
    (valid_ker_anti h.toValid w inf_le_right)) ?_).symm
  have m := profile_mass_sup_add_mass_inf P Q
  have hu : (P ⊔ Q).mass ≤ w := by linarith only [m, hw, (P ⊓ Q).mass_nonneg]
  have hval := len_val (F.ker w P) (F.ker w Q)
  rw [← valid_ker_sup h.toValid, phase_interp hi hu,
    phase_interp hi ((Profile.mass_mono le_sup_left).trans hu),
    phase_interp hi ((Profile.mass_mono le_sup_right).trans hu)] at hval
  rw [phase_interp hi ((Profile.mass_mono inf_le_sup).trans hu)]
  linear_combination hval + F.fam.ρ * m

private theorem basis_regular_of_ker (h : PhaseBasis F) (hi : F.Interpolates)
    {P : Profile G} {w : ℝ} (hw : P.mass < w) (hr : W.Reg (F.fam.T w) (F.ker w P)) :
    F.Regular P := by
  refine profile_of_clip P (sub_pos.mpr hw) (basis_regular_zero h)
    (basis_regular_sup h) fun B hb => ?_
  have hw' : P.mass + (B.profile (G := G)).mass ≤ w := by
    rw [box_mass_profile]; linarith
  have hm : B.mass ≤ w := by linarith [P.mass_nonneg]
  refine basis_regular_of_slot h (w := w) inf_le_right ?_
  rw [valid_slotKer_clip,
    ← (h.eval_epi hm).map_comap (U := F.slotKer B w P)
      (by rw [W.η.tgt_arr, (h.rf.valid.eval B w).tgt]; exact valid_slotKer_le h.toValid B w P),
    ← basis_ker_clip h, basis_ker_inf h hi hw']
  exact reg_map (reg_sup hr (basis_reg_ker h (basis_regular_box h B) w))
    (h.rf.bundle_S B w) (h.rf.valid.eval B w)

theorem basis_regLaw (h : PhaseBasis F) : RegLaw F where
  regular_zero := basis_regular_zero h
  regular_box := basis_regular_box h
  regular_sup := basis_regular_sup h
  regular_inf := basis_regular_inf h
  regular_of_slot hp := basis_regular_of_slot h hp
  reg_ker := basis_reg_ker h
  regular_of_ker hi := basis_regular_of_ker h hi

/-! ### Cost laws (`C07/E/Cost.lean`) -/

private theorem basis_cutCost_lsc (h : PhaseBasis F) {A : W.C.Ob} (ha : W.Bundle A) :
    LowerSemicontinuous (F.cutCost A) := by
  apply lowerSemicontinuous_iff_isClosed_preimage.mpr
  intro c
  induction c with
  | top => simp
  | bot =>
    have e : F.cutCost A ⁻¹' Iic ⊥ = ∅ := eq_empty_iff_forall_notMem.mpr
      fun X hx => F.cutCost_ne_bot A X (bot_unique hx)
    exact e ▸ isClosed_empty
  | coe c =>
    convert (Coh.Metric.closed ha).preimage
      (continuous_id.prodMk (continuous_const (y := W.d A - c * F.fam.ρ))) using 1
    ext X
    simp only [mem_preimage, mem_Iic, mem_ofPred_eq, id_eq, SeedC07.PhaseRF.cutCost]
    split
    · rename_i hx
      rw [and_iff_right hx, EReal.coe_le_coe_iff, div_le_iff₀ h.ρ_pos, sub_le_comm]
    · simp [*]

private theorem basis_of_submod (h : PhaseBasis F) {A D : W.C.Ob} {X Y X' Y' : W.G.Cut}
    (hxy : W.Reg A X → W.Reg D Y →
      W.Reg A X' ∧ W.Reg D Y' ∧ W.deg A X + W.deg D Y ≤ W.deg A X' + W.deg D Y') :
    F.cutCost A X' + F.cutCost D Y' ≤ F.cutCost A X + F.cutCost D Y := by
  by_cases hx : F.cutCost A X = ⊤
  · rw [hx, EReal.top_add_of_ne_bot (F.cutCost_ne_bot _ _)]; exact le_top
  by_cases hy : F.cutCost D Y = ⊤
  · rw [hy, EReal.add_top_of_ne_bot (F.cutCost_ne_bot _ _)]; exact le_top
  replace hx := F.cutCost_ne_top.mp hx
  replace hy := F.cutCost_ne_top.mp hy
  obtain ⟨hx', hy', le⟩ := hxy hx hy
  rw [F.cutCost_of_reg hx, F.cutCost_of_reg hy, F.cutCost_of_reg hx', F.cutCost_of_reg hy',
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, ← add_div, ← add_div,
    div_le_div_iff_of_pos_right h.ρ_pos]
  linarith only [le]

private theorem basis_submod (h : PhaseBasis F) (A : W.C.Ob) (X Y : W.G.Cut) :
    F.cutCost A (X ⊓ Y) + F.cutCost A (X ⊔ Y) ≤ F.cutCost A X + F.cutCost A Y :=
  basis_of_submod h fun hx hy => ⟨reg_inf hx hy, reg_sup hx hy, supermod_coh hx hy⟩

private theorem basis_charge_submod (h : PhaseBasis F) (B : Box) (w : ℝ) (P Q : Profile G) :
    F.charge B w (P ⊔ Q) + F.charge B w (P ⊓ Q) ≤ F.charge B w P + F.charge B w Q := by
  unfold SeedC07.PhaseRF.charge
  rw [(valid_slotSplit h.toValid B w).sup, (valid_slotSplit h.toValid B w).inf]
  exact basis_submod h ..

private theorem basis_eval_submod (h : PhaseBasis F) (P : Profile G) {B : Box} {Q : Profile G}
    (hq : Q ≤ B.profile) (w : ℝ) :
    F.h w (P ⊔ Q) +
      F.cutCost (F.fam.S B w)
        (F.slotKer B w Q ⊔ (W.η.arr (F.fam.eval B w)).map (F.ker w P))
    ≤ F.h w P + F.charge B w Q := by
  unfold SeedC07.PhaseRF.h SeedC07.PhaseRF.charge
  rw [valid_ker_sup h.toValid, basis_ker_of_le h hq]
  exact basis_of_submod h fun hx hy =>
    ⟨reg_inf hx (reg_comap hy (h.rf.bundle_T w) (h.rf.valid.eval B w)),
      reg_sup hy (reg_map hx (h.rf.bundle_S B w) (h.rf.valid.eval B w)),
      map_supermod_coh (h.rf.valid.eval B w) hx hy⟩

private theorem cost_full {A : W.C.Ob} (ha : W.Bundle A) :
    F.cutCost A (W.η.ob A).full = 0 := by
  rw [F.cutCost_of_reg (bundle_reg_full ha), deg_full, sub_self, zero_div, EReal.coe_zero]

private theorem basis_charge_zero (h : PhaseBasis F) (B : Box) (w : ℝ) :
    F.charge B w 0 = 0 := by
  rw [SeedC07.PhaseRF.charge, valid_slotKer_zero h.toValid, cost_full (h.rf.bundle_S B w)]

private theorem basis_charge_box (h : PhaseBasis F) (B : Box) (w : ℝ) :
    F.charge B w B.profile = ↑(W.d (F.fam.S B w) / F.fam.ρ : ℝ) := by
  rw [SeedC07.PhaseRF.charge, valid_slotKer_box h.toValid,
    F.cutCost_of_reg (bundle_reg_bot (h.rf.bundle_S B w)),
    bundle_deg_bot (h.rf.bundle_S B w), sub_zero]

private theorem basis_h_zero (h : PhaseBasis F) (w : ℝ) : F.h w 0 = 0 := by
  rw [SeedC07.PhaseRF.h, valid_ker_zero h.toValid, cost_full (h.rf.bundle_T w)]

private theorem basis_tape_d (h : PhaseBasis F) (w : ℝ) : W.d (F.fam.T w) = 0 :=
  (h.rf.tape.neutral w).eq

private theorem basis_h_eq (h : PhaseBasis F) {w : ℝ} {P : Profile G}
    (hr : W.Reg (F.fam.T w) (F.ker w P)) :
    F.h w P = ↑(-W.deg (F.fam.T w) (F.ker w P) / F.fam.ρ : ℝ) := by
  rw [SeedC07.PhaseRF.h, F.cutCost_of_reg hr, basis_tape_d h, zero_sub]

private theorem basis_tape_nonneg (h : PhaseBasis F) (w : ℝ) (X : W.G.Cut) :
    0 ≤ F.cutCost (F.fam.T w) X := by
  unfold SeedC07.PhaseRF.cutCost
  split
  · rename_i hx
    rw [basis_tape_d h, zero_sub, EReal.coe_nonneg]
    exact div_nonneg (neg_nonneg.mpr ((h.rf.tape.neutral w).le hx)) h.ρ_pos.le
  · exact le_top

private theorem basis_h_sup (h : PhaseBasis F) (w : ℝ) (P Q : Profile G) :
    F.h w (P ⊔ Q) ≤ F.h w P + F.h w Q := by
  unfold SeedC07.PhaseRF.h
  rw [valid_ker_sup h.toValid]
  exact le_trans (le_add_of_nonneg_right (basis_tape_nonneg h ..)) (basis_submod h ..)

private theorem basis_span (h : PhaseBasis F) (hi : F.Interpolates) (hh : F.Haar)
    {B : Box} {P Q : Profile G} (hq : Q ≤ B.profile) (hd : P ⊓ Q = 0)
    {w : ℝ} (hw : P.mass + Q.mass ≤ w) :
    F.slotKer B w Q ⊔ (W.η.arr (F.fam.eval B w)).map (F.ker w P) =
      (W.η.ob (F.fam.S B w)).full := by
  have m := profile_mass_sup_add_mass_inf P Q
  rw [hd, profile_mass_zero, add_zero] at m
  rw [sup_comm]
  refine eq_of_len_eq (sup_le
    ((W.η.arr _).map_le_full _ |>.trans_eq (by rw [W.η.tgt_arr, (h.rf.valid.eval B w).tgt]))
    (valid_slotKer_le h.toValid B w Q)) ?_
  refine sub_left_inj (a := len (F.slotKer B w Q)) |>.mp ?_
  have hker_le : F.ker w P ≤ (W.η.arr (F.fam.eval B w)).src.full := by
    rw [W.η.src_arr, (h.rf.valid.eval B w).src]; exact valid_ker_le h.toValid w P
  rw [← gap_eq_sup, gap_map_eq _ hker_le, gap_eq, ← basis_ker_of_le h hq,
    ← valid_ker_sup h.toValid,
    phase_interp hi (m.le.trans hw),
    phase_interp hi ((le_add_of_nonneg_right Q.mass_nonneg).trans hw),
    Ob.len_full, show (W.η.ob (F.fam.S B w)).rk = F.fam.ρ * B.mass by rw [rk_eta, h.rf.rank_S],
    basis_len_slotKer h,
    inf_eq_left.mpr hq, hh, intensity_m_haar, m]
  ring

private theorem basis_h_sup_le_charge (h : PhaseBasis F) (hi : F.Interpolates) (hh : F.Haar)
    {B : Box} {P Q : Profile G} (hq : Q ≤ B.profile) (hd : P ⊓ Q = 0)
    {w : ℝ} (hw : P.mass + Q.mass ≤ w) :
    F.h w (P ⊔ Q) ≤ F.h w P + F.charge B w Q := by
  have hsub := basis_eval_submod h P hq w
  rwa [basis_span h hi hh hq hd hw, cost_full (h.rf.bundle_S B w), add_zero] at hsub

private theorem basis_map_eval (h : PhaseBasis F) {B : Box} {P : Profile G}
    (hp : P ≤ B.profile) {w : ℝ} (hw : B.mass ≤ w) :
    (W.η.arr (F.fam.eval B w)).map (F.ker w P) = F.slotKer B w P := by
  rw [basis_ker_of_le h hp,
    (h.eval_epi hw).map_comap
      (by rw [W.η.tgt_arr, (h.rf.valid.eval B w).tgt]; exact valid_slotKer_le h.toValid B w P)]

private theorem basis_h_le_charge (h : PhaseBasis F) {B : Box} {P : Profile G}
    (hp : P ≤ B.profile) {w : ℝ} (hw : B.mass ≤ w) :
    F.h w P ≤ F.charge B w P := by
  have hsub := basis_eval_submod h 0 hp w
  have h0 : (W.η.arr (F.fam.eval B w)).map (F.ker w 0) = F.slotKer B w 0 :=
    basis_map_eval h (show (0 : Profile G) ≤ B.profile from bot_le) hw
  rw [show (0 : Profile G) ⊔ P = P from sup_eq_right.mpr bot_le,
    h0, valid_slotKer_zero h.toValid,
    sup_eq_right.mpr (valid_slotKer_le h.toValid B w P),
    cost_full (h.rf.bundle_S B w), basis_h_zero h, add_zero, zero_add] at hsub
  exact hsub

private theorem basis_charge_le (h : PhaseBasis F) {B : Box} {P : Profile G}
    (hp : P ≤ B.profile) {w : ℝ} (hw : B.mass ≤ w) :
    F.charge B w P ≤ F.h w P + ↑(F.fam.defect B w / F.fam.ρ : ℝ) := by
  have hsub := basis_eval_submod h P (B := B) le_rfl w
  rw [sup_eq_right.mpr hp, valid_slotKer_box h.toValid, basis_map_eval h hp hw, bot_sup_eq,
    basis_charge_box h, basis_h_eq h (basis_reg_ker h (basis_regular_box h B) w),
    basis_ker_box h] at hsub
  rw [Table.defect, ← sub_neg_eq_add, sub_div, EReal.coe_sub, ← add_sub_assoc,
    EReal.le_sub_iff_add_le (by simp) (by simp), add_comm]
  exact hsub

theorem basis_costLaw (h : PhaseBasis F) : CostLaw F where
  charge_zero := basis_charge_zero h
  charge_box := basis_charge_box h
  charge_submod := basis_charge_submod h
  h_zero := basis_h_zero h
  h_nonneg _ _ := basis_tape_nonneg h ..
  h_eq := basis_h_eq h
  h_sup := basis_h_sup h
  h_le_charge hp := basis_h_le_charge h hp
  charge_le hp := basis_charge_le h hp
  h_sup_le_charge hi hh _ _ _ hq hd := basis_h_sup_le_charge h hi hh hq hd
  cutCost_lsc := basis_cutCost_lsc h

/-! ### Local specialized kernel laws (`C07/E/KernelProof.lean`) -/

private theorem basis_locSplit (h : PhaseBasis F) {p : Nat.Primes} (hp : p ∈ S)
    {d : ℝ} (hd : 0 ≤ d) (B : Box) (w : ℝ) :
    SplitLaw ((W.place (some p)).red d (F.fam.S B w))
      (F.loc p d B w) (locSlotKer F p d B w) where
  masks := (localTheory.law h.toValid hp hd).masks B w
  le P := (W.extended (some p)).spec_le hd ⟨h.rf.bundle_S B w, valid_slotKer_le h.toValid B w P⟩
  zero := by
    rw [locSlotKer, valid_slotKer_zero h.toValid,
      spec_full (W.extended (some p)) hd (h.rf.bundle_S B w)]
  map he hle :=
    spec_map_spec (specializable_spec (h.specializable hp hd B w he)) (W.extended (some p))
      (valid_slotKer_le h.toValid B w _) (valid_slotKer_le h.toValid B w _)
      ((valid_slotSplit h.toValid B w).map he hle)

private theorem basis_loc (h : PhaseBasis F) {p : Nat.Primes} (hp : p ∈ S)
    {d : ℝ} (hd : 0 ≤ d) : LocalLaw F p d where
  le B w := (basis_locSplit h hp hd B w).le
  zero B w := (basis_locSplit h hp hd B w).zero
  box B w := by
    rw [locSlotKer, valid_slotKer_box h.toValid,
      spec_bot (W.extended (some p)) hd (h.rf.bundle_S B w)]
  piece B w := (basis_locSplit h hp hd B w).piece
  sup B w := (basis_locSplit h hp hd B w).sup
  inf B w := (basis_locSplit h hp hd B w).inf
  anti B w := (basis_locSplit h hp hd B w).anti
  res {B A} ha w P := by
    let v := W.place (some p)
    have e : v.Extended := W.extended (some p)
    have hf := h.rf.valid.res B A w
    have hb := h.rf.bundle_S B w
    have haB := h.rf.bundle_S A w
    have s := specializes_arr e hd hb haB hf
    have hU := valid_slotKer_le h.toValid A w P
    have he_eta := h.epi_res ha w
    have he_red := h.local_epi_res hp hd ha w
    rw [locSlotKer, locSlotKer, ← basis_slotKer_res h ha]
    have hle_c : v.spec d (F.fam.S B w) ((W.η.arr (F.fam.res B A w)).comap (F.slotKer A w P)) ≤
        (v.redArr d (F.fam.res B A w)).comap (v.spec d (F.fam.S A w) (F.slotKer A w P)) := by
      have hsrc : v.spec d (F.fam.S B w) ((W.η.arr (F.fam.res B A w)).comap (F.slotKer A w P)) ≤
          (v.redArr d (F.fam.res B A w)).src.full := by
        rw [src_redArr, hf.src]
        exact e.spec_le hd ⟨hb, ((W.η.arr _).comap_le_full _).trans_eq (by rw [W.η.src_arr, hf.src])⟩
      rw [← Arr.map_le_iff_le_comap hsrc]
      exact spec_map_spec s e
        (((W.η.arr _).comap_le_full _).trans_eq (by rw [W.η.src_arr, hf.src])) hU
        (by rw [Arr.map_comap]; exact inf_le_right)
    have hc_lhs : W.charge (v.spec d (F.fam.S B w) ((W.η.arr (F.fam.res B A w)).comap (F.slotKer A w P))) =
        v.weight * d * len ((W.η.arr (F.fam.res B A w)).comap (F.slotKer A w P)) :=
      e.charge_spec hd ⟨hb, ((W.η.arr _).comap_le_full _).trans_eq (by rw [W.η.src_arr, hf.src])⟩
    have hc_len : len ((W.η.arr (F.fam.res B A w)).comap (F.slotKer A w P)) =
        W.r (F.fam.S B w) - W.r (F.fam.S A w) + len (F.slotKer A w P) := by
      have := len_comap_epi
        ⟨by rw [W.η.src_arr, hf.src], by rw [W.η.tgt_arr, hf.tgt]⟩ he_eta hU
      exact this
    have hV_le : v.spec d (F.fam.S A w) (F.slotKer A w P) ≤ (v.redArr d (F.fam.res B A w)).tgt.full := by
      rw [tgt_redArr, hf.tgt]; exact e.spec_le hd ⟨haB, hU⟩
    have hsum_ker : W.charge ((v.redArr d (F.fam.res B A w)).comap (v.spec d (F.fam.S A w) (F.slotKer A w P))) =
        W.charge (v.redArr d (F.fam.res B A w)).ker + W.charge (v.spec d (F.fam.S A w) (F.slotKer A w P)) := by
      have hsub : (v.redArr d (F.fam.res B A w)).ker ≤
          (v.redArr d (F.fam.res B A w)).comap (v.spec d (F.fam.S A w) (F.slotKer A w P)) := by
        rw [← Arr.comap_bot]; exact (v.redArr d _).comap_mono bot_le
      have hgap := charge_map_eq_gap (f := v.redArr d (F.fam.res B A w))
        (U := (v.redArr d (F.fam.res B A w)).comap (v.spec d (F.fam.S A w) (F.slotKer A w P)))
        W.charge ((v.redArr d (F.fam.res B A w)).comap_le_full _)
      rw [he_red.map_comap hV_le, Charge.gap, inf_eq_right.mpr hsub] at hgap
      linarith
    have hker_eq : W.charge (v.redArr d (F.fam.res B A w)).ker =
        v.weight * d * (W.r (F.fam.S B w) - W.r (F.fam.S A w)) := by
      have hsum := charge_arr_add_ker W.charge (v.redArr d (F.fam.res B A w))
      rw [src_redArr, hf.src, charge_arr_epi W.charge he_red, tgt_redArr, hf.tgt] at hsum
      change W.d (v.red d (F.fam.S A w)) + W.charge (v.redArr d _).ker = W.d (v.red d (F.fam.S B w)) at hsum
      rw [d_red v hd hb, d_red v hd haB] at hsum
      linarith
    have hc_rhs : W.charge ((v.redArr d (F.fam.res B A w)).comap (v.spec d (F.fam.S A w) (F.slotKer A w P))) =
        W.charge (v.spec d (F.fam.S B w) ((W.η.arr (F.fam.res B A w)).comap (F.slotKer A w P))) := by
      rw [hsum_ker, hker_eq, e.charge_spec hd ⟨haB, hU⟩, hc_lhs, hc_len]
      ring
    exact (by_contra fun hne =>
      (charge_strict_mono_lt (tor_strict (tor_red v hd (F.fam.S B w)))
        (((v.redArr d _).comap_le_full _).trans_eq (by rw [src_redArr, hf.src]))
        (lt_of_le_of_ne hle_c hne)).ne hc_rhs.symm).symm
  eval B w P :=
    spec_map_spec (specializes_arr (W.extended (some p)) hd (h.rf.bundle_T w) (h.rf.bundle_S B w)
      (h.rf.valid.eval B w)) (W.extended (some p))
      (valid_ker_le h.toValid w P) (valid_slotKer_le h.toValid B w P)
      (valid_map_ker_le h.toValid w P B)

theorem valid_basis (h : F.Valid) : PhaseBasis F where
  toValid := h
  toMyMaxEval := weakRF_maxEval h.rf
  iso_rad B _ hq _ _ hu := periodRF_generic_isoRad h.rf.toPeriodRF hq B hu
  epi_res ha w := periodRF_epi_eta_res h.rf.toPeriodRF ha w
  local_epi_res {p} hp {d} hd {B A} ha w := by
    obtain ⟨q, hq, hne⟩ := S.exists_mem_ne p
    let v := W.place (some p)
    have hbig : ∀ᶠ u in atTop, (v.redArr d (F.fam.res B A u)).Epi := by
      filter_upwards [eventually_ge_atTop (A.h * SeedC07.logPrime p)] with u hu
      have hev : (v.redArr d (F.fam.eval A u)).Epi :=
        periodRF_localEpi_eval h.rf.toPeriodRF hp hu d hd
      rw [← h.rf.res_eval ha u, redArr_comp v d ((h.rf.valid.eval B u).tgt.trans (h.rf.valid.res B A u).src.symm)] at hev
      exact le_antisymm (v.redArr d (F.fam.res B A u)).im_le_full
        (by rw [← Arr.tgt_comp, ← hev]; exact Arr.im_comp_le_im _ _)
    obtain ⟨u, hu, hepi⟩ := ((eventually_ge_atTop w).and hbig).exists
    have hsq : Arr.comp (v.redArr d ((F.fam.slot A).rad q w u)) (v.redArr d (F.fam.res B A w)) =
        Arr.comp (v.redArr d (F.fam.res B A u)) (v.redArr d ((F.fam.slot B).rad q w u)) := by
      rw [← redArr_comp v d (by rw [(h.rf.valid.res B A w).tgt, ((h.rf.valid.slot A).rad q w u).src]),
          ← redArr_comp v d (by rw [((h.rf.valid.slot B).rad q w u).tgt, (h.rf.valid.res B A u).src]),
          (h.rf.res_hom B A).rad q w u]
    have hiA : (v.redArr d ((F.fam.slot A).rad q w u)).Iso := h.rf.other A hp hq hne.symm hu d hd
    have hiB : (v.redArr d ((F.fam.slot B).rad q w u)).Iso := h.rf.other B hp hq hne.symm hu d hd
    obtain ⟨g, hg_on, hg_left, hg_iso⟩ :=
      outOf_exists (Ob.epi_id (v.redArr d ((F.fam.slot A).rad q w u)).src) hiA.2
        (Ob.src_id _) (by rw [hiA.1, Ob.ker_id])
    have hg_epi : g.Epi := (hg_iso (by rw [hiA.1, Ob.ker_id])).2
    have hcomp := hg_epi.comp
      (hepi.comp hiB.2 (by rw [tgt_redArr, src_redArr, ((h.rf.valid.slot B).rad q w u).tgt, (h.rf.valid.res B A u).src]))
      (by rw [Arr.tgt_comp, hg_on.src, tgt_redArr, tgt_redArr, (h.rf.valid.res B A u).tgt, ((h.rf.valid.slot A).rad q w u).tgt])
    rw [← hsq, ← Arr.comp_assoc, hg_left,
      Arr.id_comp (by rw [src_redArr, tgt_redArr, (h.rf.valid.res B A w).tgt, ((h.rf.valid.slot A).rad q w u).src])] at hcomp
    exact hcomp

theorem buildKernelLaw (h : F.Valid) : KernelLaw F := by
  have hb := valid_basis h
  exact {
    toSlotLaw := basis_slotLaw hb
    toTapeLaw := basis_tapeLaw hb
    toRegLaw := basis_regLaw hb
    toCostLaw := basis_costLaw hb
    loc hp _ hd := basis_loc hb hp hd
  }

end CostAndKernel

end Conjectures.Bsd.ClosureC07KernelAux

/-- Unconditional proof of the profile kernel calculus theory (`C07.E.KernelTheory`). -/
theorem Conjectures.Bsd.ClosureC07KernelTheory :
    Conjectures.Bsd.RadcomProviders2.PhaseRF.KernelTheory := by
  exact ⟨fun h => Conjectures.Bsd.ClosureC07KernelAux.buildKernelLaw h⟩
