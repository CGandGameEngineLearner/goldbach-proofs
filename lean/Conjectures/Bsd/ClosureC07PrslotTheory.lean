import Conjectures.Bsd.ClosureC07PrslotTheory.KernelNoLocal

/-!
Unconditional proof of `Conjectures.Bsd.RadcomProviders2.PhaseRF.PrSlotTheory`.
Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
C07/PrSlot/{Subdivision,Proof}.
-/

noncomputable section

namespace Conjectures.Bsd.ClosureC07PrslotTheoryAux

open Filter Topology
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.RadcomProviders2

section Subdivision
variable {W : Coh} [W.Here] {S : GoodSet} {G : QGroup} {F : PhaseRF W S G}

private lemma eq_of_affine_le {a b c d : ℝ} (hle : ∀ w : ℝ, a + w * b ≤ c + w * d) :
    b = d := by
  by_contra hne
  let w := (c + 1 - a) / (b - d)
  have bad : (1 : ℝ) ≤ 0 := by
    have e : w * (b - d) = c + 1 - a := div_mul_cancel₀ _ (sub_ne_zero.mpr hne)
    linear_combination hle w - e
  exact not_le.mpr zero_lt_one bad

private lemma prSlot_clip (B : Box) (P : Profile G) :
    PhaseRF.prSlot F B (P ⊓ B.profile) = PhaseRF.prSlot F B P := by
  have e : PhaseRF.prKer F B (P ⊓ B.profile) = PhaseRF.prKer F B P := by
    funext w; unfold PhaseRF.prKer; rw [prslot_slotKer_clip]
  rw [PhaseRF.prSlot, PhaseRF.prSlot, e]

private lemma prSlot_congr (h : F.Valid) (B : Box) {P Q : Profile G}
    (d : F.intensity.δ P Q = 0) :
    PhaseRF.prSlot F B P = PhaseRF.prSlot F B Q := by
  have e : PhaseRF.prKer F B P = PhaseRF.prKer F B Q := by
    funext w; unfold PhaseRF.prKer; rw [prslot_slotKer_congr h _ _ d]
  rw [PhaseRF.prSlot, PhaseRF.prSlot, e]

private lemma regular_clip (h : F.Valid) {P : Profile G} (hP : F.Regular P) (B : Box) :
    F.Regular (P ⊓ B.profile) :=
  prslot_regular_inf h hP (prslot_regular_box h B)

private lemma reg_bundle_PS {P : Profile G} (r : F.Regular P) (B : Box) (w : ℝ) :
    W.Bundle (PhaseRF.PS F B P w) :=
  reg_bundle_post (r.reg B w)

private lemma reg_charge_PS {P : Profile G} (r : F.Regular P) (B : Box) (w : ℝ) :
    F.charge B w P = ↑(W.d (PhaseRF.PS F B P w) / F.fam.ρ : ℝ) := by
  rw [F.charge_of_reg (r.reg B w),
    show PhaseRF.PS F B P w = W.post (F.fam.S B w) (F.slotKer B w P) from rfl,
    reg_d_post (r.reg B w)]

private lemma reg_exit_ker {P : Profile G} (r : F.Regular P) (B : Box) (w : ℝ) :
    (PhaseRF.prExit F B P w).ker = PhaseRF.prKer F B P w :=
  reg_ker_proj (r.reg B w)

private lemma reg_eta_exit_ker {P : Profile G} (r : F.Regular P) (B : Box) (w : ℝ) :
    (W.η.arr (PhaseRF.prExit F B P w)).ker = F.slotKer B w P := by
  rw [← cut_kerT W.η, reg_exit_ker r, PhaseRF.prKer, reg_eta_sat (r.reg B w)]

private lemma rank_PS (h : F.Valid) {P : Profile G} (r : F.Regular P) (B : Box) (w : ℝ) :
    W.r (PhaseRF.PS F B P w) = F.fam.ρ * F.intensity.m (P ⊓ B.profile) := by
  change W.r (W.post (F.fam.S B w) (F.slotKer B w P)) = _
  rw [reg_r_post (r.reg B w), ← rk_eta, base_rk_slot h.toBase, prslot_len_slotKer h]
  ring

private lemma exit_box (h : F.Valid) (B : Box) (w : ℝ) :
    PhaseRF.prExit F B B.profile w = (F.fam.S B w).id := by
  change W.proj (F.fam.S B w) (F.slotKer B w B.profile) = _
  rw [prslot_slotKer_box h, bundle_proj_bot (h.rf.bundle_S B w)]

private lemma eval_box (h : F.Valid) (B : Box) (w : ℝ) :
    PhaseRF.prEval F B B.profile w = F.fam.eval B w := by
  rw [PhaseRF.prEval, exit_box h, Arr.id_comp (h.rf.valid.eval B w).tgt]

private lemma eval_ker (h : F.Valid) {P : Profile G} (r : F.Regular P) (B : Box) (w : ℝ) :
    (W.η.arr (PhaseRF.prEval F B P w)).ker = F.ker w (P ⊓ B.profile) := by
  have h1 := h.rf.valid.eval B w
  have h2 : Arr.On (PhaseRF.prExit F B P w) (F.fam.S B w) (PhaseRF.PS F B P w) :=
    Ob.proj_on _ _
  rw [PhaseRF.prEval, arr_compT W.η (h1.tgt.trans h2.src.symm),
    Arr.ker_comp (by rw [W.η.tgt_arr, W.η.src_arr, h1.tgt, h2.src]),
    reg_eta_exit_ker r, prslot_ker_clip h]

private lemma stable_pr (h : F.Valid) {P : Profile G} (r : F.Regular P) (B : Box) :
    IsStable (F.fam.slot B) S (fun w => F.slotKer B w P) where
  reg := r.reg B
  map_eq hp _ _ hu := prslot_map_slotKer_rad h B hp hu P

private lemma cut_pr (h : F.Valid) {P : Profile G} (r : F.Regular P) (B : Box) :
    (F.fam.slot B).IsCut (PhaseRF.prKer F B P) where
  le w := reg_sat_le (r.reg B w)
  stable := by
    rintro ⟨p, u, v⟩
    change ((F.fam.slot B).rad p u v).map (PhaseRF.prKer F B P u) ≤ PhaseRF.prKer F B P v
    by_cases hz : p ∈ S ∧ u ≤ v
    · exact reg_map_sat_le (r.reg B u) (r.reg B v) ((h.rf.valid.slot B).rad p u v)
        (prslot_map_slotKer_rad h B hz.1 hz.2 P).le
    rw [(h.rf.slot_laws B).rad_zero hz, Ob.map_zero_arr]
    exact bot_le

private lemma exit_hom (h : F.Valid) {P : Profile G} (r : F.Regular P) (B : Box) :
    (F.fam.slot B).IsHom (PhaseRF.prSlot F B P) (PhaseRF.prExit F B P) :=
  tbl_isCut_isHom_proj (cut_pr h r B) (h.rf.valid.slot B)

private lemma eval_hom_pr (h : F.Valid) {P : Profile G} (r : F.Regular P) (B : Box) :
    F.fam.tape.IsHom (PhaseRF.prSlot F B P) (PhaseRF.prEval F B P) :=
  tbl_isHom_comp (exit_hom h r B) (h.rf.eval_hom B)

private lemma slot_box (h : F.Valid) (B : Box) :
    PhaseRF.prSlot F B B.profile = F.fam.slot B := by
  have e : (fun w => ((F.fam.slot B).obj w).id) = PhaseRF.prExit F B B.profile :=
    (funext (exit_box h B)).symm
  have v := h.rf.valid.slot B
  symm
  apply tbl_ext_of_id v (tbl_valid_quot v _)
  rw [e]
  exact exit_hom h (prslot_regular_box h B) B

private lemma mapKer_pr (h : F.Valid) {P Q : Profile G}
    (r : F.Regular P) (s : F.Regular Q) (l : Q ≤ P) {A B : Box} (a : A ≤ B) (w : ℝ) :
    (F.fam.res B A w).map (PhaseRF.prKer F B P w) ≤ PhaseRF.prKer F A Q w := by
  refine reg_map_sat_le (r.reg B w) (s.reg A w) (h.rf.valid.res B A w) ?_
  rw [prslot_map_slotKer_res h a]
  exact split_anti (prslot_slotSplit h A w) l

private lemma res_hom_pr (h : F.Valid) {P Q : Profile G}
    (r : F.Regular P) (s : F.Regular Q) (l : Q ≤ P) {A B : Box} (a : A ≤ B) :
    (PhaseRF.prSlot F B P).IsHom (PhaseRF.prSlot F A Q) (PhaseRF.prRes F B P A Q) :=
  tbl_isHom_quotMap (h.rf.res_hom B A) (h.rf.valid.slot B) (h.rf.valid.slot A)
    (cut_pr h r B) (cut_pr h s A) (mapKer_pr h r s l a)

private lemma res_exit_pr (h : F.Valid) {P Q : Profile G}
    (r : F.Regular P) (s : F.Regular Q) (l : Q ≤ P) {A B : Box} (a : A ≤ B) (w : ℝ) :
    Arr.comp (PhaseRF.prRes F B P A Q w) (PhaseRF.prExit F B P w) =
      Arr.comp (PhaseRF.prExit F A Q w) (F.fam.res B A w) :=
  quotMap_proj_eq (h.rf.valid.res B A w) (mapKer_pr h r s l a w)

private lemma res_eval_pr (h : F.Valid) {P Q : Profile G}
    (r : F.Regular P) (s : F.Regular Q) (l : Q ≤ P) {A B : Box} (a : A ≤ B) (w : ℝ) :
    Arr.comp (PhaseRF.prRes F B P A Q w) (PhaseRF.prEval F B P w) = PhaseRF.prEval F A Q w := by
  rw [PhaseRF.prEval, ← Arr.comp_assoc, res_exit_pr h r s l a, Arr.comp_assoc,
    h.rf.res_eval a]; rfl

private lemma prRes_on_local (h : F.Valid) (B : Box) (P : Profile G) (A : Box) (Q : Profile G) (w : ℝ) :
    Arr.On (PhaseRF.prRes F B P A Q w) (PhaseRF.PS F B P w) (PhaseRF.PS F A Q w) :=
  ⟨by rw [PhaseRF.prRes, Arr.src_quotMap, (h.rf.valid.res B A w).src]; rfl,
   by rw [PhaseRF.prRes, Arr.tgt_quotMap, (h.rf.valid.res B A w).tgt]; rfl⟩

private lemma etaIso_pr (h : F.Valid) {A B : Box} (a : A ≤ B) {P : Profile G}
    (hp : P ≤ A.profile) (r : F.Regular P) (w : ℝ) :
    (W.η.arr (PhaseRF.prRes F B P A P w)).Iso := by
  refine eta_iso_of_mono W (prRes_on_local h B P A P w) ?_ ?_
  · apply mono_quotMap ((h.rf.valid.res B A w).src.symm ▸ reg_sat_le (r.reg B w))
    rw [PhaseRF.prKer, ← reg_sat_comap (r.reg A w) (h.rf.valid.res B A w),
      prslot_slotKer_res h a, inf_eq_left.mpr hp]; rfl
  · rw [rank_PS h r, rank_PS h r, inf_eq_left.mpr hp,
      inf_eq_left.mpr (hp.trans (Box.profile_mono a))]

private lemma flows_pr (h : F.Valid) {P : Profile G} (r : F.Regular P) (B : Box) :
    FlowsIn (PhaseRF.prSlot F B P) S B :=
  let ⟨p₀, hp₀⟩ := S.exists_mem
  let ⟨q₀, hq₀, hne⟩ := S.exists_mem_ne p₀
  flowsIn_quot ⟨⟨h.rf.valid.slot B, ⟨p₀, hp₀, q₀, hq₀, hne.symm⟩,
    fun hp u => (h.rf.slot_laws B).rad_self hp u,
    fun {p} _ _ _ _ hu hv => (h.rf.slot_laws B).rad_comp p hu hv,
    fun {p q} _ _ _ _ _ _ _ _ d => (h.rf.slot_laws B).rad_comm p q d,
    fun hp _ _ hu => (h.rf.sharp B hp hu).isSharp⟩,
    fun hp _ _ hu => h.rf.sharp B hp hu⟩ (stable_pr h r B)

private lemma speed_res (h : F.Valid) {A B : Box} (a : A ≤ B) {P : Profile G}
    (hp : P ≤ A.profile) (hP : F.Regular P) :
    RadialSpeed (PhaseRF.prSlot F B P) = RadialSpeed (PhaseRF.prSlot F A P) := by
  have aff (C : Box) (w t : ℝ) :
      W.d (PhaseRF.PS F C P (w + t)) = W.d (PhaseRF.PS F C P w) + t * RadialSpeed (PhaseRF.prSlot F C P) := by
    have j := isFlow_hasRate (flows_pr h hP C).toIsFlow w (w + t)
    rw [add_sub_cancel_left, mul_comm] at j
    exact sub_eq_iff_eq_add'.mp j
  apply eq_of_affine_le (a := W.d (PhaseRF.PS F B P 0)) (c := W.d (PhaseRF.PS F A P 0))
  intro w
  have hb0 := aff B 0 w
  have ha0 := aff A 0 w
  rw [zero_add] at hb0 ha0
  rw [← hb0, ← ha0]
  exact bundle_d_le (reg_bundle_PS hP B w) (prRes_on_local h B P A P w) (etaIso_pr h a hp hP w)

private lemma speed_zero (h : F.Valid) (B : Box) :
    RadialSpeed (PhaseRF.prSlot F B 0) = 0 := by
  obtain ⟨l, r⟩ := flowsIn_speed_mem (flows_pr h (prslot_regular_zero h) B) 0
  rw [rank_PS h (prslot_regular_zero h), zero_inf, F.intensity.m_zero, mul_zero, mul_zero] at l r
  exact le_antisymm r l

private lemma speed_add (h : F.Valid) {P Q : Profile G}
    (hP : F.Regular P) (hQ : F.Regular Q) (d : Disjoint P Q) (B : Box) :
    RadialSpeed (PhaseRF.prSlot F B (P ⊔ Q)) =
      RadialSpeed (PhaseRF.prSlot F B P) + RadialSpeed (PhaseRF.prSlot F B Q) := by
  have aff (R : Profile G) (hR : F.Regular R) (w t : ℝ) :
      W.d (PhaseRF.PS F B R (w + t)) = W.d (PhaseRF.PS F B R w) + t * RadialSpeed (PhaseRF.prSlot F B R) := by
    have j := isFlow_hasRate (flows_pr h hR B).toIsFlow w (w + t)
    rw [add_sub_cancel_left, mul_comm] at j
    exact sub_eq_iff_eq_add'.mp j
  apply eq_of_affine_le (a := W.d (PhaseRF.PS F B (P ⊔ Q) 0))
    (c := W.d (PhaseRF.PS F B P 0) + W.d (PhaseRF.PS F B Q 0))
  intro w
  have e := prslot_charge_submod h B (0 + w) P Q
  rw [d.eq_bot, bot_eq_zero, prslot_charge_zero h, add_zero,
    reg_charge_PS (prslot_regular_sup h hP hQ), reg_charge_PS hP, reg_charge_PS hQ,
    ← EReal.coe_add, EReal.coe_le_coe_iff, ← add_div,
    div_le_div_iff_of_pos_right h.ρ_pos] at e
  rw [mul_add, add_add_add_comm, ← aff P hP 0 w, ← aff Q hQ 0 w,
    ← aff (P ⊔ Q) (prslot_regular_sup h hP hQ) 0 w]
  exact e

private lemma speed_sup (h : F.Valid) {ι : Type} {f : ι → Profile G}
    (hr : ∀ i, F.Regular (f i)) (hd : Pairwise fun i j => Disjoint (f i) (f j))
    (B : Box) (s : Finset ι) :
    F.Regular (s.sup f) ∧
      RadialSpeed (PhaseRF.prSlot F B (s.sup f)) = ∑ i ∈ s, RadialSpeed (PhaseRF.prSlot F B (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty, bot_eq_zero, Finset.sum_empty]
    exact ⟨prslot_regular_zero h, speed_zero h B⟩
  | @insert i s hn ih =>
    rw [Finset.sup_insert, Finset.sum_insert hn, speed_add h (hr i) ih.1]
    · exact ⟨prslot_regular_sup h (hr i) ih.1, congrArg (_ + ·) ih.2⟩
    · exact Finset.disjoint_sup_right.mpr fun j hj => hd (ne_of_mem_of_not_mem hj hn).symm

private lemma speed_eq (h : F.Valid) {P : Profile G} (hP : F.Regular P) (B : Box) :
    RadialSpeed (PhaseRF.prSlot F B P) = F.fam.ρ * F.intensity.M (P ⊓ B.profile) := by
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  apply box_le_of_subdivision B (F.fam.ρ * B.h)
  intro ι _ g p
  have r i := regular_clip h hP (B.withBand (g i))
  rw [sub_zero, ← prSlot_clip B P,
    prSlot_congr h B (subdiv_delta_clips F.intensity p P),
    (speed_sup h r (subdiv_disjoint_clips p P) B Finset.univ).2,
    subdiv_M_clips F.intensity p P, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
  let A := B.withBand (g i)
  have ha : A ≤ B := B.withBand_le (band_sub_le p i)
  have hp : P ⊓ A.profile ≤ A.profile := inf_le_right
  obtain ⟨l, u⟩ := flowsIn_speed_mem (flows_pr h (r i) A) 0
  have er := rank_PS h (r i) A 0
  rw [inf_eq_left.mpr hp] at er
  rw [er] at l u
  have l' := intensity_nuLo_mul_m_le_M F.intensity hp
  have u' := intensity_M_le_nuHi_mul_m F.intensity hp
  have rp := h.ρ_pos
  rw [speed_res h ha hp (r i)]
  apply le_trans (b := A.dNu * (F.fam.ρ * F.intensity.m (P ⊓ A.profile)))
  · rw [abs_le, Band.dNu]
    exact ⟨by linear_combination l + F.fam.ρ * u', by linear_combination u + F.fam.ρ * l'⟩
  · have e := intensity_m_le_mass F.intensity hp
    rw [Box.mass] at e
    have := A.band.dNu_pos
    have hh : A.h = B.h := rfl
    calc A.dNu * (F.fam.ρ * F.intensity.m (P ⊓ A.profile))
        ≤ A.dNu * (F.fam.ρ * (A.h * A.ell)) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e rp.le) this.le
      _ ≤ F.fam.ρ * B.h * ((g i).dNu * (g i).ell) := by
          rw [hh]; change (g i).dNu * (F.fam.ρ * (B.h * (g i).ell)) ≤ _; exact le_of_eq (by ring)

private lemma d_pr (h : F.Valid) {P : Profile G} (hP : F.Regular P) (B : Box) (w t : ℝ) :
    W.d (PhaseRF.PS F B P (w + t)) =
      W.d (PhaseRF.PS F B P w) + t * (F.fam.ρ * F.intensity.M (P ⊓ B.profile)) := by
  have j := isFlow_hasRate (flows_pr h hP B).toIsFlow w (w + t)
  rw [add_sub_cancel_left, mul_comm, speed_eq h hP] at j
  exact sub_eq_iff_eq_add'.mp j

private lemma charge_add_pr (h : F.Valid) (B : Box) (P : Profile G) (w t : ℝ) :
    F.charge B (w + t) P = F.charge B w P + ↑(t * F.intensity.M (P ⊓ B.profile) : ℝ) := by
  let Q := P ⊓ B.profile
  have hp : Q ≤ B.profile := inf_le_right
  have clip (u : ℝ) : F.charge B u P = F.charge B u Q := by
    unfold PhaseRF.charge; rw [prslot_slotKer_clip]
  rw [clip, clip]
  by_cases hr : F.Regular Q
  · rw [reg_charge_PS hr, reg_charge_PS hr, ← EReal.coe_add, d_pr h hr, inf_eq_left.mpr hp]
    have := h.ρ_pos
    unfold Q; congr 1; field_simp
  · have top (u : ℝ) : F.charge B u Q = ⊤ :=
      not_ne_iff.mp fun ne => hr (prslot_regular_of_slot h hp (F.charge_ne_top.mp ne))
    rw [top, top, EReal.top_add_coe]

private lemma recover_pr (h : F.Valid) (full : F.fam.IsRF S) {B : Box} {P : Profile G}
    (hb : P ≤ B.profile) (w : ℝ) :
    Tendsto (fun v => F.h v P - ↑((v - w) * F.intensity.M P : ℝ)) atTop (𝓝 (F.charge B w P)) := by
  apply prslot_tendsto_h_sub h full hb
  intro v
  simpa [inf_eq_left.mpr hb] using charge_add_pr h B P w (v - w)

private lemma d_unique_pr (h : F.Valid) (full : F.fam.IsRF S) {A B : Box} {P : Profile G}
    (ap : P ≤ A.profile) (bp : P ≤ B.profile) (hP : F.Regular P) (w : ℝ) :
    W.d (PhaseRF.PS F A P w) = W.d (PhaseRF.PS F B P w) := by
  have e := tendsto_nhds_unique (recover_pr h full ap w) (recover_pr h full bp w)
  rw [reg_charge_PS hP, reg_charge_PS hP, EReal.coe_eq_coe_iff] at e
  exact (div_left_inj₀ h.ρ_pos.ne').mp e

private lemma epi_res_full (h : F.Valid) (full : F.fam.IsRF S) {A B : Box} (a : A ≤ B) (w : ℝ) :
    (F.fam.res B A w).Epi := by
  have r := prslot_regular_box h A
  have hiso : (PhaseRF.prRes F B A.profile A A.profile w).Iso :=
    bundle_iso (reg_bundle_PS r B w) (prRes_on_local h B A.profile A A.profile w)
      (etaIso_pr h a le_rfl r w)
      (d_unique_pr h full le_rfl (Box.profile_mono a) r w).le
  have e := res_exit_pr h r r le_rfl a w
  rw [exit_box h, Arr.id_comp (h.rf.valid.res B A w).tgt] at e
  rw [← e]
  exact hiso.2.comp (Ob.epi_proj _ _)
    ((Ob.tgt_proj _ _).trans (prRes_on_local h B A.profile A A.profile w).src.symm)

lemma buildPrSlotLaw (h : F.Valid) : PhaseRF.PrSlotLaw F where
  charge r := reg_charge_PS r
  charge_add := charge_add_pr h
  recover full := recover_pr h full
  rank r := rank_PS h r
  d r := d_pr h r
  bundle r := reg_bundle_PS r
  slot_box := slot_box h
  PS_box B w := by rw [PhaseRF.PS, slot_box h]
  exit_box := exit_box h
  eval_box := eval_box h
  exit_ker r := reg_exit_ker r
  eta_exit_ker r := reg_eta_exit_ker r
  eval_ker := eval_ker h
  flow r := flows_pr h r
  exit r := exit_hom h r
  eval r := eval_hom_pr h r
  res r s l _ _ a := res_hom_pr h r s l a
  res_exit r s l _ _ a := res_exit_pr h r s l a
  res_eval r s l _ _ a := res_eval_pr h r s l a
  res_epi full _ _ r s l _ _ a w := epi_quotMap (epi_res_full h full a w) (mapKer_pr h r s l a w)

end Subdivision

end Conjectures.Bsd.ClosureC07PrslotTheoryAux

/-- Unconditional proof of the profile quotient-slot theory provider. -/
theorem Conjectures.Bsd.ClosureC07PrslotTheory :
    Conjectures.Bsd.RadcomProviders2.PhaseRF.PrSlotTheory := by
  exact ⟨fun h => Conjectures.Bsd.ClosureC07PrslotTheoryAux.buildPrSlotLaw h⟩
