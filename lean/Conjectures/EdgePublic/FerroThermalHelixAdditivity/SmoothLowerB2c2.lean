import Mathlib
import Conjectures.EdgePublic.FerroThermalHelixAdditivity.SmoothLowerB2c

open scoped BigOperators Real Matrix Classical
open Filter Topology
open Conjectures.EdgePublic.FerroSingleDeficitEntropy
open FerroSpinGap hiding R X tip V card_X R_pos

/-!
Window lower bound Case B2, Part 3b:
`site_hopf_bounds` assembling `site_hopf_decay` from `SmoothLowerB2c` with
the main-ball lower bound, pointwise amplitude comparisons, and sharp tail bound.
-/

namespace FerroHelix

section LowerB2c2

private lemma b2_vnorm_cont : Continuous (fun q : ℝ × ℝ × ℝ => vNorm q.1 q.2.1) := by
  have h1 : Continuous (fun q : ℝ × ℝ × ℝ => Real.sin q.1 ^ 2 + (Real.cos q.1 * Real.sin q.2.1) ^ 2) :=
    ((Real.continuous_sin.comp continuous_fst).pow 2).add
      (((Real.continuous_cos.comp continuous_fst).mul (Real.continuous_sin.comp (continuous_fst.comp continuous_snd))).pow 2)
  exact (Real.continuous_sqrt.comp h1).congr fun q => (by unfold vNorm; rfl)

private lemma b2_continuous_finset_sum {X ι : Type*} [TopologicalSpace X] {M : Type*}
    [TopologicalSpace M] [AddCommMonoid M] [ContinuousAdd M]
    (s : Finset ι) (f : ι → X → M) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact (h1.add h2).congr fun x => by dsimp only [Pi.add_apply]; exact (Finset.sum_insert (f := fun i => f i x) ha).symm

private lemma b2_continuous_finset_prod {X ι : Type*} [TopologicalSpace X] {M : Type*}
    [TopologicalSpace M] [CommMonoid M] [ContinuousMul M]
    (s : Finset ι) (f : ι → X → M) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∏ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact (h1.mul h2).congr fun x => by dsimp only [Pi.mul_apply]; exact (Finset.prod_insert (f := fun i => f i x) ha).symm

private lemma b2_lg_integrable {f : ℝ × ℝ × ℝ → ℝ} (hf : Continuous f) :
    MeasureTheory.Integrable f lgvol3 := by
  unfold lgvol3
  rw [MeasureTheory.Measure.prod_restrict, MeasureTheory.Measure.prod_restrict]
  exact (hf.continuousOn.integrableOn_compact
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).mono_set
    (Set.prod_mono Set.Ioc_subset_Icc_self (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self))

private lemma b2_su2_cont (i j : Fin 2) : Continuous (fun q : ℝ × ℝ × ℝ => su2 q.1 q.2.1 q.2.2 i j) := by
  have hc1 : Continuous (fun q : ℝ × ℝ × ℝ => ((Real.cos q.1 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_cos.comp continuous_fst)
  have hs1 : Continuous (fun q : ℝ × ℝ × ℝ => ((Real.sin q.1 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_fst)
  have hb : Continuous (fun q : ℝ × ℝ × ℝ => Complex.exp (Complex.I * (q.2.1 : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_fst.comp continuous_snd)))
  have hbn : Continuous (fun q : ℝ × ℝ × ℝ => Complex.exp (-(Complex.I * (q.2.1 : ℂ)))) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_fst.comp continuous_snd))).neg
  have hg : Continuous (fun q : ℝ × ℝ × ℝ => Complex.exp (Complex.I * (q.2.2 : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_snd.comp continuous_snd)))
  have hgn : Continuous (fun q : ℝ × ℝ × ℝ => Complex.exp (-(Complex.I * (q.2.2 : ℂ)))) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_snd.comp continuous_snd))).neg
  fin_cases i <;> fin_cases j
  · exact (hc1.mul hb).congr fun q => by simp [su2]
  · exact (hs1.neg.mul hgn).congr fun q => by simp [su2]
  · exact (hs1.mul hg).congr fun q => by simp [su2]
  · exact (hc1.mul hbn).congr fun q => by simp [su2]

private lemma b2_G_cont {l m z p : ℕ} (x : ℝ)
    (toX : Fin z × Fin z × Fin z → X (rectBox (fun _ => m)) → X (torus l))
    (φ : ∀ j : Fin z × Fin z × Fin z, Finset (X (rectBox (fun _ => m))) → ℝ) :
    Continuous (fun q : ℝ × ℝ × ℝ =>
      (star (su2 q.1 q.2.1 q.2.2 0 0)) ^ (V (torus l) - 2 * p) *
      (∏ j : Fin z × Fin z × Fin z,
        let φR := actSiteAll (fun u => rotMat x (ωSite l (toX j u))) (fun S => (φ j S : ℂ))
        cinnerB φR (actAllB (su2 q.1 q.2.1 q.2.2) φR)) *
      (∏ y : {y : X (torus l) // ∃ t : Fin 3, z * m ≤ (y t).val}, polyF x (ωSite l y.1) q.1 q.2.1 q.2.2)) := by
  have hpoly_c : ∀ ω : ℂ, Continuous (fun q : ℝ × ℝ × ℝ => polyF x ω q.1 q.2.1 q.2.2) := fun ω => by
    unfold polyF
    exact b2_continuous_finset_sum _ _ fun i _ => b2_continuous_finset_sum _ _ fun j _ =>
      (continuous_const.mul (b2_su2_cont i j)).mul continuous_const
  have hF_c : ∀ j : Fin z × Fin z × Fin z, Continuous (fun q : ℝ × ℝ × ℝ =>
      let φR := actSiteAll (fun u => rotMat x (ωSite l (toX j u))) (fun S => (φ j S : ℂ))
      cinnerB φR (actAllB (su2 q.1 q.2.1 q.2.2) φR)) := fun _j => by
    dsimp only; unfold cinnerB actAllB
    refine b2_continuous_finset_sum _ _ fun A _ => continuous_const.mul (b2_continuous_finset_sum _ _ fun C _ =>
      (b2_continuous_finset_prod _ _ fun u _ => b2_su2_cont (indB A u) (indB C u)).mul continuous_const)
  exact ((continuous_star.comp (b2_su2_cont 0 0)).pow _ |>.mul
    (b2_continuous_finset_prod _ _ fun j _ => hF_c j)).mul
    (b2_continuous_finset_prod _ _ fun y _ => hpoly_c (ωSite l y.1))

private lemma b2_rem_card_add {l m z r : ℕ} (hzm : z * m + r = l + 3) :
    (Finset.univ : Finset (Fin z × Fin z × Fin z)).card * m ^ 3 +
    (Finset.univ : Finset {y : X (torus l) // ∃ t : Fin 3, z * m ≤ (y t).val}).card = V (torus l) := by
  let Rem := {y : X (torus l) // ∃ t : Fin 3, z * m ≤ (y t).val}
  have hc1 : (Finset.univ : Finset (Fin z × Fin z × Fin z)).card = z ^ 3 := by
    simp [Fintype.card_prod, Fintype.card_fin, pow_succ, mul_assoc]
  have hbad : (Finset.univ : Finset Rem).card + (z * m) ^ 3 = (l + 3) ^ 3 := by
    let Good := Finset.univ.filter fun y : X (torus l) => ∀ t : Fin 3, (y t).val < z * m
    have hG : Good.card = (z * m) ^ 3 := by
      have : Good.card = Fintype.card (Fin 3 → Fin (z * m)) :=
        Finset.card_bij (fun y hy t => ⟨(y t).val, (Finset.mem_filter.mp hy).2 t⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun y1 _ y2 _ he => funext fun t => ZMod.val_injective _ (congrArg (fun f => (f t).val) he))
          (fun f _ => ⟨fun t => ((f t).val : ZMod (l + 3)),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t => by
              rw [ZMod.val_natCast_of_lt (by have := (f t).isLt; omega)]; exact (f t).isLt⟩,
            funext fun t => Fin.ext (by
              dsimp only
              exact ZMod.val_natCast_of_lt (by have := (f t).isLt; omega))⟩)
      simpa [Fintype.card_fun, Fintype.card_fin] using this
    have hR' : (Finset.univ : Finset Rem).card =
        (Finset.univ.filter fun y : X (torus l) => ∃ t : Fin 3, z * m ≤ (y t).val).card :=
      Finset.card_bij (fun y _ => y.1) (fun y _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩)
        (fun _ _ _ _ h => Subtype.ext h) (fun y hy => ⟨⟨y, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩)
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (X (torus l))))
      (fun y => ∃ t : Fin 3, z * m ≤ (y t).val)
    have hcard_u : (Finset.univ : Finset (X (torus l))).card = (l + 3) ^ 3 := by
      rw [Finset.card_univ, card_X]; simp [V, torus]
    simp only [not_exists, not_le] at htot
    rw [hcard_u] at htot
    change (Finset.univ.filter fun y : X (torus l) => ∀ t : Fin 3, (y t).val < z * m).card = (z * m) ^ 3 at hG
    omega
  rw [hc1, ← mul_pow]
  change (z * m) ^ 3 + (Finset.univ : Finset Rem).card = V (torus l)
  have hVt : V (torus l) = (l + 3) ^ 3 := by simp [V, torus]
  omega

private lemma b2_G_shift {l m z r p : ℕ} (hzm : z * m + r = l + 3) (h2p : 2 * p ≤ V (torus l)) (x : ℝ)
    (toX : Fin z × Fin z × Fin z → X (rectBox (fun _ => m)) → X (torus l))
    (φ : ∀ j : Fin z × Fin z × Fin z, Finset (X (rectBox (fun _ => m))) → ℝ)
    (α β γ : ℝ) :
    let Fcube : Fin z × Fin z × Fin z → ℝ → ℝ → ℝ → ℂ := fun j a b c =>
      let φR := actSiteAll (fun u => rotMat x (ωSite l (toX j u))) (fun S => (φ j S : ℂ))
      cinnerB φR (actAllB (su2 a b c) φR)
    let Frem : ℝ → ℝ → ℝ → ℂ := fun a b c =>
      ∏ y : {y : X (torus l) // ∃ t : Fin 3, z * m ≤ (y t).val}, polyF x (ωSite l y.1) a b c
    (star (su2 α (β + Real.pi) (γ + Real.pi) 0 0)) ^ (V (torus l) - 2 * p) *
      (∏ j, Fcube j α (β + Real.pi) (γ + Real.pi)) * Frem α (β + Real.pi) (γ + Real.pi) =
    (star (su2 α β γ 0 0)) ^ (V (torus l) - 2 * p) *
      (∏ j, Fcube j α β γ) * Frem α β γ := by
  intro Fcube Frem
  have hm_card : Fintype.card (X (rectBox (fun _ => m))) = m ^ 3 := by rw [card_X]; simp [V, rectBox]
  have hsu_neg : su2 α (β + Real.pi) (γ + Real.pi) = -su2 α β γ := by
    have hpi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
      rw [mul_comm]; exact Complex.exp_pi_mul_I
    have hpin : Complex.exp (-(Complex.I * (Real.pi : ℂ))) = -1 := by
      rw [Complex.exp_neg, hpi, inv_neg, inv_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [su2, mul_add, Complex.exp_add, hpi, hpin]
  have hF_neg : ∀ j, Fcube j α (β + Real.pi) (γ + Real.pi) = ((-1 : ℂ) ^ (m ^ 3)) * Fcube j α β γ := fun _j => by
    dsimp [Fcube]; rw [hsu_neg]; unfold cinnerB actAllB
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun A _ => ?_
    rw [← mul_assoc, mul_comm ((-1 : ℂ) ^ (m ^ 3)), mul_assoc]; congr 1
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun C _ => ?_
    simp only [Matrix.neg_apply, Finset.prod_neg, Finset.card_univ, hm_card]
    ring
  have hP_neg : ∀ ω, polyF x ω α (β + Real.pi) (γ + Real.pi) = -polyF x ω α β γ := fun ω => by
    unfold polyF; rw [hsu_neg]; simp_rw [Matrix.neg_apply, mul_neg, neg_mul, Finset.sum_neg_distrib]
  dsimp only [Frem]
  simp_rw [hF_neg, hP_neg, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_neg,
    hsu_neg, Matrix.neg_apply, star_neg]
  rw [neg_eq_neg_one_mul (star (su2 α β γ 0 0)), mul_pow, ← pow_mul]
  have hcard_tot := b2_rem_card_add hzm
  have hev : Even ((V (torus l) - 2 * p) + V (torus l)) := ⟨V (torus l) - p, by omega⟩
  have hsign : (-1 : ℂ) ^ (V (torus l) - 2 * p) *
      (-1 : ℂ) ^ (m ^ 3 * (Finset.univ : Finset (Fin z × Fin z × Fin z)).card) *
      (-1 : ℂ) ^ (Finset.univ : Finset {y : X (torus l) // ∃ t : Fin 3, z * m ≤ (y t).val}).card = 1 := by
    rw [← pow_add, ← pow_add, mul_comm (m ^ 3), add_assoc, hcard_tot]
    exact hev.neg_one_pow
  linear_combination (star (su2 α β γ 0 0)) ^ (V (torus l) - 2 * p) * (∏ j, Fcube j α β γ) *
    (∏ y : {y : X (torus l) // ∃ t : Fin 3, z * m ≤ (y t).val}, polyF x (ωSite l y.1) α β γ) * hsign

private lemma b2_sin_v2_le {Vn C0 α β γ : ℝ} (hVp : 0 < Vn) (hV_ge1 : 1 ≤ Vn) (hC0_ge1 : (1 : ℝ) ≤ C0)
    (hq : (α, β, γ) ∈ Set.Ioc (0 : ℝ) (Real.arcsin (1 / (2 * Real.sqrt Vn))) ×ˢ
      (Set.Ioc (-(Real.arcsin (1 / (2 * Real.sqrt Vn)))) (Real.arcsin (1 / (2 * Real.sqrt Vn))) ×ˢ
       Set.Ioc (0 : ℝ) (2 * Real.pi))) :
    vNorm α β ^ 2 ≤ 1 / (2 * Vn) ∧ vNorm α β ≤ C0 / Real.sqrt Vn := by
  rcases hq with ⟨⟨hα0, hα1⟩, ⟨hβ0, hβ1⟩, _⟩
  dsimp only at hα0 hα1 hβ0 hβ1
  set tM : ℝ := 1 / (2 * Real.sqrt Vn)
  set aM : ℝ := Real.arcsin tM
  have htM_pos : 0 < tM := by positivity
  have htM_le : tM ≤ 1 / 2 := by
    have : (1 : ℝ) ≤ Real.sqrt Vn := Real.one_le_sqrt.mpr hV_ge1
    dsimp [tM]; exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith only [this])
  have haM_le : aM ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two tM
  have hs1 : |Real.sin α| ≤ tM := by
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hα0.le (by linarith only [hα1, haM_le, Real.pi_pos]))]
    exact (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [Real.pi_pos, hα0]) haM_le hα1).trans_eq
      (Real.sin_arcsin (by linarith only [htM_pos]) (by linarith only [htM_le]))
  have hs2 : |Real.sin β| ≤ tM := by
    rw [abs_le]
    constructor
    · have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [haM_le]) (by linarith only [hβ1, haM_le]) hβ0.le
      rwa [Real.sin_neg, Real.sin_arcsin (by linarith only [htM_pos]) (by linarith only [htM_le])] at this
    · exact (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [hβ0, haM_le]) haM_le hβ1).trans_eq
        (Real.sin_arcsin (by linarith only [htM_pos]) (by linarith only [htM_le]))
  have hv2 : vNorm α β ^ 2 ≤ 1 / (2 * Vn) := by
    have h1 : Real.sin α ^ 2 ≤ tM ^ 2 := by nlinarith only [sq_abs (Real.sin α), abs_nonneg (Real.sin α), hs1]
    have h2 : (Real.cos α * Real.sin β) ^ 2 ≤ tM ^ 2 := by
      rw [mul_pow]
      nlinarith only [Real.sin_sq_add_cos_sq α, sq_nonneg (Real.sin α), sq_nonneg (Real.sin β),
        sq_abs (Real.sin β), abs_nonneg (Real.sin β), hs2]
    have h2t : 2 * tM ^ 2 = 1 / (2 * Vn) := by
      dsimp [tM]; rw [div_pow, mul_pow, Real.sq_sqrt hVp.le]; field_simp [hVp.ne']
    linarith only [h1, h2, h2t, vNorm_sq α β]
  have hv_le : vNorm α β ≤ C0 / Real.sqrt Vn := by
    have hsq : vNorm α β ^ 2 ≤ (2 * tM) ^ 2 := by
      rw [show (2 * tM) ^ 2 = 1 / Vn by dsimp [tM]; rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hVp.le]; field_simp [hVp.ne']]
      exact hv2.trans (div_le_div_of_nonneg_left zero_le_one hVp (by linarith only [hVp]))
    have h1 : vNorm α β ≤ 2 * tM := by nlinarith only [hsq, vNorm_nonneg α β, htM_pos]
    have h2t : 2 * tM = 1 / Real.sqrt Vn := by dsimp [tM]; ring
    exact (h1.trans_eq h2t).trans (div_le_div_of_nonneg_right hC0_ge1 (Real.sqrt_pos.mpr hVp).le)
  exact ⟨hv2, hv_le⟩

private lemma b2_ball_prod_part {l m z r : ℕ} (hzm : z * m + r = l + 3) (hm1 : 1 ≤ m)
    {x : ℝ} (α β γ : ℝ) :
    let toX : Fin z × Fin z × Fin z → X (rectBox (fun _ => m)) → X (torus l) :=
      fun ⟨j0, j1, j2⟩ u t =>
        (((if t = 0 then j0.val else if t = 1 then j1.val else j2.val) * m + (u t).val : ℕ) : ZMod (l + 3))
    let Rem := {y : X (torus l) // ∃ t : Fin 3, z * m ≤ (y t).val}
    (∏ j : Fin z × Fin z × Fin z, ∏ u : X (rectBox (fun _ => m)), polyF x (ωSite l (toX j u)) α β γ) *
      (∏ y : Rem, polyF x (ωSite l y.1) α β γ) =
    ∏ y : X (torus l), polyF x (ωSite l y) α β γ := by
  intro toX Rem
  let Good := Finset.univ.filter fun y : X (torus l) => ∀ t : Fin 3, (y t).val < z * m
  have h1 : (∏ j : Fin z × Fin z × Fin z, ∏ u : X (rectBox (fun _ => m)), polyF x (ωSite l (toX j u)) α β γ) =
      ∏ y ∈ Good, polyF x (ωSite l y) α β γ := by
    rw [← Fintype.prod_sigma']
    exact Finset.prod_bij (fun ⟨j, u⟩ _ => toX j u)
      (fun ⟨j, u⟩ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t => by
        rcases j with ⟨j0, j1, j2⟩
        have hj : (if t = 0 then j0.val else if t = 1 then j1.val else j2.val) < z := by
          fin_cases t <;> simp [j0.isLt, j1.isLt, j2.isLt]
        have hlt : (if t = 0 then j0.val else if t = 1 then j1.val else j2.val) * m + (u t).val < z * m := by
          have hu : (u t).val < m := (u t).isLt
          have h2 : ((if t = 0 then j0.val else if t = 1 then j1.val else j2.val) + 1) * m ≤ z * m :=
            Nat.mul_le_mul_right m (Nat.succ_le_of_lt hj)
          rw [Nat.add_mul, one_mul] at h2; omega
        dsimp [toX]; rwa [ZMod.val_natCast_of_lt (by omega)]⟩)
      (fun ⟨j1, u1⟩ _ ⟨j2, u2⟩ _ he => by
        have hlt_b : ∀ (j : Fin z × Fin z × Fin z) (u : X (rectBox (fun _ => m))) (t : Fin 3),
            (if t = 0 then j.1.val else if t = 1 then j.2.1.val else j.2.2.val) * m + (u t).val < l + 3 := fun j u t => by
          have hj : (if t = 0 then j.1.val else if t = 1 then j.2.1.val else j.2.2.val) < z := by
            fin_cases t <;> simp [j.1.isLt, j.2.1.isLt, j.2.2.isLt]
          have hu : (u t).val < m := (u t).isLt
          have h2 : ((if t = 0 then j.1.val else if t = 1 then j.2.1.val else j.2.2.val) + 1) * m ≤ z * m :=
            Nat.mul_le_mul_right m (by omega)
          rw [Nat.add_mul, one_mul] at h2; omega
        have hval : ∀ t : Fin 3,
            (if t = 0 then j1.1.val else if t = 1 then j1.2.1.val else j1.2.2.val) * m + (u1 t).val =
            (if t = 0 then j2.1.val else if t = 1 then j2.2.1.val else j2.2.2.val) * m + (u2 t).val := fun t => by
          have hct := congrArg ZMod.val (congrFun he t)
          dsimp [toX] at hct
          rwa [ZMod.val_natCast_of_lt (hlt_b j1 u1 t), ZMod.val_natCast_of_lt (hlt_b j2 u2 t)] at hct
        have hd : ∀ t : Fin 3, (if t = 0 then j1.1.val else if t = 1 then j1.2.1.val else j1.2.2.val) =
            (if t = 0 then j2.1.val else if t = 1 then j2.2.1.val else j2.2.2.val) := fun t => by
          have hdiv := congrArg (· / m) (hval t)
          have hu1 : (u1 t).val < m := (u1 t).isLt
          have hu2 : (u2 t).val < m := (u2 t).isLt
          rw [add_comm _ (u1 t).val, add_comm _ (u2 t).val,
            Nat.add_mul_div_right _ _ hm1, Nat.add_mul_div_right _ _ hm1,
            Nat.div_eq_of_lt hu1, Nat.div_eq_of_lt hu2, zero_add, zero_add] at hdiv
          exact hdiv
        have hj : j1 = j2 := Prod.ext (Fin.ext (hd 0)) (Prod.ext (Fin.ext (hd 1)) (Fin.ext (hd 2)))
        subst hj; congr 1; funext t; apply Fin.ext; have ht := hval t; omega)
      (fun y hy => by
        have hlt := (Finset.mem_filter.mp hy).2
        let j : Fin z × Fin z × Fin z :=
          (⟨(y 0).val / m, Nat.div_lt_of_lt_mul (by linarith only [hlt 0])⟩,
           ⟨(y 1).val / m, Nat.div_lt_of_lt_mul (by linarith only [hlt 1])⟩,
           ⟨(y 2).val / m, Nat.div_lt_of_lt_mul (by linarith only [hlt 2])⟩)
        let u : X (rectBox (fun _ => m)) := fun t => ⟨(y t).val % m, Nat.mod_lt _ hm1⟩
        exact ⟨⟨j, u⟩, Finset.mem_univ _, funext fun t => ZMod.val_injective _ (by
          dsimp [toX, j, u]
          have hq : (if t = 0 then (y 0).val / m else if t = 1 then (y 1).val / m else (y 2).val / m) = (y t).val / m := by
            fin_cases t <;> rfl
          rw [hq, mul_comm, Nat.div_add_mod, ZMod.val_natCast_of_lt (by have := hlt t; omega)])⟩)
      (fun _ _ => rfl)
  have h2 : (∏ y : Rem, polyF x (ωSite l y.1) α β γ) = ∏ y ∈ Goodᶜ, polyF x (ωSite l y) α β γ :=
    Finset.prod_bij (fun y _ => y.1)
      (fun y _ => Finset.mem_compl.mpr fun h => by
        obtain ⟨t, ht⟩ := y.2; exact absurd ht (not_le.mpr ((Finset.mem_filter.mp h).2 t)))
      (fun _ _ _ _ h => Subtype.ext h)
      (fun y hy => ⟨⟨y, by
        have := Finset.mem_compl.mp hy
        simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_lt] at this
        exact this⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  rw [h1, h2, mul_comm, Finset.prod_compl_mul_prod]

private lemma b2_ball_phase_bd {l m z r p K : ℕ}
    (hzm : z * m + r = l + 3) (hm1 : 1 ≤ m) (hz64 : 64 ≤ z) (hrm : r ≤ m)
    (hstep : 2 * Real.pi * (m : ℝ) / (l + 3 : ℝ) ≤ 1 / 16)
    (deg : Fin z × Fin z × Fin z → ℕ)
    (hdeg_le : ∀ j, deg j ≤ K)
    (hdeg_indep : ∀ j0 j1 j2, deg (j0, j1, j2) = deg (⟨0, by omega⟩, j1, j2))
    {x c0 C0 εh : ℝ} (hc0 : 0 < c0) (hx_lo : c0 ≤ x) (hx_hi : x ≤ 1 / 2)
    (hk_eq : ((V (torus l) - 2 * p : ℕ) : ℝ) = ((V (torus l) - 2 * ∑ j, deg j : ℕ) : ℝ) * (1 - 2 * x))
    (h2d_le : 2 * ∑ j, deg j ≤ V (torus l))
    (hlin_le : 8 * (K : ℝ) * (z : ℝ) ^ 2 * (C0 / Real.sqrt (V (torus l) : ℝ)) ≤ εh / 16)
    (hcub_le : 2 * (V (torus l) : ℝ) * (4 * C0 / Real.sqrt (V (torus l) : ℝ)) ^ 3 / 3 ≤ εh / 16)
    {α β γ : ℝ} (hv_b : vNorm α β ≤ C0 / Real.sqrt (V (torus l) : ℝ))
    (hv_le4 : vNorm α β ≤ 1 / 4)
    (hx0_pos : 0 < Real.cos α * Real.cos β) (hx0_ge : 3 / 4 ≤ Real.cos α * Real.cos β) :
    let ωB : Fin z × Fin z × Fin z → ℂ := fun j =>
      Complex.exp (2 * Real.pi * Complex.I * ((j.1.val * m : ℕ) : ℂ) / ((l + 3 : ℕ) : ℂ))
    let x0 : ℝ := Real.cos α * Real.cos β
    let x3 : ℝ := Real.cos α * Real.sin β
    let r0 : ℝ := Real.sin α
    let yOf : ℂ → ℝ := fun ω => (1 - 2 * x) * x3 - 2 * Real.sqrt (x * (1 - x)) * r0 * (ω.im * Real.cos γ - ω.re * Real.sin γ)
    |-((V (torus l) - 2 * p : ℕ) : ℝ) * Real.arctan (x3 / x0) +
      (∑ y : X (torus l), Real.arctan (yOf (ωSite l y) / x0)) -
      2 * ∑ j, (deg j : ℝ) * Real.arctan (yOf (ωB j) / x0)| ≤ εh / 8 := by
  intro ωB x0 x3 r0 yOf
  set Vn : ℝ := (V (torus l) : ℝ)
  set v : ℝ := vNorm α β
  have hVp : 0 < Vn := by dsimp [Vn]; exact_mod_cast (by simp [V, torus] : 0 < V (torus l))
  have hωB_n : ∀ j, ‖ωB j‖ = 1 := fun j => by
    dsimp [ωB]
    rw [show 2 * Real.pi * Complex.I * ((j.1.val * m : ℕ) : ℂ) / ((l + 3 : ℕ) : ℂ) =
        Complex.I * ((2 * Real.pi * ((j.1.val * m : ℕ) : ℝ) / (l + 3 : ℝ) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal]
  have hlin_eq : -((V (torus l) - 2 * p : ℕ) : ℝ) * (x3 / x0) +
      (∑ y : X (torus l), yOf (ωSite l y) / x0) -
      2 * ∑ j, (deg j : ℝ) * (yOf (ωB j) / x0) =
      (4 * Real.sqrt (x * (1 - x)) * r0 / x0) *
        ∑ j, (deg j : ℝ) * ((ωB j).im * Real.cos γ - (ωB j).re * Real.sin γ) := by
    have hsum_ω := ωSite_sum_zero l
    have hre0 : ∑ y : X (torus l), (ωSite l y).re = 0 := by
      have := congrArg Complex.re hsum_ω; simpa [Complex.re_sum] using this
    have him0 : ∑ y : X (torus l), (ωSite l y).im = 0 := by
      have := congrArg Complex.im hsum_ω; simpa [Complex.im_sum] using this
    have hs1 : ∑ y : X (torus l), yOf (ωSite l y) / x0 = Vn * (1 - 2 * x) * (x3 / x0) := by
      have hr : ∀ y, yOf (ωSite l y) / x0 = (1 - 2 * x) * (x3 / x0) -
          (2 * Real.sqrt (x * (1 - x)) * r0 / x0) * (Real.cos γ * (ωSite l y).im - Real.sin γ * (ωSite l y).re) :=
        fun y => by dsimp [yOf]; ring
      simp_rw [hr, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
        him0, hre0, mul_zero, sub_zero, mul_zero, sub_zero, Finset.sum_const, Finset.card_univ, card_X, nsmul_eq_mul]
      dsimp [Vn]; ring
    have hs2 : ∑ j, (deg j : ℝ) * (yOf (ωB j) / x0) =
        (∑ j, (deg j : ℝ)) * (1 - 2 * x) * (x3 / x0) -
        (2 * Real.sqrt (x * (1 - x)) * r0 / x0) *
          ∑ j, (deg j : ℝ) * ((ωB j).im * Real.cos γ - (ωB j).re * Real.sin γ) := by
      have hr : ∀ j, (deg j : ℝ) * (yOf (ωB j) / x0) =
          (deg j : ℝ) * ((1 - 2 * x) * (x3 / x0)) -
          (2 * Real.sqrt (x * (1 - x)) * r0 / x0) * ((deg j : ℝ) * ((ωB j).im * Real.cos γ - (ωB j).re * Real.sin γ)) :=
        fun j => by dsimp [yOf]; ring
      simp_rw [hr, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]; ring
    rw [hs1, hs2, hk_eq, Nat.cast_sub h2d_le]
    push_cast; ring
  have hlin_bd : |-((V (torus l) - 2 * p : ℕ) : ℝ) * (x3 / x0) +
      (∑ y : X (torus l), yOf (ωSite l y) / x0) -
      2 * ∑ j, (deg j : ℝ) * (yOf (ωB j) / x0)| ≤ εh / 16 := by
    rw [hlin_eq, abs_mul]
    have hsθ : 2 * Real.sqrt (x * (1 - x)) ≤ 1 := by
      nlinarith only [Real.sq_sqrt (by nlinarith only [hc0, hx_lo, hx_hi] : 0 ≤ x * (1 - x)), sq_nonneg (x - 1 / 2)]
    have hr_le : |r0| ≤ v := by
      have : r0 ^ 2 ≤ v ^ 2 := by rw [vNorm_sq]; linarith only [sq_nonneg x3]
      nlinarith only [sq_abs r0, abs_nonneg r0, vNorm_nonneg α β, this]
    have hfac : |4 * Real.sqrt (x * (1 - x)) * r0 / x0| ≤ 4 * v := by
      rw [abs_div, abs_mul, abs_of_pos hx0_pos, abs_of_nonneg (by positivity : 0 ≤ 4 * Real.sqrt (x * (1 - x)))]
      exact (div_le_iff₀ hx0_pos).mpr (by
        have h1 : 4 * Real.sqrt (x * (1 - x)) * |r0| ≤ 2 * v := by nlinarith only [hsθ, hr_le, abs_nonneg r0, vNorm_nonneg α β]
        have h2 : 2 * v ≤ 4 * v * x0 := by change 3 / 4 ≤ x0 at hx0_ge; nlinarith only [hx0_ge, vNorm_nonneg α β]
        exact h1.trans h2)
    have hgeom_bd : |∑ j : Fin z × Fin z × Fin z, (deg j : ℝ) * ((ωB j).im * Real.cos γ - (ωB j).re * Real.sin γ)| ≤
        2 * (K : ℝ) * (z : ℝ) ^ 2 := by
      let c0j : Fin z → ℝ := fun j0 =>
        (Complex.exp (2 * Real.pi * Complex.I * ((j0.val * m : ℕ) : ℂ) / ((l + 3 : ℕ) : ℂ))).im * Real.cos γ -
        (Complex.exp (2 * Real.pi * Complex.I * ((j0.val * m : ℕ) : ℂ) / ((l + 3 : ℕ) : ℂ))).re * Real.sin γ
      have hfact : ∑ j : Fin z × Fin z × Fin z, (deg j : ℝ) * ((ωB j).im * Real.cos γ - (ωB j).re * Real.sin γ) =
          (∑ p12 : Fin z × Fin z, (deg (⟨0, by omega⟩, p12.1, p12.2) : ℝ)) * ∑ j0 : Fin z, c0j j0 := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j0 _ => ?_
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j1 _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j2 _ => by rw [hdeg_indep j0 j1 j2]
      let S0 : ℂ := ∑ j0 : Fin z, Complex.exp (2 * Real.pi * Complex.I * ((j0.val * m : ℕ) : ℂ) / ((l + 3 : ℕ) : ℂ))
      have hS0_le : ‖S0‖ ≤ 2 := cube_base_phase_sum_le hm1 (by omega) hzm
        (by have : 2 * (m : ℝ) ≤ (l + 3 : ℝ) := by
              rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < l + 3))] at hstep
              nlinarith only [hstep, Real.pi_gt_three, Nat.cast_nonneg (α := ℝ) m]
            exact_mod_cast this) hrm
      have hcs_S : |S0.im * Real.cos γ - S0.re * Real.sin γ| ≤ ‖S0‖ := by
        have hsq : (S0.im * Real.cos γ - S0.re * Real.sin γ) ^ 2 ≤ ‖S0‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          nlinarith only [sq_nonneg (S0.re * Real.cos γ + S0.im * Real.sin γ), Real.sin_sq_add_cos_sq γ]
        nlinarith only [sq_abs (S0.im * Real.cos γ - S0.re * Real.sin γ),
          abs_nonneg (S0.im * Real.cos γ - S0.re * Real.sin γ), norm_nonneg S0, hsq]
      have hsum_d : |∑ p12 : Fin z × Fin z, (deg (⟨0, by omega⟩, p12.1, p12.2) : ℝ)| ≤ (K : ℝ) * (z : ℝ) ^ 2 := by
        rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)]
        calc _ ≤ ∑ _p12 : Fin z × Fin z, (K : ℝ) := Finset.sum_le_sum fun p12 _ => by exact_mod_cast hdeg_le _
          _ = (K : ℝ) * (z : ℝ) ^ 2 := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      have hrew : ∑ j0 : Fin z, c0j j0 = S0.im * Real.cos γ - S0.re * Real.sin γ := by
        dsimp [c0j, S0]; rw [Complex.im_sum, Complex.re_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
      rw [hfact, hrew, abs_mul]
      exact (mul_le_mul hsum_d (hcs_S.trans hS0_le) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have h4v_nn : 0 ≤ 4 * v := mul_nonneg (by norm_num) (vNorm_nonneg α β)
    exact (mul_le_mul hfac hgeom_bd (abs_nonneg _) h4v_nn).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv_b (by norm_num)) (by positivity)).trans
        (by linarith only [hlin_le]))
  have hy_bd : ∀ ω : ℂ, ‖ω‖ = 1 → |yOf ω / x0| ≤ 3 * v := fun ω hω => by
    have h1 : |yOf ω| ≤ |x3| + |r0| := by
      dsimp [yOf]; refine (abs_sub _ _).trans ?_
      have hc1 : |(1 - 2 * x) * x3| ≤ |x3| := by
        rw [abs_mul, abs_of_nonneg (by linarith only [hx_hi] : 0 ≤ 1 - 2 * x)]
        nlinarith only [abs_nonneg x3, hx_lo, hc0]
      have hs1 : |2 * Real.sqrt (x * (1 - x)) * r0 * (ω.im * Real.cos γ - ω.re * Real.sin γ)| ≤ |r0| := by
        have hsθ : 2 * Real.sqrt (x * (1 - x)) ≤ 1 := by
          nlinarith only [Real.sq_sqrt (by nlinarith only [hc0, hx_lo, hx_hi] : 0 ≤ x * (1 - x)), sq_nonneg (x - 1 / 2)]
        have hcs : |ω.im * Real.cos γ - ω.re * Real.sin γ| ≤ 1 := by
          have hw1 : ω.re ^ 2 + ω.im ^ 2 = 1 := by
            have := congrArg (· ^ 2) hω
            rwa [one_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq] at this
          have hsq : (ω.im * Real.cos γ - ω.re * Real.sin γ) ^ 2 ≤ 1 := by
            nlinarith only [sq_nonneg (ω.re * Real.cos γ + ω.im * Real.sin γ), Real.sin_sq_add_cos_sq γ, hw1]
          nlinarith only [sq_abs (ω.im * Real.cos γ - ω.re * Real.sin γ),
            abs_nonneg (ω.im * Real.cos γ - ω.re * Real.sin γ), hsq]
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.sqrt (x * (1 - x)))]
        calc _ ≤ (1 * |r0|) * 1 := mul_le_mul (mul_le_mul_of_nonneg_right hsθ (abs_nonneg _)) hcs (abs_nonneg _) (by positivity)
          _ = |r0| := by ring
      linarith only [hc1, hs1]
    have hxr : |x3| + |r0| ≤ 2 * v := by
      have h1' : |x3| ≤ v := by
        have : x3 ^ 2 ≤ v ^ 2 := by rw [vNorm_sq]; linarith only [sq_nonneg r0]
        nlinarith only [sq_abs x3, abs_nonneg x3, vNorm_nonneg α β, this]
      have h2' : |r0| ≤ v := by
        have : r0 ^ 2 ≤ v ^ 2 := by rw [vNorm_sq]; linarith only [sq_nonneg x3]
        nlinarith only [sq_abs r0, abs_nonneg r0, vNorm_nonneg α β, this]
      linarith only [h1', h2']
    rw [abs_div, abs_of_pos hx0_pos, div_le_iff₀ hx0_pos]
    change 3 / 4 ≤ x0 at hx0_ge
    nlinarith only [h1, hxr, hx0_ge, vNorm_nonneg α β]
  have hx3_bd : |x3 / x0| ≤ 3 * v := by
    have h1' : |x3| ≤ v := by
      have : x3 ^ 2 ≤ v ^ 2 := by rw [vNorm_sq]; linarith only [sq_nonneg r0]
      nlinarith only [sq_abs x3, abs_nonneg x3, vNorm_nonneg α β, this]
    rw [abs_div, abs_of_pos hx0_pos, div_le_iff₀ hx0_pos]
    change 3 / 4 ≤ x0 at hx0_ge
    nlinarith only [h1', hx0_ge, vNorm_nonneg α β]
  have hΦ_rw : -((V (torus l) - 2 * p : ℕ) : ℝ) * Real.arctan (x3 / x0) +
        (∑ y : X (torus l), Real.arctan (yOf (ωSite l y) / x0)) -
        2 * ∑ j, (deg j : ℝ) * Real.arctan (yOf (ωB j) / x0) =
      (-((V (torus l) - 2 * p : ℕ) : ℝ) * (x3 / x0) +
        (∑ y, yOf (ωSite l y) / x0) - 2 * ∑ j, (deg j : ℝ) * (yOf (ωB j) / x0)) +
      (-((V (torus l) - 2 * p : ℕ) : ℝ) * (Real.arctan (x3 / x0) - x3 / x0) +
        (∑ y, (Real.arctan (yOf (ωSite l y) / x0) - yOf (ωSite l y) / x0)) -
        2 * ∑ j, (deg j : ℝ) * (Real.arctan (yOf (ωB j) / x0) - yOf (ωB j) / x0)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
  rw [hΦ_rw]; refine (abs_add_le _ _).trans ?_
  have hcub1 : |((V (torus l) - 2 * p : ℕ) : ℝ) * (Real.arctan (x3 / x0) - x3 / x0)| ≤ Vn * (3 * v) ^ 3 / 3 := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hle : ((V (torus l) - 2 * p : ℕ) : ℝ) ≤ Vn := by dsimp [Vn]; exact_mod_cast Nat.sub_le (V (torus l)) (2 * p)
    calc _ ≤ Vn * (|x3 / x0| ^ 3 / 3) := mul_le_mul hle (abs_arctan_sub_self_le _) (abs_nonneg _) hVp.le
      _ ≤ Vn * ((3 * v) ^ 3 / 3) := mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx3_bd 3) (by norm_num)) hVp.le
      _ = _ := by ring
  have hcub2 : |∑ y : X (torus l), (Real.arctan (yOf (ωSite l y) / x0) - yOf (ωSite l y) / x0)| ≤ Vn * (3 * v) ^ 3 / 3 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _y : X (torus l), ((3 * v) ^ 3 / 3) := Finset.sum_le_sum fun y _ =>
          (abs_arctan_sub_self_le _).trans
            (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hy_bd _ (ωSite_norm l y)) 3) (by norm_num))
      _ = Vn * (3 * v) ^ 3 / 3 := by rw [Finset.sum_const, Finset.card_univ, card_X, nsmul_eq_mul]; dsimp [Vn]; ring
  have hcub3 : |2 * ∑ j, (deg j : ℝ) * (Real.arctan (yOf (ωB j) / x0) - yOf (ωB j) / x0)| ≤ 2 * (Vn / 2) * (3 * v) ^ 3 / 3 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hd_le : ∑ j, (deg j : ℝ) ≤ Vn / 2 := by
      have : 2 * (∑ j, (deg j : ℝ)) ≤ Vn := by dsimp [Vn]; exact_mod_cast h2d_le
      linarith only [this]
    have h3v3_nn : 0 ≤ (3 * v) ^ 3 / 3 := div_nonneg (pow_nonneg (mul_nonneg (by norm_num) (vNorm_nonneg α β)) 3) (by norm_num)
    have hs : |∑ j, (deg j : ℝ) * (Real.arctan (yOf (ωB j) / x0) - yOf (ωB j) / x0)| ≤ (Vn / 2) * ((3 * v) ^ 3 / 3) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (by
        calc _ ≤ ∑ j, (deg j : ℝ) * ((3 * v) ^ 3 / 3) := Finset.sum_le_sum fun j _ => by
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
              exact mul_le_mul_of_nonneg_left ((abs_arctan_sub_self_le _).trans
                (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hy_bd _ (hωB_n j)) 3) (by norm_num)))
                (Nat.cast_nonneg _)
          _ = (∑ j, (deg j : ℝ)) * ((3 * v) ^ 3 / 3) := (Finset.sum_mul _ _ _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_right hd_le h3v3_nn)
    linarith only [hs]
  have hcub_tot : Vn * (3 * v) ^ 3 / 3 + Vn * (3 * v) ^ 3 / 3 + 2 * (Vn / 2) * (3 * v) ^ 3 / 3 ≤ εh / 16 := by
    have hv_nn : 0 ≤ v := vNorm_nonneg α β
    have h1 : v ^ 3 ≤ (C0 / Real.sqrt Vn) ^ 3 := pow_le_pow_left₀ hv_nn hv_b 3
    have h2 : Vn * (3 * v) ^ 3 ≤ 2 * Vn * (4 * (C0 / Real.sqrt Vn)) ^ 3 / 3 := by
      have h27 : (27 : ℝ) ≤ 128 / 3 := by norm_num
      have hcoef := mul_le_mul_of_nonneg_right h27 (mul_nonneg hVp.le (pow_nonneg hv_nn 3))
      have hmon := mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 128 / 3) hVp.le)
      linarith only [hcoef, hmon,
        show Vn * (3 * v) ^ 3 = 27 * (Vn * v ^ 3) by ring,
        show (128 / 3 : ℝ) * (Vn * (C0 / Real.sqrt Vn) ^ 3) = 2 * Vn * (4 * (C0 / Real.sqrt Vn)) ^ 3 / 3 by ring]
    rw [show 4 * (C0 / Real.sqrt Vn) = 4 * C0 / Real.sqrt Vn by ring] at h2
    linarith only [h2, hcub_le, show Vn * (3 * v) ^ 3 / 3 + Vn * (3 * v) ^ 3 / 3 + 2 * (Vn / 2) * (3 * v) ^ 3 / 3 = Vn * (3 * v) ^ 3 by ring]
  have ht_all := abs_add_le (-((V (torus l) - 2 * p : ℕ) : ℝ) * (Real.arctan (x3 / x0) - x3 / x0) +
      ∑ y, (Real.arctan (yOf (ωSite l y) / x0) - yOf (ωSite l y) / x0))
    (-(2 * ∑ j, (deg j : ℝ) * (Real.arctan (yOf (ωB j) / x0) - yOf (ωB j) / x0)))
  have ht_all2 := abs_add_le (-((V (torus l) - 2 * p : ℕ) : ℝ) * (Real.arctan (x3 / x0) - x3 / x0))
    (∑ y, (Real.arctan (yOf (ωSite l y) / x0) - yOf (ωSite l y) / x0))
  rw [abs_neg] at ht_all
  rw [neg_mul, abs_neg] at ht_all2
  have ht_sub : -((V (torus l) - 2 * p : ℕ) : ℝ) * (Real.arctan (x3 / x0) - x3 / x0) +
      (∑ y, (Real.arctan (yOf (ωSite l y) / x0) - yOf (ωSite l y) / x0)) -
      2 * ∑ j, (deg j : ℝ) * (Real.arctan (yOf (ωB j) / x0) - yOf (ωB j) / x0) =
    (-((V (torus l) - 2 * p : ℕ) : ℝ) * (Real.arctan (x3 / x0) - x3 / x0) +
      ∑ y, (Real.arctan (yOf (ωSite l y) / x0) - yOf (ωSite l y) / x0)) +
    -(2 * ∑ j, (deg j : ℝ) * (Real.arctan (yOf (ωB j) / x0) - yOf (ωB j) / x0)) := by ring
  rw [ht_sub]
  rw [← neg_mul] at ht_all2
  linarith only [hlin_bd, hcub1, hcub2, hcub3, hcub_tot, ht_all, ht_all2]

private lemma b2_re_exp_mul_ge {Φ0 εh : ℝ} {Zerr : ℂ} (hεh : 0 < εh) (hεh1 : εh ≤ 1 / 4)
    (hΦ0_le : |Φ0| ≤ εh / 8) (hη_prod : ‖Zerr - 1‖ ≤ εh / 4) :
    1 - εh / 2 ≤ (Complex.exp (Complex.I * (Φ0 : ℂ)) * Zerr).re := by
  have hZ_re : 1 - εh / 4 ≤ Zerr.re := by
    have := (abs_le.mp ((Complex.abs_re_le_norm (Zerr - 1)).trans hη_prod)).1
    rw [Complex.sub_re, Complex.one_re] at this; linarith only [this]
  have hZ_im : |Zerr.im| ≤ εh / 4 := by
    simpa [Complex.sub_im] using (Complex.abs_im_le_norm (Zerr - 1)).trans hη_prod
  rw [show Complex.I * (Φ0 : ℂ) = (Φ0 : ℂ) * Complex.I by ring, Complex.exp_mul_I,
    Complex.mul_re, Complex.add_re, Complex.add_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
  have hcos : 1 - εh / 16 ≤ Real.cos Φ0 := by
    have h := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg Φ0) (by linarith only [Real.pi_gt_three, hεh1]) hΦ0_le
    rw [Real.cos_abs] at h
    have hc := Real.one_sub_sq_div_two_le_cos (x := εh / 8)
    nlinarith only [h, hc, hεh, hεh1]
  have hsin : |Real.sin Φ0| ≤ εh / 8 := Real.abs_sin_le_abs.trans hΦ0_le
  have hmul_im : Real.sin Φ0 * Zerr.im ≤ (εh / 8) * (εh / 4) := by
    calc _ ≤ |Real.sin Φ0 * Zerr.im| := le_abs_self _
      _ = |Real.sin Φ0| * |Zerr.im| := abs_mul _ _
      _ ≤ (εh / 8) * (εh / 4) := mul_le_mul hsin hZ_im (abs_nonneg _) (by positivity)
  nlinarith only [hZ_re, hcos, hmul_im, hεh, hεh1]

private lemma b2_ball_amp_sin_ge {l p : ℕ} {x c0 C0 : ℝ} (hc0 : 0 < c0) (hx_lo : c0 ≤ x) (hx_hi : x ≤ 1 / 2)
    (hV_ge2 : 2 ≤ (V (torus l) : ℝ)) (hC0_ge1 : (1 : ℝ) ≤ C0)
    {α β γ : ℝ} (hq : (α, β, γ) ∈ Set.Ioc (0 : ℝ) (Real.pi / 2) ×ˢ (Set.Ioc (-(Real.pi / 2)) (Real.pi / 2) ×ˢ Set.Ioc (0 : ℝ) (2 * Real.pi)))
    (hSin : (α, β, γ) ∈ Set.Ioc (0 : ℝ) (Real.arcsin (1 / (2 * Real.sqrt (V (torus l) : ℝ)))) ×ˢ
      (Set.Ioc (-(Real.arcsin (1 / (2 * Real.sqrt (V (torus l) : ℝ))))) (Real.arcsin (1 / (2 * Real.sqrt (V (torus l) : ℝ)))) ×ˢ
       Set.Ioc (0 : ℝ) (2 * Real.pi))) :
    (1 / 4 : ℝ) ≤ ‖star (su2 α β γ 0 0)‖ ^ (V (torus l) - 2 * p) *
      (∏ y : X (torus l), ‖polyF x (ωSite l y) α β γ‖) := by
  set Vn : ℝ := (V (torus l) : ℝ)
  have hVp : 0 < Vn := by linarith only [hV_ge2]
  have hv2_le : vNorm α β ^ 2 ≤ 1 / (2 * Vn) :=
    (b2_sin_v2_le hVp (by linarith only [hV_ge2]) hC0_ge1 hSin).1
  have h1_sub_ge : Real.exp (-1 / Vn) ≤ 1 - 1 / (2 * Vn) := by
    have hinv : (1 : ℝ) + 1 / Vn ≤ Real.exp (1 / Vn) := by linarith only [Real.add_one_le_exp (1 / Vn)]
    have hprod_ge : 1 ≤ (1 - 1 / (2 * Vn)) * (1 + 1 / Vn) := by
      have h := show (1 - 1 / (2 * Vn)) * (1 + 1 / Vn) - 1 = (1 - 1 / Vn) / (2 * Vn) by field_simp [hVp.ne']; ring
      have hnn : 0 ≤ (1 - 1 / Vn) / (2 * Vn) := div_nonneg (by rw [sub_nonneg, div_le_one hVp]; linarith only [hV_ge2]) (by positivity)
      linarith only [h, hnn]
    rw [show -1 / Vn = -(1 / Vn) by ring, Real.exp_neg]
    calc (Real.exp (1 / Vn))⁻¹ ≤ (1 + 1 / Vn)⁻¹ := inv_anti₀ (by positivity) hinv
      _ ≤ 1 - 1 / (2 * Vn) := (inv_le_iff_one_le_mul₀ (by positivity)).mpr (by linarith only [hprod_ge])
  have ha_ge : Real.exp (-1 / (2 * Vn)) ≤ ‖star (su2 α β γ 0 0)‖ := by
    have hsq : (Real.exp (-1 / (2 * Vn))) ^ 2 ≤ ‖star (su2 α β γ 0 0)‖ ^ 2 := by
      rw [← Real.exp_nat_mul, show (2 : ℕ) * (-1 / (2 * Vn)) = -1 / Vn by ring]
      have ha_sq : 1 - vNorm α β ^ 2 ≤ ‖star (su2 α β γ 0 0)‖ ^ 2 := by
        rw [norm_star]; unfold su2; dsimp [Matrix.of_apply, Matrix.cons_val_zero]
        rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith only [hq.1.1, Real.pi_pos], hq.1.2⟩),
          Complex.norm_exp_I_mul_ofReal, mul_one]
        nlinarith only [vNorm_sq α β, Real.sin_sq_add_cos_sq α, sq_nonneg (Real.cos α * Real.sin β)]
      linarith only [h1_sub_ge, hv2_le, ha_sq]
    nlinarith only [norm_nonneg (star (su2 α β γ 0 0)), Real.exp_pos (-1 / (2 * Vn)), hsq]
  have hp_ge : ∀ y : X (torus l), Real.exp (-1 / (2 * Vn)) ≤ ‖polyF x (ωSite l y) α β γ‖ := fun y => by
    have hsq : (Real.exp (-1 / (2 * Vn))) ^ 2 ≤ ‖polyF x (ωSite l y) α β γ‖ ^ 2 := by
      rw [← Real.exp_nat_mul, show (2 : ℕ) * (-1 / (2 * Vn)) = -1 / Vn by ring]
      have h1 : (Real.cos α * Real.cos β) ^ 2 ≤ ‖polyF x (ωSite l y) α β γ‖ ^ 2 := by
        rw [polyF_norm_sq x (by linarith only [hc0, hx_lo]) (by linarith only [hx_hi]) _ (ωSite_norm l y)]
        linarith only [sq_nonneg ((1 - 2 * x) * Real.cos α * Real.sin β -
          2 * Real.sqrt (x * (1 - x)) * Real.sin α * ((ωSite l y).im * Real.cos γ - (ωSite l y).re * Real.sin γ))]
      linarith only [h1_sub_ge, hv2_le, h1, vNorm_sq_eq α β]
    nlinarith only [norm_nonneg (polyF x (ωSite l y) α β γ), Real.exp_pos (-1 / (2 * Vn)), hsq]
  have hpow1 : Real.exp (-((V (torus l) - 2 * p : ℕ) : ℝ) / (2 * Vn)) ≤
      ‖star (su2 α β γ 0 0)‖ ^ (V (torus l) - 2 * p) :=
    (by rw [← Real.exp_nat_mul]; congr 1; ring :
      Real.exp (-((V (torus l) - 2 * p : ℕ) : ℝ) / (2 * Vn)) = (Real.exp (-1 / (2 * Vn))) ^ (V (torus l) - 2 * p)).le.trans
      (pow_le_pow_left₀ (Real.exp_pos _).le ha_ge _)
  have hpow2 : Real.exp (-Vn / (2 * Vn)) ≤ ∏ y : X (torus l), ‖polyF x (ωSite l y) α β γ‖ := by
    calc Real.exp (-Vn / (2 * Vn))
        = (Real.exp (-1 / (2 * Vn))) ^ (V (torus l)) := by
            rw [← Real.exp_nat_mul]; congr 1; dsimp [Vn]; ring
      _ = ∏ _y : X (torus l), Real.exp (-1 / (2 * Vn)) := by rw [Finset.prod_const, Finset.card_univ, card_X]
      _ ≤ _ := prod_le_prod_nn Finset.univ _ _ (fun _ _ => (Real.exp_pos _).le) fun y _ => hp_ge y
  have hprod_ge : (1 / 4 : ℝ) ≤ Real.exp (-((V (torus l) - 2 * p : ℕ) : ℝ) / (2 * Vn)) * Real.exp (-Vn / (2 * Vn)) := by
    rw [← Real.exp_add]
    have hle : ((V (torus l) - 2 * p : ℕ) : ℝ) ≤ Vn := by dsimp [Vn]; exact_mod_cast Nat.sub_le (V (torus l)) (2 * p)
    have hexp_ge : (-1 : ℝ) ≤ -((V (torus l) - 2 * p : ℕ) : ℝ) / (2 * Vn) + -Vn / (2 * Vn) := by
      rw [← add_div, le_div_iff₀ (by positivity)]; linarith only [hle, hVp]
    have he1 : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos 1) (by linarith only [Real.exp_one_lt_d9])
    exact he1.trans (Real.exp_le_exp.mpr hexp_ge)
  exact hprod_ge.trans (mul_le_mul hpow1 hpow2 (Real.exp_pos _).le (pow_nonneg (norm_nonneg _) _))

private lemma b2_ball_pt {l m z r p K : ℕ}
    (hzm : z * m + r = l + 3) (hm1 : 1 ≤ m) (hz64 : 64 ≤ z) (hrm : r ≤ m)
    (hstep : 2 * Real.pi * (m : ℝ) / (l + 3 : ℝ) ≤ 1 / 16)
    (deg : Fin z × Fin z × Fin z → ℕ)
    (hdeg_le : ∀ j, deg j ≤ K)
    (hdeg_indep : ∀ j0 j1 j2, deg (j0, j1, j2) = deg (⟨0, by omega⟩, j1, j2))
    {x c0 C0 εh : ℝ} (hc0 : 0 < c0) (hx_lo : c0 ≤ x) (hx_hi : x ≤ 1 / 2)
    (hk_eq : ((V (torus l) - 2 * p : ℕ) : ℝ) = ((V (torus l) - 2 * ∑ j, deg j : ℕ) : ℝ) * (1 - 2 * x))
    (h2d_le : 2 * ∑ j, deg j ≤ V (torus l))
    (hεh : 0 < εh) (hεh1 : εh ≤ 1 / 4)
    (hV_ge2 : 2 ≤ (V (torus l) : ℝ))
    (hC0_ge1 : (1 : ℝ) ≤ C0)
    (hC0_le4 : C0 / Real.sqrt (V (torus l) : ℝ) ≤ εh / 16)
    (hlin_le : 8 * (K : ℝ) * (z : ℝ) ^ 2 * (C0 / Real.sqrt (V (torus l) : ℝ)) ≤ εh / 16)
    (hcub_le : 2 * (V (torus l) : ℝ) * (4 * C0 / Real.sqrt (V (torus l) : ℝ)) ^ 3 / 3 ≤ εh / 16)
    (hK_C0_le : 16 * (K : ℝ) * C0 ^ 2 / (m : ℝ) ^ 3 ≤ εh)
    (hη_sum_le : (z : ℝ) ^ 3 * (8 * (K : ℝ) * (1 + 4 * (K : ℝ) * (1 + 4 * max 1 ((256 * ((K : ℝ) + 1) / c0) ^ 2)) ^ K)) *
      (2 * Real.pi * (m : ℝ) / R l) *
      (C0 / Real.sqrt (V (torus l) : ℝ) + (m : ℝ) ^ 3 * (C0 / Real.sqrt (V (torus l) : ℝ)) ^ 2) ≤ εh / 8)
    (hm3_C1 : (m : ℝ) ^ 3 * (C0 / Real.sqrt (V (torus l) : ℝ)) ^ 2 ≤ max 1 ((256 * ((K : ℝ) + 1) / c0) ^ 2))
    (mB : Fin z × Fin z × Fin z → ℝ) (hm_pos : ∀ j, 0 < mB j)
    (Fcube : Fin z × Fin z × Fin z → ℝ → ℝ → ℝ → ℂ)
    (hF_b : ∀ j α β γ, vNorm α β ≤ 1 / 2 →
      ‖Fcube j α β γ -
        (∏ u : X (rectBox (fun _ => m)),
          polyF x (ωSite l (fun t => (((if t = 0 then j.1.val else if t = 1 then j.2.1.val else j.2.2.val) * m + (u t).val : ℕ) : ZMod (l + 3)))) α β γ) *
        (((polyF x (Complex.exp (2 * Real.pi * Complex.I * ((j.1.val * m : ℕ) : ℂ) / ((l + 3 : ℕ) : ℂ))) α β γ) ^ 2)⁻¹) ^ (deg j) *
        (mB j : ℂ)‖ ≤
      (∏ u : X (rectBox (fun _ => m)),
        ‖polyF x (ωSite l (fun t => (((if t = 0 then j.1.val else if t = 1 then j.2.1.val else j.2.2.val) * m + (u t).val : ℕ) : ZMod (l + 3)))) α β γ‖) *
        (8 * (K : ℝ) * (2 * Real.pi * (m : ℝ) / R l) *
          (vNorm α β + (K : ℝ) * (4 * (m : ℝ) ^ 3 * vNorm α β ^ 2) * (1 + 4 * (m : ℝ) ^ 3 * vNorm α β ^ 2) ^ K)) * mB j)
    {q : ℝ × ℝ × ℝ}
    (hq : q ∈ Set.Ioc (0 : ℝ) (Real.pi / 2) ×ˢ (Set.Ioc (-(Real.pi / 2)) (Real.pi / 2) ×ˢ Set.Ioc (0 : ℝ) (2 * Real.pi)))
    (hv_b : vNorm q.1 q.2.1 ≤ C0 / Real.sqrt (V (torus l) : ℝ)) :
    let toX : Fin z × Fin z × Fin z → X (rectBox (fun _ => m)) → X (torus l) :=
      fun ⟨j0, j1, j2⟩ u t =>
        (((if t = 0 then j0.val else if t = 1 then j1.val else j2.val) * m + (u t).val : ℕ) : ZMod (l + 3))
    let Rem := {y : X (torus l) // ∃ t : Fin 3, z * m ≤ (y t).val}
    let mTot : ℝ := ∏ j, mB j
    let Frem : ℝ → ℝ → ℝ → ℂ := fun a b c => ∏ y : Rem, polyF x (ωSite l y.1) a b c
    let Gall : ℝ → ℝ → ℝ → ℂ := fun a b c =>
      (star (su2 a b c 0 0)) ^ (V (torus l) - 2 * p) * (∏ j, Fcube j a b c) * Frem a b c
    (‖star (su2 q.1 q.2.1 q.2.2 0 0)‖ ^ (V (torus l) - 2 * p) *
        (∏ y : X (torus l), ‖polyF x (ωSite l y) q.1 q.2.1 q.2.2‖) * mTot ≤
      (1 + εh) * (Gall q.1 q.2.1 q.2.2).re ∧
      ‖(∏ j, Fcube j q.1 q.2.1 q.2.2) * Frem q.1 q.2.1 q.2.2‖ ≤
        (1 + εh) * (∏ y : X (torus l), ‖polyF x (ωSite l y) q.1 q.2.1 q.2.2‖) * mTot ∧
      (∀ j, (1 - εh) * (∏ u, ‖polyF x (ωSite l (toX j u)) q.1 q.2.1 q.2.2‖) * mB j ≤ ‖Fcube j q.1 q.2.1 q.2.2‖ ∧
            ‖Fcube j q.1 q.2.1 q.2.2‖ ≤ (1 + εh) * (∏ u, ‖polyF x (ωSite l (toX j u)) q.1 q.2.1 q.2.2‖) * mB j) ∧
      (∀ y : X (torus l), 1 - εh ≤ ‖polyF x (ωSite l y) q.1 q.2.1 q.2.2‖)) ∧
    (q ∈ Set.Ioc (0 : ℝ) (Real.arcsin (1 / (2 * Real.sqrt (V (torus l) : ℝ)))) ×ˢ
        (Set.Ioc (-(Real.arcsin (1 / (2 * Real.sqrt (V (torus l) : ℝ))))) (Real.arcsin (1 / (2 * Real.sqrt (V (torus l) : ℝ)))) ×ˢ
         Set.Ioc (0 : ℝ) (2 * Real.pi)) →
      (1 / 8 : ℝ) * mTot ≤ (Gall q.1 q.2.1 q.2.2).re) := by
  intro toX Rem mTot Frem Gall
  rcases q with ⟨α, β, γ⟩
  set Vn : ℝ := (V (torus l) : ℝ)
  set C1 : ℝ := max 1 ((256 * ((K : ℝ) + 1) / c0) ^ 2)
  set A1 : ℝ := 8 * (K : ℝ) * (1 + 4 * (K : ℝ) * (1 + 4 * C1) ^ K)
  set δB : ℝ := 2 * Real.pi * (m : ℝ) / R l
  set v : ℝ := vNorm α β
  have hVp : 0 < Vn := by linarith only [hV_ge2]
  have hR_eq : R l = ((l + 3 : ℕ) : ℝ) := by unfold R; push_cast; ring
  have hδB_nn : 0 ≤ δB := by dsimp [δB]; have := R_pos l; positivity
  have hmTot_pos : 0 < mTot := Finset.prod_pos fun j _ => hm_pos j
  have hv_le4 : v ≤ 1 / 4 := hv_b.trans (hC0_le4.trans (by linarith only [hεh1]))
  have hv_le2 : v ≤ 1 / 2 := by linarith only [hv_le4]
  set x0 : ℝ := Real.cos α * Real.cos β
  set x3 : ℝ := Real.cos α * Real.sin β
  set r0 : ℝ := Real.sin α
  have hx0_nn : 0 ≤ x0 := mul_nonneg
    (Real.cos_nonneg_of_mem_Icc ⟨by linarith only [hq.1.1, Real.pi_pos], hq.1.2⟩)
    (Real.cos_nonneg_of_mem_Icc ⟨hq.2.1.1.le, hq.2.1.2⟩)
  have hx0_ge : 3 / 4 ≤ x0 := by
    have := vNorm_sq_eq α β; nlinarith only [hv_le4, vNorm_nonneg α β, hx0_nn, this]
  have hx0_pos : 0 < x0 := by linarith only [hx0_ge]
  let ωB : Fin z × Fin z × Fin z → ℂ := fun j =>
    Complex.exp (2 * Real.pi * Complex.I * ((j.1.val * m : ℕ) : ℂ) / ((l + 3 : ℕ) : ℂ))
  have hωB_n : ∀ j, ‖ωB j‖ = 1 := fun j => by
    dsimp [ωB]
    rw [show 2 * Real.pi * Complex.I * ((j.1.val * m : ℕ) : ℂ) / ((l + 3 : ℕ) : ℂ) =
        Complex.I * ((2 * Real.pi * ((j.1.val * m : ℕ) : ℝ) / (l + 3 : ℝ) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal]
  have hph_bd : ∀ j, 1 ≤ ‖(((polyF x (ωB j) α β γ) ^ 2)⁻¹) ^ (deg j)‖ ∧
      ‖(((polyF x (ωB j) α β γ) ^ 2)⁻¹) ^ (deg j)‖ ≤ Real.exp (2 * (deg j : ℝ) * v ^ 2) :=
    fun j => ph_inv_bd (by linarith only [hc0, hx_lo]) (by linarith only [hx_hi]) (hωB_n j) (deg j) hv_le2
  let paJ : Fin z × Fin z × Fin z → ℂ := fun j => ∏ u, polyF x (ωSite l (toX j u)) α β γ
  let phB : Fin z × Fin z × Fin z → ℂ := fun j => (((polyF x (ωB j) α β γ) ^ 2)⁻¹) ^ (deg j)
  let ηJ : Fin z × Fin z × Fin z → ℂ := fun j => Fcube j α β γ / (paJ j * phB j * (mB j : ℂ)) - 1
  have hpaJ_ne : ∀ j, paJ j ≠ 0 := fun j => Finset.prod_ne_zero_iff.mpr fun u _ h => by
    have hge := polyF_norm_ge_half (x := x) (γ := γ) (by linarith only [hc0, hx_lo]) (by linarith only [hx_hi]) (ωSite_norm l (toX j u)) hv_le2
    rw [h, norm_zero] at hge; linarith only [hge]
  have hphB_lo : ∀ j, 1 ≤ ‖phB j‖ := fun j => (hph_bd j).1
  have hphB_ne : ∀ j, phB j ≠ 0 := fun j h => by have := hphB_lo j; rw [h, norm_zero] at this; linarith only [this]
  have hprod_one_le : ∀ (s : Finset (Fin z × Fin z × Fin z)), 1 ≤ ∏ i ∈ s, ‖phB i‖ := fun s =>
    Finset.induction_on s (by simp) fun a s ha ih => by
      rw [Finset.prod_insert ha]; nlinarith only [hphB_lo a, ih]
  have hprod_phB_ge : 1 ≤ ∏ j, ‖phB j‖ := hprod_one_le Finset.univ
  have hprod_phB_le : ∏ j, ‖phB j‖ ≤ 1 + εh / 4 := by
    have hzm_r : (z : ℝ) * (m : ℝ) ≤ R l := by
      have h1 : z * m ≤ l + 3 := by omega
      have h2 : ((z * m : ℕ) : ℝ) ≤ ((l + 3 : ℕ) : ℝ) := by exact_mod_cast h1
      have hR' : R l = ((l + 3 : ℕ) : ℝ) := hR_eq
      rw [hR']; simpa only [Nat.cast_mul] using h2
    have hz3m3 : (z : ℝ) ^ 3 * (m : ℝ) ^ 3 ≤ Vn := by
      dsimp [Vn]; rw [Conjectures.EdgePublic.FerroSingleDeficitEntropy.V_eq_R_pow l]
      have := pow_le_pow_left₀ (by positivity) hzm_r 3; rwa [mul_pow] at this
    have hsum_deg : ∑ j : Fin z × Fin z × Fin z, 2 * (deg j : ℝ) * v ^ 2 ≤ εh / 8 := by
      have hsd : ∑ j : Fin z × Fin z × Fin z, (deg j : ℝ) ≤ (z : ℝ) ^ 3 * (K : ℝ) := by
        calc _ ≤ ∑ _j : Fin z × Fin z × Fin z, (K : ℝ) := Finset.sum_le_sum fun j _ => by exact_mod_cast hdeg_le j
          _ = (z : ℝ) ^ 3 * (K : ℝ) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
                push_cast; ring
      have hv2 : v ^ 2 ≤ C0 ^ 2 / Vn := by
        have := pow_le_pow_left₀ (vNorm_nonneg α β) hv_b 2
        rwa [div_pow, Real.sq_sqrt hVp.le] at this
      have hstep1 : 2 * (K : ℝ) * (z : ℝ) ^ 3 * (C0 ^ 2 / Vn) ≤ 2 * (K : ℝ) * C0 ^ 2 / (m : ℝ) ^ 3 := by
        have hm3p : (0 : ℝ) < (m : ℝ) ^ 3 := by exact_mod_cast Nat.pow_pos hm1 (n := 3)
        rw [mul_div_assoc', div_le_div_iff₀ hVp hm3p]
        have hkc_nn : 0 ≤ 2 * (K : ℝ) * C0 ^ 2 := by positivity
        nlinarith only [hz3m3, hkc_nn]
      calc _ = 2 * (∑ j, (deg j : ℝ)) * v ^ 2 := by rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ ≤ 2 * ((z : ℝ) ^ 3 * (K : ℝ)) * (C0 ^ 2 / Vn) := by
              have := mul_le_mul hsd hv2 (sq_nonneg v) (by positivity); linarith only [this]
        _ = 2 * (K : ℝ) * (z : ℝ) ^ 3 * (C0 ^ 2 / Vn) := by ring
        _ ≤ 2 * (K : ℝ) * C0 ^ 2 / (m : ℝ) ^ 3 := hstep1
        _ = (16 * (K : ℝ) * C0 ^ 2 / (m : ℝ) ^ 3) / 8 := by ring
        _ ≤ εh / 8 := by linarith only [hK_C0_le]
    have hpr_exp : ∏ j, ‖phB j‖ ≤ Real.exp (∑ j, 2 * (deg j : ℝ) * v ^ 2) := by
      rw [Real.exp_sum]
      exact prod_le_prod_nn Finset.univ _ _ (fun _ _ => norm_nonneg _) fun j _ => (hph_bd j).2
    refine hpr_exp.trans ((Real.exp_le_exp.mpr hsum_deg).trans ?_)
    have hneg : 1 - εh / 8 ≤ Real.exp (-(εh / 8)) := by linarith only [Real.add_one_le_exp (-(εh / 8))]
    rw [show Real.exp (εh / 8) = (Real.exp (-(εh / 8)))⁻¹ by rw [Real.exp_neg, inv_inv]]
    exact (inv_anti₀ (by linarith only [hεh1]) hneg).trans ((inv_le_iff_one_le_mul₀ (by linarith only [hεh1])).mpr (by nlinarith only [hεh, hεh1]))
  have hphB_hi1 : ∀ j, ‖phB j‖ ≤ 1 + εh / 4 := fun j => by
    have hsplit : ∏ i, ‖phB i‖ = ‖phB j‖ * ∏ i ∈ Finset.univ.erase j, ‖phB i‖ :=
      (Finset.mul_prod_erase Finset.univ (fun i => ‖phB i‖) (Finset.mem_univ j)).symm
    nlinarith only [hprod_phB_le, hsplit, hprod_one_le (Finset.univ.erase j), hphB_lo j]
  have hη_le : ∀ j, ‖ηJ j‖ ≤ A1 * δB * (v + (m : ℝ) ^ 3 * v ^ 2) := fun j => by
    have hden_ne : paJ j * phB j * (mB j : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (hpaJ_ne j) (hphB_ne j)) (by exact_mod_cast (hm_pos j).ne')
    have hrew : ηJ j = (Fcube j α β γ - paJ j * phB j * (mB j : ℂ)) / (paJ j * phB j * (mB j : ℂ)) := by
      dsimp [ηJ]; rw [div_sub_one hden_ne]
    rw [hrew, norm_div, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (hm_pos j).le, norm_prod]
    have hb := hF_b j α β γ hv_le2
    have hdn_pos : 0 < (∏ u, ‖polyF x (ωSite l (toX j u)) α β γ‖) * mB j :=
      mul_pos (Finset.prod_pos fun u _ => lt_of_lt_of_le (by norm_num)
        (polyF_norm_ge_half (x := x) (γ := γ) (by linarith only [hc0, hx_lo]) (by linarith only [hx_hi]) (ωSite_norm l (toX j u)) hv_le2)) (hm_pos j)
    have hdn_ge : (∏ u, ‖polyF x (ωSite l (toX j u)) α β γ‖) * mB j ≤
        (∏ u, ‖polyF x (ωSite l (toX j u)) α β γ‖) * ‖phB j‖ * mB j := by
      nlinarith only [hphB_lo j, hdn_pos]
    have hm3v2 : (m : ℝ) ^ 3 * v ^ 2 ≤ C1 := by
      have hv2 : v ^ 2 ≤ (C0 / Real.sqrt Vn) ^ 2 := pow_le_pow_left₀ (vNorm_nonneg α β) hv_b 2
      exact (mul_le_mul_of_nonneg_left hv2 (pow_nonneg (Nat.cast_nonneg m) 3)).trans hm3_C1
    exact (div_le_div_of_nonneg_left (norm_nonneg _) hdn_pos hdn_ge).trans ((div_le_iff₀ hdn_pos).mpr (by
      rw [show A1 * δB * (v + (m : ℝ) ^ 3 * v ^ 2) * ((∏ u, ‖polyF x (ωSite l (toX j u)) α β γ‖) * mB j) =
          (∏ u, ‖polyF x (ωSite l (toX j u)) α β γ‖) * (A1 * δB * (v + (m : ℝ) ^ 3 * v ^ 2)) * mB j by ring]
      refine hb.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _)) (hm_pos j).le)
      dsimp only [A1]
      change 8 * (K : ℝ) * δB * (v + (K : ℝ) * (4 * (m : ℝ) ^ 3 * v ^ 2) * (1 + 4 * (m : ℝ) ^ 3 * v ^ 2) ^ K) ≤
        8 * (K : ℝ) * (1 + 4 * (K : ℝ) * (1 + 4 * C1) ^ K) * δB * (v + (m : ℝ) ^ 3 * v ^ 2)
      have hv_nn : 0 ≤ v := vNorm_nonneg α β
      have hm3v2_nn : 0 ≤ (m : ℝ) ^ 3 * v ^ 2 := mul_nonneg (pow_nonneg (Nat.cast_nonneg m) 3) (sq_nonneg v)
      have hpK : (1 + 4 * (m : ℝ) ^ 3 * v ^ 2) ^ K ≤ (1 + 4 * C1) ^ K :=
        pow_le_pow_left₀ (by linarith only [hm3v2_nn]) (by linarith only [hm3v2]) K
      have hmid : v + (K : ℝ) * (4 * (m : ℝ) ^ 3 * v ^ 2) * (1 + 4 * (m : ℝ) ^ 3 * v ^ 2) ^ K ≤
          (1 + 4 * (K : ℝ) * (1 + 4 * C1) ^ K) * (v + (m : ℝ) ^ 3 * v ^ 2) := by
        have h1 : (K : ℝ) * (4 * (m : ℝ) ^ 3 * v ^ 2) * (1 + 4 * (m : ℝ) ^ 3 * v ^ 2) ^ K ≤
            4 * (K : ℝ) * (1 + 4 * C1) ^ K * ((m : ℝ) ^ 3 * v ^ 2) := by
          have hm1' := mul_le_mul_of_nonneg_left hpK
            (mul_nonneg (Nat.cast_nonneg (α := ℝ) K) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hm3v2_nn))
          linarith only [hm1',
            show (K : ℝ) * (4 * (m : ℝ) ^ 3 * v ^ 2) * (1 + 4 * C1) ^ K =
              4 * (K : ℝ) * (1 + 4 * C1) ^ K * ((m : ℝ) ^ 3 * v ^ 2) by ring]
        have hKC_nn : 0 ≤ 4 * (K : ℝ) * (1 + 4 * C1) ^ K :=
          mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (Nat.cast_nonneg (α := ℝ) K))
            (pow_nonneg (by linarith only [le_max_left (1 : ℝ) ((256 * ((K : ℝ) + 1) / c0) ^ 2)] : 0 ≤ 1 + 4 * C1) K)
        have hmul_v : 0 ≤ 4 * (K : ℝ) * (1 + 4 * C1) ^ K * v := mul_nonneg hKC_nn hv_nn
        linarith only [h1, hmul_v, hm3v2_nn]
      have hmul := mul_le_mul_of_nonneg_left hmid
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (Nat.cast_nonneg (α := ℝ) K)) hδB_nn)
      linarith only [hmul,
        show 8 * (K : ℝ) * (1 + 4 * (K : ℝ) * (1 + 4 * C1) ^ K) * δB * (v + (m : ℝ) ^ 3 * v ^ 2) =
          8 * (K : ℝ) * δB * ((1 + 4 * (K : ℝ) * (1 + 4 * C1) ^ K) * (v + (m : ℝ) ^ 3 * v ^ 2)) by ring]))
  have hη_sum : ∑ j, ‖ηJ j‖ ≤ εh / 8 := by
    calc _ ≤ ∑ _j : Fin z × Fin z × Fin z, (A1 * δB * (C0 / Real.sqrt Vn + (m : ℝ) ^ 3 * (C0 / Real.sqrt Vn) ^ 2)) :=
            Finset.sum_le_sum fun j _ => (hη_le j).trans (mul_le_mul_of_nonneg_left (by
              have h2 : v ^ 2 ≤ (C0 / Real.sqrt Vn) ^ 2 := pow_le_pow_left₀ (vNorm_nonneg α β) hv_b 2
              have h3 := mul_le_mul_of_nonneg_left h2 (pow_nonneg (Nat.cast_nonneg m) 3)
              linarith only [hv_b, h3]) (by positivity))
      _ = (z : ℝ) ^ 3 * A1 * δB * (C0 / Real.sqrt Vn + (m : ℝ) ^ 3 * (C0 / Real.sqrt Vn) ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
      _ ≤ εh / 8 := hη_sum_le
  have hη_prod : ‖(∏ j, (1 + ηJ j)) - 1‖ ≤ εh / 4 :=
    (prod_one_add_sub_one_le Finset.univ ηJ (by linarith only [hη_sum, hεh1])).trans (by linarith only [hη_sum])
  set Zerr : ℂ := ∏ j, (1 + ηJ j)
  have hF_rw : ∀ j, Fcube j α β γ = paJ j * phB j * (mB j : ℂ) * (1 + ηJ j) := fun j => by
    have hden_ne : paJ j * phB j * (mB j : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (hpaJ_ne j) (hphB_ne j)) (by exact_mod_cast (hm_pos j).ne')
    dsimp [ηJ]; rw [add_sub_cancel, mul_div_cancel₀ _ hden_ne]
  have hprod_F : (∏ j, Fcube j α β γ) * Frem α β γ =
      (∏ y : X (torus l), polyF x (ωSite l y) α β γ) * (∏ j, phB j) * (mTot : ℂ) * Zerr := by
    have hpart := b2_ball_prod_part hzm hm1 α β γ (x := x)
    simp_rw [hF_rw, Finset.prod_mul_distrib]
    have hm_c : (∏ j, (mB j : ℂ)) = (mTot : ℂ) := by dsimp [mTot]; push_cast; rfl
    rw [hm_c, show (∏ j, paJ j) * (∏ j, phB j) * (mTot : ℂ) * Zerr * Frem α β γ =
        ((∏ j, paJ j) * Frem α β γ) * (∏ j, phB j) * (mTot : ℂ) * Zerr by ring, hpart]
  let yOf : ℂ → ℝ := fun ω => (1 - 2 * x) * x3 - 2 * Real.sqrt (x * (1 - x)) * r0 * (ω.im * Real.cos γ - ω.re * Real.sin γ)
  have hpol : ∀ ω : ℂ, ‖ω‖ = 1 → polyF x ω α β γ =
      (‖polyF x ω α β γ‖ : ℂ) * Complex.exp (Complex.I * (Real.arctan (yOf ω / x0) : ℂ)) := fun ω hω => by
    have heq : polyF x ω α β γ = (x0 : ℂ) + (yOf ω : ℂ) * Complex.I := by
      rw [polyF_eq x (by linarith only [hc0, hx_lo]) (by linarith only [hx_hi]) ω hω]; dsimp [yOf, x0, x3, r0]; push_cast; ring
    have hc := complex_eq_norm_mul_exp_arctan x0 (yOf ω) hx0_pos
    rw [mul_comm Complex.I (yOf ω : ℂ)] at hc
    rw [heq, hc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Complex.norm_exp_I_mul_ofReal, mul_one]
  have ha_pol : star (su2 α β γ 0 0) =
      (‖star (su2 α β γ 0 0)‖ : ℂ) * Complex.exp (Complex.I * (-(Real.arctan (x3 / x0)) : ℂ)) := by
    have ha_eq : (starRingEnd ℂ) (su2 α β γ 0 0) = (x0 : ℂ) + ((-x3 : ℝ) : ℂ) * Complex.I := by
      unfold su2; dsimp [Matrix.of_apply, Matrix.cons_val_zero]
      rw [map_mul, Complex.conj_ofReal,
        show Complex.I * (β : ℂ) = (β : ℂ) * Complex.I by ring, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, map_add, map_mul,
        Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
      dsimp [x0, x3]; push_cast; ring
    have hc := complex_eq_norm_mul_exp_arctan x0 (-x3) hx0_pos
    rw [mul_comm Complex.I ((-x3 : ℝ) : ℂ)] at hc
    rw [Complex.star_def, ha_eq, hc, neg_div, Real.arctan_neg, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp_I_mul_ofReal, mul_one, Complex.ofReal_neg]
  have hphB_pol : ∀ j, phB j = ((‖phB j‖ : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((-2 * (deg j : ℝ) * Real.arctan (yOf (ωB j) / x0) : ℝ) : ℂ)) := fun j => by
    dsimp [phB]; rw [hpol (ωB j) (hωB_n j)]
    rw [mul_pow, ← Complex.exp_nat_mul, mul_inv, ← Complex.exp_neg, mul_pow, ← Complex.exp_nat_mul]
    congr 1
    · rw [norm_mul, norm_pow, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        show ((deg j : ℕ) : ℂ) * -((2 : ℕ) * (Complex.I * (Real.arctan (yOf (ωB j) / x0) : ℂ))) =
          Complex.I * ((-2 * (deg j : ℝ) * Real.arctan (yOf (ωB j) / x0) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp_I_mul_ofReal, mul_one]
      push_cast; rfl
    · congr 1; push_cast; ring
  let Φ0 : ℝ := -((V (torus l) - 2 * p : ℕ) : ℝ) * Real.arctan (x3 / x0) +
    (∑ y : X (torus l), Real.arctan (yOf (ωSite l y) / x0)) -
    2 * ∑ j, (deg j : ℝ) * Real.arctan (yOf (ωB j) / x0)
  have hGall_pol : Gall α β γ =
      ((‖star (su2 α β γ 0 0)‖ ^ (V (torus l) - 2 * p) *
        (∏ y : X (torus l), ‖polyF x (ωSite l y) α β γ‖) * (∏ j, ‖phB j‖) * mTot : ℝ) : ℂ) *
      (Complex.exp (Complex.I * (Φ0 : ℂ)) * Zerr) := by
    have ha_pow : (star (su2 α β γ 0 0)) ^ (V (torus l) - 2 * p) =
        ((‖star (su2 α β γ 0 0)‖ : ℝ) : ℂ) ^ (V (torus l) - 2 * p) *
        Complex.exp (((V (torus l) - 2 * p : ℕ) : ℂ) * (Complex.I * (-(Real.arctan (x3 / x0)) : ℂ))) := by
      conv_lhs => arg 1; rw [ha_pol]
      rw [mul_pow, ← Complex.exp_nat_mul]
    dsimp [Gall]
    rw [mul_assoc ((starRingEnd ℂ) (su2 α β γ 0 0) ^ (V (torus l) - 2 * p)), hprod_F, ← Complex.star_def, ha_pow]
    have hpy : ∏ y : X (torus l), polyF x (ωSite l y) α β γ =
        ((∏ y, ‖polyF x (ωSite l y) α β γ‖ : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((∑ y, Real.arctan (yOf (ωSite l y) / x0) : ℝ) : ℂ)) := by
      conv_lhs => arg 2; ext y; rw [hpol (ωSite l y) (ωSite_norm l y)]
      rw [Finset.prod_mul_distrib, ← Complex.exp_sum]; push_cast; congr 2
      rw [Finset.mul_sum]
    have hpB : ∏ j, phB j = ((∏ j, ‖phB j‖ : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((-2 * ∑ j, (deg j : ℝ) * Real.arctan (yOf (ωB j) / x0) : ℝ) : ℂ)) := by
      conv_lhs => arg 2; ext j; rw [hphB_pol j]
      rw [Finset.prod_mul_distrib, ← Complex.exp_sum]; push_cast; congr 2
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hpy, hpB]
    have he : Complex.exp (((V (torus l) - 2 * p : ℕ) : ℂ) * (Complex.I * (-(Real.arctan (x3 / x0)) : ℂ))) *
        Complex.exp (Complex.I * ((∑ y, Real.arctan (yOf (ωSite l y) / x0) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((-2 * ∑ j, (deg j : ℝ) * Real.arctan (yOf (ωB j) / x0) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (Φ0 : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; dsimp [Φ0]; push_cast; ring
    rw [← he]
    push_cast; ring
  have hΦ0_le : |Φ0| ≤ εh / 8 :=
    b2_ball_phase_bd hzm hm1 hz64 hrm hstep deg hdeg_le hdeg_indep hc0 hx_lo hx_hi hk_eq h2d_le hlin_le hcub_le hv_b hv_le4 hx0_pos hx0_ge
  have hre_ph : 1 - εh / 2 ≤ (Complex.exp (Complex.I * (Φ0 : ℂ)) * Zerr).re :=
    b2_re_exp_mul_ge hεh hεh1 hΦ0_le hη_prod
  have hre_ph_half : 1 / 2 ≤ (Complex.exp (Complex.I * (Φ0 : ℂ)) * Zerr).re := by linarith only [hre_ph, hεh1]
  have hamp_nn : 0 ≤ ‖star (su2 α β γ 0 0)‖ ^ (V (torus l) - 2 * p) *
      (∏ y : X (torus l), ‖polyF x (ωSite l y) α β γ‖) * mTot :=
    mul_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)) hmTot_pos.le
  rw [hGall_pol, Complex.re_ofReal_mul]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun hSin => ?_⟩
  · have h1 : (1 - εh / 2) * (1 + εh) ≥ 1 := by nlinarith only [hεh, hεh1]
    calc _ = 1 * (‖star (su2 α β γ 0 0)‖ ^ (V (torus l) - 2 * p) *
            (∏ y : X (torus l), ‖polyF x (ωSite l y) α β γ‖) * mTot) := (one_mul _).symm
      _ ≤ ((1 - εh / 2) * (1 + εh)) * _ := mul_le_mul_of_nonneg_right h1 hamp_nn
      _ ≤ ((Complex.exp (Complex.I * (Φ0 : ℂ)) * Zerr).re * (1 + εh)) *
            ((∏ j, ‖phB j‖) * (‖star (su2 α β γ 0 0)‖ ^ (V (torus l) - 2 * p) *
              (∏ y : X (torus l), ‖polyF x (ωSite l y) α β γ‖) * mTot)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hre_ph (by linarith only [hεh]))
              (by nlinarith only [hprod_phB_ge, hamp_nn]) hamp_nn (by nlinarith only [hre_ph_half, hεh])
      _ = _ := by ring
  · rw [hprod_F, norm_mul, norm_mul, norm_mul, norm_prod,
      Complex.norm_real, Real.norm_of_nonneg hmTot_pos.le]
    have hZn : ‖Zerr‖ ≤ 1 + εh / 4 := by
      have := norm_sub_norm_le Zerr 1; rw [norm_one] at this; linarith only [this, hη_prod]
    have hp_nn : 0 ≤ (∏ y : X (torus l), ‖polyF x (ωSite l y) α β γ‖) * mTot :=
      mul_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _) hmTot_pos.le
    have hcomb : (∏ j, ‖phB j‖) * ‖Zerr‖ ≤ 1 + εh := by
      nlinarith only [hprod_phB_le, hZn, hεh, hεh1, hprod_phB_ge, norm_nonneg Zerr]
    have hmul := mul_le_mul_of_nonneg_right hcomb hp_nn
    have hrew_l : (∏ y : X (torus l), ‖polyF x (ωSite l y) α β γ‖) * ‖∏ j, phB j‖ * mTot * ‖Zerr‖ =
        ((∏ j, ‖phB j‖) * ‖Zerr‖) * ((∏ y : X (torus l), ‖polyF x (ωSite l y) α β γ‖) * mTot) := by
      have hp_eq : ‖∏ j, phB j‖ = ∏ j, ‖phB j‖ := norm_prod Finset.univ phB
      rw [hp_eq]; ring
    linarith only [hmul, hrew_l]
  · intro j
    have hηj : ‖ηJ j‖ ≤ εh / 8 :=
      (Finset.single_le_sum (fun i _ => norm_nonneg (ηJ i)) (Finset.mem_univ j)).trans hη_sum
    have hnF : ‖Fcube j α β γ‖ = (∏ u, ‖polyF x (ωSite l (toX j u)) α β γ‖) * mB j * (‖phB j‖ * ‖1 + ηJ j‖) := by
      rw [hF_rw j, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hm_pos j).le, norm_prod]; ring
    have hlo1 : 1 - εh ≤ ‖1 + ηJ j‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-ηJ j)
      rw [norm_one, norm_neg, sub_neg_eq_add] at this; linarith only [this, hηj, hεh]
    have hhi1 : ‖1 + ηJ j‖ ≤ 1 + εh / 8 := (norm_add_le 1 (ηJ j)).trans (by rw [norm_one]; linarith only [hηj])
    have hpa_nn : 0 ≤ (∏ u, ‖polyF x (ωSite l (toX j u)) α β γ‖) * mB j :=
      mul_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _) (hm_pos j).le
    rw [hnF]
    have hflo : 1 - εh ≤ ‖phB j‖ * ‖1 + ηJ j‖ := by nlinarith only [hlo1, hphB_lo j, hεh1]
    have hfhi : ‖phB j‖ * ‖1 + ηJ j‖ ≤ 1 + εh := by nlinarith only [hhi1, hphB_hi1 j, hεh, hεh1, hphB_lo j, norm_nonneg (1 + ηJ j)]
    exact ⟨by linarith only [mul_le_mul_of_nonneg_left hflo hpa_nn], by linarith only [mul_le_mul_of_nonneg_left hfhi hpa_nn]⟩
  · intro y
    have hsub := polyF_sub_one_le (x := x) (by linarith only [hc0, hx_lo]) (by linarith only [hx_hi]) (ωSite_norm l y)
      (Real.cos_nonneg_of_mem_Icc ⟨by linarith only [hq.1.1, Real.pi_pos], hq.1.2⟩)
      (Real.cos_nonneg_of_mem_Icc ⟨hq.2.1.1.le, hq.2.1.2⟩) γ
    have h1 := norm_sub_norm_le (1 : ℂ) (1 - polyF x (ωSite l y) α β γ)
    rw [norm_one, show (1 : ℂ) - (1 - polyF x (ωSite l y) α β γ) = polyF x (ωSite l y) α β γ by ring,
      norm_sub_rev] at h1
    linarith only [h1, hsub, hv_b, hC0_le4, hεh]
  · have hamp_ge : (1 / 4 : ℝ) * mTot ≤
        ‖star (su2 α β γ 0 0)‖ ^ (V (torus l) - 2 * p) *
          (∏ y : X (torus l), ‖polyF x (ωSite l y) α β γ‖) * mTot :=
      mul_le_mul_of_nonneg_right (b2_ball_amp_sin_ge hc0 hx_lo hx_hi hV_ge2 hC0_ge1 hq hSin) hmTot_pos.le
    have h1 : (1 / 8 : ℝ) * mTot ≤
        (‖star (su2 α β γ 0 0)‖ ^ (V (torus l) - 2 * p) *
          (∏ y : X (torus l), ‖polyF x (ωSite l y) α β γ‖) * mTot) *
        (Complex.exp (Complex.I * (Φ0 : ℂ)) * Zerr).re := by
      have hm := mul_le_mul hamp_ge hre_ph_half (by norm_num) (by linarith only [hamp_ge, hmTot_pos])
      linarith only [hm]
    have h2 : (‖star (su2 α β γ 0 0)‖ ^ (V (torus l) - 2 * p) *
          (∏ y : X (torus l), ‖polyF x (ωSite l y) α β γ‖) * mTot) *
        (Complex.exp (Complex.I * (Φ0 : ℂ)) * Zerr).re ≤
        ((‖star (su2 α β γ 0 0)‖ ^ (V (torus l) - 2 * p) *
          (∏ y : X (torus l), ‖polyF x (ωSite l y) α β γ‖) * mTot) *
        (Complex.exp (Complex.I * (Φ0 : ℂ)) * Zerr).re) * (∏ j, ‖phB j‖) :=
      le_mul_of_one_le_right (mul_nonneg hamp_nn (by linarith only [hre_ph_half])) hprod_phB_ge
    linarith only [h1, h2, show ‖star (su2 α β γ 0 0)‖ ^ (V (torus l) - 2 * p) *
          (∏ y : X (torus l), ‖polyF x (ωSite l y) α β γ‖) * (∏ j, ‖phB j‖) * mTot *
        (Complex.exp (Complex.I * (Φ0 : ℂ)) * Zerr).re =
        ((‖star (su2 α β γ 0 0)‖ ^ (V (torus l) - 2 * p) *
          (∏ y : X (torus l), ‖polyF x (ωSite l y) α β γ‖) * mTot) *
        (Complex.exp (Complex.I * (Φ0 : ℂ)) * Zerr).re) * (∏ j, ‖phB j‖) by ring]

private lemma b2_tail_half_bd {l : ℕ} {c0 C0 : ℝ} (hc0 : 0 < c0) (hc0_hi : c0 ≤ 1 / 2)
    (hC0_lo : 1000 / (c0 / 2048) ≤ C0)
    (hC0_log : 32 * Real.log (V (torus l) : ℝ) ≤ (c0 / 2048) * C0 ^ 2)
    (hV_big : (10 ^ 16 : ℝ) / c0 ^ 4 ≤ (V (torus l) : ℝ)) :
    let cTail : ℝ := c0 / 2048
    let Bset : Set (ℝ × ℝ × ℝ) := {q | vNorm q.1 q.2.1 ≤ C0 / Real.sqrt (V (torus l) : ℝ)}
    ∫ q in Bsetᶜ, Real.sin (2 * q.1) *
        Real.exp (-(cTail / 2) * (V (torus l) : ℝ) * vNorm q.1 q.2.1 ^ 2) ∂lgvol3 ≤
      1 / (4000 * (V (torus l) : ℝ) ^ 4 * Real.sqrt (V (torus l) : ℝ)) := by
  intro cTail Bset
  set Vn : ℝ := (V (torus l) : ℝ)
  have hVp : 0 < Vn := lt_of_lt_of_le (by positivity) hV_big
  have hcTail_pos : 0 < cTail := by dsimp [cTail]; positivity
  have hc2_pos : 0 < cTail / 2 := by linarith only [hcTail_pos]
  have hC0_nn : 0 ≤ C0 := (by dsimp [cTail] at hcTail_pos ⊢; positivity : (0 : ℝ) ≤ 1000 / (c0 / 2048)).trans hC0_lo
  have h1 := lg_vnorm_tail_le hc2_pos hVp (div_nonneg hC0_nn (Real.sqrt_nonneg Vn))
  have hC0_sq : -(cTail / 2 * Vn) * (C0 / Real.sqrt Vn) ^ 2 / 2 = -(cTail * C0 ^ 2 / 4) := by
    rw [div_pow, Real.sq_sqrt hVp.le]; field_simp [hVp.ne']; ring
  rw [hC0_sq] at h1
  have hsub_c : Bsetᶜ ⊆ {q | C0 / Real.sqrt Vn ≤ vNorm q.1 q.2.1} := fun q hq =>
    le_of_not_ge (show ¬ vNorm q.1 q.2.1 ≤ C0 / Real.sqrt Vn from hq)
  have hae : ∀ᵐ q ∂lgvol3, q ∈ Set.Ioc (0 : ℝ) (Real.pi / 2) ×ˢ (Set.Ioc (-(Real.pi / 2)) (Real.pi / 2) ×ˢ Set.Ioc (0 : ℝ) (2 * Real.pi)) := by
    unfold lgvol3; rw [MeasureTheory.Measure.prod_restrict, MeasureTheory.Measure.prod_restrict]
    exact MeasureTheory.ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc))
  have hmono : ∫ q in Bsetᶜ, Real.sin (2 * q.1) *
        Real.exp (-(cTail / 2) * Vn * vNorm q.1 q.2.1 ^ 2) ∂lgvol3 ≤
      ∫ q in {q : ℝ × ℝ × ℝ | C0 / Real.sqrt Vn ≤ vNorm q.1 q.2.1},
        Real.sin (2 * q.1) * Real.exp (-(cTail / 2) * Vn * vNorm q.1 q.2.1 ^ 2) ∂lgvol3 :=
    MeasureTheory.setIntegral_mono_set
      ((b2_lg_integrable ((Real.continuous_sin.comp (continuous_const.mul continuous_fst)).mul
        (Real.continuous_exp.comp (continuous_const.mul (b2_vnorm_cont.pow 2))))).mono_measure MeasureTheory.Measure.restrict_le_self)
      (by filter_upwards [MeasureTheory.ae_restrict_of_ae hae] with q hd
          have hsn : 0 ≤ Real.sin (2 * q.1) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [hd.1.1]) (by linarith only [hd.1.2])
          positivity)
      (Filter.Eventually.of_forall hsub_c)
  have hcTail_le : cTail ≤ 1 / 4096 := by dsimp [cTail]; linarith only [hc0_hi]
  have hexp_sq : ∀ t : ℝ, 0 ≤ t → t ^ 2 / 2 ≤ Real.exp t := fun t ht => by
    have h := Real.sum_le_exp_of_nonneg ht 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
      Nat.cast_ofNat, pow_zero, pow_one, div_one, zero_add] at h
    linarith only [h, ht]
  have hcC_lo : 1000000 / cTail ≤ cTail * C0 ^ 2 := by
    have hsq : (1000 / cTail) ^ 2 ≤ C0 ^ 2 := pow_le_pow_left₀ (by positivity) hC0_lo 2
    have hm := mul_le_mul_of_nonneg_left hsq hcTail_pos.le
    refine le_trans (le_of_eq ?_) hm; field_simp [hcTail_pos.ne']; norm_num
  have he_c2 : Real.exp (-(cTail * C0 ^ 2 / 16)) ≤ cTail ^ 2 := by
    rw [Real.exp_neg]
    have h := hexp_sq (cTail * C0 ^ 2 / 16) (by positivity)
    have h1 : 1 / cTail ^ 2 ≤ (cTail * C0 ^ 2 / 16) ^ 2 / 2 := by
      have hlo : 62500 / cTail ≤ cTail * C0 ^ 2 / 16 := by
        rw [show (62500 : ℝ) / cTail = (1000000 / cTail) / 16 by ring]
        linarith only [hcC_lo]
      have hsq := pow_le_pow_left₀ (by positivity) hlo 2
      rw [div_pow] at hsq
      have h62 : (1 : ℝ) ≤ (62500 : ℝ) ^ 2 / 2 := by norm_num
      have hm := mul_le_mul_of_nonneg_right h62 (by positivity : (0 : ℝ) ≤ 1 / cTail ^ 2)
      linarith only [hsq, hm,
        show (62500 : ℝ) ^ 2 / 2 * (1 / cTail ^ 2) = ((62500 : ℝ) ^ 2 / cTail ^ 2) / 2 by ring,
        show (1 : ℝ) * (1 / cTail ^ 2) = 1 / cTail ^ 2 by ring]
    exact (inv_anti₀ (by positivity) (h1.trans h)).trans_eq (by rw [one_div, inv_inv])
  have he_tiny : Real.exp (-(cTail * C0 ^ 2 / 16)) ≤ 1 / (10 ^ 12) := by
    have h1 : (2 : ℝ) ^ 40 ≤ Real.exp 40 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (by linarith only [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1) 40
      rwa [← Real.exp_nat_mul, mul_one] at this
    have h2 : (40 : ℝ) ≤ cTail * C0 ^ 2 / 16 := by
      have : 1000000 ≤ 1000000 / cTail := (le_div_iff₀ hcTail_pos).mpr (by linarith only [hcTail_le])
      linarith only [hcC_lo, this]
    have h3 : (10 ^ 12 : ℝ) ≤ Real.exp (cTail * C0 ^ 2 / 16) :=
      (by norm_num : (10 ^ 12 : ℝ) ≤ (2 : ℝ) ^ 40).trans (h1.trans (Real.exp_le_exp.mpr h2))
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by positivity) h3
  have he_V4 : Real.exp (-(cTail * C0 ^ 2 / 8)) ≤ 1 / Vn ^ 4 := by
    have h1 : 4 * Real.log Vn ≤ cTail * C0 ^ 2 / 8 := by dsimp [cTail, Vn] at *; linarith only [hC0_log]
    rw [Real.exp_neg, one_div]; refine inv_anti₀ (pow_pos hVp 4) ?_
    calc Vn ^ 4 = Real.exp (4 * Real.log Vn) := by rw [← Real.exp_log hVp, ← Real.exp_nat_mul]; norm_num
      _ ≤ Real.exp (cTail * C0 ^ 2 / 8) := Real.exp_le_exp.mpr h1
  have he_prod : Real.exp (-(cTail * C0 ^ 2 / 4)) ≤ cTail ^ 2 * (1 / 10 ^ 12) * (1 / Vn ^ 4) := by
    rw [show -(cTail * C0 ^ 2 / 4) = (-(cTail * C0 ^ 2 / 16) + -(cTail * C0 ^ 2 / 16)) + -(cTail * C0 ^ 2 / 8) by ring,
      Real.exp_add, Real.exp_add]
    exact mul_le_mul (mul_le_mul he_c2 he_tiny (Real.exp_pos _).le (sq_nonneg _)) he_V4 (Real.exp_pos _).le (by positivity)
  have hV_ge1 : 1 ≤ Vn := by
    have hc4 : c0 ^ 4 ≤ 1 := pow_le_one₀ hc0.le (by linarith only [hc0_hi])
    exact (show (1 : ℝ) ≤ (10 ^ 16 : ℝ) / c0 ^ 4 by rw [le_div_iff₀ (pow_pos hc0 4)]; linarith only [hc4]).trans hV_big
  have hpi2 : Real.pi ^ 2 ≤ 16 := by nlinarith only [Real.pi_lt_four, Real.pi_pos]
  have hterm_a : 16 * Real.pi ^ 2 / ((cTail / 2) * Vn * Real.sqrt ((cTail / 2) * Vn)) *
        Real.exp (-(cTail * C0 ^ 2 / 4)) ≤ 1 / (8000 * Vn ^ 4 * Real.sqrt Vn) := by
    have hsc : cTail ^ 2 / 4 ≤ (cTail / 2) * Real.sqrt (cTail / 2) := by
      have : cTail / 2 ≤ Real.sqrt (cTail / 2) := by
        nlinarith only [Real.sq_sqrt hc2_pos.le, Real.sqrt_nonneg (cTail / 2), hcTail_le, hc2_pos]
      nlinarith only [this, hc2_pos]
    have hden : (cTail ^ 2 / 4) * (Vn * Real.sqrt Vn) ≤ (cTail / 2) * Vn * Real.sqrt ((cTail / 2) * Vn) := by
      rw [Real.sqrt_mul hc2_pos.le]
      calc _ ≤ ((cTail / 2) * Real.sqrt (cTail / 2)) * (Vn * Real.sqrt Vn) := mul_le_mul_of_nonneg_right hsc (by positivity)
        _ = _ := by ring
    have hV_le4 : Vn ^ 4 * Real.sqrt Vn ≤ Vn ^ 5 * Real.sqrt Vn :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hV_ge1 (by decide)) (Real.sqrt_nonneg _)
    calc _ ≤ (16 * 16 / ((cTail ^ 2 / 4) * (Vn * Real.sqrt Vn))) * (cTail ^ 2 * (1 / 10 ^ 12) * (1 / Vn ^ 4)) :=
            mul_le_mul (div_le_div₀ (by positivity) (by nlinarith only [hpi2]) (by positivity) hden) he_prod (Real.exp_pos _).le (by positivity)
      _ = (1024 / 10 ^ 12) * (1 / (Vn ^ 5 * Real.sqrt Vn)) := by field_simp [hcTail_pos.ne', hVp.ne']; ring
      _ ≤ (1 / 8000) * (1 / (Vn ^ 4 * Real.sqrt Vn)) :=
            mul_le_mul (by norm_num) (one_div_le_one_div_of_le (by positivity) hV_le4) (by positivity) (by norm_num)
      _ = 1 / (8000 * Vn ^ 4 * Real.sqrt Vn) := by ring
  have hterm_b : 2 * Real.pi ^ 2 * Real.exp (-((cTail / 2) * Vn) / 4) *
        Real.exp (-(cTail * C0 ^ 2 / 4)) ≤ 1 / (8000 * Vn ^ 4 * Real.sqrt Vn) := by
    have he_V : Real.exp (-((cTail / 2) * Vn) / 4) ≤ 128 / (cTail ^ 2 * Vn ^ 2) := by
      rw [show -((cTail / 2) * Vn) / 4 = -((cTail * Vn) / 8) by ring, Real.exp_neg]
      have h := hexp_sq ((cTail * Vn) / 8) (by positivity)
      exact (inv_anti₀ (by positivity) h).trans_eq (by field_simp [hcTail_pos.ne', hVp.ne']; ring)
    have hV2 : Vn ^ 4 * Real.sqrt Vn ≤ Vn ^ 6 := by
      have : Real.sqrt Vn ≤ Vn := by nlinarith only [Real.sq_sqrt hVp.le, Real.sqrt_nonneg Vn, hV_ge1]
      have : Vn ^ 5 ≤ Vn ^ 6 := pow_le_pow_right₀ hV_ge1 (by decide)
      nlinarith only [‹Real.sqrt Vn ≤ Vn›, ‹Vn ^ 5 ≤ Vn ^ 6›, pow_nonneg hVp.le 4]
    calc _ ≤ (2 * 16 * (128 / (cTail ^ 2 * Vn ^ 2))) * (cTail ^ 2 * (1 / 10 ^ 12) * (1 / Vn ^ 4)) :=
            mul_le_mul (mul_le_mul (by linarith only [hpi2]) he_V (Real.exp_pos _).le (by norm_num)) he_prod (Real.exp_pos _).le (by positivity)
      _ = (4096 / 10 ^ 12) * (1 / Vn ^ 6) := by field_simp [hcTail_pos.ne', hVp.ne']; ring
      _ ≤ (1 / 8000) * (1 / (Vn ^ 4 * Real.sqrt Vn)) :=
            mul_le_mul (by norm_num) (one_div_le_one_div_of_le (by positivity) hV2) (by positivity) (by norm_num)
      _ = 1 / (8000 * Vn ^ 4 * Real.sqrt Vn) := by ring
  exact hmono.trans (h1.trans (by
    linarith only [hterm_a, hterm_b, show 1 / (8000 * Vn ^ 4 * Real.sqrt Vn) + 1 / (8000 * Vn ^ 4 * Real.sqrt Vn) =
      1 / (4000 * Vn ^ 4 * Real.sqrt Vn) by ring]))

private lemma b2_sin_vol_ge {Vn : ℝ} (hVp : 0 < Vn) (hV_ge1 : 1 ≤ Vn) :
    let tM : ℝ := 1 / (2 * Real.sqrt Vn)
    let aM : ℝ := Real.arcsin tM
    let Sin : Set (ℝ × ℝ × ℝ) := Set.Ioc 0 aM ×ˢ (Set.Ioc (-aM) aM ×ˢ Set.Ioc 0 (2 * Real.pi))
    Real.pi / (2 * Vn * Real.sqrt Vn) ≤ ∫ q in Sin, Real.sin (2 * q.1) ∂lgvol3 := by
  intro tM aM Sin
  have htM_pos : 0 < tM := by positivity
  have htM_le : tM ≤ 1 / 2 := by
    have : (1 : ℝ) ≤ Real.sqrt Vn := Real.one_le_sqrt.mpr hV_ge1
    dsimp [tM]; exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith only [this])
  have haM_pos : 0 < aM := Real.arcsin_pos.mpr htM_pos
  have haM_le : aM ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two tM
  have haM_ge : tM ≤ aM := by
    have h1 : Real.sin aM = tM := Real.sin_arcsin (by linarith only [htM_pos]) (by linarith only [htM_le])
    rw [← h1]; exact Real.sin_le haM_pos.le
  have hSin_meas : MeasurableSet Sin := measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc)
  have hdom_sub : Sin ⊆ Set.Ioc (0 : ℝ) (Real.pi / 2) ×ˢ (Set.Ioc (-(Real.pi / 2)) (Real.pi / 2) ×ˢ Set.Ioc (0 : ℝ) (2 * Real.pi)) :=
    fun ⟨α, β, γ⟩ hq => ⟨⟨hq.1.1, hq.1.2.trans haM_le⟩, ⟨⟨by linarith only [hq.2.1.1, haM_le], hq.2.1.2.trans haM_le⟩, hq.2.2⟩⟩
  have hres : lgvol3.restrict Sin =
      (MeasureTheory.volume.restrict (Set.Ioc 0 aM)).prod
      ((MeasureTheory.volume.restrict (Set.Ioc (-aM) aM)).prod
       (MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi)))) := by
    unfold lgvol3; rw [MeasureTheory.Measure.prod_restrict, MeasureTheory.Measure.prod_restrict,
      MeasureTheory.Measure.prod_restrict, MeasureTheory.Measure.prod_restrict,
      MeasureTheory.Measure.restrict_restrict hSin_meas, Set.inter_eq_left.mpr hdom_sub]
  rw [hres]
  have hint : MeasureTheory.Integrable (fun q : ℝ × ℝ × ℝ => Real.sin (2 * q.1))
      ((MeasureTheory.volume.restrict (Set.Ioc 0 aM)).prod
       ((MeasureTheory.volume.restrict (Set.Ioc (-aM) aM)).prod
        (MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))))) := by
    rw [MeasureTheory.Measure.prod_restrict, MeasureTheory.Measure.prod_restrict]
    exact ((Real.continuous_sin.comp (continuous_const.mul continuous_fst)).continuousOn.integrableOn_compact
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self))
  rw [MeasureTheory.integral_prod _ hint]
  have hc : ∀ α : ℝ, ∫ _p : ℝ × ℝ, Real.sin (2 * α)
        ∂((MeasureTheory.volume.restrict (Set.Ioc (-aM) aM)).prod
          (MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi)))) =
      Real.sin (2 * α) * ((2 * aM) * (2 * Real.pi)) := fun α => by
    rw [MeasureTheory.integral_const, smul_eq_mul, MeasureTheory.measureReal_def,
      show (Set.univ : Set (ℝ × ℝ)) = Set.univ ×ˢ Set.univ from Set.univ_prod_univ.symm,
      MeasureTheory.Measure.prod_prod,
      MeasureTheory.Measure.restrict_apply_univ, MeasureTheory.Measure.restrict_apply_univ,
      Real.volume_Ioc, Real.volume_Ioc, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by linarith only [haM_pos]),
      ENNReal.toReal_ofReal (by linarith only [Real.pi_pos])]; ring
  simp_rw [hc, MeasureTheory.integral_mul_const, ← intervalIntegral.integral_of_le haM_pos.le]
  have hs_val : ∫ α in (0 : ℝ)..aM, Real.sin (2 * α) = tM ^ 2 := by
    have hd : ∀ α ∈ Set.uIcc (0 : ℝ) aM, HasDerivAt (fun x => -Real.cos (2 * x) / 2) (Real.sin (2 * α)) α :=
      fun α _ => (((Real.hasDerivAt_cos (2 * α)).comp α ((hasDerivAt_id α).const_mul 2)).neg.div_const 2).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    have hcos : Real.cos (2 * aM) = 1 - 2 * Real.sin aM ^ 2 := by
      have hc := Real.cos_two_mul aM; have hp := Real.sin_sq_add_cos_sq aM; linarith only [hc, hp]
    rw [hcos, Real.sin_arcsin (by linarith only [htM_pos]) (by linarith only [htM_le])]; simp; ring
  rw [hs_val]
  have hcalc : tM ^ 2 * (2 * tM) * (2 * Real.pi) ≤ tM ^ 2 * ((2 * aM) * (2 * Real.pi)) :=
    calc tM ^ 2 * (2 * tM) * (2 * Real.pi) = (4 * Real.pi * tM ^ 2) * tM := by ring
      _ ≤ (4 * Real.pi * tM ^ 2) * aM := mul_le_mul_of_nonneg_left haM_ge (by positivity)
      _ = tM ^ 2 * ((2 * aM) * (2 * Real.pi)) := by ring
  have ht3 : tM ^ 2 * (2 * tM) * (2 * Real.pi) = Real.pi / (2 * Vn * Real.sqrt Vn) := by
    dsimp [tM]; rw [div_pow, mul_pow, Real.sq_sqrt hVp.le]; field_simp [hVp.ne']
  linarith only [hcalc, ht3]

private lemma b2_main_ball_lb {Vn cTail C0 mTot : ℝ} {Gall : ℝ → ℝ → ℝ → ℂ}
    (hVp : 0 < Vn) (hV_ge1 : 1 ≤ Vn) (hcTail_pos : 0 < cTail) (hmTot_pos : 0 < mTot)
    (hC0_ge1 : (1 : ℝ) ≤ C0)
    (hG_cont : Continuous (fun q : ℝ × ℝ × ℝ => Gall q.1 q.2.1 q.2.2))
    (hG_shift : ∀ α β γ, Gall α (β + Real.pi) (γ + Real.pi) = Gall α β γ)
    (hG_perβ : ∀ α β γ, Gall α (β + 2 * Real.pi) γ = Gall α β γ)
    (hG_perγ : ∀ α β γ, Gall α β (γ + 2 * Real.pi) = Gall α β γ)
    (hG_B_nn : ∀ q ∈ Set.Ioc (0 : ℝ) (Real.pi / 2) ×ˢ (Set.Ioc (-(Real.pi / 2)) (Real.pi / 2) ×ˢ Set.Ioc (0 : ℝ) (2 * Real.pi)),
      vNorm q.1 q.2.1 ≤ C0 / Real.sqrt Vn → 0 ≤ (Gall q.1 q.2.1 q.2.2).re)
    (hG_Sin_lb : ∀ q ∈ Set.Ioc (0 : ℝ) (Real.arcsin (1 / (2 * Real.sqrt Vn))) ×ˢ
        (Set.Ioc (-(Real.arcsin (1 / (2 * Real.sqrt Vn)))) (Real.arcsin (1 / (2 * Real.sqrt Vn))) ×ˢ
         Set.Ioc (0 : ℝ) (2 * Real.pi)),
      (1 / 8 : ℝ) * mTot ≤ (Gall q.1 q.2.1 q.2.2).re)
    (hG_tail_norm : ∀ α β γ, C0 / Real.sqrt Vn ≤ vNorm α β →
      ‖Gall α β γ‖ ≤ Real.exp (-cTail * Vn * vNorm α β ^ 2) * mTot)
    (htail_half_bd : ∫ q in {q : ℝ × ℝ × ℝ | vNorm q.1 q.2.1 ≤ C0 / Real.sqrt Vn}ᶜ,
        Real.sin (2 * q.1) * Real.exp (-(cTail / 2) * Vn * vNorm q.1 q.2.1 ^ 2) ∂lgvol3 ≤
      1 / (4000 * Vn ^ 4 * Real.sqrt Vn)) :
    mTot / (400 * Vn * Real.sqrt Vn) ≤ (hopfInt Gall).re := by
  let dom := Set.Ioc (0 : ℝ) (Real.pi / 2) ×ˢ (Set.Ioc (-(Real.pi / 2)) (Real.pi / 2) ×ˢ Set.Ioc (0 : ℝ) (2 * Real.pi))
  let Bset : Set (ℝ × ℝ × ℝ) := {q | vNorm q.1 q.2.1 ≤ C0 / Real.sqrt Vn}
  let tM : ℝ := 1 / (2 * Real.sqrt Vn)
  let aM : ℝ := Real.arcsin tM
  let Sin : Set (ℝ × ℝ × ℝ) := Set.Ioc 0 aM ×ˢ (Set.Ioc (-aM) aM ×ˢ Set.Ioc 0 (2 * Real.pi))
  have hBmeas : MeasurableSet Bset := measurableSet_le b2_vnorm_cont.measurable measurable_const
  have hSin_meas : MeasurableSet Sin := measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc)
  have hSin_sub : Sin ⊆ Bset := fun ⟨α, β, γ⟩ hq => (b2_sin_v2_le hVp hV_ge1 hC0_ge1 hq).2
  have haM_le : aM ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two tM
  have hdom_sub_Sin : Sin ⊆ dom := fun ⟨α, β, γ⟩ hq =>
    ⟨⟨hq.1.1, hq.1.2.trans haM_le⟩, ⟨⟨by linarith only [hq.2.1.1, haM_le], hq.2.1.2.trans haM_le⟩, hq.2.2⟩⟩
  have hae_dom : ∀ᵐ q ∂lgvol3, q ∈ dom := by
    unfold lgvol3; rw [MeasureTheory.Measure.prod_restrict, MeasureTheory.Measure.prod_restrict]
    exact MeasureTheory.ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc))
  have hint_g : MeasureTheory.Integrable (fun q : ℝ × ℝ × ℝ => Real.sin (2 * q.1) * (Gall q.1 q.2.1 q.2.2).re) lgvol3 :=
    b2_lg_integrable ((Real.continuous_sin.comp (continuous_const.mul continuous_fst)).mul (Complex.continuous_re.comp hG_cont))
  have hint_tail : MeasureTheory.Integrable (fun q : ℝ × ℝ × ℝ =>
      mTot * (Real.sin (2 * q.1) * Real.exp (-(cTail / 2) * Vn * vNorm q.1 q.2.1 ^ 2))) lgvol3 :=
    b2_lg_integrable (continuous_const.mul ((Real.continuous_sin.comp (continuous_const.mul continuous_fst)).mul
      (Real.continuous_exp.comp (continuous_const.mul (b2_vnorm_cont.pow 2)))))
  have hint_sin_c : MeasureTheory.Integrable (fun q : ℝ × ℝ × ℝ => Real.sin (2 * q.1) * ((1 / 8 : ℝ) * mTot)) lgvol3 :=
    b2_lg_integrable ((Real.continuous_sin.comp (continuous_const.mul continuous_fst)).mul continuous_const)
  have htail_bd : |∫ q in Bsetᶜ, Real.sin (2 * q.1) * (Gall q.1 q.2.1 q.2.2).re ∂lgvol3| ≤
      mTot / (4000 * Vn * Real.sqrt Vn) := by
    have hstep1 : |∫ q in Bsetᶜ, Real.sin (2 * q.1) * (Gall q.1 q.2.1 q.2.2).re ∂lgvol3| ≤
        mTot * ∫ q in Bsetᶜ, Real.sin (2 * q.1) * Real.exp (-(cTail / 2) * Vn * vNorm q.1 q.2.1 ^ 2) ∂lgvol3 := by
      have h1_le : |∫ q in Bsetᶜ, Real.sin (2 * q.1) * (Gall q.1 q.2.1 q.2.2).re ∂lgvol3| ≤
          ∫ q in Bsetᶜ, |Real.sin (2 * q.1) * (Gall q.1 q.2.1 q.2.2).re| ∂lgvol3 := by
        simpa only [Real.norm_eq_abs] using
          MeasureTheory.norm_integral_le_integral_norm
            (μ := lgvol3.restrict Bsetᶜ) (f := fun q : ℝ × ℝ × ℝ => Real.sin (2 * q.1) * (Gall q.1 q.2.1 q.2.2).re)
      have h2_le : ∫ q in Bsetᶜ, |Real.sin (2 * q.1) * (Gall q.1 q.2.1 q.2.2).re| ∂lgvol3 ≤
          ∫ q in Bsetᶜ, mTot * (Real.sin (2 * q.1) * Real.exp (-(cTail / 2) * Vn * vNorm q.1 q.2.1 ^ 2)) ∂lgvol3 :=
        MeasureTheory.integral_mono_ae
          hint_g.abs.integrableOn
          hint_tail.integrableOn
          (by filter_upwards [MeasureTheory.ae_restrict_of_ae hae_dom, MeasureTheory.ae_restrict_mem hBmeas.compl] with q hd hb
              have hge : C0 / Real.sqrt Vn ≤ vNorm q.1 q.2.1 :=
                le_of_not_ge (show ¬ vNorm q.1 q.2.1 ≤ C0 / Real.sqrt Vn from hb)
              have hsn : 0 ≤ Real.sin (2 * q.1) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [hd.1.1]) (by linarith only [hd.1.2])
              rw [abs_mul, abs_of_nonneg hsn]
              have hhalf : Real.exp (-cTail * Vn * vNorm q.1 q.2.1 ^ 2) ≤ Real.exp (-(cTail / 2) * Vn * vNorm q.1 q.2.1 ^ 2) :=
                Real.exp_le_exp.mpr (by
                  have hnn : 0 ≤ cTail * Vn * vNorm q.1 q.2.1 ^ 2 :=
                    mul_nonneg (mul_nonneg hcTail_pos.le hVp.le) (sq_nonneg (vNorm q.1 q.2.1))
                  linarith only [hnn])
              have hre : |(Gall q.1 q.2.1 q.2.2).re| ≤ mTot * Real.exp (-(cTail / 2) * Vn * vNorm q.1 q.2.1 ^ 2) :=
                (Complex.abs_re_le_norm _).trans ((hG_tail_norm q.1 q.2.1 q.2.2 hge).trans (by
                  have hm := mul_le_mul_of_nonneg_right hhalf hmTot_pos.le
                  linarith only [hm]))
              calc _ ≤ Real.sin (2 * q.1) * (mTot * Real.exp (-(cTail / 2) * Vn * vNorm q.1 q.2.1 ^ 2)) :=
                      mul_le_mul_of_nonneg_left hre hsn
                _ = _ := by ring)
      exact h1_le.trans (h2_le.trans_eq (MeasureTheory.integral_const_mul _ _))
    have hV_le4 : 4000 * Vn * Real.sqrt Vn ≤ 4000 * Vn ^ 4 * Real.sqrt Vn := by
      have : Vn ≤ Vn ^ 4 := le_self_pow₀ hV_ge1 (by decide)
      nlinarith only [this, Real.sqrt_nonneg Vn]
    exact hstep1.trans ((mul_le_mul_of_nonneg_left (htail_half_bd.trans (one_div_le_one_div_of_le (by positivity) hV_le4)) hmTot_pos.le).trans_eq (by ring))
  have hIB_lo : mTot * Real.pi / (16 * Vn * Real.sqrt Vn) ≤
      ∫ q in Bset, Real.sin (2 * q.1) * (Gall q.1 q.2.1 q.2.2).re ∂lgvol3 := by
    have h1 : ∫ q in Sin, Real.sin (2 * q.1) * ((1 / 8 : ℝ) * mTot) ∂lgvol3 ≤
        ∫ q in Sin, Real.sin (2 * q.1) * (Gall q.1 q.2.1 q.2.2).re ∂lgvol3 :=
      MeasureTheory.integral_mono_ae
        hint_sin_c.integrableOn
        hint_g.integrableOn
        (by filter_upwards [MeasureTheory.ae_restrict_mem hSin_meas] with q hq
            exact mul_le_mul_of_nonneg_left (hG_Sin_lb q hq) (lg_sin_nn q (hdom_sub_Sin hq)))
    have h2 : ∫ q in Sin, Real.sin (2 * q.1) * (Gall q.1 q.2.1 q.2.2).re ∂lgvol3 ≤
        ∫ q in Bset, Real.sin (2 * q.1) * (Gall q.1 q.2.1 q.2.2).re ∂lgvol3 :=
      MeasureTheory.setIntegral_mono_set (hint_g.mono_measure MeasureTheory.Measure.restrict_le_self)
        (by filter_upwards [MeasureTheory.ae_restrict_of_ae hae_dom, MeasureTheory.ae_restrict_mem hBmeas] with q hd hq
            exact mul_nonneg (lg_sin_nn q hd) (hG_B_nn q hd hq))
        (Filter.Eventually.of_forall hSin_sub)
    rw [MeasureTheory.integral_mul_const] at h1
    have h3 := mul_le_mul_of_nonneg_right (b2_sin_vol_ge hVp hV_ge1) (by positivity : 0 ≤ (1 / 8 : ℝ) * mTot)
    linarith only [h1, h2, h3, show Real.pi / (2 * Vn * Real.sqrt Vn) * ((1 / 8 : ℝ) * mTot) =
      mTot * Real.pi / (16 * Vn * Real.sqrt Vn) by ring]
  have hμ_pos : 0 < lgμ := by unfold lgμ; positivity
  have hμ_le1 : lgμ ≤ 1 := by unfold lgμ; rw [div_le_one (by positivity)]; nlinarith only [Real.pi_gt_three]
  rw [hopfInt_eq_lgvol3 Gall hG_cont hG_shift hG_perβ hG_perγ, ← MeasureTheory.integral_add_compl hBmeas hint_g]
  have h1 := mul_le_mul_of_nonneg_left hIB_lo hμ_pos.le
  have h2 : -(mTot / (4000 * Vn * Real.sqrt Vn)) ≤
      lgμ * ∫ q in Bsetᶜ, Real.sin (2 * q.1) * (Gall q.1 q.2.1 q.2.2).re ∂lgvol3 := by
    have hlow := mul_le_mul_of_nonneg_left (abs_le.mp htail_bd).1 hμ_pos.le
    have hmul : lgμ * (mTot / (4000 * Vn * Real.sqrt Vn)) ≤ mTot / (4000 * Vn * Real.sqrt Vn) :=
      mul_le_of_le_one_left (by positivity) hμ_le1
    linarith only [hlow, hmul]
  have hVs : 0 < Vn * Real.sqrt Vn := mul_pos hVp (Real.sqrt_pos.mpr hVp)
  have h3 : mTot / (128 * Vn * Real.sqrt Vn) ≤ lgμ * (mTot * Real.pi / (16 * Vn * Real.sqrt Vn)) := by
    unfold lgμ
    rw [show 2 / (4 * Real.pi ^ 2) * (mTot * Real.pi / (16 * Vn * Real.sqrt Vn)) =
        mTot / (32 * Real.pi * (Vn * Real.sqrt Vn)) by field_simp [Real.pi_ne_zero]; ring,
      show 128 * Vn * Real.sqrt Vn = 128 * (Vn * Real.sqrt Vn) by ring]
    exact div_le_div_of_nonneg_left hmTot_pos.le (mul_pos (mul_pos (by norm_num) Real.pi_pos) hVs)
      (by nlinarith only [Real.pi_lt_four, hVs])
  have h4 : mTot / (400 * Vn * Real.sqrt Vn) ≤
      mTot / (128 * Vn * Real.sqrt Vn) - mTot / (4000 * Vn * Real.sqrt Vn) := by
    have hmul := mul_le_mul_of_nonneg_right (by norm_num : (1 / 400 : ℝ) ≤ 1 / 128 - 1 / 4000)
      (div_nonneg hmTot_pos.le hVs.le)
    linarith only [hmul, show (1 / 400 : ℝ) * (mTot / (Vn * Real.sqrt Vn)) = mTot / (400 * Vn * Real.sqrt Vn) by ring,
      show (1 / 128 : ℝ) * (mTot / (Vn * Real.sqrt Vn)) = mTot / (128 * Vn * Real.sqrt Vn) by ring,
      show (1 / 4000 : ℝ) * (mTot / (Vn * Real.sqrt Vn)) = mTot / (4000 * Vn * Real.sqrt Vn) by ring]
  linarith only [h1, h2, h3, h4]

/-- Exact Hopf-integral estimates for the site-by-site twisted `mkSlabPart` family. -/
theorem site_hopf_bounds {l m z r : ℕ}
    (hzm : z * m + r = l + 3) (hm1 : 1 ≤ m) (hz64 : 64 ≤ z) (hrm : r ≤ m)
    (hstep : 2 * Real.pi * (m : ℝ) / (l + 3 : ℝ) ≤ 1 / 16)
    (hvol_half : (V (torus l) : ℝ) ≤ 2 * (z : ℝ) ^ 3 * (m : ℝ) ^ 3)
    {K : ℕ} (deg : Fin z × Fin z × Fin z → ℕ)
    (hdeg_le : ∀ j, deg j ≤ K)
    (hdeg_indep : ∀ j0 j1 j2, deg (j0, j1, j2) = deg (⟨0, by omega⟩, j1, j2))
    (hk_fit : 2 * K + 1 ≤ m ^ 3)
    {x c0 : ℝ} (hc0 : 0 < c0) (hx_lo : c0 ≤ x) (hx_hi : x ≤ 1 / 2)
    {p : ℕ} (h2p : 2 * p ≤ V (torus l))
    (hk_eq : ((V (torus l) - 2 * p : ℕ) : ℝ) = ((V (torus l) - 2 * ∑ j, deg j : ℕ) : ℝ) * (1 - 2 * x))
    (h2d_le : 2 * ∑ j, deg j ≤ V (torus l))
    (h2d_le_p : ∑ j, deg j ≤ p)
    {C0 εh : ℝ} (hεh : 0 < εh) (hεh1 : εh ≤ 1 / 4)
    (hC0_lo : 1000 / (c0 / 2048) ≤ C0)
    (hC0_log : 32 * Real.log (V (torus l) : ℝ) ≤ (c0 / 2048) * C0 ^ 2)
    -- Asymptotic smallness thresholds (all fixed constants in `c0, K, εh`, satisfied for large `l`):
    (hm3_big : 4 * (K : ℝ) + 4096 * (K : ℝ) / c0 + (16 / c0) * ((K : ℝ) * Real.log ((m : ℝ) ^ 3) + 1) ≤ (m : ℝ) ^ 3)
    (hC0_def : ∀ A1 C1 : ℝ,
      C1 = max 1 ((256 * ((K : ℝ) + 1) / c0) ^ 2) →
      A1 = 8 * (K : ℝ) * (1 + 4 * (K : ℝ) * (1 + 4 * C1) ^ K) →
      (z : ℝ) ^ 3 * A1 * (2 * Real.pi * (m : ℝ) / R l) *
        (C0 / Real.sqrt (V (torus l) : ℝ) + (m : ℝ) ^ 3 * (C0 / Real.sqrt (V (torus l) : ℝ)) ^ 2) ≤ εh / 8 ∧
      2 * Real.pi * A1 ≤ (c0 / 1024) * (m : ℝ) ^ 2 * R l * (C0 / Real.sqrt (V (torus l) : ℝ)) ∧
      2 * Real.pi * A1 * ((m : ℝ) / R l) ≤ c0 / 1024 ∧
      8 * (K : ℝ) * (z : ℝ) ^ 2 * (C0 / Real.sqrt (V (torus l) : ℝ)) ≤ εh / 16 ∧
      2 * (V (torus l) : ℝ) * (4 * C0 / Real.sqrt (V (torus l) : ℝ)) ^ 3 / 3 ≤ εh / 16 ∧
      C0 / Real.sqrt (V (torus l) : ℝ) ≤ εh / 16 ∧
      1 / (2 * Real.sqrt (V (torus l) : ℝ)) ≤ C0 / Real.sqrt (V (torus l) : ℝ) ∧
      (m : ℝ) ^ 3 * (C0 / Real.sqrt (V (torus l) : ℝ)) ^ 2 ≤ C1 ∧
      16 * (K : ℝ) * C0 ^ 2 / (m : ℝ) ^ 3 ≤ εh)
    (hV_big : (10 ^ 16 : ℝ) / c0 ^ 4 ≤ (V (torus l) : ℝ))
    (φ : ∀ j : Fin z × Fin z × Fin z, Finset (X (rectBox (fun _ => m))) → ℝ)
    (hsupp : ∀ j S, S.card ≠ deg j → φ j S = 0)
    (htop : ∀ j, LpB (fun S => (φ j S : ℂ)) = 0)
    (hmass_pos : ∀ j, 0 < ∑ S, φ j S ^ 2) :
    let toX : Fin z × Fin z × Fin z → X (rectBox (fun _ => m)) → X (torus l) :=
      fun ⟨j0, j1, j2⟩ u t =>
        (((if t = 0 then j0.val else if t = 1 then j1.val else j2.val) * m + (u t).val : ℕ) : ZMod (l + 3))
    let Rem := {y : X (torus l) // ∃ t : Fin 3, z * m ≤ (y t).val}
    let mB : Fin z × Fin z × Fin z → ℝ := fun j => ∑ S, φ j S ^ 2
    let mTot : ℝ := ∏ j, mB j
    let Fcube : Fin z × Fin z × Fin z → ℝ → ℝ → ℝ → ℂ := fun j α β γ =>
      let φR := actSiteAll (fun u => rotMat x (ωSite l (toX j u))) (fun S => (φ j S : ℂ))
      cinnerB φR (actAllB (su2 α β γ) φR)
    let Frem : ℝ → ℝ → ℝ → ℂ := fun α β γ => ∏ y : Rem, polyF x (ωSite l y.1) α β γ
    let Gall : ℝ → ℝ → ℝ → ℂ := fun α β γ =>
      (star (su2 α β γ 0 0)) ^ (V (torus l) - 2 * p) * (∏ j, Fcube j α β γ) * Frem α β γ
    let cTail : ℝ := c0 / 2048
    let dom := Set.Ioc (0 : ℝ) (Real.pi / 2) ×ˢ (Set.Ioc (-(Real.pi / 2)) (Real.pi / 2) ×ˢ Set.Ioc (0 : ℝ) (2 * Real.pi))
    let Bset : Set (ℝ × ℝ × ℝ) := {q | vNorm q.1 q.2.1 ≤ C0 / Real.sqrt (V (torus l) : ℝ)}
    -- (1) Uniform Gaussian decay on `{vNorm ≥ C0 / √V}` (even with any 2 cubes dropped!):
    (∀ (α β γ : ℝ), C0 / Real.sqrt (V (torus l) : ℝ) ≤ vNorm α β →
      ‖(∏ j, Fcube j α β γ) * Frem α β γ‖ ≤
      Real.exp (-cTail * (V (torus l) : ℝ) * vNorm α β ^ 2) * mTot) ∧
    (∀ (S : Finset (Fin z × Fin z × Fin z)), S.card ≤ 2 → ∀ (α β γ : ℝ),
      C0 / Real.sqrt (V (torus l) : ℝ) ≤ vNorm α β →
      (∏ j ∈ Finset.univ \ S, ‖Fcube j α β γ‖) ≤
      Real.exp (-(cTail / 2) * (V (torus l) : ℝ) * vNorm α β ^ 2) * (∏ j ∈ Finset.univ \ S, mB j)) ∧
    -- (2) Main-ball lower bound on `Ig := (hopfInt Gall).re`:
    (mTot / (400 * (V (torus l) : ℝ) * Real.sqrt (V (torus l) : ℝ)) ≤ (hopfInt Gall).re) ∧
    -- (3) Pointwise amplitude comparison on `dom ∩ Bset`:
    (∀ q ∈ dom, q ∈ Bset →
      ‖star (su2 q.1 q.2.1 q.2.2 0 0)‖ ^ (V (torus l) - 2 * p) *
        (∏ y : X (torus l), ‖polyF x (ωSite l y) q.1 q.2.1 q.2.2‖) * mTot ≤
      (1 + εh) * (Gall q.1 q.2.1 q.2.2).re ∧
      ‖(∏ j, Fcube j q.1 q.2.1 q.2.2) * Frem q.1 q.2.1 q.2.2‖ ≤
        (1 + εh) * (∏ y : X (torus l), ‖polyF x (ωSite l y) q.1 q.2.1 q.2.2‖) * mTot ∧
      (∀ j, (1 - εh) * (∏ u, ‖polyF x (ωSite l (toX j u)) q.1 q.2.1 q.2.2‖) * mB j ≤ ‖Fcube j q.1 q.2.1 q.2.2‖ ∧
            ‖Fcube j q.1 q.2.1 q.2.2‖ ≤ (1 + εh) * (∏ u, ‖polyF x (ωSite l (toX j u)) q.1 q.2.1 q.2.2‖) * mB j) ∧
      (∀ y : X (torus l), 1 - εh ≤ ‖polyF x (ωSite l y) q.1 q.2.1 q.2.2‖)) ∧
    -- (4) Sharp tail integral bound for `cTail / 2`:
    (∫ q in Bsetᶜ, Real.sin (2 * q.1) *
        Real.exp (-(cTail / 2) * (V (torus l) : ℝ) * vNorm q.1 q.2.1 ^ 2) ∂lgvol3 ≤
      1 / (4000 * (V (torus l) : ℝ) ^ 4 * Real.sqrt (V (torus l) : ℝ))) := by
  intro toX Rem mB mTot Fcube Frem Gall cTail dom Bset
  set Vn : ℝ := (V (torus l) : ℝ)
  have hVp : 0 < Vn := lt_of_lt_of_le (by positivity) hV_big
  have hc0_hi : c0 ≤ 1 / 2 := hx_lo.trans hx_hi
  have hV_ge2 : 2 ≤ Vn := by
    have hc4 : c0 ^ 4 ≤ 1 := pow_le_one₀ hc0.le (by linarith only [hc0_hi])
    have h1 : (10 ^ 16 : ℝ) ≤ Vn := ((le_div_iff₀ (pow_pos hc0 4)).mpr (by nlinarith only [hc4])).trans hV_big
    linarith only [h1]
  have hcTail_pos : 0 < cTail := by dsimp [cTail]; positivity
  have hmTot_pos : 0 < mTot := Finset.prod_pos fun j _ => hmass_pos j
  have ⟨hη_sum_le, _, _, hlin_le, hcub_le, hC0_le4, hSin_le_C0, hm3_C1, hK_C0_le⟩ :=
    hC0_def (8 * (K : ℝ) * (1 + 4 * (K : ℝ) * (1 + 4 * max 1 ((256 * ((K : ℝ) + 1) / c0) ^ 2)) ^ K))
      (max 1 ((256 * ((K : ℝ) + 1) / c0) ^ 2)) rfl rfl
  have hC0_ge1 : (1 : ℝ) ≤ C0 :=
    ((le_div_iff₀ hcTail_pos).mpr (by dsimp [cTail]; linarith only [hc0_hi])).trans hC0_lo
  have hFrem_le1 : ∀ α β γ, ‖Frem α β γ‖ ≤ 1 := fun α β γ => by
    dsimp [Frem]; rw [norm_prod]
    exact prod_le_one_nn Finset.univ _ (fun _ _ => norm_nonneg _) fun y _ =>
      polyF_norm_le_one x (by linarith only [hc0, hx_lo]) (by linarith only [hx_hi]) (ωSite l y.1) (ωSite_norm l y.1) α β γ
  have hdecay_sub := site_hopf_decay hzm hm1 hz64 hrm hstep hvol_half deg hdeg_le hdeg_indep hk_fit
    hc0 hx_lo hx_hi h2p hk_eq h2d_le h2d_le_p hεh hεh1 hC0_lo hC0_log hm3_big hC0_def hV_big
    φ hsupp htop hmass_pos
  have hdecay0 : ∀ α β γ, C0 / Real.sqrt Vn ≤ vNorm α β →
      ‖(∏ j, Fcube j α β γ) * Frem α β γ‖ ≤ Real.exp (-cTail * Vn * vNorm α β ^ 2) * mTot := fun α β γ hv => by
    have h1 := hdecay_sub ∅ (by simp) α β γ hv
    simp only [Finset.card_empty, ite_true, Finset.sdiff_empty] at h1
    rw [norm_mul, norm_prod]
    exact (mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ => norm_nonneg _) (hFrem_le1 α β γ)).trans h1
  have hF_b : ∀ j α β γ, vNorm α β ≤ 1 / 2 →
      ‖Fcube j α β γ -
        (∏ u : X (rectBox (fun _ => m)),
          polyF x (ωSite l (fun t => (((if t = 0 then j.1.val else if t = 1 then j.2.1.val else j.2.2.val) * m + (u t).val : ℕ) : ZMod (l + 3)))) α β γ) *
        (((polyF x (Complex.exp (2 * Real.pi * Complex.I * ((j.1.val * m : ℕ) : ℂ) / ((l + 3 : ℕ) : ℂ))) α β γ) ^ 2)⁻¹) ^ (deg j) *
        (mB j : ℂ)‖ ≤
      (∏ u : X (rectBox (fun _ => m)),
        ‖polyF x (ωSite l (fun t => (((if t = 0 then j.1.val else if t = 1 then j.2.1.val else j.2.2.val) * m + (u t).val : ℕ) : ZMod (l + 3)))) α β γ‖) *
        (8 * (K : ℝ) * (2 * Real.pi * (m : ℝ) / R l) *
          (vNorm α β + (K : ℝ) * (4 * (m : ℝ) ^ 3 * vNorm α β ^ 2) * (1 + 4 * (m : ℝ) ^ 3 * vNorm α β ^ 2) ^ K)) * mB j :=
    fun j α β γ hv => ((b2_cube_F_bd (by omega) hm1 hc0 hx_lo hx_hi rfl (hdeg_le j) hk_fit j (φ j) (hsupp j) (htop j) (hmass_pos j) α β γ).2.2 hv).2
  have hB_lb : ∀ q ∈ dom, q ∈ Bset → _ := fun q hq hv_b =>
    b2_ball_pt hzm hm1 hz64 hrm hstep deg hdeg_le hdeg_indep hc0 hx_lo hx_hi hk_eq h2d_le hεh hεh1
      hV_ge2 hC0_ge1 hC0_le4 hlin_le hcub_le hK_C0_le hη_sum_le hm3_C1 mB hmass_pos Fcube hF_b hq hv_b
  have hG_cont : Continuous (fun q : ℝ × ℝ × ℝ => Gall q.1 q.2.1 q.2.2) := b2_G_cont x toX φ
  have hG_shift : ∀ α β γ, Gall α (β + Real.pi) (γ + Real.pi) = Gall α β γ :=
    fun α β γ => b2_G_shift hzm h2p x toX φ α β γ
  have h2pi : Complex.exp (Complex.I * (2 * (Real.pi : ℂ))) = 1 := by
    rw [mul_comm]; exact Complex.exp_two_pi_mul_I
  have h2pin : Complex.exp (-(Complex.I * (2 * (Real.pi : ℂ)))) = 1 := by
    rw [Complex.exp_neg, h2pi, inv_one]
  have hG_perβ : ∀ α β γ, Gall α (β + 2 * Real.pi) γ = Gall α β γ := fun α β γ => by
    have hsu : su2 α (β + 2 * Real.pi) γ = su2 α β γ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [su2, mul_add, Complex.exp_add, h2pi, h2pin]
    dsimp [Gall, Fcube, Frem, polyF]; simp_rw [hsu]
  have hG_perγ : ∀ α β γ, Gall α β (γ + 2 * Real.pi) = Gall α β γ := fun α β γ => by
    have hsu : su2 α β (γ + 2 * Real.pi) = su2 α β γ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [su2, mul_add, Complex.exp_add, h2pi, h2pin]
    dsimp [Gall, Fcube, Frem, polyF]; simp_rw [hsu]
  have htail_half_bd := b2_tail_half_bd hc0 hc0_hi hC0_lo hC0_log hV_big
  have hmain_lb : mTot / (400 * Vn * Real.sqrt Vn) ≤ (hopfInt Gall).re :=
    b2_main_ball_lb hVp (by linarith only [hV_ge2]) hcTail_pos hmTot_pos hC0_ge1 hG_cont hG_shift hG_perβ hG_perγ
      (fun q hd hq => by
        have h1 := (hB_lb q hd hq).1.1
        have hnn : 0 ≤ ‖star (su2 q.1 q.2.1 q.2.2 0 0)‖ ^ (V (torus l) - 2 * p) *
            (∏ y : X (torus l), ‖polyF x (ωSite l y) q.1 q.2.1 q.2.2‖) * mTot :=
          mul_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)) hmTot_pos.le
        nlinarith only [h1, hnn, hεh])
      (fun q hSin => by
        have haM_le : Real.arcsin (1 / (2 * Real.sqrt Vn)) ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
        have hd : q ∈ dom := ⟨⟨hSin.1.1, hSin.1.2.trans haM_le⟩,
          ⟨⟨by linarith only [hSin.2.1.1, haM_le], hSin.2.1.2.trans haM_le⟩, hSin.2.2⟩⟩
        exact (hB_lb q hd (b2_sin_v2_le hVp (by linarith only [hV_ge2]) hC0_ge1 hSin).2).2 hSin)
      (fun α β γ hge => by
        dsimp [Gall]; rw [mul_assoc, norm_mul, norm_pow]
        have ha1 : ‖star (su2 α β γ 0 0)‖ ≤ 1 := lg_ha_norm_le_one α β γ
        exact (mul_le_mul (pow_le_one₀ (norm_nonneg _) ha1) (hdecay0 α β γ hge) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
      htail_half_bd
  refine ⟨hdecay0, fun S hSc α β γ hv => by
      have h := hdecay_sub S hSc α β γ hv
      by_cases h0 : S.card = 0
      · rw [ite_eq_left h0] at h
        refine h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
          (Finset.prod_nonneg fun j _ => (hmass_pos j).le))
        have hnn : 0 ≤ (c0 / 2048) * Vn * vNorm α β ^ 2 := by positivity
        dsimp only [cTail, Vn]; linarith only [hnn]
      · rw [ite_eq_right h0] at h; exact h,
    hmain_lb, fun q hq hb => (hB_lb q hq hb).1, htail_half_bd⟩

end LowerB2c2

end FerroHelix
