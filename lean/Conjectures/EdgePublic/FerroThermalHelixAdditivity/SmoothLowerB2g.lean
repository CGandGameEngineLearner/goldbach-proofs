import Mathlib
import Conjectures.EdgePublic.FerroThermalHelixAdditivity.SmoothLowerB2c2
import Conjectures.EdgePublic.FerroThermalHelixAdditivity.SmoothLowerB2f

open scoped BigOperators Real Matrix Classical
open Filter Topology
open Conjectures.EdgePublic.FerroSingleDeficitEntropy
open FerroSpinGap hiding R X tip V card_X R_pos V_eq_R_pow

/-!
Window lower bound Case B2, Part 7:
`site_block_proj_W_lower` combining `site_hopf_bounds`, `intra_edge_kernel_le`,
`cross_edge_kernel_le`, `cinner_cross_swap_eq`, and the `SmoothLowerB2f` helpers.
-/

namespace FerroHelix

section LowerB2g

lemma b2g_continuous_finset_sum {X ι : Type*} [TopologicalSpace X] {M : Type*}
    [TopologicalSpace M] [AddCommMonoid M] [ContinuousAdd M]
    (s : Finset ι) {f : ι → X → M} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact (h1.add h2).congr fun x => by dsimp only [Pi.add_apply]; exact (Finset.sum_insert (f := fun i => f i x) ha).symm

lemma b2g_continuous_finset_prod {X ι : Type*} [TopologicalSpace X] {M : Type*}
    [TopologicalSpace M] [CommMonoid M] [ContinuousMul M]
    (s : Finset ι) {f : ι → X → M} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∏ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact (h1.mul h2).congr fun x => by dsimp only [Pi.mul_apply]; exact (Finset.prod_insert (f := fun i => f i x) ha).symm

lemma b2g_hopfInt_sum {ι : Type*} (g : ι → ℝ → ℝ → ℝ → ℂ)
    (hc : ∀ i, Continuous (fun q : ℝ × ℝ × ℝ => g i q.1 q.2.1 q.2.2))
    (s : Finset ι) :
    hopfInt (fun α β γ => ∑ i ∈ s, g i α β γ) = ∑ i ∈ s, hopfInt (g i) := by
  induction s using Finset.induction_on with
  | empty => simp [hopfInt]
  | @insert e s he ih =>
    have hcs : Continuous (fun q : ℝ × ℝ × ℝ => ∑ e' ∈ s, g e' q.1 q.2.1 q.2.2) :=
      b2g_continuous_finset_sum s fun e' _ => hc e'
    have hfg : ∀ α β γ, (∑ i ∈ insert e s, g i α β γ) = g e α β γ + ∑ e' ∈ s, g e' α β γ :=
      fun α β γ => Finset.sum_insert he
    have hα : ∀ α,
        (∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi),
          (g e α β γ + ∑ e' ∈ s, g e' α β γ)) =
        (∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi), g e α β γ) +
        (∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi), ∑ e' ∈ s, g e' α β γ) := fun α => by
      have hγ : ∀ β,
          (∫ γ in (0 : ℝ)..(2 * Real.pi), (g e α β γ + ∑ e' ∈ s, g e' α β γ)) =
          (∫ γ in (0 : ℝ)..(2 * Real.pi), g e α β γ) +
          (∫ γ in (0 : ℝ)..(2 * Real.pi), ∑ e' ∈ s, g e' α β γ) := fun β =>
        intervalIntegral.integral_add
          (((hc e).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
          ((hcs.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
      simp_rw [hγ]
      have hce_α : Continuous (Function.uncurry fun β γ => g e α β γ) :=
        (hc e).comp (continuous_const.prodMk continuous_id)
      have hcs_α : Continuous (Function.uncurry fun β γ => ∑ e' ∈ s, g e' α β γ) :=
        hcs.comp (continuous_const.prodMk continuous_id)
      exact intervalIntegral.integral_add
        ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hce_α 0 (2 * Real.pi)).intervalIntegrable _ _)
        ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcs_α 0 (2 * Real.pi)).intervalIntegrable _ _)
    have hcb1 : Continuous (Function.uncurry fun α β => ∫ γ in (0 : ℝ)..(2 * Real.pi), g e α β γ) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (p : ℝ × ℝ) γ => g e p.1 p.2 γ)
        ((hc e).comp (Continuous.prodMk (continuous_fst.comp continuous_fst)
          (Continuous.prodMk (continuous_snd.comp continuous_fst) continuous_snd))) 0 (2 * Real.pi)
    have hcb2 : Continuous (Function.uncurry fun α β => ∫ γ in (0 : ℝ)..(2 * Real.pi), ∑ e' ∈ s, g e' α β γ) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (p : ℝ × ℝ) γ => ∑ e' ∈ s, g e' p.1 p.2 γ)
        (hcs.comp (Continuous.prodMk (continuous_fst.comp continuous_fst)
          (Continuous.prodMk (continuous_snd.comp continuous_fst) continuous_snd))) 0 (2 * Real.pi)
    have hc1 : Continuous (fun α => (Real.sin (2 * α) : ℂ) *
        ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi), g e α β γ) :=
      (Complex.continuous_ofReal.comp (Real.continuous_sin.comp (continuous_const.mul continuous_id))).mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcb1 0 (2 * Real.pi))
    have hc2 : Continuous (fun α => (Real.sin (2 * α) : ℂ) *
        ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi), ∑ e' ∈ s, g e' α β γ) :=
      (Complex.continuous_ofReal.comp (Real.continuous_sin.comp (continuous_const.mul continuous_id))).mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcb2 0 (2 * Real.pi))
    rw [Finset.sum_insert he, ← ih]
    unfold hopfInt
    have hrew : (∫ α in (0 : ℝ)..(Real.pi / 2), (Real.sin (2 * α) : ℂ) *
        ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi), ∑ i ∈ insert e s, g i α β γ) =
      (∫ α in (0 : ℝ)..(Real.pi / 2),
        ((Real.sin (2 * α) : ℂ) * ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi), g e α β γ) +
        ((Real.sin (2 * α) : ℂ) * ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi), ∑ e' ∈ s, g e' α β γ)) := by
      refine intervalIntegral.integral_congr fun α _ => ?_
      simp_rw [hfg α]; rw [hα α, mul_add]
    rw [hrew, intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _), mul_add]

lemma b2g_hshift_e {l p : ℕ} (h2p : 2 * p ≤ V (torus l)) (ψ : CState l)
    (e : Conjectures.EdgePublic.FerroSingleDeficitEntropy.E (torus l)) (α β γ : ℝ) :
    let gE := fun (α β γ : ℝ) => (star (su2 α β γ 0 0)) ^ (V (torus l) - 2 * p) *
      ((1 / 2 : ℂ) * (cinner ψ (actAll (su2 α β γ) ψ) -
        cinner ψ (actAll (su2 α β γ) (swapState e.1 (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e) ψ))))
    gE α (β + Real.pi) (γ + Real.pi) = gE α β γ := by
  intro gE
  have hneg_cancel : (-1 : ℂ) ^ (V (torus l) - 2 * p) * (-1 : ℂ) ^ (V (torus l)) = 1 := by
    rw [← pow_add, show V (torus l) - 2 * p + V (torus l) = 2 * (V (torus l) - p) by omega,
      pow_mul]; norm_num
  obtain ⟨hs, _, _⟩ := su2_shift_sym α β γ
  have hact_s : ∀ u : CState l,
      (star ((-su2 α β γ) 0 0)) ^ (V (torus l) - 2 * p) * cinner ψ (actAll (-su2 α β γ) u) =
      (star (su2 α β γ 0 0)) ^ (V (torus l) - 2 * p) * cinner ψ (actAll (su2 α β γ) u) := fun u => by
    rw [actAll_neg]; unfold cinner
    rw [Matrix.neg_apply, star_neg, neg_eq_neg_one_mul (star (su2 α β γ 0 0)), mul_pow]
    simp only [Pi.smul_apply, smul_eq_mul]
    set S : ℂ := ∑ A : Finset (FerroSpinGap.X l), star (ψ A) * actAll (su2 α β γ) u A
    set w : ℂ := (star (su2 α β γ 0 0)) ^ (V (torus l) - 2 * p)
    have hpull : (∑ A : Finset (FerroSpinGap.X l), star (ψ A) * ((-1 : ℂ) ^ V (torus l) * actAll (su2 α β γ) u A)) =
        (-1 : ℂ) ^ V (torus l) * S := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hpull, show ((-1 : ℂ) ^ (V (torus l) - 2 * p) * w) * ((-1 : ℂ) ^ V (torus l) * S) =
        ((-1 : ℂ) ^ (V (torus l) - 2 * p) * (-1 : ℂ) ^ V (torus l)) * (w * S) by ring,
      hneg_cancel, one_mul]
  dsimp only [gE]
  have hmul : ∀ a b c : ℂ, a * ((1 / 2 : ℂ) * (b - c)) = (1 / 2 : ℂ) * (a * b - a * c) :=
    fun _ _ _ => by ring
  rw [hs, hmul, hmul, hact_s ψ, hact_s (swapState e.1 (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e) ψ)]

lemma b2g_cont_cinner {l p : ℕ} (u v : CState l) :
    Continuous (fun q : ℝ × ℝ × ℝ =>
      (star (su2 q.1 q.2.1 q.2.2 0 0)) ^ (V (torus l) - 2 * p) * cinner u (actAll (su2 q.1 q.2.1 q.2.2) v)) := by
  have hc_su : ∀ r c : Fin 2, Continuous (fun q : ℝ × ℝ × ℝ => su2 q.1 q.2.1 q.2.2 r c) := fun r c => by
    fin_cases r <;> fin_cases c <;> simp only [su2, Matrix.of_apply] <;> fun_prop
  refine (Continuous.pow ((hc_su 0 0).star) _).mul ?_
  unfold cinner actAll
  refine b2g_continuous_finset_sum _ fun A _ => continuous_const.mul ?_
  refine b2g_continuous_finset_sum _ fun B _ => (b2g_continuous_finset_prod _ fun y _ => hc_su _ _).mul continuous_const

lemma b2g_hForm_eq {l p : ℕ} (h2p : 2 * p ≤ V (torus l)) (ψ : CState l) :
    let gE : Conjectures.EdgePublic.FerroSingleDeficitEntropy.E (torus l) → ℝ → ℝ → ℝ → ℂ := fun e α β γ =>
      (star (su2 α β γ 0 0)) ^ (V (torus l) - 2 * p) *
        ((1 / 2 : ℂ) * (cinner ψ (actAll (su2 α β γ) ψ) -
          cinner ψ (actAll (su2 α β γ) (swapState e.1 (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e) ψ))))
    hFormC (projS l p ψ) =
      ((V (torus l) - 2 * p + 1 : ℕ) : ℝ) * ∑ e : Conjectures.EdgePublic.FerroSingleDeficitEntropy.E (torus l),
        lgμ * ∫ q, Real.sin (2 * q.1) * (gE e q.1 q.2.1 q.2.2).re ∂lgvol3 := by
  intro gE
  rw [hFormC_projS_eq h2p ψ]; refine congrArg (((V (torus l) - 2 * p + 1 : ℕ) : ℝ) * ·) ?_
  have hH : ∀ α β γ,
      (star (su2 α β γ 0 0)) ^ (V (torus l) - 2 * p) * cinner ψ (actAll (su2 α β γ) (HState l ψ)) =
      ∑ e : Conjectures.EdgePublic.FerroSingleDeficitEntropy.E (torus l), gE e α β γ := fun α β γ => by
    dsimp only [gE]; rw [← Finset.mul_sum, ← Finset.mul_sum]; congr 2
    unfold cinner actAll HState
    have h1 : ∀ (A B : Finset (FerroSpinGap.X l)),
        (∏ x : FerroSpinGap.X l, su2 α β γ (ind A x) (ind B x)) *
          ((1 / 2 : ℂ) * ∑ e : Conjectures.EdgePublic.FerroSingleDeficitEntropy.E (torus l),
            (ψ B - swapState e.1 (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e) ψ B)) =
        (1 / 2 : ℂ) * ∑ e : Conjectures.EdgePublic.FerroSingleDeficitEntropy.E (torus l),
          (∏ x : FerroSpinGap.X l, su2 α β γ (ind A x) (ind B x)) *
            (ψ B - swapState e.1 (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e) ψ B) :=
      fun _ _ => by rw [← mul_assoc, mul_comm _ (1 / 2 : ℂ), mul_assoc, Finset.mul_sum]
    calc (∑ A : Finset (FerroSpinGap.X l), star (ψ A) *
          ∑ B : Finset (FerroSpinGap.X l), (∏ x, su2 α β γ (ind A x) (ind B x)) *
            ((1 / 2 : ℂ) * ∑ e : Conjectures.EdgePublic.FerroSingleDeficitEntropy.E (torus l),
              (ψ B - swapState e.1 (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e) ψ B)))
        = ∑ A, (1 / 2 : ℂ) * ∑ e : Conjectures.EdgePublic.FerroSingleDeficitEntropy.E (torus l),
            star (ψ A) * ∑ B, (∏ x, su2 α β γ (ind A x) (ind B x)) *
              (ψ B - swapState e.1 (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e) ψ B) :=
          Finset.sum_congr rfl fun A _ => by
            trans star (ψ A) * ∑ B : Finset (FerroSpinGap.X l), (1 / 2 : ℂ) * ∑ e : Conjectures.EdgePublic.FerroSingleDeficitEntropy.E (torus l), (∏ x, su2 α β γ (ind A x) (ind B x)) *
                (ψ B - swapState e.1 (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e) ψ B)
            · exact congrArg (star (ψ A) * ·) (Finset.sum_congr rfl fun B _ => h1 A B)
            rw [← Finset.mul_sum, Finset.sum_comm, mul_left_comm, Finset.mul_sum]
      _ = (1 / 2 : ℂ) * ∑ e : Conjectures.EdgePublic.FerroSingleDeficitEntropy.E (torus l),
            ∑ A, star (ψ A) * ∑ B, (∏ x, su2 α β γ (ind A x) (ind B x)) *
              (ψ B - swapState e.1 (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e) ψ B) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ = _ := congrArg ((1 / 2 : ℂ) * ·) (Finset.sum_congr rfl fun e _ => by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun A _ => ?_
          rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1
          exact Finset.sum_congr rfl fun B _ => by ring)
  have hc_e : ∀ e, Continuous (fun q : ℝ × ℝ × ℝ => gE e q.1 q.2.1 q.2.2) := fun e => by
    have h1 := b2g_cont_cinner (p := p) ψ ψ
    have h2 := b2g_cont_cinner (p := p) ψ (swapState e.1 (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e) ψ)
    refine ((h1.sub h2).const_mul (1 / 2 : ℂ)).congr fun q => ?_
    change (1 / 2 : ℂ) * (_ - _) = _ * ((1 / 2 : ℂ) * (_ - _))
    rw [← mul_sub, mul_left_comm]
  have hsum_hopf : (hopfInt (fun α β γ => ∑ e, gE e α β γ)).re = ∑ e, (hopfInt (gE e)).re := by
    rw [b2g_hopfInt_sum gE hc_e Finset.univ, Complex.re_sum]
  rw [show (fun α β γ => (star (su2 α β γ 0 0)) ^ (V (torus l) - 2 * p) * cinner ψ (actAll (su2 α β γ) (HState l ψ))) =
      fun α β γ => ∑ e, gE e α β γ from funext fun α => funext fun β => funext fun γ => hH α β γ, hsum_hopf]
  exact Finset.sum_congr rfl fun e _ => hopfInt_eq_lgvol3 (gE e) (hc_e e) (b2g_hshift_e h2p ψ e)
    (fun α β γ => by dsimp only [gE]; rw [(su2_shift_sym α β γ).2.1])
    (fun α β γ => by dsimp only [gE]; rw [(su2_shift_sym α β γ).2.2])


lemma b2g_hqst_e {l : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hx1' : x ≤ 1)
    (hgap_nn : 0 ≤ FerroSpinGap.gap l) (hsmall_gap : FerroSpinGap.gap l ≤ 1 / 2)
    (e : Conjectures.EdgePublic.FerroSingleDeficitEntropy.E (torus l)) :
    ‖(Real.sqrt 2 : ℂ)⁻¹ * (qVec x (ωSite l e.1) (ωSite l (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e)) 1 0 -
        qVec x (ωSite l e.1) (ωSite l (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e)) 0 1)‖ ^ 2 ≤ 1 ∧
      ‖(Real.sqrt 2 : ℂ)⁻¹ * (qVec x (ωSite l e.1) (ωSite l (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e)) 1 0 +
        qVec x (ωSite l e.1) (ωSite l (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e)) 0 1)‖ ^ 2 ≤
        2 * x ^ 2 * (if e.2 = 0 then FerroSpinGap.gap l else 0) := by
    by_cases hd : e.2 = 0
    · rw [ite_eq_left hd]
      have hv0 : ((Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e) 0).val = ((e.1 0).val + 1) % (l + 3) := by
        change (e.1 0 + if (0 : Fin 3) = e.2 then 1 else 0).val = _
        rw [ite_eq_left hd.symm, ZMod.val_add, ZMod.val_one_eq_one_mod _ |>.trans (Nat.mod_eq_of_lt (by omega))]
      have hrel : ωSite l (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e) =
          ωSite l e.1 * Complex.exp (Complex.I * (2 * Real.pi / R l : ℝ)) := by
        unfold ωSite; rw [hv0, ← Complex.exp_add]
        have hR : R l = ((l + 3 : ℕ) : ℝ) := by unfold R; push_cast; ring
        obtain ⟨kq, hkq⟩ : ∃ kq : ℕ, (e.1 0).val + 1 = kq * (l + 3) + ((e.1 0).val + 1) % (l + 3) :=
          ⟨((e.1 0).val + 1) / (l + 3), by rw [Nat.mul_comm]; exact (Nat.div_add_mod _ _).symm⟩
        have hdiff : 2 * Real.pi * Complex.I * (((e.1 0).val + 1) % (l + 3) : ℕ) / ((l : ℂ) + 3) =
            (2 * Real.pi * Complex.I * ((e.1 0).val : ℂ) / ((l : ℂ) + 3) + Complex.I * (2 * Real.pi / R l : ℝ)) -
            (kq : ℂ) * (2 * Real.pi * Complex.I) := by
          have hnz : (l : ℂ) + 3 ≠ 0 := by exact_mod_cast (by omega : l + 3 ≠ 0)
          have hqC : (((e.1 0).val : ℂ) + 1) = (kq : ℂ) * ((l : ℂ) + 3) + ((((e.1 0).val + 1) % (l + 3) : ℕ) : ℂ) := by
            have h := congrArg (Nat.cast (R := ℂ)) hkq; push_cast at h; exact h
          rw [hR]; push_cast
          rw [show ((((e.1 0).val + 1) % (l + 3) : ℕ) : ℂ) = ((e.1 0).val : ℂ) + 1 - (kq : ℂ) * ((l : ℂ) + 3) by
            linear_combination -hqC]
          field_simp [hnz]
        trans Complex.exp (2 * Real.pi * Complex.I * (((e.1 0).val + 1) % (l + 3) : ℕ) / ((l : ℂ) + 3))
        · congr 1; push_cast; ring
        rw [hdiff, Complex.exp_sub, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, div_one]
        congr 1; push_cast; ring
      obtain ⟨hqs, hqt⟩ := qVec_st_decomp l (ωSite_norm l e.1) (ωSite_norm l _) hrel
      constructor
      · rw [hqs, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        have hxg0 : 0 ≤ x * FerroSpinGap.gap l := mul_nonneg hx0 hgap_nn
        have hxg1 : x * FerroSpinGap.gap l ≤ 1 := by nlinarith only [hx0, hx1', hgap_nn, hsmall_gap]
        nlinarith only [hxg0, hxg1]
      · rw [hqt]
        have hsin2 : Real.sin (2 * Real.pi / FerroSpinGap.R l) ^ 2 ≤ 2 * FerroSpinGap.gap l := by
          unfold FerroSpinGap.gap
          nlinarith only [Real.cos_sq_add_sin_sq (2 * Real.pi / FerroSpinGap.R l),
            Real.cos_le_one (2 * Real.pi / FerroSpinGap.R l),
            Real.neg_one_le_cos (2 * Real.pi / FerroSpinGap.R l)]
        exact (mul_le_mul_of_nonneg_left hsin2 (sq_nonneg x)).trans_eq (by ring)
    · rw [ite_eq_right hd]
      have hv0 : (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e) 0 = e.1 0 := by
        change e.1 0 + (if (0 : Fin 3) = e.2 then 1 else 0) = e.1 0
        simp [Ne.symm hd]
      have heq_ω : ωSite l (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e) = ωSite l e.1 := by
        unfold ωSite; rw [hv0]
      rw [heq_ω]; unfold qVec
      have hww : ωSite l e.1 * star (ωSite l e.1) = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, ωSite_norm]; simp
      have hww' : star (ωSite l e.1) * ωSite l e.1 = 1 := by rw [mul_comm]; exact hww
      have hsq2 : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (1 / 2 : ℂ) := by
        rw [← mul_inv, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      constructor
      · dsimp only
        rw [mul_assoc (x : ℂ), hww, mul_assoc (x : ℂ), hww',
          show ((1 - x : ℝ) : ℂ) + (x : ℂ) * 1 = 1 by push_cast; ring,
          show (Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ * 1 - -(Real.sqrt 2 : ℂ)⁻¹ * 1) = 1 by linear_combination 2 * hsq2]
        norm_num
      · dsimp only
        rw [mul_assoc (x : ℂ), hww, mul_assoc (x : ℂ), hww',
          show (Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ * (((1 - x : ℝ) : ℂ) + (x : ℂ) * 1) +
            -(Real.sqrt 2 : ℂ)⁻¹ * (((1 - x : ℝ) : ℂ) + (x : ℂ) * 1)) = 0 by ring]
        simp

lemma b2g_hne_end {l : ℕ} (e : Conjectures.EdgePublic.FerroSingleDeficitEntropy.E (torus l)) :
    e.1 ≠ Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e := fun eq => by
  have h := congrFun eq e.2
  change e.1 e.2 = e.1 e.2 + (if e.2 = e.2 then 1 else 0) at h
  rw [ite_eq_left rfl] at h
  have h10 : (1 : ZMod (l + 3)) = 0 := by linear_combination -h
  have := congrArg ZMod.val h10
  rw [ZMod.val_one'' (by omega), ZMod.val_zero] at this; omega

lemma b2g_hrat_frac {εh gval : ℝ} (hεh : 0 < εh) (hεh1 : εh ≤ 1 / 4)
    (hcoeff_bd : (1 + εh) ^ 4 / (1 - εh) ^ 4 ≤ 1 + 12 * εh) (hg : 0 ≤ gval)
    (a : ℝ) (ha : 0 ≤ a) :
    (1 + εh) / (1 - εh) ^ 4 * ((1 + εh) ^ 2 * gval * a) ≤
      (1 + 12 * εh) * a * gval := by
  have h1e_pos : 0 < 1 - εh := by linarith
  have h1 : (1 + εh) / (1 - εh) ^ 4 * (1 + εh) ^ 2 ≤ (1 + εh) ^ 4 / (1 - εh) ^ 4 := by
    rw [div_mul_eq_mul_div, show (1 + εh) * (1 + εh) ^ 2 = (1 + εh) ^ 3 by ring]
    refine div_le_div_of_nonneg_right ?_ (pow_nonneg h1e_pos.le 4)
    exact pow_le_pow_right₀ (by linarith) (by decide : 3 ≤ 4)
  have h2 := h1.trans hcoeff_bd
  nlinarith only [h2, mul_nonneg ha hg]

lemma b2g_fac_cube_poly2 {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → ℝ) (hf : ∀ a, 0 < f a) (u v : α) (huv : u ≠ v) :
    (∏ a : {a : α // a ≠ u ∧ a ≠ v}, f a.1) = (∏ a : α, f a) / (f u * f v) := by
  rw [eq_div_iff (mul_pos (hf u) (hf v)).ne',
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u),
    ← Finset.mul_prod_erase (Finset.univ.erase u) _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ _⟩), mul_comm]
  rw [show (∏ a : {a : α // a ≠ u ∧ a ≠ v}, f a.1) = ∏ a ∈ (Finset.univ.erase u).erase v, f a from
    Finset.prod_bij (fun a _ => a.1) (fun a _ => Finset.mem_erase.mpr ⟨a.2.2, Finset.mem_erase.mpr ⟨a.2.1, Finset.mem_univ _⟩⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun a ha => ⟨⟨a, (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1, (Finset.mem_erase.mp ha).1⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)]
  ring

lemma b2g_cross_rest_fac {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {site : Idx → Type*} [∀ i, Fintype (site i)] [∀ i, DecidableEq (site i)]
    (fR : Idx → ℝ) (hfR : ∀ i, 0 ≤ fR i)
    (pf : ∀ i, site i → ℝ) (hpf : ∀ i a, 0 < pf i a)
    (mFn : Idx → ℝ) (hmFn : ∀ i, 0 < mFn i)
    (i1 i2 : Idx) (hne : i1 ≠ i2) (u1 : site i1) (u2 : site i2)
    {εh Ptot mTot : ℝ} (hεh : 0 < εh) (hεh1 : εh ≤ 1 / 4)
    (hblk1 : (1 - εh) ^ 2 * (∏ a : site i1, pf i1 a) * mFn i1 ≤ fR i1 * pf i1 u1)
    (hblk2 : (1 - εh) ^ 2 * (∏ a : site i2, pf i2 a) * mFn i2 ≤ fR i2 * pf i2 u2)
    (hprod_hi : (∏ i : Idx, fR i) ≤ (1 + εh) * Ptot * mTot) :
    (∏ i ∈ (Finset.univ.erase i1).erase i2, fR i) *
      (∏ u : {u : site i1 // u ≠ u1}, pf i1 u.1) *
      (∏ u : {u : site i2 // u ≠ u2}, pf i2 u.1) * mFn i1 * mFn i2 ≤
      ((1 + εh) / (1 - εh) ^ 4) * Ptot * mTot := by
  have h1e_pos : 0 < 1 - εh := by linarith
  have hsplit_all : ∏ i : Idx, fR i = fR i1 * fR i2 * ∏ i ∈ (Finset.univ.erase i1).erase i2, fR i := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i1),
      ← Finset.mul_prod_erase (Finset.univ.erase i1) _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)]
    ring
  have hp_u : ∀ (i' : Idx) (u' : site i'),
      (∏ u : {u : site i' // u ≠ u'}, pf i' u.1) * pf i' u' = ∏ a : site i', pf i' a := fun i' u' => by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u'), mul_comm]
    congr 1; exact Finset.prod_bij (fun a _ => a.1) (fun a _ => Finset.mem_erase.mpr ⟨a.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h => Subtype.ext h) (fun a ha => ⟨⟨a, (Finset.mem_erase.mp ha).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
  have hlo12 := mul_le_mul hblk1 hblk2
    (mul_nonneg (mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ => (hpf _ _).le)) (hmFn _).le)
    (mul_nonneg (hfR _) (hpf _ _).le)
  have hp_pos : 0 < (∏ a : site i1, pf i1 a) * (∏ a : site i2, pf i2 a) :=
    mul_pos (Finset.prod_pos fun _ _ => hpf _ _) (Finset.prod_pos fun _ _ => hpf _ _)
  rw [show ((1 + εh) / (1 - εh) ^ 4) * Ptot * mTot = ((1 + εh) * Ptot * mTot) / (1 - εh) ^ 4 by ring,
    le_div_iff₀ (pow_pos h1e_pos 4)]
  refine le_of_mul_le_mul_right ?_ hp_pos
  have h1 := mul_le_mul_of_nonneg_left hlo12 (Finset.prod_nonneg (s := (Finset.univ.erase i1).erase i2) fun i _ => hfR i)
  have h2 := mul_le_mul_of_nonneg_right h1
    (mul_nonneg (Finset.prod_nonneg (s := (Finset.univ : Finset {u : site i1 // u ≠ u1})) fun u _ => (hpf i1 u.1).le)
      (Finset.prod_nonneg (s := (Finset.univ : Finset {u : site i2 // u ≠ u2})) fun u _ => (hpf i2 u.1).le))
  have h3 := mul_le_mul_of_nonneg_right hprod_hi
    (mul_nonneg (mul_nonneg (hpf i1 u1).le (hpf i2 u2).le)
      (mul_nonneg (Finset.prod_nonneg (s := (Finset.univ : Finset {u : site i1 // u ≠ u1})) fun u _ => (hpf i1 u.1).le)
        (Finset.prod_nonneg (s := (Finset.univ : Finset {u : site i2 // u ≠ u2})) fun u _ => (hpf i2 u.1).le)))
  rw [hsplit_all] at h3
  have hpu1 := hp_u i1 u1
  have hpu2 := hp_u i2 u2
  have hLHS :
      (∏ i ∈ (Finset.univ.erase i1).erase i2, fR i) *
        (∏ u : {u : site i1 // u ≠ u1}, pf i1 u.1) *
        (∏ u : {u : site i2 // u ≠ u2}, pf i2 u.1) * mFn i1 * mFn i2 * (1 - εh) ^ 4 *
        ((∏ a : site i1, pf i1 a) * (∏ a : site i2, pf i2 a)) =
      (∏ i ∈ (Finset.univ.erase i1).erase i2, fR i) *
        (((1 - εh) ^ 2 * (∏ a : site i1, pf i1 a) * mFn i1) *
          ((1 - εh) ^ 2 * (∏ a : site i2, pf i2 a) * mFn i2)) *
        ((∏ u : {u : site i1 // u ≠ u1}, pf i1 u.1) * (∏ u : {u : site i2 // u ≠ u2}, pf i2 u.1)) := by ring
  have hMID :
      (∏ i ∈ (Finset.univ.erase i1).erase i2, fR i) * (fR i1 * pf i1 u1 * (fR i2 * pf i2 u2)) *
        ((∏ u : {u : site i1 // u ≠ u1}, pf i1 u.1) * (∏ u : {u : site i2 // u ≠ u2}, pf i2 u.1)) =
      fR i1 * fR i2 * (∏ i ∈ (Finset.univ.erase i1).erase i2, fR i) *
        (pf i1 u1 * pf i2 u2 * ((∏ u : {u : site i1 // u ≠ u1}, pf i1 u.1) * (∏ u : {u : site i2 // u ≠ u2}, pf i2 u.1))) := by ring
  have hRHS :
      (1 + εh) * Ptot * mTot *
        (pf i1 u1 * pf i2 u2 * ((∏ u : {u : site i1 // u ≠ u1}, pf i1 u.1) * (∏ u : {u : site i2 // u ≠ u2}, pf i2 u.1))) =
      (1 + εh) * Ptot * mTot * ((∏ a : site i1, pf i1 a) * (∏ a : site i2, pf i2 a)) := by
    rw [show pf i1 u1 * pf i2 u2 * ((∏ u : {u : site i1 // u ≠ u1}, pf i1 u.1) * (∏ u : {u : site i2 // u ≠ u2}, pf i2 u.1)) =
        ((∏ u : {u : site i1 // u ≠ u1}, pf i1 u.1) * pf i1 u1) * ((∏ u : {u : site i2 // u ≠ u2}, pf i2 u.1) * pf i2 u2) by ring,
      hpu1, hpu2]
  linarith only [h2, h3, hLHS, hMID, hRHS]

lemma b2g_hintra_rest_fac {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {α : Type*} [Fintype α] [DecidableEq α]
    (fR : Idx → ℝ) (hfR : ∀ i, 0 ≤ fR i) (i0 : Idx)
    (pf : α → ℝ) (hpf : ∀ a, 0 < pf a) (u1 u2 : α) (h12 : u1 ≠ u2)
    {εh Ptot mTot m0 : ℝ} (hεh : 0 < εh) (hεh1 : εh ≤ 1 / 4) (hm0 : 0 < m0)
    (hF_lo : (1 - εh) * (∏ a : α, pf a) * m0 ≤ fR i0)
    (hp1_lo : 1 - εh ≤ pf u1) (hp2_lo : 1 - εh ≤ pf u2)
    (hprod_hi : (∏ i : Idx, fR i) ≤ (1 + εh) * Ptot * mTot) :
    (∏ i ∈ Finset.univ.erase i0, fR i) *
      (∏ u : {u : α // u ≠ u1 ∧ u ≠ u2}, pf u.1) * m0 ≤
      ((1 + εh) / (1 - εh) ^ 3) * Ptot * mTot := by
  have h1e_pos : 0 < 1 - εh := by linarith
  have hsp : ∏ i : Idx, fR i = fR i0 * ∏ i ∈ Finset.univ.erase i0, fR i :=
    (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)).symm
  have hlo_all := mul_le_mul hF_lo (mul_le_mul hp1_lo hp2_lo h1e_pos.le (hpf u1).le)
    (mul_nonneg h1e_pos.le h1e_pos.le) (hfR i0)
  have hp_u2 := b2g_fac_cube_poly2 pf hpf u1 u2 h12
  have hp_pos : 0 < ∏ a : α, pf a := Finset.prod_pos fun a _ => hpf a
  rw [show ((1 + εh) / (1 - εh) ^ 3) * Ptot * mTot = ((1 + εh) * Ptot * mTot) / (1 - εh) ^ 3 by ring,
    le_div_iff₀ (pow_pos h1e_pos 3)]
  refine le_of_mul_le_mul_right ?_ hp_pos
  have h1 := mul_le_mul_of_nonneg_left hlo_all (Finset.prod_nonneg (s := Finset.univ.erase i0) fun i _ => hfR i)
  have h2 := mul_le_mul_of_nonneg_right h1 (Finset.prod_nonneg (s := (Finset.univ : Finset {u : α // u ≠ u1 ∧ u ≠ u2})) fun u _ => (hpf u.1).le)
  have h3 := mul_le_mul_of_nonneg_right hprod_hi
    (mul_nonneg (mul_nonneg (hpf u1).le (hpf u2).le)
      (Finset.prod_nonneg (s := (Finset.univ : Finset {u : α // u ≠ u1 ∧ u ≠ u2})) fun u _ => (hpf u.1).le))
  rw [hsp] at h3
  have hpu : (∏ u : {u : α // u ≠ u1 ∧ u ≠ u2}, pf u.1) * (pf u1 * pf u2) = ∏ a : α, pf a := by
    rw [hp_u2]; field_simp [(hpf u1).ne', (hpf u2).ne']
  have hLHS :
      (∏ i ∈ Finset.univ.erase i0, fR i) * (∏ u : {u : α // u ≠ u1 ∧ u ≠ u2}, pf u.1) * m0 * (1 - εh) ^ 3 * (∏ a : α, pf a) =
      (∏ i ∈ Finset.univ.erase i0, fR i) * ((1 - εh) * (∏ a : α, pf a) * m0 * ((1 - εh) * (1 - εh))) *
        (∏ u : {u : α // u ≠ u1 ∧ u ≠ u2}, pf u.1) := by ring
  have hMID :
      (∏ i ∈ Finset.univ.erase i0, fR i) * (fR i0 * (pf u1 * pf u2)) * (∏ u : {u : α // u ≠ u1 ∧ u ≠ u2}, pf u.1) =
      fR i0 * (∏ i ∈ Finset.univ.erase i0, fR i) * ((pf u1 * pf u2) * (∏ u : {u : α // u ≠ u1 ∧ u ≠ u2}, pf u.1)) := by ring
  have hRHS :
      (1 + εh) * Ptot * mTot * ((pf u1 * pf u2) * (∏ u : {u : α // u ≠ u1 ∧ u ≠ u2}, pf u.1)) =
      (1 + εh) * Ptot * mTot * (∏ a : α, pf a) := by rw [mul_comm (pf u1 * pf u2), hpu]
  linarith only [h2, h3, hLHS, hMID, hRHS]

lemma b2g_hK_sum {l m z r K : ℕ}
    (hzm : z * m + r = l + 3) (hm1 : 1 ≤ m) (hz2 : 2 ≤ z)
    (deg : Fin z × Fin z × Fin z → ℕ)
    (hdeg_le : ∀ j, deg j ≤ K)
    (hk_fit : 2 * K + 1 ≤ m ^ 3)
    {δct t : ℝ} (hδct : 0 < δct) (ht_nn : 0 ≤ t)
    (hsmall_K_m3 : ((K : ℝ) + 1) / (m : ℝ) ^ 3 ≤ δct ^ 2)
    (φ : ∀ j : Fin z × Fin z × Fin z, Finset (X (rectBox (fun _ => m))) → ℝ)
    (hsupp : ∀ j S, S.card ≠ deg j → φ j S = 0)
    (hmass_pos : ∀ j, 0 < ∑ S, φ j S ^ 2) :
    let toX : Fin z × Fin z × Fin z → X (rectBox (fun _ => m)) → X (torus l) :=
      fun ⟨j0, j1, j2⟩ u t =>
        (((if t = 0 then j0.val else if t = 1 then j1.val else j2.val) * m + (u t).val : ℕ) : ZMod (l + 3))
    let P := mkSlabPartGen l m z r hzm hm1 (by omega) deg (fun j => by have := hdeg_le j; omega)
    let φ_all : ∀ i : P.Idx, Finset (P.site i) → ℝ := fun i => match i with
      | Sum.inl j => φ j
      | Sum.inr _ => fun S => if S = ∅ then 1 else 0
    let mB : Fin z × Fin z × Fin z → ℝ := fun j => ∑ S, φ j S ^ 2
    let Ecr := Finset.univ.filter (fun e : Conjectures.EdgePublic.FerroSingleDeficitEntropy.E (torus l) =>
      (P.equiv.symm e.1).1 ≠ (P.equiv.symm (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e)).1)
    let dB : Fin z × Fin z × Fin z → ℝ := fun j =>
      (1 / 2 : ℝ) * ∑ e ∈ Ecr,
        ∑ S ∈ Finset.univ.filter (fun S : Finset (X (rectBox (fun _ => m))) =>
          (∃ a, toX j a = e.1 ∧ a ∈ S) ∨
          (∃ a, toX j a = Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e ∧ a ∈ S)),
          φ j S ^ 2
    let tE : Conjectures.EdgePublic.FerroSingleDeficitEntropy.E (torus l) → ℝ := fun e =>
      if e.2 = 0 then t else 0
    let occAt : ∀ (j : Fin z × Fin z × Fin z) (u : X (rectBox (fun _ => m))), ℝ := fun j u =>
      ∑ S ∈ Finset.univ.filter (fun S : Finset (X (rectBox (fun _ => m))) => u ∈ S), φ j S ^ 2
    let K_e : Conjectures.EdgePublic.FerroSingleDeficitEntropy.E (torus l) → ℝ := fun e =>
      match P.equiv.symm e.1, P.equiv.symm (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e) with
      | ⟨Sum.inl j1, u1⟩, ⟨Sum.inl j2, u2⟩ =>
        if j1 = j2 then
          ((1 + 4 * δct) * ((1 / 4 : ℝ) * P.edgeIntEnergy φ_all (Sum.inl j1) e) +
            (1 + 2 * δct) * (tE e * mB j1) +
            10 * δct⁻¹ * (tE e * (occAt j1 u1 + occAt j1 u2))) / mB j1
        else
          (1 + 3 * δct) * (tE e + (1 / 2 : ℝ) * (occAt j1 u1 / mB j1 + occAt j2 u2 / mB j2))
      | ⟨Sum.inl j1, u1⟩, ⟨Sum.inr _, _⟩ => (1 + 3 * δct) * (tE e + (1 / 2 : ℝ) * (occAt j1 u1 / mB j1))
      | ⟨Sum.inr _, _⟩, ⟨Sum.inl j2, u2⟩ => (1 + 3 * δct) * (tE e + (1 / 2 : ℝ) * (occAt j2 u2 / mB j2))
      | ⟨Sum.inr _, _⟩, ⟨Sum.inr _, _⟩ => (1 + 3 * δct) * tE e
    let E_int : ℝ := ∑ j, ((1 / 4 : ℝ) * ∑ e : Conjectures.EdgePublic.FerroSingleDeficitEntropy.E (torus l),
        P.edgeIntEnergy φ_all (Sum.inl j) e + dB j) / mB j
    ∑ e : Conjectures.EdgePublic.FerroSingleDeficitEntropy.E (torus l), K_e e ≤
      (1 + 23 * δct) * (E_int + t * (V (torus l) : ℝ)) := by
  intro toX P φ_all mB Ecr dB tE occAt K_e E_int
  letI : ∀ i : P.Idx, Fintype (P.site i) := P.fintypeSite
  letI : ∀ i : P.Idx, DecidableEq (P.site i) := P.decEqSite
  letI : ∀ j : Fin z × Fin z × Fin z, Fintype (P.site (Sum.inl j)) :=
    fun _ => (inferInstance : Fintype (X (rectBox (fun _ => m))))
  letI : ∀ j : Fin z × Fin z × Fin z, DecidableEq (P.site (Sum.inl j)) :=
    fun _ => (inferInstance : DecidableEq (X (rectBox (fun _ => m))))
  letI : ∀ y : {y : X (torus l) // ∃ t : Fin 3, z * m ≤ (y t).val}, Fintype (P.site (Sum.inr y)) :=
    fun _ => (inferInstance : Fintype Unit)
  letI : ∀ y : {y : X (torus l) // ∃ t : Fin 3, z * m ≤ (y t).val}, DecidableEq (P.site (Sum.inr y)) :=
    fun _ => (inferInstance : DecidableEq Unit)
  let Vn : ℝ := (V (torus l) : ℝ)
  have hV_eq : V (torus l) = (l + 3) ^ 3 := by
    rw [← Conjectures.EdgePublic.FerroSingleDeficitEntropy.card_X]
    change Fintype.card (Fin 3 → ZMod (l + 3)) = (l + 3) ^ 3
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hVp : 0 < Vn := by dsimp [Vn]; rw [hV_eq]; positivity
  have hm_pos : ∀ j, 0 < mB j := hmass_pos
  let eIntT : Conjectures.EdgePublic.FerroSingleDeficitEntropy.E (torus l) → ℝ := fun e =>
    match P.equiv.symm e.1, P.equiv.symm (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e) with
    | ⟨Sum.inl j1, _⟩, ⟨Sum.inl j2, _⟩ => if j1 = j2 then ((1 / 4 : ℝ) * P.edgeIntEnergy φ_all (Sum.inl j1) e) / mB j1 else 0
    | _, _ => 0
  let dT : Conjectures.EdgePublic.FerroSingleDeficitEntropy.E (torus l) → ℝ := fun e =>
    match P.equiv.symm e.1, P.equiv.symm (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e) with
    | ⟨Sum.inl j1, u1⟩, ⟨Sum.inl j2, u2⟩ => if j1 = j2 then 0 else (1 / 2 : ℝ) * (occAt j1 u1 / mB j1 + occAt j2 u2 / mB j2)
    | ⟨Sum.inl j1, u1⟩, ⟨Sum.inr _, _⟩ => (1 / 2 : ℝ) * (occAt j1 u1 / mB j1)
    | ⟨Sum.inr _, _⟩, ⟨Sum.inl j2, u2⟩ => (1 / 2 : ℝ) * (occAt j2 u2 / mB j2)
    | ⟨Sum.inr _, _⟩, ⟨Sum.inr _, _⟩ => 0
  let occT : Conjectures.EdgePublic.FerroSingleDeficitEntropy.E (torus l) → ℝ := fun e =>
    match P.equiv.symm e.1, P.equiv.symm (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e) with
    | ⟨Sum.inl j1, u1⟩, ⟨Sum.inl j2, u2⟩ => if j1 = j2 then tE e * (occAt j1 u1 + occAt j2 u2) / mB j1 else 0
    | _, _ => 0
  have hpt_K : ∀ e, K_e e ≤ (1 + 4 * δct) * eIntT e + (1 + 3 * δct) * dT e + (1 + 3 * δct) * tE e + 10 * δct⁻¹ * occT e := fun e => by
    cases h1 : P.equiv.symm e.1 with | mk i1 u1 =>
    cases h2 : P.equiv.symm (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e) with | mk i2 u2 =>
    have htE : 0 ≤ tE e := by dsimp [tE]; split_ifs <;> linarith
    cases i1 <;> cases i2 <;> simp only [K_e, eIntT, dT, occT, h1, h2]
    · rename_i j1 j2
      by_cases hj : j1 = j2
      · subst hj
        simp only [ite_true]
        rw [show ((1 + 4 * δct) * ((1 / 4 : ℝ) * P.edgeIntEnergy φ_all (Sum.inl j1) e) +
            (1 + 2 * δct) * (tE e * mB j1) + 10 * δct⁻¹ * (tE e * (occAt j1 u1 + occAt j1 u2))) / mB j1 =
            (1 + 4 * δct) * ((1 / 4 : ℝ) * P.edgeIntEnergy φ_all (Sum.inl j1) e / mB j1) +
            (1 + 2 * δct) * tE e + 10 * δct⁻¹ * (tE e * (occAt j1 u1 + occAt j1 u2) / mB j1) by field_simp [(hm_pos j1).ne']]
        nlinarith only [hδct, htE]
      · simp only [hj, ite_false]; linarith
    · linarith
    · linarith
    · linarith
  have hsum_tE : ∑ e : Conjectures.EdgePublic.FerroSingleDeficitEntropy.E (torus l), tE e = t * Vn := by
    dsimp [tE, Vn]; rw [Fintype.sum_prod_type]
    simp_rw [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
      Conjectures.EdgePublic.FerroSingleDeficitEntropy.card_X, nsmul_eq_mul, mul_comm]
  have hsum_eInt : ∑ e, eIntT e = ∑ j, ((1 / 4 : ℝ) * ∑ e, P.edgeIntEnergy φ_all (Sum.inl j) e) / mB j := by
    rw [show (∑ j, ((1 / 4 : ℝ) * ∑ e, P.edgeIntEnergy φ_all (Sum.inl j) e) / mB j) =
        ∑ e, ∑ j, ((1 / 4 : ℝ) * P.edgeIntEnergy φ_all (Sum.inl j) e) / mB j by
      simp_rw [Finset.mul_sum, Finset.sum_div]; exact Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    cases h1 : P.equiv.symm e.1 with | mk i1 u1 => cases h2 : P.equiv.symm (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e) with | mk i2 u2 =>
    simp only [eIntT, h1, h2]
    cases i1 <;> cases i2
    · rename_i j1 j2
      by_cases hj : j1 = j2
      · subst hj; simp only [ite_true]; symm; rw [Finset.sum_eq_single j1]
        · intro j _ hj'
          have hne' : ¬((P.equiv.symm e.1).1 = Sum.inl j ∧ (P.equiv.symm (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e)).1 = Sum.inl j) := by
            rw [h1, h2]; exact fun ⟨ha, _⟩ => hj' (Sum.inl.inj ha).symm
          rw [P.edgeIntEnergy_ne φ_all (Sum.inl j) e hne']; simp
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hj, ite_false]; symm; exact Finset.sum_eq_zero fun j _ => by
          have hne' : ¬((P.equiv.symm e.1).1 = Sum.inl j ∧ (P.equiv.symm (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e)).1 = Sum.inl j) := by
            rw [h1, h2]; exact fun ⟨ha, hb⟩ => hj (Sum.inl.inj (ha.trans hb.symm))
          rw [P.edgeIntEnergy_ne φ_all (Sum.inl j) e hne']; simp
    · symm; exact Finset.sum_eq_zero fun j _ => by
        have hne' : ¬((P.equiv.symm e.1).1 = Sum.inl j ∧ (P.equiv.symm (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e)).1 = Sum.inl j) := by
          rw [h1, h2]; intro ⟨_, hb⟩; cases hb
        rw [P.edgeIntEnergy_ne φ_all (Sum.inl j) e hne']; simp
    · symm; exact Finset.sum_eq_zero fun j _ => by
        have hne' : ¬((P.equiv.symm e.1).1 = Sum.inl j ∧ (P.equiv.symm (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e)).1 = Sum.inl j) := by
          rw [h1, h2]; intro ⟨ha, _⟩; cases ha
        rw [P.edgeIntEnergy_ne φ_all (Sum.inl j) e hne']; simp
    · symm; exact Finset.sum_eq_zero fun j _ => by
        have hne' : ¬((P.equiv.symm e.1).1 = Sum.inl j ∧ (P.equiv.symm (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e)).1 = Sum.inl j) := by
          rw [h1, h2]; intro ⟨ha, _⟩; cases ha
        rw [P.edgeIntEnergy_ne φ_all (Sum.inl j) e hne']; simp
  have hsum_dT : ∑ e, dT e = ∑ j, dB j / mB j := by
    rw [show (∑ j, dB j / mB j) = ∑ e ∈ Ecr, ∑ j, (1 / 2 : ℝ) * (∑ S ∈ Finset.univ.filter (fun S : Finset (X (rectBox (fun _ => m))) =>
        (∃ a, toX j a = e.1 ∧ a ∈ S) ∨ (∃ a, toX j a = Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e ∧ a ∈ S)), φ j S ^ 2) / mB j by
      dsimp [dB]; simp_rw [Finset.mul_sum, Finset.sum_div]; exact Finset.sum_comm]
    rw [show (∑ e, dT e) = ∑ e ∈ Ecr, dT e from (Finset.sum_subset (Finset.subset_univ _) fun e _ he => by
      have heq : (P.equiv.symm e.1).1 = (P.equiv.symm (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e)).1 :=
        not_not.mp (by simpa [Ecr] using he)
      dsimp [dT]; cases h1 : P.equiv.symm e.1 with | mk i1 u1 => cases h2 : P.equiv.symm (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e) with | mk i2 u2 =>
      rw [h1, h2] at heq; dsimp only at heq; subst heq; cases i1 <;> simp).symm]
    refine Finset.sum_congr rfl fun e he => ?_
    have hne_i : (P.equiv.symm e.1).1 ≠ (P.equiv.symm (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e)).1 := (Finset.mem_filter.mp he).2
    have hterm : ∀ j, (∑ S ∈ Finset.univ.filter (fun S : Finset (X (rectBox (fun _ => m))) =>
          (∃ a, toX j a = e.1 ∧ a ∈ S) ∨ (∃ a, toX j a = Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e ∧ a ∈ S)), φ j S ^ 2) =
        (match P.equiv.symm e.1 with | ⟨Sum.inl j1, u1⟩ => if j = j1 then occAt j u1 else 0 | ⟨Sum.inr _, _⟩ => 0) +
        (match P.equiv.symm (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e) with | ⟨Sum.inl j2, u2⟩ => if j = j2 then occAt j u2 else 0 | ⟨Sum.inr _, _⟩ => 0) := fun j => by
      have hex_pt : ∀ (v : X (torus l)) (S : Finset (X (rectBox (fun _ => m)))),
          (∃ a, toX j a = v ∧ a ∈ S) ↔ match P.equiv.symm v with | ⟨Sum.inl j1, u1⟩ => j = j1 ∧ u1 ∈ S | ⟨Sum.inr _, _⟩ => False := fun v S => by
        cases hv : P.equiv.symm v with | mk i1 u1 =>
        have hev : P.equiv ⟨i1, u1⟩ = v := by rw [← hv, Equiv.apply_symm_apply]
        rw [← hev]; cases i1 with
        | inr y1 =>
          refine ⟨?_, False.elim⟩
          rintro ⟨a, ha, _⟩
          have hi := (Sigma.mk.inj (P.equiv.injective (show P.equiv ⟨Sum.inl j, a⟩ = P.equiv ⟨Sum.inr y1, u1⟩ from ha))).1
          cases hi
        | inl j1 =>
          constructor
          · rintro ⟨a, ha, hS⟩
            have hi := Sigma.mk.inj (P.equiv.injective (show P.equiv ⟨Sum.inl j, a⟩ = P.equiv ⟨Sum.inl j1, u1⟩ from ha))
            have hj' : j = j1 := Sum.inl.inj hi.1; subst hj'; exact ⟨rfl, by rwa [eq_of_heq hi.2] at hS⟩
          · rintro ⟨rfl, hS⟩; exact ⟨u1, rfl, hS⟩
      simp_rw [hex_pt e.1, hex_pt (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e)]
      cases h1 : P.equiv.symm e.1 with | mk i1 u1 => cases h2 : P.equiv.symm (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e) with | mk i2 u2 =>
      rw [h1, h2] at hne_i; dsimp only at hne_i
      cases i1 <;> cases i2
      · rename_i j1 j2
        by_cases hj1 : j = j1
        · subst hj1
          have hne12 : j ≠ j2 := fun h => hne_i (congrArg Sum.inl h)
          simp only [ite_true, hne12, ite_false, add_zero, or_false, occAt, true_and]
          exact Finset.sum_congr (by ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, false_and, or_false]; exact Iff.rfl) fun _ _ => rfl
        · by_cases hj2 : j = j2
          · subst hj2
            simp only [hj1, ite_false, ite_true, zero_add, false_or, true_and, occAt]
            exact Finset.sum_congr (by ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, false_and, false_or]; exact Iff.rfl) fun _ _ => rfl
          · simp [hj1, hj2]
      · rename_i j1 _
        by_cases hj1 : j = j1
        · subst hj1
          simp only [ite_true, add_zero, or_false, true_and, occAt]
          exact Finset.sum_congr (by ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Iff.rfl) fun _ _ => rfl
        · simp [hj1]
      · rename_i _ j2
        by_cases hj2 : j = j2
        · subst hj2
          simp only [ite_true, zero_add, false_or, true_and, occAt]
          exact Finset.sum_congr (by ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Iff.rfl) fun _ _ => rfl
        · simp [hj2]
      · simp
    simp_rw [hterm, mul_add, add_div, Finset.sum_add_distrib]
    cases h1 : P.equiv.symm e.1 with | mk i1 u1 => cases h2 : P.equiv.symm (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e) with | mk i2 u2 =>
    rw [h1, h2] at hne_i; dsimp only at hne_i
    simp only [dT, h1, h2]
    cases i1 <;> cases i2
    · rename_i j1 j2
      simp only [show j1 ≠ j2 from fun h => hne_i (congrArg Sum.inl h), ite_false,
        mul_ite, mul_zero, ite_div, zero_div, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    · rename_i j1 _
      simp only [mul_ite, mul_zero, ite_div, zero_div, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        Finset.sum_const_zero, add_zero]
      ring
    · rename_i _ j2
      simp only [mul_ite, mul_zero, ite_div, zero_div, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        Finset.sum_const_zero, zero_add]
      ring
    · simp
  have hsum_occ : ∑ e, occT e ≤ 2 * (K : ℝ) * (z : ℝ) ^ 3 * t := by
    have hsub_occ : ∑ e, occT e ≤ ∑ j : Fin z × Fin z × Fin z, (2 * t * ∑ u : X (rectBox (fun _ => m)), occAt j u) / mB j := by
      let f1 : Fin z × Fin z × Fin z → Conjectures.EdgePublic.FerroSingleDeficitEntropy.E (torus l) → ℝ := fun j e =>
        if e.2 = 0 ∧ (P.equiv.symm e.1).1 = Sum.inl j then
          t * (match P.equiv.symm e.1 with | ⟨Sum.inl _, u1⟩ => occAt j u1 | _ => 0) else 0
      let f2 : Fin z × Fin z × Fin z → Conjectures.EdgePublic.FerroSingleDeficitEntropy.E (torus l) → ℝ := fun j e =>
        if e.2 = 0 ∧ (P.equiv.symm (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e)).1 = Sum.inl j then
          t * (match P.equiv.symm (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e) with | ⟨Sum.inl _, u2⟩ => occAt j u2 | _ => 0) else 0
      have hstep1 : ∑ e, occT e ≤ ∑ j : Fin z × Fin z × Fin z, ((∑ e, f1 j e) + (∑ e, f2 j e)) / mB j := by
        simp_rw [add_div, Finset.sum_add_distrib, Finset.sum_div]
        rw [Finset.sum_comm (f := fun j e => f1 j e / mB j),
          Finset.sum_comm (f := fun j e => f2 j e / mB j), ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun e _ => ?_
        cases h1 : P.equiv.symm e.1 with | mk i1 u1 => cases h2 : P.equiv.symm (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e) with | mk i2 u2 =>
        have hf1_nn : 0 ≤ ∑ j : Fin z × Fin z × Fin z, f1 j e / mB j := Finset.sum_nonneg fun j _ => by
          dsimp only [f1]; split_ifs
          · refine div_nonneg (mul_nonneg ht_nn ?_) (hm_pos j).le
            cases P.equiv.symm e.1 with | mk a b => cases a <;> [exact Finset.sum_nonneg fun _ _ => sq_nonneg _; exact le_rfl]
          · exact div_nonneg le_rfl (hm_pos j).le
        have hf2_nn : 0 ≤ ∑ j : Fin z × Fin z × Fin z, f2 j e / mB j := Finset.sum_nonneg fun j _ => by
          dsimp only [f2]; split_ifs
          · refine div_nonneg (mul_nonneg ht_nn ?_) (hm_pos j).le
            cases P.equiv.symm (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e) with | mk a b => cases a <;> [exact Finset.sum_nonneg fun _ _ => sq_nonneg _; exact le_rfl]
          · exact div_nonneg le_rfl (hm_pos j).le
        simp only [occT, h1, h2]
        cases i1 <;> cases i2
        · rename_i j1 j2
          by_cases hd : e.2 = 0
          · by_cases hj : j1 = j2
            · subst hj; simp only [ite_true, tE, hd]
              rw [Finset.sum_eq_single j1 (fun j _ hj' => by dsimp only [f1]; rw [h1, ite_eq_right (fun ⟨_, h⟩ => hj' (Sum.inl.inj h).symm), zero_div]) (fun h => absurd (Finset.mem_univ _) h),
                Finset.sum_eq_single j1 (fun j _ hj' => by dsimp only [f2]; rw [h2, ite_eq_right (fun ⟨_, h⟩ => hj' (Sum.inl.inj h).symm), zero_div]) (fun h => absurd (Finset.mem_univ _) h)]
              dsimp only [f1, f2]; rw [h1, h2, ite_eq_left ⟨hd, rfl⟩, ite_eq_left ⟨hd, rfl⟩, ← add_div, ← mul_add]
            · simp only [hj, ite_false]; exact add_nonneg hf1_nn hf2_nn
          · simp only [tE, hd, ite_false, zero_mul, zero_div, ite_self]; exact add_nonneg hf1_nn hf2_nn
        · exact add_nonneg hf1_nn hf2_nn
        · exact add_nonneg hf1_nn hf2_nn
        · exact add_nonneg hf1_nn hf2_nn
      refine hstep1.trans (Finset.sum_le_sum fun j _ => div_le_div_of_nonneg_right ?_ (hm_pos j).le)
      have h1 : (∑ e, f1 j e) ≤ t * ∑ u : X (rectBox (fun _ => m)), occAt j u := by
        dsimp only [f1]; rw [← Finset.sum_filter, Finset.mul_sum]
        refine le_of_eq (Finset.sum_bij (fun e _ => match P.equiv.symm e.1 with | ⟨Sum.inl _, u1⟩ => u1 | _ => fun _ => ⟨0, hm1⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun e1 h1 e2 h2 he => by
            have ⟨hd1, hi1⟩ := (Finset.mem_filter.mp h1).2; have ⟨hd2, hi2⟩ := (Finset.mem_filter.mp h2).2
            cases ha1 : P.equiv.symm e1.1 with | mk a1 b1 => cases ha2 : P.equiv.symm e2.1 with | mk a2 b2 =>
            rw [ha1] at hi1; rw [ha2] at hi2; dsimp only at hi1 hi2; subst hi1 hi2
            simp only [ha1, ha2] at he; subst he
            exact Prod.ext (by rw [← Equiv.apply_symm_apply P.equiv e1.1, ha1, ← Equiv.apply_symm_apply P.equiv e2.1, ha2]) (hd1.trans hd2.symm))
          (fun u _ => ⟨(toX j u, 0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, by
            change (P.equiv.symm (P.equiv ⟨Sum.inl j, u⟩)).1 = Sum.inl j; rw [Equiv.symm_apply_apply]⟩, by
            change (match P.equiv.symm (P.equiv ⟨Sum.inl j, u⟩) with | ⟨Sum.inl _, u1⟩ => u1 | _ => fun _ => ⟨0, hm1⟩) = u
            rw [Equiv.symm_apply_apply]⟩)
          (fun e h => by cases ha : P.equiv.symm e.1 with | mk a b =>
            have hi := (Finset.mem_filter.mp h).2.2; rw [ha] at hi; dsimp only at hi; subst hi; simp [ha]))
      have h2 : (∑ e, f2 j e) ≤ t * ∑ u : X (rectBox (fun _ => m)), occAt j u := by
        dsimp only [f2]; rw [← Finset.sum_filter, Finset.mul_sum]
        refine le_of_eq (Finset.sum_bij (fun e _ => match P.equiv.symm (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e) with | ⟨Sum.inl _, u2⟩ => u2 | _ => fun _ => ⟨0, hm1⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun e1 h1 e2 h2 he => by
            have ⟨hd1, hi1⟩ := (Finset.mem_filter.mp h1).2; have ⟨hd2, hi2⟩ := (Finset.mem_filter.mp h2).2
            cases ha1 : P.equiv.symm (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e1) with | mk a1 b1 =>
            cases ha2 : P.equiv.symm (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e2) with | mk a2 b2 =>
            rw [ha1] at hi1; rw [ha2] at hi2; dsimp only at hi1 hi2; subst hi1 hi2
            simp only [ha1, ha2] at he; subst he
            have ht_eq : Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e1 = Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e2 := by
              rw [← Equiv.apply_symm_apply P.equiv (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e1), ha1,
                ← Equiv.apply_symm_apply P.equiv (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e2), ha2]
            exact Prod.ext (funext fun d => add_right_cancel (show e1.1 d + (if d = e1.2 then 1 else 0) = e2.1 d + (if d = e1.2 then 1 else 0) by
              have := congrFun ht_eq d
              change e1.1 d + (if d = e1.2 then 1 else 0) = e2.1 d + (if d = e2.2 then 1 else 0) at this
              rwa [hd2, ← hd1] at this)) (hd1.trans hd2.symm))
          (fun u _ =>
            let e0 : Conjectures.EdgePublic.FerroSingleDeficitEntropy.E (torus l) := (fun d => toX j u d - if d = 0 then 1 else 0, 0)
            have htp : Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e0 = toX j u := funext fun d => by
              dsimp [e0]; change (toX j u d - if d = 0 then 1 else 0) + (if d = 0 then 1 else 0) = toX j u d; ring
            ⟨e0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, by rw [htp]; change (P.equiv.symm (P.equiv ⟨Sum.inl j, u⟩)).1 = _; rw [Equiv.symm_apply_apply]⟩,
              by rw [htp]; change (match P.equiv.symm (P.equiv ⟨Sum.inl j, u⟩) with | ⟨Sum.inl _, u2⟩ => u2 | _ => fun _ => ⟨0, hm1⟩) = u; rw [Equiv.symm_apply_apply]⟩)
          (fun e h => by cases ha : P.equiv.symm (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e) with | mk a b =>
            have hi := (Finset.mem_filter.mp h).2.2; rw [ha] at hi; dsimp only at hi; subst hi; simp [ha]))
      linarith only [h1, h2]
    have hsum_deg : ∀ j, ∑ u : X (rectBox (fun _ => m)), occAt j u = (deg j : ℝ) * mB j := fun j => by
      dsimp [occAt, mB]; simp_rw [Finset.sum_filter]; rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hc : S.card = deg j
      · have h1 : ∑ u : X (rectBox (fun _ => m)), (if u ∈ S then φ j S ^ 2 else 0) = (S.card : ℝ) * φ j S ^ 2 := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, show Finset.univ.filter (fun u => u ∈ S) = S from by ext u; simp]
        rw [h1, hc]
      · simp [hsupp j S hc]
    calc ∑ e, occT e ≤ ∑ j : Fin z × Fin z × Fin z, (2 * t * ((deg j : ℝ) * mB j)) / mB j :=
          hsub_occ.trans (Finset.sum_le_sum fun j _ => by rw [hsum_deg j])
      _ ≤ ∑ _j : Fin z × Fin z × Fin z, 2 * t * (K : ℝ) := Finset.sum_le_sum fun j _ => by
          rw [show (2 * t * ((deg j : ℝ) * mB j)) / mB j = 2 * t * (deg j : ℝ) by field_simp [(hm_pos j).ne']]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast hdeg_le j) (by linarith)
      _ = 2 * (K : ℝ) * (z : ℝ) ^ 3 * t := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  have hocc_bd : 10 * δct⁻¹ * ∑ e, occT e ≤ 20 * δct * (t * Vn) := by
    have hz3m3 : (z : ℝ) ^ 3 * (m : ℝ) ^ 3 ≤ Vn := by
      have h1 : z * m ≤ l + 3 := by omega
      have h2 : (z * m) ^ 3 ≤ (l + 3) ^ 3 := Nat.pow_le_pow_left h1 3
      rw [show Vn = ((l + 3 : ℕ) : ℝ) ^ 3 by dsimp [Vn]; rw [hV_eq]; push_cast; rfl]
      exact_mod_cast (by rwa [mul_pow] at h2 : z ^ 3 * m ^ 3 ≤ (l + 3) ^ 3)
    have hK_le : (K : ℝ) * (z : ℝ) ^ 3 ≤ δct ^ 2 * Vn := by
      have h1 : (K : ℝ) ≤ δct ^ 2 * (m : ℝ) ^ 3 := by
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) ^ 3)).mp hsmall_K_m3; linarith
      calc (K : ℝ) * (z : ℝ) ^ 3 ≤ (δct ^ 2 * (m : ℝ) ^ 3) * (z : ℝ) ^ 3 := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = δct ^ 2 * ((z : ℝ) ^ 3 * (m : ℝ) ^ 3) := by ring
        _ ≤ δct ^ 2 * Vn := mul_le_mul_of_nonneg_left hz3m3 (sq_nonneg _)
    calc 10 * δct⁻¹ * ∑ e, occT e ≤ 10 * δct⁻¹ * (2 * (K : ℝ) * (z : ℝ) ^ 3 * t) :=
          mul_le_mul_of_nonneg_left hsum_occ (by positivity)
      _ = 20 * δct⁻¹ * t * ((K : ℝ) * (z : ℝ) ^ 3) := by ring
      _ ≤ 20 * δct⁻¹ * t * (δct ^ 2 * Vn) := mul_le_mul_of_nonneg_left hK_le (by positivity)
      _ = 20 * δct * (t * Vn) := by field_simp [hδct.ne']
  have hE_eq : ∑ e, eIntT e + ∑ e, dT e = E_int := by
    dsimp only [E_int]
    rw [hsum_eInt, hsum_dT, ← Finset.sum_add_distrib]
    simp_rw [← add_div]
  have hsum_K := Finset.sum_le_sum (s := Finset.univ) fun e _ => hpt_K e
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hsum_tE] at hsum_K
  have hdT_nn : 0 ≤ ∑ e, dT e := Finset.sum_nonneg fun e _ => by
    cases h1 : P.equiv.symm e.1 with | mk i1 u1 =>
    cases h2 : P.equiv.symm (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e) with | mk i2 u2 =>
    cases i1 <;> cases i2 <;> simp only [dT, h1, h2]
    · rename_i j1 j2
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (by norm_num) (add_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (hm_pos j1).le) (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (hm_pos j2).le))
    · rename_i j1 _
      exact mul_nonneg (by norm_num) (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (hm_pos j1).le)
    · rename_i _ j2
      exact mul_nonneg (by norm_num) (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (hm_pos j2).le)
    · exact le_rfl
  have heIntT_nn : 0 ≤ ∑ e, eIntT e := Finset.sum_nonneg fun e _ => by
    cases h1 : P.equiv.symm e.1 with | mk i1 u1 =>
    cases h2 : P.equiv.symm (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e) with | mk i2 u2 =>
    cases i1 <;> cases i2 <;> simp only [eIntT, h1, h2]
    · rename_i j1 j2
      split_ifs with hj
      · subst hj
        refine div_nonneg (mul_nonneg (by norm_num) ?_) (hm_pos j1).le
        rw [P.edgeIntEnergy_eq φ_all (Sum.inl j1) e u1 u2 h1 h2]
        exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
  nlinarith only [hsum_K, hocc_bd, hE_eq, heIntT_nn, hdT_nn, hδct, ht_nn, hVp]

end LowerB2g

end FerroHelix
