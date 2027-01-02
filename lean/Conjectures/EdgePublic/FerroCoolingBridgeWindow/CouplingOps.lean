import Mathlib
import Conjectures.EdgePublic.FerroCoolingBridgeWindow.BridgeDefs
import Conjectures.EdgePublic.FerroCoolingBridgeWindow.CouplingMeasure
import Conjectures.EdgePublic.FerroCoolingBridgeWindow.CouplingMoments
import Conjectures.EdgePublic.FerroCoolingBridgeWindow.CouplingIdeal
import Conjectures.EdgePublic.FerroCoolingBridgeWindow.CouplingFinOp

/-
L²/L¹ operator convergence of `cntLen`, `JPlus`, `JMinus`, `jump`, and `rate`
under `eqLaw`, parameterized by the 4 total-variation decoupling hypotheses.
-/

noncomputable section

namespace FerroBridge

open Finset BigOperators Filter Topology MeasureTheory
open scoped Classical ENNReal

/-! ### L² concentration of `M₁` (unforced) and `N₁` (forced) around `finOp` -/

lemma unforced_L2_bound (l : ℕ) {B : ℝ} (hB : 0 < B)
    (f : Equiv.Perm (X l) → Equiv.Perm (X l) → ℝ)
    (hconj : ∀ γ π π', f (γ * π * γ⁻¹) (γ * π' * γ⁻¹) = f π π')
    {M : ℝ} (hM : 0 ≤ M) (hf : ∀ π π', |f π π'| ≤ M) :
    (∫ w, ((∫ x, f (perm l w) (perm l (x :: w)) ∂mark l B) - finOp l f (perm l w)) ^ 2
        ∂eqLaw l B) ≤
      M ^ 2 * (∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l, |unforcedLaw2 l B π r - prodRef2 l B π r|) +
      2 * M ^ 2 * (∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l, |unforcedLaw1 l B π r - prodRef1 l B π r|) := by
  have : IsProbabilityMeasure _ := mark_prob l hB
  have : IsProbabilityMeasure _ := baseLaw_prob l hB
  have : IsProbabilityMeasure _ := eqLaw_prob l hB
  let M1 (w : Z l) : ℝ := ∫ x, f (perm l w) (perm l (x :: w)) ∂mark l B
  let F (π : Equiv.Perm (X l)) : ℝ := finOp l f π
  have hm_M1 : Measurable M1 :=
    (permPairMeas (l := l) measurable_snd consMeas f).stronglyMeasurable.integral_prod_left'.measurable
  have hb_M1 (w : Z l) : |M1 w| ≤ M := by
    dsimp only [M1]; rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hmw : Measurable (fun x : E l × ℝ => f (perm l w) (perm l (x :: w))) :=
      permPairMeas (l := l) measurable_const (consMeas.comp ((measurable_id : Measurable (fun x : E l × ℝ => x)).prodMk measurable_const)) f
    have hmono := integral_mono (intBdd (mark l B) hmw (fun _ => hf _ _)).norm (integrable_const M)
      (fun _ => (Real.norm_eq_abs _).le.trans (hf _ _))
    rwa [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul] at hmono
  have hm_F : Measurable (fun w : Z l => F (perm l w)) := permAnyMeas F
  have hb_F (w : Z l) : |F (perm l w)| ≤ M := finOp_bound l hM hf (perm l w)
  have hexp_sq : (fun w : Z l => (M1 w - F (perm l w)) ^ 2) =
      fun w => M1 w ^ 2 - 2 * (M1 w * F (perm l w)) + F (perm l w) ^ 2 := funext fun w => by ring
  have hi1 : Integrable (fun w => M1 w ^ 2) (eqLaw l B) :=
    intBdd _ (hm_M1.pow_const 2) (C := M ^ 2) fun w => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hb_M1 w) 2
  have hi2 : Integrable (fun w => 2 * (M1 w * F (perm l w))) (eqLaw l B) :=
    intBdd _ (measurable_const.mul (hm_M1.mul hm_F)) (C := 2 * M ^ 2) fun w => by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), sq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hb_M1 w) (hb_F w) (abs_nonneg _) hM) (by norm_num)
  have hi3 : Integrable (fun w => F (perm l w) ^ 2) (eqLaw l B) :=
    intBdd _ (hm_F.pow_const 2) (C := M ^ 2) fun w => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hb_F w) 2
  have hi12 : Integrable (fun w => M1 w ^ 2 - 2 * (M1 w * F (perm l w))) (eqLaw l B) := hi1.sub hi2
  rw [hexp_sq, integral_add hi12 hi3, integral_sub hi1 hi2, integral_const_mul]
  -- Evaluate the 3 terms
  have hT1 : (∫ w, M1 w ^ 2 ∂eqLaw l B) =
      ∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l,
        unforcedLaw2 l B π r * f π (π * Equiv.swap (r 0) (r 1)) * f π (π * Equiv.swap (r 2) (r 3)) :=
    eqLaw_unforced_moment2 l hB f hconj
  have hT2 : (∫ w, M1 w * F (perm l w) ∂eqLaw l B) =
      ∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
        unforcedLaw1 l B π r * (f π (π * Equiv.swap (r 0) (r 1)) * F π) := by
    have hrew : (fun w : Z l => M1 w * F (perm l w)) =
        fun w => ∫ x, f (perm l w) (perm l (x :: w)) * F (perm l w) ∂mark l B := by
      funext w; dsimp only [M1]; exact (integral_mul_const _ _).symm
    rw [hrew]
    exact eqLaw_unforced_moment1 l hB (fun π π' => f π π' * F π)
      (fun γ π π' => by dsimp only [F]; rw [hconj, finOp_conj l f hconj])
  have hT3 : (∫ w, F (perm l w) ^ 2 ∂eqLaw l B) =
      ∑ π : Equiv.Perm (X l), Ferro_conj l B π * F π ^ 2 :=
    integral_eqLaw_perm_conj l hB (fun π => F π ^ 2) (fun γ π => by dsimp only [F]; rw [finOp_conj l f hconj])
  -- Reference expectations equal hT3 identically!
  have hR1 : (∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
        prodRef1 l B π r * (f π (π * Equiv.swap (r 0) (r 1)) * F π)) =
      ∑ π : Equiv.Perm (X l), Ferro_conj l B π * F π ^ 2 := by
    refine Finset.sum_congr rfl fun π _ => ?_
    unfold prodRef1
    trans (Ferro_conj l B π * F π * ((1 / (V l : ℝ) ^ 2) * ∑ r : Fin 2 → X l, f π (π * Equiv.swap (r 0) (r 1))))
    · rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
    · change Ferro_conj l B π * F π * F π = _; ring
  have hR2 : (∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l,
        prodRef2 l B π r * f π (π * Equiv.swap (r 0) (r 1)) * f π (π * Equiv.swap (r 2) (r 3))) =
      ∑ π : Equiv.Perm (X l), Ferro_conj l B π * F π ^ 2 := by
    refine Finset.sum_congr rfl fun π _ => ?_
    unfold prodRef2
    let e4 : (Fin 4 → X l) ≃ (Fin 2 → X l) × (Fin 2 → X l) :=
      { toFun := fun r => (![r 0, r 1], ![r 2, r 3])
        invFun := fun p => ![p.1 0, p.1 1, p.2 0, p.2 1]
        left_inv := fun r => by funext i; fin_cases i <;> rfl
        right_inv := fun p => by
          apply Prod.ext <;> (funext i; fin_cases i <;> rfl) }
    trans (∑ p : (Fin 2 → X l) × (Fin 2 → X l),
      Ferro_conj l B π / (V l : ℝ) ^ 4 * f π (π * Equiv.swap (p.1 0) (p.1 1)) *
        f π (π * Equiv.swap (p.2 0) (p.2 1)))
    · exact Fintype.sum_equiv e4 _ _ (fun _ => rfl)
    rw [Fintype.sum_prod_type]
    have hfact : (∑ r₁ : Fin 2 → X l, ∑ r₂ : Fin 2 → X l,
        Ferro_conj l B π / (V l : ℝ) ^ 4 * f π (π * Equiv.swap (r₁ 0) (r₁ 1)) *
          f π (π * Equiv.swap (r₂ 0) (r₂ 1))) =
        Ferro_conj l B π * ((1 / (V l : ℝ) ^ 2) * ∑ r₁ : Fin 2 → X l, f π (π * Equiv.swap (r₁ 0) (r₁ 1))) *
          ((1 / (V l : ℝ) ^ 2) * ∑ r₂ : Fin 2 → X l, f π (π * Equiv.swap (r₂ 0) (r₂ 1))) := by
      calc ∑ r₁ : Fin 2 → X l, ∑ r₂ : Fin 2 → X l,
            Ferro_conj l B π / (V l : ℝ) ^ 4 * f π (π * Equiv.swap (r₁ 0) (r₁ 1)) *
              f π (π * Equiv.swap (r₂ 0) (r₂ 1))
          = ∑ r₁ : Fin 2 → X l,
              (Ferro_conj l B π * ((1 / (V l : ℝ) ^ 2) * f π (π * Equiv.swap (r₁ 0) (r₁ 1)))) *
                ((1 / (V l : ℝ) ^ 2) * ∑ r₂ : Fin 2 → X l, f π (π * Equiv.swap (r₂ 0) (r₂ 1))) := by
            refine Finset.sum_congr rfl fun r₁ _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r₂ _ => by ring
        _ = (∑ r₁ : Fin 2 → X l, Ferro_conj l B π * ((1 / (V l : ℝ) ^ 2) * f π (π * Equiv.swap (r₁ 0) (r₁ 1)))) *
              ((1 / (V l : ℝ) ^ 2) * ∑ r₂ : Fin 2 → X l, f π (π * Equiv.swap (r₂ 0) (r₂ 1))) :=
            (Finset.sum_mul _ _ _).symm
        _ = Ferro_conj l B π * ((1 / (V l : ℝ) ^ 2) * ∑ r₁ : Fin 2 → X l, f π (π * Equiv.swap (r₁ 0) (r₁ 1))) *
              ((1 / (V l : ℝ) ^ 2) * ∑ r₂ : Fin 2 → X l, f π (π * Equiv.swap (r₂ 0) (r₂ 1))) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
    rw [hfact]; change Ferro_conj l B π * F π * F π = _; ring
  rw [hT1, hT2, hT3]
  set E2 := ∑ π : Equiv.Perm (X l), Ferro_conj l B π * F π ^ 2
  have hdiff2 : |(∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l,
      unforcedLaw2 l B π r * f π (π * Equiv.swap (r 0) (r 1)) * f π (π * Equiv.swap (r 2) (r 3))) - E2| ≤
      M ^ 2 * ∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l, |unforcedLaw2 l B π r - prodRef2 l B π r| := by
    rw [← hR2, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun π _ => ?_)
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
    rw [show unforcedLaw2 l B π r * f π (π * Equiv.swap (r 0) (r 1)) * f π (π * Equiv.swap (r 2) (r 3)) -
        prodRef2 l B π r * f π (π * Equiv.swap (r 0) (r 1)) * f π (π * Equiv.swap (r 2) (r 3)) =
        (unforcedLaw2 l B π r - prodRef2 l B π r) *
          (f π (π * Equiv.swap (r 0) (r 1)) * f π (π * Equiv.swap (r 2) (r 3))) by ring,
      abs_mul, abs_mul, sq]
    calc |unforcedLaw2 l B π r - prodRef2 l B π r| * (|f π _| * |f π _|)
        ≤ |unforcedLaw2 l B π r - prodRef2 l B π r| * (M * M) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hf _ _) (hf _ _) (abs_nonneg _) hM) (abs_nonneg _)
      _ = M * M * |unforcedLaw2 l B π r - prodRef2 l B π r| := mul_comm _ _
  have hdiff1 : |(∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
      unforcedLaw1 l B π r * (f π (π * Equiv.swap (r 0) (r 1)) * F π)) - E2| ≤
      M ^ 2 * ∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l, |unforcedLaw1 l B π r - prodRef1 l B π r| := by
    rw [← hR1, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun π _ => ?_)
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
    rw [← sub_mul, abs_mul, abs_mul, sq]
    calc |unforcedLaw1 l B π r - prodRef1 l B π r| * (|f π _| * |F π|)
        ≤ |unforcedLaw1 l B π r - prodRef1 l B π r| * (M * M) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hf _ _) (finOp_bound l hM hf π) (abs_nonneg _) hM) (abs_nonneg _)
      _ = M * M * |unforcedLaw1 l B π r - prodRef1 l B π r| := mul_comm _ _
  have h1 := (abs_le.mp hdiff2).2
  have h2 := (abs_le.mp hdiff1).1
  linarith

lemma Ferro_conj_sum_one (l : ℕ) {B : ℝ} (hB : 0 < B) :
    (∑ π : Equiv.Perm (X l), Ferro_conj l B π) = 1 := by
  have : IsProbabilityMeasure _ := eqLaw_prob l hB
  have h := integral_eqLaw_perm_conj l hB (fun _ => (1 : ℝ)) (fun _ _ => rfl)
  simp only [mul_one, integral_const, smul_eq_mul, Measure.real, measure_univ,
    ENNReal.toReal_one] at h
  exact h.symm

lemma prodRef1_sum_one (l : ℕ) {B : ℝ} (hB : 0 < B) :
    (∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l, prodRef1 l B π r) = 1 := by
  have hV : (0 : ℝ) < V l := by exact_mod_cast V_pos l
  have hinner (π : Equiv.Perm (X l)) :
      (∑ r : Fin 2 → X l, prodRef1 l B π r) = Ferro_conj l B π := by
    unfold prodRef1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, card_X l,
      nsmul_eq_mul, Nat.cast_pow]
    field_simp [hV.ne']
  simp_rw [hinner]
  exact Ferro_conj_sum_one l hB

private lemma prodRef2_noninj_le (l : ℕ) {B : ℝ} (hB : 0 < B) :
    (∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l,
      if ¬ Function.Injective r then prodRef2 l B π r else 0) ≤ 6 / (V l : ℝ) := by
  have hV : (0 : ℝ) < V l := by exact_mod_cast V_pos l
  have hFerro_nn (π : Equiv.Perm (X l)) : 0 ≤ Ferro_conj l B π := by
    unfold Ferro_conj Ferro_prob
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun γ _ => ?_)
    exact div_nonneg (mul_nonneg (p0_nonneg l hB.le _) (wt0_pos _).le) (bg_wt0_pos l hB.le).le
  have hcount : ((Finset.univ.filter (fun r : Fin 4 → X l => ¬ Function.Injective r)).card : ℝ) ≤
      6 * (V l : ℝ) ^ 3 := by
    let pairSet (a b : Fin 4) : Finset (Fin 4 → X l) := Finset.univ.filter (fun r => r a = r b)
    have hsub : Finset.univ.filter (fun r : Fin 4 → X l => ¬ Function.Injective r) ⊆
        (Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 < p.2)).biUnion (fun p => pairSet p.1 p.2) := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.Injective, not_forall] at hr
      obtain ⟨a, b, hab, hne⟩ := hr
      rw [Finset.mem_biUnion]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨(a, b), by simp [hlt], by simp [pairSet, hab]⟩
      · exact ⟨(b, a), by simp [hgt], by simp [pairSet, hab.symm]⟩
    have hcard_pair : ∀ a b : Fin 4, a < b → (pairSet a b).card ≤ (V l) ^ 3 := by
      intro a b hab
      obtain ⟨k, hbk⟩ := Fin.exists_succAbove_eq hab.ne'
      have hcard_univ : (Finset.univ : Finset (Fin 3 → X l)).card = (V l) ^ 3 := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, card_X l]
      rw [← hcard_univ]
      refine Finset.card_le_card_of_injOn (fun r m => r (a.succAbove m))
        (fun _ _ => Finset.mem_univ _) (fun r₁ hr₁ r₂ hr₂ heq => ?_)
      have h1 : r₁ a = r₁ b := (Finset.mem_filter.mp hr₁).2
      have h2 : r₂ a = r₂ b := (Finset.mem_filter.mp hr₂).2
      funext i
      by_cases hia : i = a
      · subst hia
        rw [h1, h2, ← hbk]
        exact congrFun heq k
      · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hia
        exact congrFun heq m
    have hnat : (Finset.univ.filter (fun r : Fin 4 → X l => ¬ Function.Injective r)).card ≤
        6 * (V l) ^ 3 := by
      calc (Finset.univ.filter (fun r : Fin 4 → X l => ¬ Function.Injective r)).card
          ≤ ((Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 < p.2)).biUnion
              (fun p => pairSet p.1 p.2)).card := Finset.card_le_card hsub
        _ ≤ ∑ p ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 < p.2), (pairSet p.1 p.2).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 < p.2), (V l) ^ 3 :=
            Finset.sum_le_sum fun p hp => hcard_pair p.1 p.2 (Finset.mem_filter.mp hp).2
        _ = (Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 < p.2)).card * (V l) ^ 3 := by
            rw [Finset.sum_const, smul_eq_mul]
        _ = 6 * (V l) ^ 3 := by
            have h6 : (Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 < p.2)).card = 6 := by decide
            rw [h6]
    exact_mod_cast hnat
  have hinner (π : Equiv.Perm (X l)) :
      (∑ r : Fin 4 → X l, if ¬ Function.Injective r then prodRef2 l B π r else 0) ≤
        Ferro_conj l B π * (6 / (V l : ℝ)) := by
    rw [← Finset.sum_filter]
    unfold prodRef2
    rw [Finset.sum_const, nsmul_eq_mul]
    calc ((Finset.univ.filter (fun r : Fin 4 → X l => ¬ Function.Injective r)).card : ℝ) *
          (Ferro_conj l B π / (V l : ℝ) ^ 4)
        ≤ (6 * (V l : ℝ) ^ 3) * (Ferro_conj l B π / (V l : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_right hcount (div_nonneg (hFerro_nn π) (by positivity))
      _ = Ferro_conj l B π * (6 / (V l : ℝ)) := by field_simp [hV.ne']
  calc (∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l,
          if ¬ Function.Injective r then prodRef2 l B π r else 0)
      ≤ ∑ π : Equiv.Perm (X l), Ferro_conj l B π * (6 / (V l : ℝ)) :=
        Finset.sum_le_sum fun π _ => hinner π
    _ = (∑ π : Equiv.Perm (X l), Ferro_conj l B π) * (6 / (V l : ℝ)) := (Finset.sum_mul _ _ _).symm
    _ = 6 / (V l : ℝ) := by rw [Ferro_conj_sum_one l hB, one_mul]

private lemma disjoint_swap_conj {l : ℕ} {r : Fin 4 → X l} (hr : Function.Injective r) :
    Equiv.swap (r 0) (r 1) * Equiv.swap (r 2) (r 3) * Equiv.swap (r 0) (r 1) =
      Equiv.swap (r 2) (r 3) := by
  have h01 : r 0 ≠ r 1 := hr.ne (by decide)
  have h02 : r 0 ≠ r 2 := hr.ne (by decide)
  have h03 : r 0 ≠ r 3 := hr.ne (by decide)
  have h12 : r 1 ≠ r 2 := hr.ne (by decide)
  have h13 : r 1 ≠ r 3 := hr.ne (by decide)
  have h23 : r 2 ≠ r 3 := hr.ne (by decide)
  refine Equiv.ext fun x => ?_
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  by_cases hx0 : x = r 0
  · subst hx0; simp [h02, h03, h12, h13, h01.symm]
  · by_cases hx1 : x = r 1
    · subst hx1; simp [h02, h03, h12, h13, h01.symm]
    · by_cases hx2 : x = r 2
      · subst hx2; simp [hx0, hx1, h03.symm, h13.symm]
      · by_cases hx3 : x = r 3
        · subst hx3; simp [hx0, hx1, hx2, h02.symm, h12.symm]
        · simp [hx0, hx1, hx2, hx3]

lemma forced_L2_bound (l : ℕ) {B : ℝ} (hB : 0 < B)
    (f : Equiv.Perm (X l) → Equiv.Perm (X l) → ℝ)
    (hconj : ∀ γ π π', f (γ * π * γ⁻¹) (γ * π' * γ⁻¹) = f π π')
    {M : ℝ} (hM : 0 ≤ M) (hf : ∀ π π', |f π π'| ≤ M) :
    (∫ w, ((∑ i : Fin w.length, f (perm l w) (perm l (w.eraseIdx i.val))) / rateIoc l 0 B -
        finOp l f (perm l w)) ^ 2 ∂eqLaw l B) ≤
      (M ^ 2 / rateIoc l 0 B) *
        (1 + ∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l, |forcedLaw1 l B π r - prodRef1 l B π r|) +
      M ^ 2 * (∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l, |forcedLaw2 l B π r - prodRef2 l B π r|) +
      12 * M ^ 2 / (V l : ℝ) +
      2 * M ^ 2 * (∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l, |forcedLaw1 l B π r - prodRef1 l B π r|) := by
  have : IsProbabilityMeasure _ := mark_prob l hB
  have : IsProbabilityMeasure _ := baseLaw_prob l hB
  have : IsProbabilityMeasure _ := eqLaw_prob l hB
  let D := rateIoc l 0 B
  have hD : 0 < D := rateIoc_pos l hB
  let M2 (w : Z l) : ℝ := (∑ i : Fin w.length, f (perm l w) (perm l (w.eraseIdx i.val))) / D
  let F (π : Equiv.Perm (X l)) : ℝ := finOp l f π
  have hm_M2 : Measurable M2 := by
    rw [listMeas]; intro n
    have he (v : Fin n → E l × ℝ) : M2 (List.ofFn v) =
        (∑ i : Fin n, f (perm l (List.ofFn v)) (perm l ((List.ofFn v).eraseIdx i.val))) / D := by
      dsimp only [M2]; congr 1
      exact Fintype.sum_equiv (finCongr List.length_ofFn) _ _ (fun _ => rfl)
    simp_rw [he]
    exact (Finset.measurable_fun_sum _ fun i _ =>
      permPairMeas (l := l) ofFnMeas ((eraseMeas i.val).comp ofFnMeas) f).div_const D
  have hb_M2 (w : Z l) : |M2 w| ≤ ((w.length : ℝ) / D) * M := by
    dsimp only [M2]
    rw [abs_div, abs_of_pos hD, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hD.le
    refine (Finset.sum_le_sum fun _ _ => hf _ _).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm_F : Measurable (fun w : Z l => F (perm l w)) := permAnyMeas F
  have hb_F (w : Z l) : |F (perm l w)| ≤ M := finOp_bound l hM hf (perm l w)
  have hexp_sq : (fun w : Z l => (M2 w - F (perm l w)) ^ 2) =
      fun w => M2 w ^ 2 - 2 * (M2 w * F (perm l w)) + F (perm l w) ^ 2 := funext fun w => by ring
  have hi1 : Integrable (fun w => M2 w ^ 2) (eqLaw l B) := by
    rw [integrable_eqLaw_iff l hB]
    refine ((lawLengthSq_int (mark l B) hD).mul_const (M ^ 2)).mono'
      (hm_M2.pow_const 2).aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    calc |M2 w| ^ 2 ≤ (((w.length : ℝ) / D) * M) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hb_M2 w) 2
      _ = ((w.length : ℝ) / D) ^ 2 * M ^ 2 := by ring
  have hi2 : Integrable (fun w => 2 * (M2 w * F (perm l w))) (eqLaw l B) := by
    rw [integrable_eqLaw_iff l hB]
    refine ((lawLength_int (mark l B) hD).mul_const (2 * M ^ 2)).mono'
      (measurable_const.mul (hm_M2.mul hm_F)).aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc 2 * (|M2 w| * |F (perm l w)|)
        ≤ 2 * ((((w.length : ℝ) / D) * M) * M) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hb_M2 w) (hb_F w) (abs_nonneg _) (by positivity))
            (by norm_num)
      _ = ((w.length : ℝ) / D) * (2 * M ^ 2) := by ring
  have hi3 : Integrable (fun w => F (perm l w) ^ 2) (eqLaw l B) :=
    intBdd _ (hm_F.pow_const 2) (C := M ^ 2) fun w => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hb_F w) 2
  have hi12 : Integrable (fun w => M2 w ^ 2 - 2 * (M2 w * F (perm l w))) (eqLaw l B) := hi1.sub hi2
  rw [hexp_sq, integral_add hi12 hi3, integral_sub hi1 hi2, integral_const_mul]
  have hT1 := eqLaw_forced_moment2 l hB f hconj
  have hT2 : (∫ w, M2 w * F (perm l w) ∂eqLaw l B) =
      ∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
        forcedLaw1 l B π r * (f π (π * Equiv.swap (r 0) (r 1)) * F π) := by
    have hrew : (fun w : Z l => M2 w * F (perm l w)) =
        fun w => (∑ i : Fin w.length, f (perm l w) (perm l (w.eraseIdx i.val)) * F (perm l w)) / D := by
      funext w; dsimp only [M2]; rw [div_mul_eq_mul_div, Finset.sum_mul]
    rw [hrew]
    exact eqLaw_forced_moment1 l hB (fun π π' => f π π' * F π)
      (fun γ π π' => by dsimp only [F]; rw [hconj, finOp_conj l f hconj])
  have hT3 : (∫ w, F (perm l w) ^ 2 ∂eqLaw l B) =
      ∑ π : Equiv.Perm (X l), Ferro_conj l B π * F π ^ 2 :=
    integral_eqLaw_perm_conj l hB (fun π => F π ^ 2) (fun γ π => by dsimp only [F]; rw [finOp_conj l f hconj])
  have hR1 : (∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
        prodRef1 l B π r * (f π (π * Equiv.swap (r 0) (r 1)) * F π)) =
      ∑ π : Equiv.Perm (X l), Ferro_conj l B π * F π ^ 2 := by
    refine Finset.sum_congr rfl fun π _ => ?_
    unfold prodRef1
    trans (Ferro_conj l B π * F π * ((1 / (V l : ℝ) ^ 2) * ∑ r : Fin 2 → X l, f π (π * Equiv.swap (r 0) (r 1))))
    · rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
    · change Ferro_conj l B π * F π * F π = _; ring
  have hR2 : (∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l,
        prodRef2 l B π r * f π (π * Equiv.swap (r 0) (r 1)) * f π (π * Equiv.swap (r 2) (r 3))) =
      ∑ π : Equiv.Perm (X l), Ferro_conj l B π * F π ^ 2 := by
    refine Finset.sum_congr rfl fun π _ => ?_
    unfold prodRef2
    let e4 : (Fin 4 → X l) ≃ (Fin 2 → X l) × (Fin 2 → X l) :=
      { toFun := fun r => (![r 0, r 1], ![r 2, r 3])
        invFun := fun p => ![p.1 0, p.1 1, p.2 0, p.2 1]
        left_inv := fun r => by funext i; fin_cases i <;> rfl
        right_inv := fun p => by apply Prod.ext <;> (funext i; fin_cases i <;> rfl) }
    trans (∑ p : (Fin 2 → X l) × (Fin 2 → X l),
      Ferro_conj l B π / (V l : ℝ) ^ 4 * f π (π * Equiv.swap (p.1 0) (p.1 1)) *
        f π (π * Equiv.swap (p.2 0) (p.2 1)))
    · exact Fintype.sum_equiv e4 _ _ (fun _ => rfl)
    rw [Fintype.sum_prod_type]
    have hfact : (∑ r₁ : Fin 2 → X l, ∑ r₂ : Fin 2 → X l,
        Ferro_conj l B π / (V l : ℝ) ^ 4 * f π (π * Equiv.swap (r₁ 0) (r₁ 1)) *
          f π (π * Equiv.swap (r₂ 0) (r₂ 1))) =
        Ferro_conj l B π * ((1 / (V l : ℝ) ^ 2) * ∑ r₁ : Fin 2 → X l, f π (π * Equiv.swap (r₁ 0) (r₁ 1))) *
          ((1 / (V l : ℝ) ^ 2) * ∑ r₂ : Fin 2 → X l, f π (π * Equiv.swap (r₂ 0) (r₂ 1))) := by
      calc ∑ r₁ : Fin 2 → X l, ∑ r₂ : Fin 2 → X l,
            Ferro_conj l B π / (V l : ℝ) ^ 4 * f π (π * Equiv.swap (r₁ 0) (r₁ 1)) *
              f π (π * Equiv.swap (r₂ 0) (r₂ 1))
          = ∑ r₁ : Fin 2 → X l,
              (Ferro_conj l B π * ((1 / (V l : ℝ) ^ 2) * f π (π * Equiv.swap (r₁ 0) (r₁ 1)))) *
                ((1 / (V l : ℝ) ^ 2) * ∑ r₂ : Fin 2 → X l, f π (π * Equiv.swap (r₂ 0) (r₂ 1))) := by
            refine Finset.sum_congr rfl fun r₁ _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r₂ _ => by ring
        _ = (∑ r₁ : Fin 2 → X l, Ferro_conj l B π * ((1 / (V l : ℝ) ^ 2) * f π (π * Equiv.swap (r₁ 0) (r₁ 1)))) *
              ((1 / (V l : ℝ) ^ 2) * ∑ r₂ : Fin 2 → X l, f π (π * Equiv.swap (r₂ 0) (r₂ 1))) :=
            (Finset.sum_mul _ _ _).symm
        _ = Ferro_conj l B π * ((1 / (V l : ℝ) ^ 2) * ∑ r₁ : Fin 2 → X l, f π (π * Equiv.swap (r₁ 0) (r₁ 1))) *
              ((1 / (V l : ℝ) ^ 2) * ∑ r₂ : Fin 2 → X l, f π (π * Equiv.swap (r₂ 0) (r₂ 1))) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
    rw [hfact]; change Ferro_conj l B π * F π * F π = _; ring
  change (∫ w, M2 w ^ 2 ∂eqLaw l B) - 2 * (∫ w, M2 w * F (perm l w) ∂eqLaw l B) +
    (∫ w, F (perm l w) ^ 2 ∂eqLaw l B) ≤ _
  rw [show (∫ w, M2 w ^ 2 ∂eqLaw l B) = _ from hT1, hT2, hT3]
  set E2 := ∑ π : Equiv.Perm (X l), Ferro_conj l B π * F π ^ 2
  have hFerro_nn (π : Equiv.Perm (X l)) : 0 ≤ Ferro_conj l B π := by
    unfold Ferro_conj Ferro_prob
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun γ _ => ?_)
    exact div_nonneg (mul_nonneg (p0_nonneg l hB.le _) (wt0_pos _).le) (bg_wt0_pos l hB.le).le
  have hprod1_nn (π : Equiv.Perm (X l)) (r : Fin 2 → X l) : 0 ≤ prodRef1 l B π r :=
    div_nonneg (hFerro_nn π) (by positivity)
  have hprod2_nn (π : Equiv.Perm (X l)) (r : Fin 4 → X l) : 0 ≤ prodRef2 l B π r :=
    div_nonneg (hFerro_nn π) (by positivity)
  have hdiag_le : (1 / D) * (∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
      forcedLaw1 l B π r * (f π (π * Equiv.swap (r 0) (r 1))) ^ 2) ≤
      (M ^ 2 / D) *
        (1 + ∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l, |forcedLaw1 l B π r - prodRef1 l B π r|) := by
    have hsum : (∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
        forcedLaw1 l B π r * (f π (π * Equiv.swap (r 0) (r 1))) ^ 2) ≤
        M ^ 2 * (1 + ∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l, |forcedLaw1 l B π r - prodRef1 l B π r|) := by
      have hterm (π : Equiv.Perm (X l)) (r : Fin 2 → X l) :
          forcedLaw1 l B π r * (f π (π * Equiv.swap (r 0) (r 1))) ^ 2 ≤
          M ^ 2 * (prodRef1 l B π r + |forcedLaw1 l B π r - prodRef1 l B π r|) := by
        have hfl_le : |forcedLaw1 l B π r| ≤ prodRef1 l B π r + |forcedLaw1 l B π r - prodRef1 l B π r| := by
          calc |forcedLaw1 l B π r| = |prodRef1 l B π r + (forcedLaw1 l B π r - prodRef1 l B π r)| := by ring_nf
            _ ≤ |prodRef1 l B π r| + |forcedLaw1 l B π r - prodRef1 l B π r| := abs_add_le _ _
            _ = prodRef1 l B π r + |forcedLaw1 l B π r - prodRef1 l B π r| := by rw [abs_of_nonneg (hprod1_nn π r)]
        have hf2 : (f π (π * Equiv.swap (r 0) (r 1))) ^ 2 ≤ M ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hf _ _) 2
        calc forcedLaw1 l B π r * (f π (π * Equiv.swap (r 0) (r 1))) ^ 2
            ≤ |forcedLaw1 l B π r| * (f π (π * Equiv.swap (r 0) (r 1))) ^ 2 :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
          _ ≤ (prodRef1 l B π r + |forcedLaw1 l B π r - prodRef1 l B π r|) * M ^ 2 :=
              mul_le_mul hfl_le hf2 (sq_nonneg _) (by linarith [hprod1_nn π r, abs_nonneg (forcedLaw1 l B π r - prodRef1 l B π r)])
          _ = M ^ 2 * (prodRef1 l B π r + |forcedLaw1 l B π r - prodRef1 l B π r|) := mul_comm _ _
      calc (∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
              forcedLaw1 l B π r * (f π (π * Equiv.swap (r 0) (r 1))) ^ 2)
          ≤ ∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
              M ^ 2 * (prodRef1 l B π r + |forcedLaw1 l B π r - prodRef1 l B π r|) :=
            Finset.sum_le_sum fun π _ => Finset.sum_le_sum fun r _ => hterm π r
        _ = M ^ 2 * ((∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l, prodRef1 l B π r) +
              ∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l, |forcedLaw1 l B π r - prodRef1 l B π r|) := by
            simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
        _ = M ^ 2 * (1 + ∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l, |forcedLaw1 l B π r - prodRef1 l B π r|) := by
            rw [prodRef1_sum_one l hB]
    calc (1 / D) * _ ≤ (1 / D) * (M ^ 2 * (1 + _)) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (M ^ 2 / D) * (1 + _) := by ring
  have hdiff2_tv : |(∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l,
      forcedLaw2 l B π r * f π (π * Equiv.swap (r 0) (r 1)) *
        f π (π * Equiv.swap (r 0) (r 1) * Equiv.swap (r 2) (r 3) * Equiv.swap (r 0) (r 1))) -
      (∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l,
      prodRef2 l B π r * f π (π * Equiv.swap (r 0) (r 1)) *
        f π (π * Equiv.swap (r 0) (r 1) * Equiv.swap (r 2) (r 3) * Equiv.swap (r 0) (r 1)))| ≤
      M ^ 2 * ∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l, |forcedLaw2 l B π r - prodRef2 l B π r| := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun π _ => ?_)
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
    rw [show forcedLaw2 l B π r * f π (π * Equiv.swap (r 0) (r 1)) *
        f π (π * Equiv.swap (r 0) (r 1) * Equiv.swap (r 2) (r 3) * Equiv.swap (r 0) (r 1)) -
        prodRef2 l B π r * f π (π * Equiv.swap (r 0) (r 1)) *
        f π (π * Equiv.swap (r 0) (r 1) * Equiv.swap (r 2) (r 3) * Equiv.swap (r 0) (r 1)) =
        (forcedLaw2 l B π r - prodRef2 l B π r) * (f π (π * Equiv.swap (r 0) (r 1)) *
        f π (π * Equiv.swap (r 0) (r 1) * Equiv.swap (r 2) (r 3) * Equiv.swap (r 0) (r 1))) by ring,
      abs_mul, abs_mul, sq]
    calc |forcedLaw2 l B π r - prodRef2 l B π r| * (|f π _| * |f π _|)
        ≤ |forcedLaw2 l B π r - prodRef2 l B π r| * (M * M) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hf _ _) (hf _ _) (abs_nonneg _) hM) (abs_nonneg _)
      _ = M * M * |forcedLaw2 l B π r - prodRef2 l B π r| := mul_comm _ _
  have hdiff2_inj : |(∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l,
      prodRef2 l B π r * f π (π * Equiv.swap (r 0) (r 1)) *
        f π (π * Equiv.swap (r 0) (r 1) * Equiv.swap (r 2) (r 3) * Equiv.swap (r 0) (r 1))) - E2| ≤
      12 * M ^ 2 / (V l : ℝ) := by
    rw [← hR2, ← Finset.sum_sub_distrib]
    have hle : |∑ π : Equiv.Perm (X l), (∑ r : Fin 4 → X l,
        prodRef2 l B π r * f π (π * Equiv.swap (r 0) (r 1)) *
          f π (π * Equiv.swap (r 0) (r 1) * Equiv.swap (r 2) (r 3) * Equiv.swap (r 0) (r 1)) -
        ∑ r : Fin 4 → X l, prodRef2 l B π r * f π (π * Equiv.swap (r 0) (r 1)) *
          f π (π * Equiv.swap (r 2) (r 3)))| ≤
        2 * M ^ 2 * ∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l,
          if ¬ Function.Injective r then prodRef2 l B π r else 0 := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun π _ => ?_)
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
      by_cases hr : Function.Injective r
      · rw [ite_eq_right (not_not.mpr hr), mul_zero]
        have hcomm : π * Equiv.swap (r 0) (r 1) * Equiv.swap (r 2) (r 3) * Equiv.swap (r 0) (r 1) =
            π * Equiv.swap (r 2) (r 3) := by
          rw [mul_assoc π, mul_assoc π, disjoint_swap_conj hr]
        rw [hcomm, sub_self, abs_zero]
      · rw [ite_eq_left hr]
        calc |prodRef2 l B π r * f π _ * f π _ - prodRef2 l B π r * f π _ * f π _|
            ≤ |prodRef2 l B π r * f π _ * f π _| + |prodRef2 l B π r * f π _ * f π _| := abs_sub _ _
          _ ≤ prodRef2 l B π r * M ^ 2 + prodRef2 l B π r * M ^ 2 := by
              refine add_le_add ?_ ?_
              · rw [abs_mul, abs_mul, abs_of_nonneg (hprod2_nn π r), sq, mul_assoc]
                exact mul_le_mul_of_nonneg_left (mul_le_mul (hf _ _) (hf _ _) (abs_nonneg _) hM) (hprod2_nn π r)
              · rw [abs_mul, abs_mul, abs_of_nonneg (hprod2_nn π r), sq, mul_assoc]
                exact mul_le_mul_of_nonneg_left (mul_le_mul (hf _ _) (hf _ _) (abs_nonneg _) hM) (hprod2_nn π r)
          _ = 2 * M ^ 2 * prodRef2 l B π r := by ring
    calc _ ≤ 2 * M ^ 2 * ∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l,
            if ¬ Function.Injective r then prodRef2 l B π r else 0 := hle
      _ ≤ 2 * M ^ 2 * (6 / (V l : ℝ)) :=
          mul_le_mul_of_nonneg_left (prodRef2_noninj_le l hB) (by positivity)
      _ = 12 * M ^ 2 / (V l : ℝ) := by ring
  have hdiff1 : |(∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
      forcedLaw1 l B π r * (f π (π * Equiv.swap (r 0) (r 1)) * F π)) - E2| ≤
      M ^ 2 * ∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l, |forcedLaw1 l B π r - prodRef1 l B π r| := by
    rw [← hR1, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun π _ => ?_)
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
    rw [← sub_mul, abs_mul, abs_mul, sq]
    calc |forcedLaw1 l B π r - prodRef1 l B π r| * (|f π _| * |F π|)
        ≤ |forcedLaw1 l B π r - prodRef1 l B π r| * (M * M) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hf _ _) (finOp_bound l hM hf π) (abs_nonneg _) hM) (abs_nonneg _)
      _ = M * M * |forcedLaw1 l B π r - prodRef1 l B π r| := mul_comm _ _
  have h2a := (abs_le.mp hdiff2_tv).2
  have h2b := (abs_le.mp hdiff2_inj).2
  have h1 := (abs_le.mp hdiff1).1
  linarith

/-! ### TV decoupling bundle, `cntLen`, and L¹ convergence of `JPlus`, `JMinus`, `jump`, `rate` -/

structure TVDecoupling (β : ℕ → ℝ) : Prop where
  u1 : Tendsto (fun l => ∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
    |unforcedLaw1 l (β l) π r - prodRef1 l (β l) π r|) atTop (nhds 0)
  u2 : Tendsto (fun l => ∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l,
    |unforcedLaw2 l (β l) π r - prodRef2 l (β l) π r|) atTop (nhds 0)
  f1 : Tendsto (fun l => ∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
    |forcedLaw1 l (β l) π r - prodRef1 l (β l) π r|) atTop (nhds 0)
  f2 : Tendsto (fun l => ∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l,
    |forcedLaw2 l (β l) π r - prodRef2 l (β l) π r|) atTop (nhds 0)

def cntRatio (β : ℕ → ℝ) (l : ℕ) (w : Z l) : ℝ := (w.length : ℝ) / Dval β l

lemma cntRatio_nonneg {β : ℕ → ℝ} {l : ℕ} (hB : 0 < β l) (w : Z l) : 0 ≤ cntRatio β l w := by
  unfold cntRatio Dval
  have hV : (0 : ℝ) < V l := by exact_mod_cast V_pos l
  positivity

lemma cntRatio_meas (β : ℕ → ℝ) (l : ℕ) : Measurable (cntRatio β l) :=
  ((measurable_from_top : Measurable (fun n : ℕ => (n : ℝ))).comp lengthMeas).div_const _

lemma cntRatio_int {β : ℕ → ℝ} (l : ℕ) (hB : 0 < β l) :
    Integrable (cntRatio β l) (eqLaw l (β l)) := by
  have : IsProbabilityMeasure _ := mark_prob l hB
  rw [integrable_eqLaw_iff l hB]
  have hfun : cntRatio β l = fun w => (w.length : ℝ) / rateIoc l 0 (β l) := by
    funext w; simp only [cntRatio, rateIoc_zero_eq_Dval]
  rw [hfun]
  exact lawLength_int (mark l (β l)) (rateIoc_pos l hB)

lemma tendsto_L1_of_L2 {β : ℕ → ℝ} (hβ : ∀ l, 0 < β l)
    (g : ∀ l, Z l → ℝ)
    (hi1 : ∀ l, Integrable (g l) (eqLaw l (β l)))
    (hi2 : ∀ l, Integrable (fun w => (g l w) ^ 2) (eqLaw l (β l)))
    (hL2 : Tendsto (fun l => ∫ w, (g l w) ^ 2 ∂eqLaw l (β l)) atTop (nhds 0)) :
    Tendsto (fun l => ∫ w, |g l w| ∂eqLaw l (β l)) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop] at hL2 ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hL2 (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N, fun l hl => ?_⟩
  have : IsProbabilityMeasure _ := eqLaw_prob l (hβ l)
  have hlt : ∫ w, (g l w) ^ 2 ∂eqLaw l (β l) < ε ^ 2 := by
    have := hN l hl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at this
    exact this
  have hpt (w : Z l) : |g l w| ≤ ε / 2 + (g l w) ^ 2 / (2 * ε) := by
    have hsq : 0 ≤ (|g l w| - ε) ^ 2 := sq_nonneg _
    have h2 : 0 < 2 * ε := by linarith
    have hsq' : 0 ≤ (g l w) ^ 2 - 2 * ε * |g l w| + ε ^ 2 := by
      have := hsq; rw [sub_sq, sq_abs] at this; linarith
    have : 2 * ε * |g l w| ≤ 2 * ε * (ε / 2) + (g l w) ^ 2 := by nlinarith
    have hrew : ε / 2 + (g l w) ^ 2 / (2 * ε) = (2 * ε * (ε / 2) + (g l w) ^ 2) / (2 * ε) := by
      field_simp [h2.ne']
    rw [hrew, le_div_iff₀ h2]
    linarith
  have hint_le : ∫ w, |g l w| ∂eqLaw l (β l) ≤ ε / 2 + (∫ w, (g l w) ^ 2 ∂eqLaw l (β l)) / (2 * ε) := by
    have hiR : Integrable (fun w => ε / 2 + (g l w) ^ 2 / (2 * ε)) (eqLaw l (β l)) :=
      (integrable_const (ε / 2)).add ((hi2 l).div_const (2 * ε))
    have hmono := integral_mono (hi1 l).abs hiR hpt
    rw [integral_add (integrable_const (ε / 2)) ((hi2 l).div_const (2 * ε)),
      integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul,
      integral_div] at hmono
    exact hmono
  have hnn : 0 ≤ ∫ w, |g l w| ∂eqLaw l (β l) := integral_nonneg fun _ => abs_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have hdiv : (∫ w, (g l w) ^ 2 ∂eqLaw l (β l)) / (2 * ε) < ε / 2 := by
    rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * ε)]
    nlinarith
  linarith

lemma cntRatio_L2_tendsto_zero {β : ℕ → ℝ} (hβ : ∀ l, 0 < β l) (hAr : Ar β) (hTV : TVDecoupling β) :
    Tendsto (fun l => ∫ w, (cntRatio β l w - 1) ^ 2 ∂eqLaw l (β l)) atTop (nhds 0) := by
  have hbound (l : ℕ) : (∫ w, (cntRatio β l w - 1) ^ 2 ∂eqLaw l (β l)) ≤
      (1 / Dval β l) *
        (1 + ∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l, |forcedLaw1 l (β l) π r - prodRef1 l (β l) π r|) +
      (∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l, |forcedLaw2 l (β l) π r - prodRef2 l (β l) π r|) +
      12 / (V l : ℝ) +
      2 * (∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l, |forcedLaw1 l (β l) π r - prodRef1 l (β l) π r|) := by
    have h := forced_L2_bound l (hβ l) (fun _ _ => (1 : ℝ)) (fun _ _ _ => rfl) zero_le_one
      (fun _ _ => by simp)
    have hfun : (fun w : Z l => ((∑ _i : Fin w.length, (1 : ℝ)) / rateIoc l 0 (β l) -
        finOp l (fun _ _ => (1 : ℝ)) (perm l w)) ^ 2) = fun w => (cntRatio β l w - 1) ^ 2 := by
      funext w
      rw [finOp_one l (perm l w), rateIoc_zero_eq_Dval, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      rfl
    rw [hfun, rateIoc_zero_eq_Dval] at h
    simpa [one_pow, one_mul] using h
  have hinvD : Tendsto (fun l => 1 / Dval β l) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Ar_Dval_tendsto_atTop hβ hAr)
  have hinvV : Tendsto (fun l => (12 : ℝ) / (V l : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop V_tendsto_atTop
  have hrhs : Tendsto (fun l =>
      (1 / Dval β l) *
        (1 + ∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l, |forcedLaw1 l (β l) π r - prodRef1 l (β l) π r|) +
      (∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l, |forcedLaw2 l (β l) π r - prodRef2 l (β l) π r|) +
      12 / (V l : ℝ) +
      2 * (∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l, |forcedLaw1 l (β l) π r - prodRef1 l (β l) π r|))
      atTop (nhds 0) := by
    have h1 := hinvD.mul ((tendsto_const_nhds (x := (1 : ℝ))).add hTV.f1)
    have h4 := (tendsto_const_nhds (x := (2 : ℝ))).mul hTV.f1
    simpa using (((h1.add hTV.f2).add hinvV).add h4)
  exact squeeze_zero (fun l => integral_nonneg fun _ => sq_nonneg _) hbound hrhs

lemma cntRatio_L1_tendsto_zero {β : ℕ → ℝ} (hβ : ∀ l, 0 < β l) (hAr : Ar β) (hTV : TVDecoupling β) :
    Tendsto (fun l => ∫ w, |cntRatio β l w - 1| ∂eqLaw l (β l)) atTop (nhds 0) := by
  refine tendsto_L1_of_L2 hβ (fun l w => cntRatio β l w - 1) ?_ ?_ (cntRatio_L2_tendsto_zero hβ hAr hTV)
  · intro l
    have : IsProbabilityMeasure _ := eqLaw_prob l (hβ l)
    exact (cntRatio_int l (hβ l)).sub (integrable_const 1)
  · intro l
    have : IsProbabilityMeasure _ := mark_prob l (hβ l)
    rw [integrable_eqLaw_iff l (hβ l)]
    have hsq := lawLengthSq_int (mark l (β l)) (rateIoc_pos l (hβ l))
    have hlin := lawLength_int (mark l (β l)) (rateIoc_pos l (hβ l))
    have hrew : (fun w : Z l => (cntRatio β l w - 1) ^ 2) =
        fun w => ((w.length : ℝ) / rateIoc l 0 (β l)) ^ 2 - 2 * ((w.length : ℝ) / rateIoc l 0 (β l)) + 1 := by
      funext w; simp only [cntRatio, rateIoc_zero_eq_Dval]; ring
    rw [hrew]
    have : IsProbabilityMeasure (law (mark l (β l)) (rateIoc l 0 (β l))) := baseLaw_prob l (hβ l)
    exact (hsq.sub (hlin.const_mul 2)).add (integrable_const 1)

lemma JPlus_rank_eq (B α : ℝ) (l : ℕ) (h : Y → ℝ) (w : Z l) :
    JPlus B α l w (fun z => h (rank l z)) =
      ∫ x, fPlus l α h (perm l w) (perm l (x :: w)) ∂mark l B := by
  unfold JPlus wPlus fPlus
  congr 1; funext x
  simp only [cnt_eq_cycCount, Nat.cast_lt, rank_eq_ranks]

lemma JMinus_rank_eq (B α : ℝ) (l : ℕ) (h : Y → ℝ) (w : Z l) :
    JMinus B α l w (fun z => h (rank l z)) =
      (∑ i : Fin w.length, fMinus l α h (perm l w) (perm l (w.eraseIdx i.val))) / rateIoc l 0 B := by
  unfold JMinus wMinus fMinus
  congr 1; refine Finset.sum_congr rfl fun i _ => ?_
  simp only [cnt_eq_cycCount, Nat.cast_lt, rank_eq_ranks]

lemma JPlus_L1_tendsto_zero {β : ℕ → ℝ} (hβ : ∀ l, 0 < β l) (_hAr : Ar β) (hTV : TVDecoupling β)
    {α C L : ℝ} (hα : 0 < α) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (h : Y → ℝ) (hh : ∀ z, RefreshPath.State z → |h z| ≤ C)
    (hhL : ∀ z w, RefreshPath.State z → RefreshPath.State w → |h z - h w| ≤ L * TothMixing.d1 z w) :
    Tendsto (fun l => ∫ w, |JPlus (β l) α l w (fun z => h (rank l z)) -
        K_plus α h (rank l w)| ∂eqLaw l (β l)) atTop (nhds 0) := by
  let M : ℝ := (2 : ℝ) ^ (α + 1) * C
  have hM : 0 ≤ M := by positivity
  have hf_bdd (l : ℕ) (π π' : Equiv.Perm (X l)) : |fPlus l α h π π'| ≤ M := by
    unfold fPlus
    rw [abs_mul]
    have hw : |if cycCount π < cycCount π' then (2 : ℝ) ^ α else (2 : ℝ) ^ (-α)| ≤ (2 : ℝ) ^ (α + 1) := by
      split_ifs
      · rw [abs_of_pos (by positivity)]; exact (weight_le_pow_add_one hα).1
      · rw [abs_of_pos (by positivity)]; exact (weight_le_pow_add_one hα).2.1
    exact mul_le_mul hw (hh _ (ranks_state l π')) (abs_nonneg _) (by positivity)
  have hL2 : Tendsto (fun l => ∫ w, (JPlus (β l) α l w (fun z => h (rank l z)) -
      finOp l (fPlus l α h) (perm l w)) ^ 2 ∂eqLaw l (β l)) atTop (nhds 0) := by
    have hbd (l : ℕ) : (∫ w, (JPlus (β l) α l w (fun z => h (rank l z)) -
        finOp l (fPlus l α h) (perm l w)) ^ 2 ∂eqLaw l (β l)) ≤
        M ^ 2 * (∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l, |unforcedLaw2 l (β l) π r - prodRef2 l (β l) π r|) +
        2 * M ^ 2 * (∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l, |unforcedLaw1 l (β l) π r - prodRef1 l (β l) π r|) := by
      simp_rw [JPlus_rank_eq]
      exact unforced_L2_bound l (hβ l) (fPlus l α h) (fPlus_conj l α h) hM (hf_bdd l)
    have hrhs : Tendsto (fun l =>
        M ^ 2 * (∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l, |unforcedLaw2 l (β l) π r - prodRef2 l (β l) π r|) +
        2 * M ^ 2 * (∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l, |unforcedLaw1 l (β l) π r - prodRef1 l (β l) π r|))
        atTop (nhds 0) := by
      simpa using ((tendsto_const_nhds (x := M ^ 2)).mul hTV.u2).add
        ((tendsto_const_nhds (x := 2 * M ^ 2)).mul hTV.u1)
    exact squeeze_zero (fun l => integral_nonneg fun _ => sq_nonneg _) hbd hrhs
  have hmeas_JP (l : ℕ) : Measurable (fun w : Z l => JPlus (β l) α l w (fun z => h (rank l z))) := by
    have : IsProbabilityMeasure (mark l (β l)) := mark_prob l (hβ l)
    simp_rw [JPlus_rank_eq]
    exact (permPairMeas (l := l) measurable_snd consMeas (fPlus l α h)).stronglyMeasurable.integral_prod_left'.measurable
  have hbdd_JP (l : ℕ) (w : Z l) : |JPlus (β l) α l w (fun z => h (rank l z))| ≤ M := by
    have : IsProbabilityMeasure _ := mark_prob l (hβ l)
    rw [JPlus_rank_eq, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hmw : Measurable (fun x : E l × ℝ => fPlus l α h (perm l w) (perm l (x :: w))) :=
      permPairMeas (l := l) measurable_const
        (consMeas.comp ((measurable_id : Measurable (fun x : E l × ℝ => x)).prodMk measurable_const))
        (fPlus l α h)
    have hmono := integral_mono (intBdd (mark l (β l)) hmw (fun _ => hf_bdd l _ _)).norm
      (integrable_const M) (fun _ => (Real.norm_eq_abs _).le.trans (hf_bdd l _ _))
    rwa [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul] at hmono
  have hL1_fin : Tendsto (fun l => ∫ w, |JPlus (β l) α l w (fun z => h (rank l z)) -
      finOp l (fPlus l α h) (perm l w)| ∂eqLaw l (β l)) atTop (nhds 0) := by
    refine tendsto_L1_of_L2 hβ (fun l w => JPlus (β l) α l w (fun z => h (rank l z)) -
        finOp l (fPlus l α h) (perm l w)) ?_ ?_ hL2
    · intro l
      have : IsProbabilityMeasure _ := eqLaw_prob l (hβ l)
      exact intBdd _ ((hmeas_JP l).sub (permAnyMeas _)) (C := 2 * M) fun w =>
        (abs_sub _ _).trans (by linarith [hbdd_JP l w, finOp_bound l hM (hf_bdd l) (perm l w)])
    · intro l
      have : IsProbabilityMeasure _ := eqLaw_prob l (hβ l)
      exact intBdd _ (((hmeas_JP l).sub (permAnyMeas _)).pow_const 2) (C := (2 * M) ^ 2) fun w => by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((abs_sub _ _).trans (by linarith [hbdd_JP l w, finOp_bound l hM (hf_bdd l) (perm l w)])) 2
  have hdet : Tendsto (fun l => (2 : ℝ) ^ (α + 1) * (2 * C + 2 * L) / (V l : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop V_tendsto_atTop
  refine squeeze_zero (fun l => integral_nonneg fun _ => abs_nonneg _) (fun l => ?_)
    (by simpa using hL1_fin.add hdet)
  have : IsProbabilityMeasure _ := eqLaw_prob l (hβ l)
  have hpt (w : Z l) : |JPlus (β l) α l w (fun z => h (rank l z)) - K_plus α h (rank l w)| ≤
      |JPlus (β l) α l w (fun z => h (rank l z)) - finOp l (fPlus l α h) (perm l w)| +
      (2 : ℝ) ^ (α + 1) * (2 * C + 2 * L) / (V l : ℝ) := by
    have htr := abs_sub_le (JPlus (β l) α l w (fun z => h (rank l z)))
      (finOp l (fPlus l α h) (perm l w)) (K_plus α h (rank l w))
    have hcl := finOp_plus_close l hα hC hL hh hhL (perm l w)
    rw [rank_eq_ranks l w] at htr ⊢
    linarith
  have hiL : Integrable (fun w => |JPlus (β l) α l w (fun z => h (rank l z)) -
      K_plus α h (rank l w)|) (eqLaw l (β l)) := by
    have hmk : Measurable (fun w : Z l => K_plus α h (rank l w)) := by
      have : (fun w : Z l => K_plus α h (rank l w)) = fun w => K_plus α h (ranks l (perm l w)) :=
        funext fun w => by rw [rank_eq_ranks]
      rw [this]; exact permAnyMeas (fun π => K_plus α h (ranks l π))
    refine (intBdd (eqLaw l (β l)) ((hmeas_JP l).sub hmk)
      (C := M + (M + (2 : ℝ) ^ (α + 1) * (2 * C + 2 * L) / (V l : ℝ))) fun w => ?_).abs
    dsimp only [Pi.sub_apply]
    have h1 := hpt w
    have h2 : |JPlus (β l) α l w (fun z => h (rank l z)) - finOp l (fPlus l α h) (perm l w)| ≤ 2 * M :=
      (abs_sub _ _).trans (by linarith [hbdd_JP l w, finOp_bound l hM (hf_bdd l) (perm l w)])
    linarith
  have hiR : Integrable (fun w => |JPlus (β l) α l w (fun z => h (rank l z)) -
      finOp l (fPlus l α h) (perm l w)|) (eqLaw l (β l)) :=
    (intBdd _ ((hmeas_JP l).sub (permAnyMeas (finOp l (fPlus l α h)))) (C := 2 * M) fun w => by
      dsimp only [Pi.sub_apply]
      exact (abs_sub _ _).trans (by linarith [hbdd_JP l w, finOp_bound l hM (hf_bdd l) (perm l w)])).abs
  have hiR' : Integrable (fun w => |JPlus (β l) α l w (fun z => h (rank l z)) -
      finOp l (fPlus l α h) (perm l w)| + (2 : ℝ) ^ (α + 1) * (2 * C + 2 * L) / (V l : ℝ)) (eqLaw l (β l)) :=
    hiR.add (integrable_const _)
  have hmono := integral_mono hiL hiR' hpt
  rwa [integral_add hiR (integrable_const _), integral_const, smul_eq_mul, Measure.real,
    measure_univ, ENNReal.toReal_one, one_mul] at hmono

lemma JMinus_L1_tendsto_zero {β : ℕ → ℝ} (hβ : ∀ l, 0 < β l) (hAr : Ar β) (hTV : TVDecoupling β)
    {α C L : ℝ} (hα : 0 < α) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (h : Y → ℝ) (hh : ∀ z, RefreshPath.State z → |h z| ≤ C)
    (hhL : ∀ z w, RefreshPath.State z → RefreshPath.State w → |h z - h w| ≤ L * TothMixing.d1 z w) :
    Tendsto (fun l => ∫ w, |JMinus (β l) α l w (fun z => h (rank l z)) -
        K_minus α h (rank l w)| ∂eqLaw l (β l)) atTop (nhds 0) := by
  let M : ℝ := (2 : ℝ) ^ (α + 1) * C
  have hM : 0 ≤ M := by positivity
  have hf_bdd (l : ℕ) (π π' : Equiv.Perm (X l)) : |fMinus l α h π π'| ≤ M := by
    unfold fMinus
    rw [abs_mul]
    have hw : |if cycCount π < cycCount π' then (2 : ℝ) ^ (1 - α) else (2 : ℝ) ^ (α - 1)| ≤ (2 : ℝ) ^ (α + 1) := by
      split_ifs
      · rw [abs_of_pos (by positivity)]; exact (weight_le_pow_add_one hα).2.2.1
      · rw [abs_of_pos (by positivity)]; exact (weight_le_pow_add_one hα).2.2.2
    exact mul_le_mul hw (hh _ (ranks_state l π')) (abs_nonneg _) (by positivity)
  have hL2 : Tendsto (fun l => ∫ w, (JMinus (β l) α l w (fun z => h (rank l z)) -
      finOp l (fMinus l α h) (perm l w)) ^ 2 ∂eqLaw l (β l)) atTop (nhds 0) := by
    have hbd (l : ℕ) : (∫ w, (JMinus (β l) α l w (fun z => h (rank l z)) -
        finOp l (fMinus l α h) (perm l w)) ^ 2 ∂eqLaw l (β l)) ≤
        (M ^ 2 / Dval β l) *
          (1 + ∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l, |forcedLaw1 l (β l) π r - prodRef1 l (β l) π r|) +
        M ^ 2 * (∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l, |forcedLaw2 l (β l) π r - prodRef2 l (β l) π r|) +
        12 * M ^ 2 / (V l : ℝ) +
        2 * M ^ 2 * (∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l, |forcedLaw1 l (β l) π r - prodRef1 l (β l) π r|) := by
      simp_rw [JMinus_rank_eq]
      rw [← rateIoc_zero_eq_Dval]
      exact forced_L2_bound l (hβ l) (fMinus l α h) (fMinus_conj l α h) hM (hf_bdd l)
    have hinvD : Tendsto (fun l => M ^ 2 / Dval β l) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Ar_Dval_tendsto_atTop hβ hAr)
    have hinvV : Tendsto (fun l => 12 * M ^ 2 / (V l : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop V_tendsto_atTop
    have hrhs : Tendsto (fun l =>
        (M ^ 2 / Dval β l) *
          (1 + ∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l, |forcedLaw1 l (β l) π r - prodRef1 l (β l) π r|) +
        M ^ 2 * (∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l, |forcedLaw2 l (β l) π r - prodRef2 l (β l) π r|) +
        12 * M ^ 2 / (V l : ℝ) +
        2 * M ^ 2 * (∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l, |forcedLaw1 l (β l) π r - prodRef1 l (β l) π r|))
        atTop (nhds 0) := by
      have h1 := hinvD.mul ((tendsto_const_nhds (x := (1 : ℝ))).add hTV.f1)
      have h2 := (tendsto_const_nhds (x := M ^ 2)).mul hTV.f2
      have h4 := (tendsto_const_nhds (x := 2 * M ^ 2)).mul hTV.f1
      simpa using (((h1.add h2).add hinvV).add h4)
    exact squeeze_zero (fun l => integral_nonneg fun _ => sq_nonneg _) hbd hrhs
  have hmeas_JM (l : ℕ) : Measurable (fun w : Z l => JMinus (β l) α l w (fun z => h (rank l z))) := by
    simp_rw [JMinus_rank_eq]
    rw [listMeas]; intro n
    have he (v : Fin n → E l × ℝ) :
        (∑ i : Fin (List.ofFn v).length, fMinus l α h (perm l (List.ofFn v))
          (perm l ((List.ofFn v).eraseIdx i.val))) / rateIoc l 0 (β l) =
        (∑ i : Fin n, fMinus l α h (perm l (List.ofFn v))
          (perm l ((List.ofFn v).eraseIdx i.val))) / rateIoc l 0 (β l) := by
      congr 1; exact Fintype.sum_equiv (finCongr List.length_ofFn) _ _ (fun _ => rfl)
    simp_rw [he]
    exact (Finset.measurable_fun_sum _ fun i _ =>
      permPairMeas (l := l) ofFnMeas ((eraseMeas i.val).comp ofFnMeas) (fMinus l α h)).div_const _
  have hbdd_JM (l : ℕ) (w : Z l) :
      |JMinus (β l) α l w (fun z => h (rank l z))| ≤ ((w.length : ℝ) / rateIoc l 0 (β l)) * M := by
    rw [JMinus_rank_eq, abs_div, abs_of_pos (rateIoc_pos l (hβ l)), div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (rateIoc_pos l (hβ l)).le
    refine (Finset.sum_le_sum fun _ _ => hf_bdd l _ _).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hi_JM (l : ℕ) : Integrable (fun w => JMinus (β l) α l w (fun z => h (rank l z))) (eqLaw l (β l)) := by
    have : IsProbabilityMeasure _ := mark_prob l (hβ l)
    rw [integrable_eqLaw_iff l (hβ l)]
    refine ((lawLength_int (mark l (β l)) (rateIoc_pos l (hβ l))).mul_const M).mono'
      (hmeas_JM l).aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs]; exact hbdd_JM l w
  have hi_fin (l : ℕ) : Integrable (fun w => finOp l (fMinus l α h) (perm l w)) (eqLaw l (β l)) := by
    have : IsProbabilityMeasure _ := eqLaw_prob l (hβ l)
    exact intBdd _ (permAnyMeas _) (fun w => finOp_bound l hM (hf_bdd l) (perm l w))
  have hL1_fin : Tendsto (fun l => ∫ w, |JMinus (β l) α l w (fun z => h (rank l z)) -
      finOp l (fMinus l α h) (perm l w)| ∂eqLaw l (β l)) atTop (nhds 0) := by
    refine tendsto_L1_of_L2 hβ (fun l w => JMinus (β l) α l w (fun z => h (rank l z)) -
        finOp l (fMinus l α h) (perm l w)) (fun l => (hi_JM l).sub (hi_fin l)) ?_ hL2
    intro l
    have : IsProbabilityMeasure _ := mark_prob l (hβ l)
    have : IsProbabilityMeasure (law (mark l (β l)) (rateIoc l 0 (β l))) := baseLaw_prob l (hβ l)
    rw [integrable_eqLaw_iff l (hβ l)]
    refine (((lawLengthSq_int (mark l (β l)) (rateIoc_pos l (hβ l))).mul_const (2 * M ^ 2)).add
      (integrable_const (2 * M ^ 2))).mono'
      (((hmeas_JM l).sub (permAnyMeas (finOp l (fMinus l α h)))).pow_const 2).aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    dsimp only [Pi.add_apply]
    have ha := hbdd_JM l w
    have hb := finOp_bound l hM (hf_bdd l) (perm l w)
    have hsq : |JMinus (β l) α l w (fun z => h (rank l z)) - finOp l (fMinus l α h) (perm l w)| ^ 2 ≤
        2 * |JMinus (β l) α l w (fun z => h (rank l z))| ^ 2 +
        2 * |finOp l (fMinus l α h) (perm l w)| ^ 2 := by
      have h1 : |JMinus (β l) α l w (fun z => h (rank l z)) - finOp l (fMinus l α h) (perm l w)| ≤
          |JMinus (β l) α l w (fun z => h (rank l z))| + |finOp l (fMinus l α h) (perm l w)| := abs_sub _ _
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      nlinarith [sq_nonneg (|JMinus (β l) α l w (fun z => h (rank l z))| - |finOp l (fMinus l α h) (perm l w)|)]
    have ha2 : |JMinus (β l) α l w (fun z => h (rank l z))| ^ 2 ≤
        ((w.length : ℝ) / rateIoc l 0 (β l)) ^ 2 * M ^ 2 := by
      calc |JMinus (β l) α l w (fun z => h (rank l z))| ^ 2
          ≤ (((w.length : ℝ) / rateIoc l 0 (β l)) * M) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ha 2
        _ = ((w.length : ℝ) / rateIoc l 0 (β l)) ^ 2 * M ^ 2 := by ring
    have hb2 : |finOp l (fMinus l α h) (perm l w)| ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
    linarith
  have hdet : Tendsto (fun l => (2 : ℝ) ^ (α + 1) * (2 * C + 2 * L) / (V l : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop V_tendsto_atTop
  refine squeeze_zero (fun l => integral_nonneg fun _ => abs_nonneg _) (fun l => ?_)
    (by simpa using hL1_fin.add hdet)
  have : IsProbabilityMeasure _ := eqLaw_prob l (hβ l)
  have hpt (w : Z l) : |JMinus (β l) α l w (fun z => h (rank l z)) - K_minus α h (rank l w)| ≤
      |JMinus (β l) α l w (fun z => h (rank l z)) - finOp l (fMinus l α h) (perm l w)| +
      (2 : ℝ) ^ (α + 1) * (2 * C + 2 * L) / (V l : ℝ) := by
    have htr := abs_sub_le (JMinus (β l) α l w (fun z => h (rank l z)))
      (finOp l (fMinus l α h) (perm l w)) (K_minus α h (rank l w))
    have hcl := finOp_minus_close l hα hC hL hh hhL (perm l w)
    rw [rank_eq_ranks l w] at htr ⊢
    linarith
  have hmk (l : ℕ) : Measurable (fun w : Z l => K_minus α h (rank l w)) := by
    have : (fun w : Z l => K_minus α h (rank l w)) = fun w => K_minus α h (ranks l (perm l w)) :=
      funext fun w => by rw [rank_eq_ranks]
    rw [this]; exact permAnyMeas (fun π => K_minus α h (ranks l π))
  have hi_Km : Integrable (fun w => K_minus α h (rank l w)) (eqLaw l (β l)) := by
    refine intBdd _ (hmk l) (C := M + (2 : ℝ) ^ (α + 1) * (2 * C + 2 * L) / (V l : ℝ)) fun w => ?_
    have hcl := finOp_minus_close l hα hC hL hh hhL (perm l w)
    have hfb := finOp_bound l hM (hf_bdd l) (perm l w)
    rw [show rank l w = ranks l (perm l w) from rank_eq_ranks l w]
    have := abs_sub_abs_le_abs_sub (K_minus α h (ranks l (perm l w))) (finOp l (fMinus l α h) (perm l w))
    rw [abs_sub_comm] at hcl
    linarith
  have hiL : Integrable (fun w => |JMinus (β l) α l w (fun z => h (rank l z)) -
      K_minus α h (rank l w)|) (eqLaw l (β l)) := ((hi_JM l).sub hi_Km).abs
  have hiR : Integrable (fun w => |JMinus (β l) α l w (fun z => h (rank l z)) -
      finOp l (fMinus l α h) (perm l w)|) (eqLaw l (β l)) := ((hi_JM l).sub (hi_fin l)).abs
  have hiR' : Integrable (fun w => |JMinus (β l) α l w (fun z => h (rank l z)) -
      finOp l (fMinus l α h) (perm l w)| + (2 : ℝ) ^ (α + 1) * (2 * C + 2 * L) / (V l : ℝ)) (eqLaw l (β l)) :=
    hiR.add (integrable_const _)
  have hmono := integral_mono hiL hiR' hpt
  rwa [integral_add hiR (integrable_const _), integral_const, smul_eq_mul, Measure.real,
    measure_univ, ENNReal.toReal_one, one_mul] at hmono

lemma jump_L1_tendsto_zero {β : ℕ → ℝ} (hβ : ∀ l, 0 < β l) (hAr : Ar β) (hTV : TVDecoupling β)
    {α C L : ℝ} (hα : 0 < α) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (h : Y → ℝ) (hh : ∀ z, RefreshPath.State z → |h z| ≤ C)
    (hhL : ∀ z w, RefreshPath.State z → RefreshPath.State w → |h z - h w| ≤ L * TothMixing.d1 z w) :
    Tendsto (fun l => ∫ w, |jump β α l w (fun z => h (rank l z)) -
        K_eff α h (rank l w)| ∂eqLaw l (β l)) atTop (nhds 0) := by
  have hJP := JPlus_L1_tendsto_zero hβ hAr hTV hα hC hL h hh hhL
  have hJM := JMinus_L1_tendsto_zero hβ hAr hTV hα hC hL h hh hhL
  refine squeeze_zero (fun l => integral_nonneg fun _ => abs_nonneg _) (fun l => ?_)
    (by simpa using hJP.add hJM)
  have hnext_m : Measurable (fun z : Z l => h (rank l z)) := by
    have : (fun z : Z l => h (rank l z)) = fun z => h (ranks l (perm l z)) :=
      funext fun z => by rw [rank_eq_ranks]
    rw [this]; exact permAnyMeas (fun π => h (ranks l π))
  have hnext_b : ∃ C', ∀ z : Z l, |h (rank l z)| ≤ C' := ⟨C, fun z => hh _ (rank_state l z)⟩
  have hsplit (w : Z l) : jump β α l w (fun z => h (rank l z)) - K_eff α h (rank l w) =
      (JPlus (β l) α l w (fun z => h (rank l z)) - K_plus α h (rank l w)) +
      (JMinus (β l) α l w (fun z => h (rank l z)) - K_minus α h (rank l w)) := by
    rw [jump_eq_JPlus_add_JMinus β α l (hβ l) w _ hnext_m hnext_b]
    unfold K_eff K_plus K_minus
    ring
  simp_rw [hsplit]
  have : IsProbabilityMeasure _ := mark_prob l (hβ l)
  have : IsProbabilityMeasure _ := eqLaw_prob l (hβ l)
  let M : ℝ := (2 : ℝ) ^ (α + 1) * C
  have hM : 0 ≤ M := by positivity
  have hKbd (x : Y) (hx : RefreshPath.State x) : |K_plus α h x| ≤ (2 : ℝ) ^ (α + 1) * (2 * C) ∧
      |K_minus α h x| ≤ (2 : ℝ) ^ (α + 1) * (2 * C) := by
    have hsq0 : 0 ≤ ∑' i : ℕ, x i ^ 2 := tsum_nonneg fun i => sq_nonneg (x i)
    have hsq1 : ∑' i : ℕ, x i ^ 2 ≤ 1 := by
      have hr := (r_eff_bounds α hx).2; unfold r_eff at hr; have := aRate_pos α; nlinarith
    have hsp : |K_split h x| ≤ C := (K_split_summable hC hh hx).2.trans (by nlinarith)
    have hmg : |K_merge h x| ≤ C := (K_merge_summable hC hh hx).2.trans (by nlinarith)
    have hw := weight_le_pow_add_one hα
    constructor
    · unfold K_plus
      calc |(2 : ℝ) ^ α * K_split h x + (2 : ℝ) ^ (-α) * K_merge h x|
          ≤ |(2 : ℝ) ^ α * K_split h x| + |(2 : ℝ) ^ (-α) * K_merge h x| := abs_add_le _ _
        _ = (2 : ℝ) ^ α * |K_split h x| + (2 : ℝ) ^ (-α) * |K_merge h x| := by
            rw [abs_mul, abs_mul, abs_of_pos (a := (2 : ℝ) ^ α) (by positivity),
              abs_of_pos (a := (2 : ℝ) ^ (-α)) (by positivity)]
        _ ≤ (2 : ℝ) ^ (α + 1) * C + (2 : ℝ) ^ (α + 1) * C := by
            exact add_le_add (mul_le_mul hw.1 hsp (abs_nonneg _) (by positivity))
              (mul_le_mul hw.2.1 hmg (abs_nonneg _) (by positivity))
        _ = (2 : ℝ) ^ (α + 1) * (2 * C) := by ring
    · unfold K_minus
      calc |(2 : ℝ) ^ (1 - α) * K_split h x + (2 : ℝ) ^ (α - 1) * K_merge h x|
          ≤ |(2 : ℝ) ^ (1 - α) * K_split h x| + |(2 : ℝ) ^ (α - 1) * K_merge h x| := abs_add_le _ _
        _ = (2 : ℝ) ^ (1 - α) * |K_split h x| + (2 : ℝ) ^ (α - 1) * |K_merge h x| := by
            rw [abs_mul, abs_mul, abs_of_pos (a := (2 : ℝ) ^ (1 - α)) (by positivity),
              abs_of_pos (a := (2 : ℝ) ^ (α - 1)) (by positivity)]
        _ ≤ (2 : ℝ) ^ (α + 1) * C + (2 : ℝ) ^ (α + 1) * C := by
            exact add_le_add (mul_le_mul hw.2.2.1 hsp (abs_nonneg _) (by positivity))
              (mul_le_mul hw.2.2.2 hmg (abs_nonneg _) (by positivity))
        _ = (2 : ℝ) ^ (α + 1) * (2 * C) := by ring
  have hi1 : Integrable (fun w => |JPlus (β l) α l w (fun z => h (rank l z)) -
      K_plus α h (rank l w)|) (eqLaw l (β l)) := by
    have hm1 : Measurable (fun w : Z l => JPlus (β l) α l w (fun z => h (rank l z))) := by
      simp_rw [JPlus_rank_eq]
      exact (permPairMeas (l := l) measurable_snd consMeas (fPlus l α h)).stronglyMeasurable.integral_prod_left'.measurable
    have hm2 : Measurable (fun w : Z l => K_plus α h (rank l w)) := by
      have : (fun w : Z l => K_plus α h (rank l w)) = fun w => K_plus α h (ranks l (perm l w)) :=
        funext fun w => by rw [rank_eq_ranks]
      rw [this]; exact permAnyMeas (fun π => K_plus α h (ranks l π))
    refine (intBdd _ (hm1.sub hm2) (C := M + (2 : ℝ) ^ (α + 1) * (2 * C)) fun w => ?_).abs
    dsimp only [Pi.sub_apply]
    have hjb : |JPlus (β l) α l w (fun z => h (rank l z))| ≤ M := by
      rw [JPlus_rank_eq, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hmw : Measurable (fun x : E l × ℝ => fPlus l α h (perm l w) (perm l (x :: w))) :=
        permPairMeas (l := l) measurable_const
          (consMeas.comp ((measurable_id : Measurable (fun x : E l × ℝ => x)).prodMk measurable_const))
          (fPlus l α h)
      have hfb : ∀ x : E l × ℝ, |fPlus l α h (perm l w) (perm l (x :: w))| ≤ M := fun x => by
        unfold fPlus; rw [abs_mul]
        have hw : |if cycCount (perm l w) < cycCount (perm l (x :: w)) then (2 : ℝ) ^ α else (2 : ℝ) ^ (-α)| ≤ (2 : ℝ) ^ (α + 1) := by
          split_ifs <;> [rw [abs_of_pos (by positivity)]; rw [abs_of_pos (by positivity)]]
          · exact (weight_le_pow_add_one hα).1
          · exact (weight_le_pow_add_one hα).2.1
        exact mul_le_mul hw (hh _ (ranks_state l _)) (abs_nonneg _) (by positivity)
      have hmono := integral_mono (intBdd (mark l (β l)) hmw hfb).norm (integrable_const M)
        (fun x => (Real.norm_eq_abs _).le.trans (hfb x))
      rwa [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul] at hmono
    exact (abs_sub _ _).trans (add_le_add hjb (hKbd _ (rank_state l w)).1)
  have hi2 : Integrable (fun w => |JMinus (β l) α l w (fun z => h (rank l z)) -
      K_minus α h (rank l w)|) (eqLaw l (β l)) := by
    have hm1 : Measurable (fun w : Z l => JMinus (β l) α l w (fun z => h (rank l z))) := by
      simp_rw [JMinus_rank_eq]
      rw [listMeas]; intro n
      have he (v : Fin n → E l × ℝ) :
          (∑ i : Fin (List.ofFn v).length, fMinus l α h (perm l (List.ofFn v))
            (perm l ((List.ofFn v).eraseIdx i.val))) / rateIoc l 0 (β l) =
          (∑ i : Fin n, fMinus l α h (perm l (List.ofFn v))
            (perm l ((List.ofFn v).eraseIdx i.val))) / rateIoc l 0 (β l) := by
        congr 1; exact Fintype.sum_equiv (finCongr List.length_ofFn) _ _ (fun _ => rfl)
      simp_rw [he]
      exact (Finset.measurable_fun_sum _ fun i _ =>
        permPairMeas (l := l) ofFnMeas ((eraseMeas i.val).comp ofFnMeas) (fMinus l α h)).div_const _
    have hm2 : Measurable (fun w : Z l => K_minus α h (rank l w)) := by
      have : (fun w : Z l => K_minus α h (rank l w)) = fun w => K_minus α h (ranks l (perm l w)) :=
        funext fun w => by rw [rank_eq_ranks]
      rw [this]; exact permAnyMeas (fun π => K_minus α h (ranks l π))
    have hi_jm : Integrable (fun w => JMinus (β l) α l w (fun z => h (rank l z))) (eqLaw l (β l)) := by
      rw [integrable_eqLaw_iff l (hβ l)]
      refine ((lawLength_int (mark l (β l)) (rateIoc_pos l (hβ l))).mul_const M).mono'
        hm1.aestronglyMeasurable (ae_of_all _ fun w => ?_)
      rw [Real.norm_eq_abs, JMinus_rank_eq, abs_div, abs_of_pos (rateIoc_pos l (hβ l)),
        div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
        (rateIoc_pos l (hβ l)).le
      refine (Finset.sum_le_sum fun i _ => ?_).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
      unfold fMinus; rw [abs_mul]
      have hw : |if cycCount (perm l w) < cycCount (perm l (w.eraseIdx i.val)) then (2 : ℝ) ^ (1 - α) else (2 : ℝ) ^ (α - 1)| ≤ (2 : ℝ) ^ (α + 1) := by
        split_ifs <;> [rw [abs_of_pos (by positivity)]; rw [abs_of_pos (by positivity)]]
        · exact (weight_le_pow_add_one hα).2.2.1
        · exact (weight_le_pow_add_one hα).2.2.2
      exact mul_le_mul hw (hh _ (ranks_state l _)) (abs_nonneg _) (by positivity)
    have hi_km : Integrable (fun w => K_minus α h (rank l w)) (eqLaw l (β l)) :=
      intBdd _ hm2 (fun w => (hKbd _ (rank_state l w)).2)
    exact (hi_jm.sub hi_km).abs
  rw [← integral_add hi1 hi2]
  exact integral_mono ((hi1.add hi2).mono' (hi1.aestronglyMeasurable.add hi2.aestronglyMeasurable |> fun _ =>
    by
      have hm_all : AEStronglyMeasurable (fun w => |(JPlus (β l) α l w (fun z => h (rank l z)) -
          K_plus α h (rank l w)) + (JMinus (β l) α l w (fun z => h (rank l z)) -
          K_minus α h (rank l w))|) (eqLaw l (β l)) := by
        have hjp_m : Measurable (fun w : Z l => JPlus (β l) α l w (fun z => h (rank l z))) := by
          simp_rw [JPlus_rank_eq]
          exact (permPairMeas (l := l) measurable_snd consMeas (fPlus l α h)).stronglyMeasurable.integral_prod_left'.measurable
        have hjm_m : Measurable (fun w : Z l => JMinus (β l) α l w (fun z => h (rank l z))) := by
          simp_rw [JMinus_rank_eq]
          rw [listMeas]; intro n
          have he (v : Fin n → E l × ℝ) :
              (∑ i : Fin (List.ofFn v).length, fMinus l α h (perm l (List.ofFn v))
                (perm l ((List.ofFn v).eraseIdx i.val))) / rateIoc l 0 (β l) =
              (∑ i : Fin n, fMinus l α h (perm l (List.ofFn v))
                (perm l ((List.ofFn v).eraseIdx i.val))) / rateIoc l 0 (β l) := by
            congr 1; exact Fintype.sum_equiv (finCongr List.length_ofFn) _ _ (fun _ => rfl)
          simp_rw [he]
          exact (Finset.measurable_fun_sum _ fun i _ =>
            permPairMeas (l := l) ofFnMeas ((eraseMeas i.val).comp ofFnMeas) (fMinus l α h)).div_const _
        have hkp_m : Measurable (fun w : Z l => K_plus α h (rank l w)) := by
          have : (fun w : Z l => K_plus α h (rank l w)) = fun w => K_plus α h (ranks l (perm l w)) :=
            funext fun w => by rw [rank_eq_ranks]
          rw [this]; exact permAnyMeas (fun π => K_plus α h (ranks l π))
        have hkm_m : Measurable (fun w : Z l => K_minus α h (rank l w)) := by
          have : (fun w : Z l => K_minus α h (rank l w)) = fun w => K_minus α h (ranks l (perm l w)) :=
            funext fun w => by rw [rank_eq_ranks]
          rw [this]; exact permAnyMeas (fun π => K_minus α h (ranks l π))
        exact (((hjp_m.sub hkp_m).add (hjm_m.sub hkm_m)).abs).aestronglyMeasurable
      exact hm_all) (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, abs_abs]
        dsimp only [Pi.add_apply]
        exact abs_add_le _ _)) (hi1.add hi2) (fun w => abs_add_le _ _)

lemma rate_L1_tendsto_zero {β : ℕ → ℝ} (hβ : ∀ l, 0 < β l) (hAr : Ar β) (hTV : TVDecoupling β)
    {α : ℝ} (hα : 0 < α) :
    Tendsto (fun l => ∫ w, |rate β α l w - r_eff α (rank l w)| ∂eqLaw l (β l)) atTop (nhds 0) := by
  have h := jump_L1_tendsto_zero hβ hAr hTV hα zero_le_one le_rfl (fun _ => (1 : ℝ))
    (fun _ _ => by simp) (fun _ _ _ _ => by simp)
  refine h.congr fun l => integral_congr_ae (ae_of_all _ fun w => ?_)
  rw [K_eff_one α (rank_state l w)]; rfl

lemma rate_nonneg {β : ℕ → ℝ} {α : ℝ} {l : ℕ} (hB : 0 < β l) (v : Z l) :
    0 ≤ rate β α l v := by
  unfold rate
  rw [jump_eq_JPlus_add_JMinus β α l hB v (fun _ => 1) measurable_const ⟨1, fun _ => by simp⟩]
  have h1 : 0 ≤ JPlus (β l) α l v (fun _ => 1) := by
    unfold JPlus
    exact integral_nonneg fun x => by rw [mul_one]; exact (wPlus_pos l α v _).le
  have h2 : 0 ≤ JMinus (β l) α l v (fun _ => 1) := by
    unfold JMinus
    exact div_nonneg (Finset.sum_nonneg fun i _ => by rw [mul_one]; exact (wMinus_pos l α v _).le)
      (rateIoc_pos l hB).le
  linarith

lemma jump_abs_le {β : ℕ → ℝ} {α C : ℝ} {l : ℕ} (hB : 0 < β l) (hα : 0 < α) (_hC : 0 ≤ C)
    (v : Z l) (next : Z l → ℝ) (hm : Measurable next) (hb : ∀ z, |next z| ≤ C) :
    |jump β α l v next| ≤ (2 : ℝ) ^ (α + 1) * C * (1 + cntRatio β l v) := by
  have : IsProbabilityMeasure _ := mark_prob l hB
  rw [jump_eq_JPlus_add_JMinus β α l hB v next hm ⟨C, hb⟩]
  have h1 : |JPlus (β l) α l v next| ≤ (2 : ℝ) ^ (α + 1) * C := by
    unfold JPlus
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hmw : Measurable (fun x : E l × ℝ => wPlus l α v (x :: v) * next (x :: v)) :=
      (wPlus_meas α measurable_const (consMeas.comp ((measurable_id : Measurable (fun x : E l × ℝ => x)).prodMk measurable_const))).mul
        (hm.comp (consMeas.comp ((measurable_id : Measurable (fun x : E l × ℝ => x)).prodMk measurable_const)))
    have hfb (x : E l × ℝ) : |wPlus l α v (x :: v) * next (x :: v)| ≤ (2 : ℝ) ^ (α + 1) * C := by
      rw [abs_mul, abs_of_pos (wPlus_pos l α v _)]
      exact mul_le_mul (wPlus_le l hα v _) (hb _) (abs_nonneg _) (by positivity)
    have hmono := integral_mono (intBdd (mark l (β l)) hmw hfb).norm (integrable_const _)
      (fun x => (Real.norm_eq_abs _).le.trans (hfb x))
    rwa [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul] at hmono
  have h2 : |JMinus (β l) α l v next| ≤ (2 : ℝ) ^ (α + 1) * C * cntRatio β l v := by
    unfold JMinus cntRatio
    rw [rateIoc_zero_eq_Dval, abs_div,
      abs_of_pos (a := Dval β l) (by rw [← rateIoc_zero_eq_Dval]; exact rateIoc_pos l hB)]
    calc |∑ i : Fin v.length, wMinus l α v (v.eraseIdx i.val) * next (v.eraseIdx i.val)| / Dval β l
        ≤ ((v.length : ℝ) * ((2 : ℝ) ^ (α + 1) * C)) / Dval β l := by
          refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
            (by rw [← rateIoc_zero_eq_Dval]; exact (rateIoc_pos l hB).le)
          refine (Finset.sum_le_sum fun i _ => ?_).trans_eq
            (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
          rw [abs_mul, abs_of_pos (wMinus_pos l α v _)]
          exact mul_le_mul (wMinus_le l hα v _) (hb _) (abs_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ (α + 1) * C * ((v.length : ℝ) / Dval β l) := by ring
  calc |JPlus (β l) α l v next + JMinus (β l) α l v next|
      ≤ |JPlus (β l) α l v next| + |JMinus (β l) α l v next| := abs_add_le _ _
    _ ≤ (2 : ℝ) ^ (α + 1) * C + (2 : ℝ) ^ (α + 1) * C * cntRatio β l v := add_le_add h1 h2
    _ = (2 : ℝ) ^ (α + 1) * C * (1 + cntRatio β l v) := by ring

lemma rate_le_pow_cntRatio {β : ℕ → ℝ} {α : ℝ} {l : ℕ} (hB : 0 < β l) (hα : 0 < α) (v : Z l) :
    rate β α l v ≤ (2 : ℝ) ^ (α + 1) * (1 + cntRatio β l v) := by
  have h := jump_abs_le hB hα zero_le_one v (fun _ => 1) measurable_const (fun _ => by simp)
  rw [mul_one] at h
  exact (le_abs_self _).trans h

lemma rate_meas (β : ℕ → ℝ) (α : ℝ) (l : ℕ) (hB : 0 < β l) :
    Measurable (rate β α l) := by
  have : IsProbabilityMeasure (mark l (β l)) := mark_prob l hB
  have hrew : rate β α l = fun v => JPlus (β l) α l v (fun _ => 1) + JMinus (β l) α l v (fun _ => 1) :=
    funext fun v => jump_eq_JPlus_add_JMinus β α l hB v (fun _ => 1) measurable_const ⟨1, fun _ => by simp⟩
  rw [hrew]
  have h1 : Measurable (fun v : Z l => JPlus (β l) α l v (fun _ => 1)) := by
    simp_rw [JPlus_rank_eq (h := fun _ => (1 : ℝ))]
    exact (permPairMeas (l := l) measurable_snd consMeas (fPlus l α (fun _ => 1))).stronglyMeasurable.integral_prod_left'.measurable
  have h2 : Measurable (fun v : Z l => JMinus (β l) α l v (fun _ => 1)) := by
    simp_rw [JMinus_rank_eq (h := fun _ => (1 : ℝ))]
    rw [listMeas]; intro n
    have he (v : Fin n → E l × ℝ) :
        (∑ i : Fin (List.ofFn v).length, fMinus l α (fun _ => 1) (perm l (List.ofFn v))
          (perm l ((List.ofFn v).eraseIdx i.val))) / rateIoc l 0 (β l) =
        (∑ i : Fin n, fMinus l α (fun _ => 1) (perm l (List.ofFn v))
          (perm l ((List.ofFn v).eraseIdx i.val))) / rateIoc l 0 (β l) := by
      congr 1; exact Fintype.sum_equiv (finCongr List.length_ofFn) _ _ (fun _ => rfl)
    simp_rw [he]
    exact (Finset.measurable_fun_sum _ fun i _ =>
      permPairMeas (l := l) ofFnMeas ((eraseMeas i.val).comp ofFnMeas) (fMinus l α (fun _ => 1))).div_const _
  exact h1.add h2

end FerroBridge
