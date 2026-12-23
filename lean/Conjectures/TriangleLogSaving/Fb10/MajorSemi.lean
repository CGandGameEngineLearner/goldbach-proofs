import Mathlib
import Conjectures.TriangleLogSaving.Fb10.MajorSemiExp

namespace Fb10
noncomputable section

open scoped BigOperators Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius
open Finset MeasureTheory
open LixiangAnalyticNumberTheory.AdditiveNumberTheory

/-- Full-circle smooth convolution integral `(1 / log Y) * ∫_{-1/2}^{1/2} Vsum a b β * expFn c d g β * e(-β n) dβ`. -/
def smoothConv (Y a b c d : ℕ) (g : ℕ → ℝ) (n : ℕ) : ℝ :=
  (1 / Real.log (Y : ℝ)) * ∑ q ∈ Ioc a b, if n - q ∈ Ioc c d then g (n - q) else 0

lemma smoothConv_eq_integral {Y a b c d n : ℕ} (hc : 1 ≤ c) (g : ℕ → ℝ) :
    (smoothConv Y a b c d g n : ℂ) =
      (1 / (Real.log (Y : ℝ) : ℂ)) *
        ∫ β in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), (Vsum a b β * expFn c d g β) * e (-β * (n : ℝ)) := by
  have hexpand : ∀ β : ℝ,
      (Vsum a b β * expFn c d g β) * e (-β * (n : ℝ)) =
        ∑ q ∈ Ioc a b, ∑ x ∈ Ioc c d,
          (g x : ℂ) * (e (β * ((q + x : ℕ) : ℝ)) * e (-β * (n : ℝ))) := by
    intro β
    unfold Vsum expFn
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    have he : e (β * (q : ℝ)) * e (β * (x : ℝ)) = e (β * ((q + x : ℕ) : ℝ)) := by
      rw [← e_add]; congr 1; push_cast; ring
    calc e (β * (q : ℝ)) * ((g x : ℂ) * e (β * (x : ℝ))) * e (-β * (n : ℝ))
        = (g x : ℂ) * ((e (β * (q : ℝ)) * e (β * (x : ℝ))) * e (-β * (n : ℝ))) := by ring
      _ = _ := by rw [he]
  have hcont_term : ∀ q x : ℕ, Continuous fun β : ℝ =>
      (g x : ℂ) * (e (β * ((q + x : ℕ) : ℝ)) * e (-β * (n : ℝ))) := fun q x =>
    continuous_const.mul
      ((continuous_e.comp (continuous_id.mul continuous_const)).mul
        (continuous_e.comp (continuous_neg.mul continuous_const)))
  have hshift :
      ∫ β in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), (Vsum a b β * expFn c d g β) * e (-β * (n : ℝ)) =
      ∫ β in (-(1 / 2 : ℝ))..(-(1 / 2 : ℝ) + 1), (Vsum a b β * expFn c d g β) * e (-β * (n : ℝ)) := by
    norm_num
  have hint_sum :
      ∫ β in (-(1 / 2 : ℝ))..(-(1 / 2 : ℝ) + 1), (Vsum a b β * expFn c d g β) * e (-β * (n : ℝ)) =
      ∑ q ∈ Ioc a b, if n - q ∈ Ioc c d then (g (n - q) : ℂ) else 0 := by
    simp_rw [hexpand]
    rw [intervalIntegral.integral_finsetSum (fun q _ =>
      (continuous_finsetSum _ fun x _ => hcont_term q x).intervalIntegrable _ _)]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [intervalIntegral.integral_finsetSum (fun x _ => (hcont_term q x).intervalIntegrable _ _)]
    have hinner : ∑ x ∈ Ioc c d,
        ∫ β in (-(1 / 2 : ℝ))..(-(1 / 2 : ℝ) + 1),
          (g x : ℂ) * (e (β * ((q + x : ℕ) : ℝ)) * e (-β * (n : ℝ))) =
        ∑ x ∈ Ioc c d, (g x : ℂ) * (if q + x = n then (1 : ℂ) else 0) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [intervalIntegral.integral_const_mul, intervalIntegral_e_mul_nat_sub_shift]
    rw [hinner]
    by_cases hmem : n - q ∈ Ioc c d
    · have hqlt : q < n := by have := (mem_Ioc.mp hmem).1; omega
      have heq : ∑ x ∈ Ioc c d, (g x : ℂ) * (if q + x = n then (1 : ℂ) else 0) =
          ∑ x ∈ Ioc c d, if x = n - q then (g x : ℂ) else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        have hiff : q + x = n ↔ x = n - q := by omega
        by_cases h : x = n - q
        · simp [h, show q + (n - q) = n by omega]
        · simp [mt hiff.mp h, h]
      rw [heq, Finset.sum_ite_eq' _ _ (fun x => (g x : ℂ)), ite_eq_left hmem]
    · rw [ite_eq_right hmem]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hne : q + x ≠ n := by
        intro heq; apply hmem
        have : n - q = x := by omega
        rwa [this]
      simp [hne]
  rw [hshift, hint_sum]
  unfold smoothConv; push_cast; congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hmem : n - q ∈ Ioc c d <;> simp [hmem]

/-- Cauchy-Schwarz β-tail bound for extending `[-1/(q₀ Q), 1/(q₀ Q)]` to `[-1/2, 1/2]`. -/
lemma norm_beta_tail_le {Y a b c d n : ℕ} (hY : 16 ≤ Y) (hab : a ≤ b) (hdY : d ≤ Y)
    (g : ℕ → ℝ) (hg : ∀ x ∈ Ioc c d, |g x| ≤ 4 / Real.log (Y : ℝ))
    {δ : ℝ} (hδ0 : 0 < δ) (hδhalf : δ ≤ 1 / 2) :
    ‖(∫ β in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), (Vsum a b β * expFn c d g β) * e (-β * (n : ℝ))) -
      (∫ β in (-δ)..δ, (Vsum a b β * expFn c d g β) * e (-β * (n : ℝ)))‖ ≤
      4 * Real.sqrt (Y : ℝ) / (Real.sqrt δ * Real.log (Y : ℝ)) := by
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  let H : ℝ → ℂ := fun β => (Vsum a b β * expFn c d g β) * e (-β * (n : ℝ))
  have hH_cont : Continuous H :=
    ((continuous_Vsum a b).mul (continuous_expFn c d g)).mul
      (continuous_e.comp (continuous_neg.mul continuous_const))
  have hsplit : (∫ β in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), H β) - (∫ β in (-δ)..δ, H β) =
      (∫ β in (-(1 / 2 : ℝ))..(-δ), H β) + (∫ β in δ..(1 / 2 : ℝ), H β) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hH_cont.intervalIntegrable (-(1 / 2 : ℝ)) (-δ) : IntervalIntegrable H volume _ _)
      (hH_cont.intervalIntegrable (-δ) δ : IntervalIntegrable H volume _ _)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hH_cont.intervalIntegrable (-(1 / 2 : ℝ)) δ : IntervalIntegrable H volume _ _)
      (hH_cont.intervalIntegrable δ (1 / 2 : ℝ) : IntervalIntegrable H volume _ _)
    rw [← h2, ← h1]; ring
  rw [hsplit]
  set T : Set ℝ := Set.Ioc (-(1 / 2 : ℝ)) (-δ) ∪ Set.Ioc δ (1 / 2 : ℝ)
  have hT_meas : MeasurableSet T := measurableSet_Ioc.union measurableSet_Ioc
  have hT_sub : T ⊆ Set.Ioc (-(1 / 2 : ℝ)) (1 / 2 : ℝ) := by
    intro β hβ
    rcases hβ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hT_disj : Disjoint (Set.Ioc (-(1 / 2 : ℝ)) (-δ)) (Set.Ioc δ (1 / 2 : ℝ)) := by
    rw [Set.disjoint_left]; intro β h1 h2; linarith [h1.2, h2.1]
  have hnorm_sum : ‖(∫ β in (-(1 / 2 : ℝ))..(-δ), H β) + (∫ β in δ..(1 / 2 : ℝ), H β)‖ ≤
      ∫ β in T, ‖Vsum a b β‖ * ‖expFn c d g β‖ := by
    have h1 : ‖∫ β in (-(1 / 2 : ℝ))..(-δ), H β‖ ≤ ∫ β in Set.Ioc (-(1 / 2 : ℝ)) (-δ), ‖H β‖ := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      exact MeasureTheory.norm_integral_le_integral_norm _
    have h2 : ‖∫ β in δ..(1 / 2 : ℝ), H β‖ ≤ ∫ β in Set.Ioc δ (1 / 2 : ℝ), ‖H β‖ := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      exact MeasureTheory.norm_integral_le_integral_norm _
    have hIntH : IntegrableOn (fun β => ‖H β‖) (Set.Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ)) volume :=
      hH_cont.norm.continuousOn.integrableOn_Icc
    have hunion : (∫ β in Set.Ioc (-(1 / 2 : ℝ)) (-δ), ‖H β‖) +
        (∫ β in Set.Ioc δ (1 / 2 : ℝ), ‖H β‖) = ∫ β in T, ‖H β‖ := by
      rw [MeasureTheory.setIntegral_union hT_disj measurableSet_Ioc
        (hIntH.mono_set (fun _ h => ⟨h.1.le, by linarith [h.2]⟩))
        (hIntH.mono_set (fun _ h => ⟨by linarith [h.1], h.2⟩))]
    have hHnorm : ∀ β : ℝ, ‖H β‖ = ‖Vsum a b β‖ * ‖expFn c d g β‖ := fun β => by
      dsimp [H]; rw [norm_mul, norm_mul, norm_e, mul_one]
    simp_rw [← hHnorm]
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq hunion)
  have hderiv_inv4 : ∀ β : ℝ, β ≠ 0 →
      HasDerivAt (fun x : ℝ => -(1 / (4 * x))) (1 / (4 * β ^ 2)) β := by
    intro β hβ0
    have h4b : 4 * β ≠ 0 := mul_ne_zero (by norm_num) hβ0
    have h1 := ((hasDerivAt_id β).const_mul (4 : ℝ)).inv h4b
    have h2 := h1.neg
    have hfun : (fun x : ℝ => -(1 / (4 * x))) = -(fun y : ℝ => (4 * id y)⁻¹) := by
      ext x; simp [one_div]
    rw [hfun]
    refine h2.congr_deriv ?_
    dsimp only [id_eq]
    field_simp [hβ0]
  have hIntV_T : ∫ β in T, ‖Vsum a b β‖ ^ 2 ≤ 1 / (2 * δ) := by
    have hV_int : IntegrableOn (fun β => ‖Vsum a b β‖ ^ 2) (Set.Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ)) volume :=
      ((continuous_Vsum a b).norm.pow 2).continuousOn.integrableOn_Icc
    rw [MeasureTheory.setIntegral_union hT_disj measurableSet_Ioc
      (hV_int.mono_set (fun _ h => ⟨h.1.le, by linarith [h.2]⟩))
      (hV_int.mono_set (fun _ h => ⟨by linarith [h.1], h.2⟩))]
    have hpos_int : ∫ β in Set.Ioc δ (1 / 2 : ℝ), ‖Vsum a b β‖ ^ 2 ≤ 1 / (4 * δ) := by
      have hcont : ContinuousOn (fun β : ℝ => 1 / (4 * β ^ 2)) (Set.Icc δ (1 / 2 : ℝ)) := by
        intro β hβ
        have hβ0 : β ≠ 0 := by linarith [hβ.1]
        have h4b2 : 4 * β ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hβ0)
        exact (continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2)) h4b2).continuousWithinAt
      have hdom : IntegrableOn (fun β : ℝ => 1 / (4 * β ^ 2)) (Set.Ioc δ (1 / 2 : ℝ)) volume :=
        hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      have hmono : ∫ β in Set.Ioc δ (1 / 2 : ℝ), ‖Vsum a b β‖ ^ 2 ≤
          ∫ β in Set.Ioc δ (1 / 2 : ℝ), 1 / (4 * β ^ 2) := by
        refine MeasureTheory.setIntegral_mono_on
          (hV_int.mono_set (fun _ h => ⟨by linarith [h.1], h.2⟩)) hdom measurableSet_Ioc fun β hβ => ?_
        have hβ0 : β ≠ 0 := by linarith [hβ.1]
        have hβ_abs : |β| ≤ 1 / 2 := by rw [abs_of_pos (by linarith [hβ.1])]; exact hβ.2
        have h1 := norm_Vsum_le_inv hab hβ0 hβ_abs
        have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
        rw [abs_of_pos (by linarith [hβ.1])] at hsq
        exact hsq.trans_eq (by ring)
      have heval : ∫ β in Set.Ioc δ (1 / 2 : ℝ), (1 / (4 * β ^ 2)) = 1 / (4 * δ) - 1 / 2 := by
        rw [← intervalIntegral.integral_of_le hδhalf]
        have hderiv : ∀ β ∈ Set.uIcc δ (1 / 2 : ℝ),
            HasDerivAt (fun x : ℝ => -(1 / (4 * x))) (1 / (4 * β ^ 2)) β := by
          intro β hβ; rw [Set.uIcc_of_le hδhalf] at hβ
          exact hderiv_inv4 β (by linarith [hβ.1])
        have hcontU : ContinuousOn (fun β : ℝ => 1 / (4 * β ^ 2)) (Set.uIcc δ (1 / 2 : ℝ)) := by
          rwa [Set.uIcc_of_le hδhalf]
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcontU.intervalIntegrable
        have hcalc : -(1 / (4 * (1 / 2 : ℝ))) - -(1 / (4 * δ)) = 1 / (4 * δ) - 1 / 2 := by
          field_simp [hδ0.ne']; ring
        rwa [hcalc] at hftc
      linarith
    have hneg_int : ∫ β in Set.Ioc (-(1 / 2 : ℝ)) (-δ), ‖Vsum a b β‖ ^ 2 ≤ 1 / (4 * δ) := by
      have hcont : ContinuousOn (fun β : ℝ => 1 / (4 * β ^ 2)) (Set.Icc (-(1 / 2 : ℝ)) (-δ)) := by
        intro β hβ
        have hβ0 : β ≠ 0 := by linarith [hβ.2]
        have h4b2 : 4 * β ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hβ0)
        exact (continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2)) h4b2).continuousWithinAt
      have hdom : IntegrableOn (fun β : ℝ => 1 / (4 * β ^ 2)) (Set.Ioc (-(1 / 2 : ℝ)) (-δ)) volume :=
        hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      have hmono : ∫ β in Set.Ioc (-(1 / 2 : ℝ)) (-δ), ‖Vsum a b β‖ ^ 2 ≤
          ∫ β in Set.Ioc (-(1 / 2 : ℝ)) (-δ), 1 / (4 * β ^ 2) := by
        refine MeasureTheory.setIntegral_mono_on
          (hV_int.mono_set (fun _ h => ⟨h.1.le, by linarith [h.2]⟩)) hdom measurableSet_Ioc fun β hβ => ?_
        have hβ0 : β ≠ 0 := by linarith [hβ.2]
        have hβ_abs : |β| ≤ 1 / 2 := by rw [abs_of_neg (by linarith [hβ.2])]; linarith [hβ.1]
        have h1 := norm_Vsum_le_inv hab hβ0 hβ_abs
        have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
        have habs_sq : |β| ^ 2 = β ^ 2 := sq_abs β
        calc ‖Vsum a b β‖ ^ 2 ≤ (1 / (2 * |β|)) ^ 2 := hsq
          _ = 1 / (4 * |β| ^ 2) := by ring
          _ = 1 / (4 * β ^ 2) := by rw [habs_sq]
      have heval : ∫ β in Set.Ioc (-(1 / 2 : ℝ)) (-δ), (1 / (4 * β ^ 2)) = 1 / (4 * δ) - 1 / 2 := by
        rw [← intervalIntegral.integral_of_le (by linarith)]
        have hderiv : ∀ β ∈ Set.uIcc (-(1 / 2 : ℝ)) (-δ),
            HasDerivAt (fun x : ℝ => -(1 / (4 * x))) (1 / (4 * β ^ 2)) β := by
          intro β hβ; rw [Set.uIcc_of_le (by linarith)] at hβ
          exact hderiv_inv4 β (by linarith [hβ.2])
        have hcontU : ContinuousOn (fun β : ℝ => 1 / (4 * β ^ 2)) (Set.uIcc (-(1 / 2 : ℝ)) (-δ)) := by
          rwa [Set.uIcc_of_le (by linarith)]
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcontU.intervalIntegrable
        have hcalc : -(1 / (4 * -δ)) - -(1 / (4 * -(1 / 2 : ℝ))) = 1 / (4 * δ) - 1 / 2 := by
          field_simp [hδ0.ne']; ring
        rwa [hcalc] at hftc
      linarith
    linarith [show 1 / (4 * δ) + 1 / (4 * δ) = 1 / (2 * δ) by ring]
  have hIntE_T : ∫ β in T, ‖expFn c d g β‖ ^ 2 ≤ 16 * (Y : ℝ) / (Real.log (Y : ℝ)) ^ 2 := by
    have hE_int : IntegrableOn (fun β => ‖expFn c d g β‖ ^ 2) (Set.Ioc (-(1 / 2 : ℝ)) (1 / 2 : ℝ)) volume :=
      ((continuous_expFn c d g).norm.pow 2).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hsub_int : ∫ β in T, ‖expFn c d g β‖ ^ 2 ≤
        ∫ β in Set.Ioc (-(1 / 2 : ℝ)) (1 / 2 : ℝ), ‖expFn c d g β‖ ^ 2 :=
      MeasureTheory.setIntegral_mono_set hE_int (ae_of_all _ fun _ => sq_nonneg _)
        (ae_of_all _ fun _ h => hT_sub h)
    have hper_eq : ∫ β in Set.Ioc (-(1 / 2 : ℝ)) (1 / 2 : ℝ), ‖expFn c d g β‖ ^ 2 =
        ∫ β in (0 : ℝ)..1, ‖expFn c d g β‖ ^ 2 := by
      have h1 : ∫ β in Set.Ioc (-(1 / 2 : ℝ)) (1 / 2 : ℝ), ‖expFn c d g β‖ ^ 2 =
          ∫ β in (-(1 / 2 : ℝ))..(-(1 / 2 : ℝ) + 1), ‖expFn c d g β‖ ^ 2 := by
        rw [← intervalIntegral.integral_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)]
        norm_num
      rw [h1]
      exact intervalIntegral_periodic_add (fun β => by simp [periodic_expFn c d g β]) (-(1 / 2 : ℝ))
    have hL2 : ∫ β in (0 : ℝ)..1, ‖expFn c d g β‖ ^ 2 ≤ 16 * (Y : ℝ) / (Real.log (Y : ℝ)) ^ 2 := by
      have heq : (fun β => ‖expFn c d g β‖ ^ 2) =
          fun β => ‖expSum (fun x => (g x : ℂ)) (Ioc c d) β‖ ^ 2 := rfl
      rw [heq, integral_norm_sq_expSum]
      calc ∑ x ∈ Ioc c d, ‖(g x : ℂ)‖ ^ 2
          ≤ ∑ _x ∈ Ioc c d, (4 / Real.log (Y : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun x hx => ?_
            rw [Complex.norm_real, Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hg x hx) 2
        _ = ((Ioc c d).card : ℝ) * (4 / Real.log (Y : ℝ)) ^ 2 := by simp [nsmul_eq_mul]
        _ ≤ (Y : ℝ) * (4 / Real.log (Y : ℝ)) ^ 2 := by
            gcongr; exact_mod_cast (show (Ioc c d).card ≤ Y by rw [Nat.card_Ioc]; omega)
        _ = 16 * (Y : ℝ) / (Real.log (Y : ℝ)) ^ 2 := by ring
    exact hsub_int.trans (hper_eq.symm ▸ hL2)
  set t : ℝ := 4 * Real.sqrt (Y : ℝ) * Real.sqrt δ / Real.log (Y : ℝ)
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have hamgm : ∀ β : ℝ, ‖Vsum a b β‖ * ‖expFn c d g β‖ ≤
      (t / 2) * ‖Vsum a b β‖ ^ 2 + (1 / (2 * t)) * ‖expFn c d g β‖ ^ 2 := by
    intro β
    have hsq : 0 ≤ (Real.sqrt t * ‖Vsum a b β‖ - (1 / Real.sqrt t) * ‖expFn c d g β‖) ^ 2 := sq_nonneg _
    have hmul : Real.sqrt t * (1 / Real.sqrt t) = 1 := by
      field_simp [(Real.sqrt_pos.mpr ht_pos).ne']
    have hsqt : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht_pos.le
    have hinvt : (1 / Real.sqrt t) ^ 2 = 1 / t := by rw [one_div_pow, hsqt]
    have hexp : (Real.sqrt t * ‖Vsum a b β‖ - (1 / Real.sqrt t) * ‖expFn c d g β‖) ^ 2 =
        t * ‖Vsum a b β‖ ^ 2 + (1 / t) * ‖expFn c d g β‖ ^ 2 - 2 * ‖Vsum a b β‖ * ‖expFn c d g β‖ := by
      calc _ = Real.sqrt t ^ 2 * ‖Vsum a b β‖ ^ 2 + (1 / Real.sqrt t) ^ 2 * ‖expFn c d g β‖ ^ 2 -
            2 * (Real.sqrt t * (1 / Real.sqrt t)) * ‖Vsum a b β‖ * ‖expFn c d g β‖ := by ring
        _ = _ := by rw [hsqt, hinvt, hmul]; ring
    have h2t : 1 / (2 * t) = (1 / t) / 2 := by ring
    rw [h2t]
    nlinarith
  have hInt1 : IntegrableOn (fun β => ‖Vsum a b β‖ * ‖expFn c d g β‖) T volume :=
    (((continuous_Vsum a b).norm.mul (continuous_expFn c d g).norm).continuousOn.integrableOn_Icc).mono_set
      (hT_sub.trans Set.Ioc_subset_Icc_self)
  have hIntV_on : IntegrableOn (fun β => ‖Vsum a b β‖ ^ 2) T volume :=
    (((continuous_Vsum a b).norm.pow 2).continuousOn.integrableOn_Icc).mono_set
      (hT_sub.trans Set.Ioc_subset_Icc_self)
  have hIntE_on : IntegrableOn (fun β => ‖expFn c d g β‖ ^ 2) T volume :=
    (((continuous_expFn c d g).norm.pow 2).continuousOn.integrableOn_Icc).mono_set
      (hT_sub.trans Set.Ioc_subset_Icc_self)
  have hIntRHS : IntegrableOn (fun β => (t / 2) * ‖Vsum a b β‖ ^ 2 +
      (1 / (2 * t)) * ‖expFn c d g β‖ ^ 2) T volume :=
    (hIntV_on.const_mul (t / 2)).add (hIntE_on.const_mul (1 / (2 * t)))
  have hmono_amgm : ∫ β in T, ‖Vsum a b β‖ * ‖expFn c d g β‖ ≤
      (t / 2) * (∫ β in T, ‖Vsum a b β‖ ^ 2) + (1 / (2 * t)) * (∫ β in T, ‖expFn c d g β‖ ^ 2) := by
    calc ∫ β in T, ‖Vsum a b β‖ * ‖expFn c d g β‖
        ≤ ∫ β in T, ((t / 2) * ‖Vsum a b β‖ ^ 2 + (1 / (2 * t)) * ‖expFn c d g β‖ ^ 2) :=
          MeasureTheory.setIntegral_mono_on hInt1 hIntRHS hT_meas fun β _ => hamgm β
      _ = (t / 2) * (∫ β in T, ‖Vsum a b β‖ ^ 2) +
            (1 / (2 * t)) * (∫ β in T, ‖expFn c d g β‖ ^ 2) := by
          rw [MeasureTheory.integral_add (hIntV_on.const_mul _) (hIntE_on.const_mul _),
            MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  have hfinal_alg :
      (t / 2) * (1 / (2 * δ)) + (1 / (2 * t)) * (16 * (Y : ℝ) / (Real.log (Y : ℝ)) ^ 2) =
        3 * Real.sqrt (Y : ℝ) / (Real.sqrt δ * Real.log (Y : ℝ)) := by
    dsimp [t]
    have hsqd : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ0.le
    have hsqY : Real.sqrt (Y : ℝ) ^ 2 = (Y : ℝ) := Real.sq_sqrt hY_pos.le
    have hsd_ne : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.mpr hδ0).ne'
    have hsY_ne : Real.sqrt (Y : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hY_pos).ne'
    field_simp [hδ0.ne', hlogY_pos.ne', hsd_ne, hsY_ne]
    nlinarith [hsqd, hsqY]
  calc ‖(∫ β in (-(1 / 2 : ℝ))..(-δ), H β) + (∫ β in δ..(1 / 2 : ℝ), H β)‖
      ≤ ∫ β in T, ‖Vsum a b β‖ * ‖expFn c d g β‖ := hnorm_sum
    _ ≤ (t / 2) * (∫ β in T, ‖Vsum a b β‖ ^ 2) +
          (1 / (2 * t)) * (∫ β in T, ‖expFn c d g β‖ ^ 2) := hmono_amgm
    _ ≤ (t / 2) * (1 / (2 * δ)) + (1 / (2 * t)) * (16 * (Y : ℝ) / (Real.log (Y : ℝ)) ^ 2) := by
        exact add_le_add (mul_le_mul_of_nonneg_left hIntV_T (by positivity))
          (mul_le_mul_of_nonneg_left hIntE_T (by positivity))
    _ = 3 * Real.sqrt (Y : ℝ) / (Real.sqrt δ * Real.log (Y : ℝ)) := hfinal_alg
    _ ≤ 4 * Real.sqrt (Y : ℝ) / (Real.sqrt δ * Real.log (Y : ℝ)) := by
        gcongr; norm_num

end
end Fb10
