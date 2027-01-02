import Mathlib
import Conjectures.EdgePublic.FerroCoolingBridgeWindow.BridgeDefs
import Conjectures.EdgePublic.FerroCoolingBridgeWindow.SpectralTrunc
import Conjectures.EdgePublic.FerroCoolingBridgeWindow.GoodRootDecoupling
import Conjectures.EdgePublic.FerroCoolingBridgeWindow.BadRootEnergy
import Conjectures.EdgePublic.FerroCoolingBridgeWindow.BadRootEwens

/-
Vanishing of bad-root mass and forced-bridge TV decoupling (Ch. 23, sections 6-7):
- Exact PSD energy upper bound: sameCycleProb <= 1/3 for all B >= 0.
- Truncated Ewens asymptotic and short-cycle fiber decomposition:
  Pr(same cycle and good) = (1/3) Pr(good) + o(1).
- Combining both yields Pr(not good) -> 0 for m = 1 and uniformly over all gap times for m = 2.
- Using unforcedLaw2_gap_symm gives full unforced TV decoupling for m = 1, 2.
- Reweighting by 2^{c(pi') - c(pi)} <= 4 with ferro_short_cycle_density yields forced TV
  decoupling for m = 1, 2.
-/

noncomputable section

namespace FerroBridge

open Finset BigOperators Filter Topology
open scoped Classical

/-! ### Elementary auxiliary bounds -/

private lemma exists_trunc_witness
    (β : ℕ → ℝ) (hβ : ∀ l, 0 < β l) (har : Ar β) :
    ∃ K : ℕ → ℕ, TruncWitness β K :=
  exists_trunc_degree β hβ har

private lemma badRoot_shortCycleMass_conj (l M : ℕ) (γ σ : Equiv.Perm (X l)) :
    shortCycleMass l M (γ * σ * γ⁻¹) = shortCycleMass l M σ := by
  unfold shortCycleMass
  congr 1
  refine Fintype.sum_equiv γ.symm _ _ fun y => ?_
  have h := len_conj γ σ (γ.symm y)
  simp only [Equiv.apply_symm_apply] at h
  rw [h]

private lemma shortCycleMass_nonneg (l M : ℕ) (σ : Equiv.Perm (X l)) :
    0 ≤ shortCycleMass l M σ := by
  unfold shortCycleMass
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)

private lemma shortCycleMass_le_one (l M : ℕ) (σ : Equiv.Perm (X l)) :
    shortCycleMass l M σ ≤ 1 := by
  unfold shortCycleMass
  have hsum : (∑ x : X l, if len σ x ≤ M then (1 : ℝ) else 0) ≤ (V l : ℝ) := by
    calc (∑ x : X l, if len σ x ≤ M then (1 : ℝ) else 0)
        ≤ ∑ _x : X l, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
      _ = (V l : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, card_X l, nsmul_eq_mul, mul_one]
  have hV : (0 : ℝ) < (V l : ℝ) := by exact_mod_cast V_pos l
  rw [one_div, inv_mul_le_iff₀ hV]
  linarith

private lemma tendsto_V_atTop : Tendsto (fun l => (V l : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono (fun l : ℕ => ?_) tendsto_natCast_atTop_atTop
  have h : l ≤ V l := by
    unfold V
    have h1 : l + 3 ≤ (l + 3) ^ 3 := Nat.le_self_pow (by norm_num) (l + 3)
    omega
  exact_mod_cast h

private lemma tendsto_inv_V_zero : Tendsto (fun l => (1 : ℝ) / (V l : ℝ)) atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop tendsto_V_atTop

private lemma goodMarg1_nonneg (K l : ℕ) {B : ℝ} (hB : 0 ≤ B) (π : Equiv.Perm (X l)) :
    0 ≤ goodMarg1 K l B π := by
  unfold goodMarg1
  exact Finset.sum_nonneg fun r _ => by
    by_cases hg : goodRoots K π r
    · simp only [hg, ite_true]; exact unforcedLaw1_nonneg l hB π r
    · simp only [hg, ite_false]; exact le_rfl

private lemma goodMarg1_le_Ferro_conj (K l : ℕ) {B : ℝ} (hB : 0 ≤ B) (π : Equiv.Perm (X l)) :
    goodMarg1 K l B π ≤ Ferro_conj l B π := by
  rw [← unforcedLaw1_pi_marg l B π]
  unfold goodMarg1
  refine Finset.sum_le_sum fun r _ => ?_
  by_cases hg : goodRoots K π r
  · simp only [hg, ite_true]; exact le_rfl
  · simp only [hg, ite_false]; exact unforcedLaw1_nonneg l hB π r

private lemma goodMarg2_gap_nonneg (K l : ℕ) {B Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔB : Δ ≤ B)
    (π : Equiv.Perm (X l)) :
    0 ≤ goodMarg2_gap K l B Δ π := by
  unfold goodMarg2_gap
  exact Finset.sum_nonneg fun r _ => by
    by_cases hg : goodRoots K π r
    · simp only [hg, ite_true]; exact unforcedLaw2_gap_nonneg l hΔ0 hΔB π r
    · simp only [hg, ite_false]; exact le_rfl

private lemma goodMarg2_gap_le_Ferro_conj (K l : ℕ) {B Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔB : Δ ≤ B)
    (π : Equiv.Perm (X l)) :
    goodMarg2_gap K l B Δ π ≤ Ferro_conj l B π := by
  rw [← unforcedLaw2_gap_pi_marg l B Δ π]
  unfold goodMarg2_gap
  refine Finset.sum_le_sum fun r _ => ?_
  by_cases hg : goodRoots K π r
  · simp only [hg, ite_true]; exact le_rfl
  · simp only [hg, ite_false]; exact unforcedLaw2_gap_nonneg l hΔ0 hΔB π r

private lemma abs_add3_le (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| :=
  (abs_add_le (a + b) c).trans (add_le_add (abs_add_le a b) le_rfl)

private lemma intervalIntegrable_sum_fun {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) MeasureTheory.volume a b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hfun : (fun t => ∑ i ∈ insert x s, f i t) = fun t => f x t + ∑ i ∈ s, f i t := by
      funext t; exact Finset.sum_insert hx
    rw [hfun]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_sum_fun {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hfun : (fun t => ∑ i ∈ insert x s, f i t) = fun t => f x t + ∑ i ∈ s, f i t := by
      funext t; exact Finset.sum_insert hx
    rw [hfun, intervalIntegral.integral_add (hf x (Finset.mem_insert_self x s))
      (intervalIntegrable_sum_fun s f a b fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert hx]

/-! ### Part 2c: (Ar10) Good same-cycle probability equals (1/3) Pr(good) + o(1) -/

private lemma ar10_good_sameCycle_step1 (K l : ℕ) (B : ℝ) :
    |(∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
        if goodRoots K π r ∧ π.SameCycle (r 0) (r 1)
        then unforcedLaw1 l B π r else 0) -
      ∑ π : Equiv.Perm (X l), goodMarg1 K l B π * qSame l π| ≤
    ∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
      |(if goodRoots K π r then unforcedLaw1 l B π r else 0) -
        goodMarg1 K l B π / (V l : ℝ) ^ 2| := by
  have hrhs : (∑ π : Equiv.Perm (X l), goodMarg1 K l B π * qSame l π) =
      ∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
        if π.SameCycle (r 0) (r 1) then goodMarg1 K l B π / (V l : ℝ) ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun π _ => ?_
    unfold qSame
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hsc : π.SameCycle (r 0) (r 1)
    · simp only [hsc, ite_true]; ring
    · simp only [hsc, ite_false]; ring
  rw [hrhs, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun π _ => ?_)
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  by_cases hsc : π.SameCycle (r 0) (r 1)
  · simp only [hsc, and_true, ite_true]
    exact le_rfl
  · simp only [hsc, and_false, ite_false, sub_self, abs_zero]
    exact abs_nonneg _

private lemma ar10_good_sameCycle
    (β : ℕ → ℝ) (hβ : ∀ l, 0 < β l) (K : ℕ → ℕ) (hK : TruncWitness β K) :
    Tendsto (fun l =>
      (∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
        if goodRoots (K l) π r ∧ π.SameCycle (r 0) (r 1)
        then unforcedLaw1 l (β l) π r else 0) -
      (1 / 3 : ℝ) * ∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
        if goodRoots (K l) π r then unforcedLaw1 l (β l) π r else 0)
      atTop (nhds 0) := by
  obtain ⟨f, hf_nn, hf_short, hf_tv⟩ := good_part_short_cycle_resampling_m1 β hβ K hK
  have hdec := good_part_decoupling_m1 β hβ K hK
  rw [Metric.tendsto_atTop]
  intro ε0 hε0
  let ε1 : ℝ := min (ε0 / 16) (1 / 16)
  let δ1 : ℝ := min (ε0 / 64) (1 / 4)
  have hε1_pos : 0 < ε1 := lt_min (by positivity) (by norm_num)
  have hδ1_pos : 0 < δ1 := lt_min (by positivity) (by norm_num)
  have hδ1_lt : δ1 < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨δe, hδe_pos, N0, hEwens⟩ := ewensPSame_close_to_one_third ε1 hε1_pos
  have h1mδ_pos : 0 < 1 - δ1 := by linarith
  have hev_V1 : ∀ᶠ l in atTop, (max N0 2 : ℝ) / (1 - δ1) ≤ (V l : ℝ) :=
    tendsto_V_atTop.eventually (Filter.eventually_ge_atTop _)
  have hev_V2 : ∀ᶠ l in atTop, (1 : ℝ) / (V l : ℝ) < ε0 / 32 :=
    tendsto_inv_V_zero.eventually (gt_mem_nhds (by positivity))
  have hev_K : ∀ᶠ l in atTop,
      (K l : ℝ) / (V l : ℝ) < min δe (1 / 2) * (1 - δ1) / 2 :=
    hK.1.eventually (gt_mem_nhds (by positivity))
  have hev_dec : ∀ᶠ l in atTop,
      (∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
        |(if goodRoots (K l) π r then unforcedLaw1 l (β l) π r else 0) -
          goodMarg1 (K l) l (β l) π / (V l : ℝ) ^ 2|) < ε0 / 8 :=
    hdec.eventually (gt_mem_nhds (by positivity))
  have hev_resamp : ∀ᶠ l in atTop,
      (∑ π : Equiv.Perm (X l), |goodMarg1 (K l) l (β l) π - f l π * Q2_prob l π|) <
        min (min (ε0 / 8) 1) (δ1 * ε0 / 16) :=
    hf_tv.eventually (gt_mem_nhds (by positivity))
  have hev_sm : ∀ᶠ l in atTop,
      av0 l (β l) (shortCycleMass l (2 * K l)) < δ1 * ε0 / 16 :=
    hK.2.1.eventually (gt_mem_nhds (by positivity))
  have hev_all := hev_V1.and (hev_V2.and (hev_K.and (hev_dec.and (hev_resamp.and hev_sm))))
  rw [Filter.eventually_atTop] at hev_all
  obtain ⟨L0, hL0⟩ := hev_all
  refine ⟨L0, fun l hl => ?_⟩
  obtain ⟨hV1, hV2, hKV, hdec_l, hres_l, hsm_l⟩ := hL0 l hl
  rw [Real.dist_eq, sub_zero]
  have hV_pos : (0 : ℝ) < (V l : ℝ) := by exact_mod_cast V_pos l
  have hstep1 := ar10_good_sameCycle_step1 (K l) l (β l)
  have hstep2 :
      |(∑ π : Equiv.Perm (X l), goodMarg1 (K l) l (β l) π * (qSame l π - 1 / 3)) -
        ∑ π : Equiv.Perm (X l), f l π * Q2_prob l π * (qSame l π - 1 / 3)| ≤
      ∑ π : Equiv.Perm (X l), |goodMarg1 (K l) l (β l) π - f l π * Q2_prob l π| := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun π _ => ?_)
    rw [← sub_mul, abs_mul]
    have hqabs : |qSame l π - 1 / 3| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [qSame_nonneg l π, qSame_le_one l π]
    exact mul_le_of_le_one_right (abs_nonneg _) hqabs
  have hM_big : ∀ n : ℕ, ((1 - δ1) * (V l : ℝ) ≤ (n : ℝ)) → n ≤ V l →
      2 ≤ n ∧ 2 * K l < n ∧ |ewensPSame (2 * K l) n - 1 / 3| ≤ ε1 := by
    intro n hn_ge _
    have hmax_le : (max N0 2 : ℝ) ≤ (n : ℝ) := by
      have h1 : (max N0 2 : ℝ) ≤ (1 - δ1) * (V l : ℝ) := by
        rwa [div_le_iff₀ h1mδ_pos, mul_comm] at hV1
      linarith
    have hN0_le : N0 ≤ n := by
      have h1 : (N0 : ℝ) ≤ (n : ℝ) := le_trans (le_max_left _ _) hmax_le
      exact_mod_cast h1
    have h2_le : 2 ≤ n := by
      have h1 : (2 : ℝ) ≤ (n : ℝ) := le_trans (le_max_right _ _) hmax_le
      exact_mod_cast h1
    have h2K_lt : ((2 * K l : ℕ) : ℝ) < min δe (1 / 2) * (n : ℝ) := by
      have h1 : (K l : ℝ) < (min δe (1 / 2) * (1 - δ1) / 2) * (V l : ℝ) :=
        (div_lt_iff₀ hV_pos).mp hKV
      have h2 : 2 * (K l : ℝ) < min δe (1 / 2) * ((1 - δ1) * (V l : ℝ)) := by linarith
      have h3 : min δe (1 / 2) * ((1 - δ1) * (V l : ℝ)) ≤ min δe (1 / 2) * (n : ℝ) :=
        mul_le_mul_of_nonneg_left hn_ge (by positivity)
      push_cast
      linarith
    have h2K_le_de : ((2 * K l : ℕ) : ℝ) ≤ δe * (n : ℝ) := by
      have h1 : min δe (1 / 2) * (n : ℝ) ≤ δe * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg n)
      linarith
    have h2K_lt_n : 2 * K l < n := by
      have h1 : ((2 * K l : ℕ) : ℝ) < (n : ℝ) := by
        have h2 : min δe (1 / 2) * (n : ℝ) ≤ (1 / 2) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg n)
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        linarith
      exact_mod_cast h1
    exact ⟨h2_le, h2K_lt_n, (hEwens n (2 * K l) hN0_le h2K_le_de).le⟩
  have hfib := short_cycle_fiber_qSame_bound l (2 * K l) (f l) (hf_nn l) (hf_short l)
    δ1 ε1 hδ1_pos hδ1_lt hε1_pos hM_big
  have hgood_sum_le : (∑ π : Equiv.Perm (X l), goodMarg1 (K l) l (β l) π) ≤ 1 := by
    calc (∑ π : Equiv.Perm (X l), goodMarg1 (K l) l (β l) π)
        ≤ ∑ π : Equiv.Perm (X l), Ferro_conj l (β l) π :=
          Finset.sum_le_sum fun π _ => goodMarg1_le_Ferro_conj (K l) l (hβ l).le π
      _ = 1 := Ferro_conj_sum_eq_one l (hβ l).le
  have hmass_f : (∑ π : Equiv.Perm (X l), f l π * Q2_prob l π) ≤ 2 := by
    have hdiff : (∑ π : Equiv.Perm (X l), f l π * Q2_prob l π) -
        (∑ π : Equiv.Perm (X l), goodMarg1 (K l) l (β l) π) ≤
        ∑ π : Equiv.Perm (X l), |goodMarg1 (K l) l (β l) π - f l π * Q2_prob l π| := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun π _ => ?_
      rw [abs_sub_comm]
      exact le_abs_self _
    have hres1 : (∑ π : Equiv.Perm (X l), |goodMarg1 (K l) l (β l) π - f l π * Q2_prob l π|) < 1 :=
      lt_of_lt_of_le hres_l (le_trans (min_le_left _ _) (min_le_right _ _))
    linarith
  have hsm_f : (∑ π : Equiv.Perm (X l), f l π * Q2_prob l π * shortCycleMass l (2 * K l) π) ≤
      (∑ π : Equiv.Perm (X l), |goodMarg1 (K l) l (β l) π - f l π * Q2_prob l π|) +
      av0 l (β l) (shortCycleMass l (2 * K l)) := by
    have h1 : (∑ π : Equiv.Perm (X l), f l π * Q2_prob l π * shortCycleMass l (2 * K l) π) -
        (∑ π : Equiv.Perm (X l), goodMarg1 (K l) l (β l) π * shortCycleMass l (2 * K l) π) ≤
        ∑ π : Equiv.Perm (X l), |goodMarg1 (K l) l (β l) π - f l π * Q2_prob l π| := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun π _ => ?_
      rw [← sub_mul]
      calc (f l π * Q2_prob l π - goodMarg1 (K l) l (β l) π) * shortCycleMass l (2 * K l) π
          ≤ |f l π * Q2_prob l π - goodMarg1 (K l) l (β l) π| * shortCycleMass l (2 * K l) π :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (shortCycleMass_nonneg l (2 * K l) π)
        _ ≤ |f l π * Q2_prob l π - goodMarg1 (K l) l (β l) π| * 1 :=
            mul_le_mul_of_nonneg_left (shortCycleMass_le_one l (2 * K l) π) (abs_nonneg _)
        _ = |goodMarg1 (K l) l (β l) π - f l π * Q2_prob l π| := by rw [mul_one, abs_sub_comm]
    have h2 : (∑ π : Equiv.Perm (X l), goodMarg1 (K l) l (β l) π * shortCycleMass l (2 * K l) π) ≤
        av0 l (β l) (shortCycleMass l (2 * K l)) := by
      rw [← Ferro_conj_avg_eq l (shortCycleMass l (2 * K l)) (badRoot_shortCycleMass_conj l (2 * K l))]
      exact Finset.sum_le_sum fun π _ => mul_le_mul_of_nonneg_right
        (goodMarg1_le_Ferro_conj (K l) l (hβ l).le π) (shortCycleMass_nonneg l (2 * K l) π)
    linarith
  have hgm_eq : (∑ π : Equiv.Perm (X l), goodMarg1 (K l) l (β l) π * (qSame l π - 1 / 3)) =
      (∑ π : Equiv.Perm (X l), goodMarg1 (K l) l (β l) π * qSame l π) -
      (1 / 3 : ℝ) * ∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
        if goodRoots (K l) π r then unforcedLaw1 l (β l) π r else 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, mul_comm _ (1 / 3 : ℝ)]
    rfl
  have htri :
      |(∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
          if goodRoots (K l) π r ∧ π.SameCycle (r 0) (r 1)
          then unforcedLaw1 l (β l) π r else 0) -
        (1 / 3 : ℝ) * ∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
          if goodRoots (K l) π r then unforcedLaw1 l (β l) π r else 0| ≤
      |(∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
          if goodRoots (K l) π r ∧ π.SameCycle (r 0) (r 1)
          then unforcedLaw1 l (β l) π r else 0) -
        ∑ π : Equiv.Perm (X l), goodMarg1 (K l) l (β l) π * qSame l π| +
      |(∑ π : Equiv.Perm (X l), goodMarg1 (K l) l (β l) π * (qSame l π - 1 / 3)) -
        ∑ π : Equiv.Perm (X l), f l π * Q2_prob l π * (qSame l π - 1 / 3)| +
      |∑ π : Equiv.Perm (X l), f l π * Q2_prob l π * (qSame l π - 1 / 3)| := by
    have hsplit :
        ((∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
            if goodRoots (K l) π r ∧ π.SameCycle (r 0) (r 1)
            then unforcedLaw1 l (β l) π r else 0) -
          (1 / 3 : ℝ) * ∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
            if goodRoots (K l) π r then unforcedLaw1 l (β l) π r else 0) =
        ((∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
            if goodRoots (K l) π r ∧ π.SameCycle (r 0) (r 1)
            then unforcedLaw1 l (β l) π r else 0) -
          ∑ π : Equiv.Perm (X l), goodMarg1 (K l) l (β l) π * qSame l π) +
        ((∑ π : Equiv.Perm (X l), goodMarg1 (K l) l (β l) π * (qSame l π - 1 / 3)) -
          ∑ π : Equiv.Perm (X l), f l π * Q2_prob l π * (qSame l π - 1 / 3)) +
        ∑ π : Equiv.Perm (X l), f l π * Q2_prob l π * (qSame l π - 1 / 3) := by
      rw [hgm_eq]; ring
    rw [hsplit]
    exact abs_add3_le _ _ _
  have hres_e8 : (∑ π : Equiv.Perm (X l), |goodMarg1 (K l) l (β l) π - f l π * Q2_prob l π|) < ε0 / 8 :=
    lt_of_lt_of_le hres_l (le_trans (min_le_left _ _) (min_le_left _ _))
  have hres_de : (∑ π : Equiv.Perm (X l), |goodMarg1 (K l) l (β l) π - f l π * Q2_prob l π|) < δ1 * ε0 / 16 :=
    lt_of_lt_of_le hres_l (min_le_right _ _)
  have htermA : (ε1 + 4 * δ1 + 2 / (V l : ℝ)) * (∑ π : Equiv.Perm (X l), f l π * Q2_prob l π) ≤
      2 * (ε1 + 4 * δ1 + 2 / (V l : ℝ)) := by
    have h1 : 0 ≤ ε1 + 4 * δ1 + 2 / (V l : ℝ) := by positivity
    have h2 := mul_le_mul_of_nonneg_left hmass_f h1
    linarith
  have htermB : (1 / δ1) * (∑ π : Equiv.Perm (X l), f l π * Q2_prob l π * shortCycleMass l (2 * K l) π) <
      ε0 / 8 := by
    have h1 : (1 / δ1) * (∑ π : Equiv.Perm (X l), f l π * Q2_prob l π * shortCycleMass l (2 * K l) π) <
        (1 / δ1) * (δ1 * ε0 / 16 + δ1 * ε0 / 16) :=
      mul_lt_mul_of_pos_left (by linarith [hsm_f, hres_de, hsm_l]) (by positivity)
    have h2 : (1 / δ1) * (δ1 * ε0 / 16 + δ1 * ε0 / 16) = ε0 / 8 := by
      field_simp [hδ1_pos.ne']; ring
    linarith
  have hε1_le : ε1 ≤ ε0 / 16 := min_le_left _ _
  have hδ1_le : δ1 ≤ ε0 / 64 := min_le_left _ _
  have h2V : 2 / (V l : ℝ) < ε0 / 16 := by
    have : 2 * ((1 : ℝ) / (V l : ℝ)) = 2 / (V l : ℝ) := by ring
    linarith
  linarith [htri, hstep1, hstep2, hfib, htermA, htermB, hdec_l, hres_e8]

/-! ### Part 3: Vanishing of bad-root mass for m = 1 and uniformly for m = 2 -/

private lemma bad_mass_m1_tendsto
    (β : ℕ → ℝ) (hβ : ∀ l, 0 < β l) (K : ℕ → ℕ) (hK : TruncWitness β K) :
    Tendsto (fun l => ∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
      if ¬ goodRoots (K l) π r then unforcedLaw1 l (β l) π r else 0)
      atTop (nhds 0) := by
  let pBad : ℕ → ℝ := fun l =>
    ∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
      if ¬ goodRoots (K l) π r then unforcedLaw1 l (β l) π r else 0
  let pGood : ℕ → ℝ := fun l =>
    ∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
      if goodRoots (K l) π r then unforcedLaw1 l (β l) π r else 0
  let pSG : ℕ → ℝ := fun l =>
    ∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
      if goodRoots (K l) π r ∧ π.SameCycle (r 0) (r 1) then unforcedLaw1 l (β l) π r else 0
  let pSB : ℕ → ℝ := fun l =>
    ∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
      if ¬ goodRoots (K l) π r ∧ π.SameCycle (r 0) (r 1) then unforcedLaw1 l (β l) π r else 0
  have hpBad_nn : ∀ l, 0 ≤ pBad l := fun l =>
    Finset.sum_nonneg fun π _ => Finset.sum_nonneg fun r _ => by
      by_cases hg : goodRoots (K l) π r
      · simp only [hg, not_true_eq_false, ite_false]; exact le_rfl
      · simp only [hg, not_false_eq_true, ite_true]; exact unforcedLaw1_nonneg l (hβ l).le π r
  have hpBad_le : ∀ l, pBad l ≤
      (3 / 2 : ℝ) * (-(pSG l - (1 / 3 : ℝ) * pGood l) +
        2 * av0 l (β l) (shortCycleMass l (2 * K l))) := by
    intro l
    have hsum1 : pGood l + pBad l = 1 := by
      dsimp only [pGood, pBad]
      rw [← Finset.sum_add_distrib, ← unforcedLaw1_sum l (hβ l).le]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hg : goodRoots (K l) π r <;> simp [hg]
    have hps_split : sameCycleProb l (β l) = pSG l + pSB l := by
      unfold sameCycleProb
      dsimp only [pSG, pSB]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hg : goodRoots (K l) π r <;> by_cases hsc : π.SameCycle (r 0) (r 1) <;>
        simp [hg, hsc]
    have hbad_bound : pBad l ≤ pSB l + 2 * av0 l (β l) (shortCycleMass l (2 * K l)) := by
      have hrew : pSB l +
          ((∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
              if len π (r 0) ≤ 2 * K l then unforcedLaw1 l (β l) π r else 0) +
           (∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
              if len π (r 1) ≤ 2 * K l then unforcedLaw1 l (β l) π r else 0)) =
          ∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
            ((if ¬ goodRoots (K l) π r ∧ π.SameCycle (r 0) (r 1)
              then unforcedLaw1 l (β l) π r else 0) +
             ((if len π (r 0) ≤ 2 * K l then unforcedLaw1 l (β l) π r else 0) +
              (if len π (r 1) ≤ 2 * K l then unforcedLaw1 l (β l) π r else 0))) := by
        dsimp only [pSB]
        simp_rw [Finset.sum_add_distrib]
      have hrhs_eq : pSB l + 2 * av0 l (β l) (shortCycleMass l (2 * K l)) =
          ∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
            ((if ¬ goodRoots (K l) π r ∧ π.SameCycle (r 0) (r 1)
              then unforcedLaw1 l (β l) π r else 0) +
             ((if len π (r 0) ≤ 2 * K l then unforcedLaw1 l (β l) π r else 0) +
              (if len π (r 1) ≤ 2 * K l then unforcedLaw1 l (β l) π r else 0))) := by
        rw [← hrew, unforcedLaw1_shortCycle_endpoint l (2 * K l) (β l) 0,
            unforcedLaw1_shortCycle_endpoint l (2 * K l) (β l) 1]
        ring
      rw [hrhs_eq]
      refine Finset.sum_le_sum fun π _ => Finset.sum_le_sum fun r _ => ?_
      have hu_nn : 0 ≤ unforcedLaw1 l (β l) π r := unforcedLaw1_nonneg l (hβ l).le π r
      have h0_nn : 0 ≤ if len π (r 0) ≤ 2 * K l then unforcedLaw1 l (β l) π r else 0 := by
        split_ifs <;> linarith
      have h1_nn : 0 ≤ if len π (r 1) ≤ 2 * K l then unforcedLaw1 l (β l) π r else 0 := by
        split_ifs <;> linarith
      have hsb_nn : 0 ≤ if ¬ goodRoots (K l) π r ∧ π.SameCycle (r 0) (r 1)
          then unforcedLaw1 l (β l) π r else 0 := by
        split_ifs <;> linarith
      by_cases hg : goodRoots (K l) π r
      · simp only [hg, not_true_eq_false, false_and, ite_false]
        linarith
      · simp only [hg, not_false_eq_true, true_and, ite_true]
        by_cases heq : r 0 = r 1
        · simp [unforcedLaw1_eq_zero_of_eq l (β l) π r heq]
        · have hinj : Function.Injective r := by
            intro i j hij
            fin_cases i <;> fin_cases j
            · rfl
            · exact absurd hij heq
            · exact absurd hij.symm heq
            · rfl
          have hex : ∃ i j : Fin 2, ∃ d : ℕ, 1 ≤ d ∧ d ≤ 2 * K l ∧ (π ^ d) (r i) = r j := by
            by_contra hall
            push Not at hall
            exact hg ⟨hinj, hall⟩
          obtain ⟨i, j, d, hd1, hd2, hd_eq⟩ := hex
          have hcase : π.SameCycle (r 0) (r 1) ∨ len π (r 0) ≤ 2 * K l ∨ len π (r 1) ≤ 2 * K l := by
            fin_cases i <;> fin_cases j
            · right; left
              dsimp only at hd_eq
              rw [len_eq_minimalPeriod]
              have hpt : Function.IsPeriodicPt (⇑π) d (r 0) := by
                change (⇑π)^[d] (r 0) = r 0
                rwa [← Equiv.Perm.coe_pow]
              exact (Nat.le_of_dvd (by omega) hpt.minimalPeriod_dvd).trans hd2
            · left
              dsimp only at hd_eq
              exact ⟨(d : ℤ), by simpa using hd_eq⟩
            · left
              dsimp only at hd_eq
              exact Equiv.Perm.SameCycle.symm ⟨(d : ℤ), by simpa using hd_eq⟩
            · right; right
              dsimp only at hd_eq
              rw [len_eq_minimalPeriod]
              have hpt : Function.IsPeriodicPt (⇑π) d (r 1) := by
                change (⇑π)^[d] (r 1) = r 1
                rwa [← Equiv.Perm.coe_pow]
              exact (Nat.le_of_dvd (by omega) hpt.minimalPeriod_dvd).trans hd2
          rcases hcase with hsc | h0 | h1
          · simp only [hsc, ite_true]; linarith
          · simp only [h0, ite_true]; split_ifs <;> linarith
          · simp only [h1, ite_true]; split_ifs <;> linarith
    have hps_le : sameCycleProb l (β l) ≤ 1 / 3 := sameCycleProb_le_one_third l (hβ l).le
    linarith
  have hrhs_tend : Tendsto (fun l =>
      (3 / 2 : ℝ) * (-(pSG l - (1 / 3 : ℝ) * pGood l) +
        2 * av0 l (β l) (shortCycleMass l (2 * K l)))) atTop (nhds 0) := by
    have h1 := (ar10_good_sameCycle β hβ K hK).neg
    have h2 := hK.2.1.const_mul (2 : ℝ)
    have h3 := (h1.add h2).const_mul (3 / 2 : ℝ)
    simpa only [neg_zero, mul_zero, add_zero] using h3
  exact squeeze_zero hpBad_nn hpBad_le hrhs_tend

private lemma bad_mass_m2_gap_le (K l : ℕ) {B Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔB : Δ ≤ B) :
    (∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l,
      if ¬ goodRoots K π r then unforcedLaw2_gap l B Δ π r else 0) ≤
    2 * (∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
      if ¬ goodRoots K π r then unforcedLaw1 l B π r else 0) +
    (16 * (K : ℝ) + 4) / (V l : ℝ) := by
  have hB : 0 ≤ B := hΔ0.trans hΔB
  have hpt : ∀ (π : Equiv.Perm (X l)) (r : Fin 4 → X l),
      (if ¬ goodRoots K π r then unforcedLaw2_gap l B Δ π r else 0) ≤
      (if ¬ goodRoots K π ![r 0, r 1] then unforcedLaw2_gap l B Δ π r else 0) +
      (if ¬ goodRoots K π ![r 2, r 3] then unforcedLaw2_gap l B Δ π r else 0) +
      (∑ i : Fin 2, ∑ j : Fin 2,
        if r (Fin.castAdd 2 i) = r (Fin.natAdd 2 j) then unforcedLaw2_gap l B Δ π r else 0) +
      (∑ i : Fin 2, ∑ j : Fin 2, ∑ d ∈ Finset.Icc 1 (2 * K),
        if (π ^ d) (r (Fin.castAdd 2 i)) = r (Fin.natAdd 2 j)
        then unforcedLaw2_gap l B Δ π r else 0) +
      (∑ i : Fin 2, ∑ j : Fin 2, ∑ d ∈ Finset.Icc 1 (2 * K),
        if ((π⁻¹) ^ d) (r (Fin.castAdd 2 i)) = r (Fin.natAdd 2 j)
        then unforcedLaw2_gap l B Δ π r else 0) := by
    intro π r
    have hu : 0 ≤ unforcedLaw2_gap l B Δ π r := unforcedLaw2_gap_nonneg l hΔ0 hΔB π r
    have hnn1 : 0 ≤ if ¬ goodRoots K π ![r 0, r 1] then unforcedLaw2_gap l B Δ π r else 0 := by
      split_ifs <;> linarith
    have hnn2 : 0 ≤ if ¬ goodRoots K π ![r 2, r 3] then unforcedLaw2_gap l B Δ π r else 0 := by
      split_ifs <;> linarith
    have hnn3 : 0 ≤ ∑ i : Fin 2, ∑ j : Fin 2,
        if r (Fin.castAdd 2 i) = r (Fin.natAdd 2 j) then unforcedLaw2_gap l B Δ π r else 0 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith
    have hnn4 : 0 ≤ ∑ i : Fin 2, ∑ j : Fin 2, ∑ d ∈ Finset.Icc 1 (2 * K),
        if (π ^ d) (r (Fin.castAdd 2 i)) = r (Fin.natAdd 2 j)
        then unforcedLaw2_gap l B Δ π r else 0 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
        split_ifs <;> linarith
    have hnn5 : 0 ≤ ∑ i : Fin 2, ∑ j : Fin 2, ∑ d ∈ Finset.Icc 1 (2 * K),
        if ((π⁻¹) ^ d) (r (Fin.castAdd 2 i)) = r (Fin.natAdd 2 j)
        then unforcedLaw2_gap l B Δ π r else 0 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
        split_ifs <;> linarith
    by_cases hg : goodRoots K π r
    · simp only [hg, not_true_eq_false, ite_false]
      linarith
    · simp only [hg, not_false_eq_true, ite_true]
      by_cases hg1 : ¬ goodRoots K π ![r 0, r 1]
      · simp only [hg1, not_false_eq_true, ite_true]; linarith
      · by_cases hg2 : ¬ goodRoots K π ![r 2, r 3]
        · simp only [hg2, not_false_eq_true, ite_true]; linarith
        · push Not at hg1 hg2
          by_cases hcross0 : ∃ i j : Fin 2, r (Fin.castAdd 2 i) = r (Fin.natAdd 2 j)
          · obtain ⟨i0, j0, hij0⟩ := hcross0
            have hinner : unforcedLaw2_gap l B Δ π r ≤
                ∑ j : Fin 2, if r (Fin.castAdd 2 i0) = r (Fin.natAdd 2 j)
                  then unforcedLaw2_gap l B Δ π r else 0 := by
              calc unforcedLaw2_gap l B Δ π r
                  = if r (Fin.castAdd 2 i0) = r (Fin.natAdd 2 j0)
                      then unforcedLaw2_gap l B Δ π r else 0 := by simp [hij0]
                _ ≤ _ := Finset.single_le_sum
                    (f := fun j : Fin 2 => if r (Fin.castAdd 2 i0) = r (Fin.natAdd 2 j)
                      then unforcedLaw2_gap l B Δ π r else 0)
                    (fun _ _ => by split_ifs <;> linarith) (Finset.mem_univ j0)
            have houter : (∑ j : Fin 2, if r (Fin.castAdd 2 i0) = r (Fin.natAdd 2 j)
                  then unforcedLaw2_gap l B Δ π r else 0) ≤
                ∑ i : Fin 2, ∑ j : Fin 2, if r (Fin.castAdd 2 i) = r (Fin.natAdd 2 j)
                  then unforcedLaw2_gap l B Δ π r else 0 :=
              Finset.single_le_sum
                (f := fun i : Fin 2 => ∑ j : Fin 2, if r (Fin.castAdd 2 i) = r (Fin.natAdd 2 j)
                  then unforcedLaw2_gap l B Δ π r else 0)
                (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith)
                (Finset.mem_univ i0)
            linarith
          · push Not at hcross0
            have hr01_ne : r 0 ≠ r 1 := fun h => by
              have h' : (![r 0, r 1] : Fin 2 → X l) 0 = ![r 0, r 1] 1 := h
              exact absurd (hg1.1 h') (by decide)
            have hr23_ne : r 2 ≠ r 3 := fun h => by
              have h' : (![r 2, r 3] : Fin 2 → X l) 0 = ![r 2, r 3] 1 := h
              exact absurd (hg2.1 h') (by decide)
            have hinj4 : Function.Injective r := by
              intro a b hab
              fin_cases a <;> fin_cases b <;> dsimp only at hab
              · rfl
              · exact absurd hab hr01_ne
              · exact absurd hab (hcross0 0 0)
              · exact absurd hab (hcross0 0 1)
              · exact absurd hab.symm hr01_ne
              · rfl
              · exact absurd hab (hcross0 1 0)
              · exact absurd hab (hcross0 1 1)
              · exact absurd hab.symm (hcross0 0 0)
              · exact absurd hab.symm (hcross0 1 0)
              · rfl
              · exact absurd hab hr23_ne
              · exact absurd hab.symm (hcross0 0 1)
              · exact absurd hab.symm (hcross0 1 1)
              · exact absurd hab.symm hr23_ne
              · rfl
            have hex : ∃ a b : Fin 4, ∃ d : ℕ, 1 ≤ d ∧ d ≤ 2 * K ∧ (π ^ d) (r a) = r b := by
              by_contra hall; push Not at hall; exact hg ⟨hinj4, hall⟩
            obtain ⟨a, b, d, hd1, hd2, hab⟩ := hex
            have hd_mem : d ∈ Finset.Icc 1 (2 * K) := Finset.mem_Icc.mpr ⟨hd1, hd2⟩
            have hcross_or : (∃ i j : Fin 2, (π ^ d) (r (Fin.castAdd 2 i)) = r (Fin.natAdd 2 j)) ∨
                (∃ i j : Fin 2, ((π⁻¹) ^ d) (r (Fin.castAdd 2 i)) = r (Fin.natAdd 2 j)) := by
              have hinv_iff : ∀ x y : X l, (π ^ d) y = x → ((π⁻¹) ^ d) x = y := by
                intro x y h
                rw [inv_pow, ← h, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
              fin_cases a <;> fin_cases b <;> dsimp only at hab
              · exact absurd hab (hg1.2 0 0 d hd1 hd2)
              · exact absurd hab (hg1.2 0 1 d hd1 hd2)
              · exact Or.inl ⟨0, 0, hab⟩
              · exact Or.inl ⟨0, 1, hab⟩
              · exact absurd hab (hg1.2 1 0 d hd1 hd2)
              · exact absurd hab (hg1.2 1 1 d hd1 hd2)
              · exact Or.inl ⟨1, 0, hab⟩
              · exact Or.inl ⟨1, 1, hab⟩
              · exact Or.inr ⟨0, 0, hinv_iff _ _ hab⟩
              · exact Or.inr ⟨1, 0, hinv_iff _ _ hab⟩
              · exact absurd hab (hg2.2 0 0 d hd1 hd2)
              · exact absurd hab (hg2.2 0 1 d hd1 hd2)
              · exact Or.inr ⟨0, 1, hinv_iff _ _ hab⟩
              · exact Or.inr ⟨1, 1, hinv_iff _ _ hab⟩
              · exact absurd hab (hg2.2 1 0 d hd1 hd2)
              · exact absurd hab (hg2.2 1 1 d hd1 hd2)
            rcases hcross_or with ⟨i0, j0, hij⟩ | ⟨i0, j0, hij⟩
            · have h1 : unforcedLaw2_gap l B Δ π r ≤
                  ∑ d' ∈ Finset.Icc 1 (2 * K),
                    if (π ^ d') (r (Fin.castAdd 2 i0)) = r (Fin.natAdd 2 j0)
                    then unforcedLaw2_gap l B Δ π r else 0 := by
                calc unforcedLaw2_gap l B Δ π r
                    = if (π ^ d) (r (Fin.castAdd 2 i0)) = r (Fin.natAdd 2 j0)
                        then unforcedLaw2_gap l B Δ π r else 0 := by simp [hij]
                  _ ≤ _ := Finset.single_le_sum
                      (f := fun d' : ℕ => if (π ^ d') (r (Fin.castAdd 2 i0)) = r (Fin.natAdd 2 j0)
                        then unforcedLaw2_gap l B Δ π r else 0)
                      (fun _ _ => by split_ifs <;> linarith) hd_mem
              have h2 : (∑ d' ∈ Finset.Icc 1 (2 * K),
                    if (π ^ d') (r (Fin.castAdd 2 i0)) = r (Fin.natAdd 2 j0)
                    then unforcedLaw2_gap l B Δ π r else 0) ≤
                  ∑ j : Fin 2, ∑ d' ∈ Finset.Icc 1 (2 * K),
                    if (π ^ d') (r (Fin.castAdd 2 i0)) = r (Fin.natAdd 2 j)
                    then unforcedLaw2_gap l B Δ π r else 0 :=
                Finset.single_le_sum
                  (f := fun j : Fin 2 => ∑ d' ∈ Finset.Icc 1 (2 * K),
                    if (π ^ d') (r (Fin.castAdd 2 i0)) = r (Fin.natAdd 2 j)
                    then unforcedLaw2_gap l B Δ π r else 0)
                  (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith)
                  (Finset.mem_univ j0)
              have h3 : (∑ j : Fin 2, ∑ d' ∈ Finset.Icc 1 (2 * K),
                    if (π ^ d') (r (Fin.castAdd 2 i0)) = r (Fin.natAdd 2 j)
                    then unforcedLaw2_gap l B Δ π r else 0) ≤
                  ∑ i : Fin 2, ∑ j : Fin 2, ∑ d' ∈ Finset.Icc 1 (2 * K),
                    if (π ^ d') (r (Fin.castAdd 2 i)) = r (Fin.natAdd 2 j)
                    then unforcedLaw2_gap l B Δ π r else 0 :=
                Finset.single_le_sum
                  (f := fun i : Fin 2 => ∑ j : Fin 2, ∑ d' ∈ Finset.Icc 1 (2 * K),
                    if (π ^ d') (r (Fin.castAdd 2 i)) = r (Fin.natAdd 2 j)
                    then unforcedLaw2_gap l B Δ π r else 0)
                  (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
                    split_ifs <;> linarith)
                  (Finset.mem_univ i0)
              linarith
            · have h1 : unforcedLaw2_gap l B Δ π r ≤
                  ∑ d' ∈ Finset.Icc 1 (2 * K),
                    if ((π⁻¹) ^ d') (r (Fin.castAdd 2 i0)) = r (Fin.natAdd 2 j0)
                    then unforcedLaw2_gap l B Δ π r else 0 := by
                calc unforcedLaw2_gap l B Δ π r
                    = if ((π⁻¹) ^ d) (r (Fin.castAdd 2 i0)) = r (Fin.natAdd 2 j0)
                        then unforcedLaw2_gap l B Δ π r else 0 := by split_ifs; rfl
                  _ ≤ _ := Finset.single_le_sum
                      (f := fun d' : ℕ => if ((π⁻¹) ^ d') (r (Fin.castAdd 2 i0)) = r (Fin.natAdd 2 j0)
                        then unforcedLaw2_gap l B Δ π r else 0)
                      (fun _ _ => by split_ifs <;> linarith) hd_mem
              have h2 : (∑ d' ∈ Finset.Icc 1 (2 * K),
                    if ((π⁻¹) ^ d') (r (Fin.castAdd 2 i0)) = r (Fin.natAdd 2 j0)
                    then unforcedLaw2_gap l B Δ π r else 0) ≤
                  ∑ j : Fin 2, ∑ d' ∈ Finset.Icc 1 (2 * K),
                    if ((π⁻¹) ^ d') (r (Fin.castAdd 2 i0)) = r (Fin.natAdd 2 j)
                    then unforcedLaw2_gap l B Δ π r else 0 :=
                Finset.single_le_sum
                  (f := fun j : Fin 2 => ∑ d' ∈ Finset.Icc 1 (2 * K),
                    if ((π⁻¹) ^ d') (r (Fin.castAdd 2 i0)) = r (Fin.natAdd 2 j)
                    then unforcedLaw2_gap l B Δ π r else 0)
                  (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith)
                  (Finset.mem_univ j0)
              have h3 : (∑ j : Fin 2, ∑ d' ∈ Finset.Icc 1 (2 * K),
                    if ((π⁻¹) ^ d') (r (Fin.castAdd 2 i0)) = r (Fin.natAdd 2 j)
                    then unforcedLaw2_gap l B Δ π r else 0) ≤
                  ∑ i : Fin 2, ∑ j : Fin 2, ∑ d' ∈ Finset.Icc 1 (2 * K),
                    if ((π⁻¹) ^ d') (r (Fin.castAdd 2 i)) = r (Fin.natAdd 2 j)
                    then unforcedLaw2_gap l B Δ π r else 0 :=
                Finset.single_le_sum
                  (f := fun i : Fin 2 => ∑ j : Fin 2, ∑ d' ∈ Finset.Icc 1 (2 * K),
                    if ((π⁻¹) ^ d') (r (Fin.castAdd 2 i)) = r (Fin.natAdd 2 j)
                    then unforcedLaw2_gap l B Δ π r else 0)
                  (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
                    split_ifs <;> linarith)
                  (Finset.mem_univ i0)
              linarith
  have hsum_le := Finset.sum_le_sum fun π (_ : π ∈ Finset.univ) =>
    Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hpt π r
  simp_rw [Finset.sum_add_distrib] at hsum_le
  let eqv4 : ((Fin 2 → X l) × (Fin 2 → X l)) ≃ (Fin 4 → X l) :=
    { toFun := fun p => ![p.1 0, p.1 1, p.2 0, p.2 1]
      invFun := fun r => (![r 0, r 1], ![r 2, r 3])
      left_inv := fun ⟨p, q⟩ => by
        apply Prod.ext
        · funext i; fin_cases i <;> rfl
        · funext i; fin_cases i <;> rfl
      right_inv := fun r => by
        funext i; fin_cases i <;> rfl }
  have hterm1 : (∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l,
      if ¬ goodRoots K π ![r 0, r 1] then unforcedLaw2_gap l B Δ π r else 0) =
      ∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
        if ¬ goodRoots K π r then unforcedLaw1 l B π r else 0 := by
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [← Fintype.sum_equiv eqv4 _ _ (fun _ => rfl), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r01 _ => ?_
    have heq_pair : ∀ r23 : Fin 2 → X l,
        (![eqv4 (r01, r23) 0, eqv4 (r01, r23) 1] : Fin 2 → X l) = r01 := by
      intro r23; funext i; fin_cases i <;> rfl
    simp_rw [heq_pair]
    by_cases hg : ¬ goodRoots K π r01
    · simp only [hg]
      exact unforcedLaw2_gap_marg_first l B Δ π r01
    · simp [hg]
  have hterm2 : (∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l,
      if ¬ goodRoots K π ![r 2, r 3] then unforcedLaw2_gap l B Δ π r else 0) =
      ∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
        if ¬ goodRoots K π r then unforcedLaw1 l B π r else 0 := by
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [← Fintype.sum_equiv eqv4 _ _ (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r23 _ => ?_
    have heq_pair : ∀ r01 : Fin 2 → X l,
        (![eqv4 (r01, r23) 2, eqv4 (r01, r23) 3] : Fin 2 → X l) = r23 := by
      intro r01; funext i; fin_cases i <;> rfl
    simp_rw [heq_pair]
    by_cases hg : ¬ goodRoots K π r23
    · simp only [hg]
      exact unforcedLaw2_gap_marg_second l B Δ π r23
    · simp [hg]
  have hterm3 : (∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l,
      ∑ i : Fin 2, ∑ j : Fin 2,
        if r (Fin.castAdd 2 i) = r (Fin.natAdd 2 j) then unforcedLaw2_gap l B Δ π r else 0) =
      4 / (V l : ℝ) := by
    have hsw : (∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l,
        ∑ i : Fin 2, ∑ j : Fin 2,
          if r (Fin.castAdd 2 i) = r (Fin.natAdd 2 j) then unforcedLaw2_gap l B Δ π r else 0) =
        ∑ i : Fin 2, ∑ j : Fin 2, ∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l,
          if (1 : Equiv.Perm (X l)) (r (Fin.castAdd 2 i)) = r (Fin.natAdd 2 j)
          then unforcedLaw2_gap l B Δ π r else 0 := by
      rw [Finset.sum_congr rfl fun π _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_congr rfl fun π _ => Finset.sum_comm, Finset.sum_comm]
      rfl
    rw [hsw]
    have heval : ∀ i j : Fin 2,
        (∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l,
          if (1 : Equiv.Perm (X l)) (r (Fin.castAdd 2 i)) = r (Fin.natAdd 2 j)
          then unforcedLaw2_gap l B Δ π r else 0) = 1 / (V l : ℝ) := fun i j =>
      unforcedLaw2_gap_cross_prob l hB Δ i j (fun _ => 1) (fun γ _ => by group)
    simp_rw [heval]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hterm4 : (∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l,
      ∑ i : Fin 2, ∑ j : Fin 2, ∑ d ∈ Finset.Icc 1 (2 * K),
        if (π ^ d) (r (Fin.castAdd 2 i)) = r (Fin.natAdd 2 j)
        then unforcedLaw2_gap l B Δ π r else 0) =
      8 * (K : ℝ) / (V l : ℝ) := by
    have hsw : (∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l,
        ∑ i : Fin 2, ∑ j : Fin 2, ∑ d ∈ Finset.Icc 1 (2 * K),
          if (π ^ d) (r (Fin.castAdd 2 i)) = r (Fin.natAdd 2 j)
          then unforcedLaw2_gap l B Δ π r else 0) =
        ∑ i : Fin 2, ∑ j : Fin 2, ∑ d ∈ Finset.Icc 1 (2 * K),
          ∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l,
            if (π ^ d) (r (Fin.castAdd 2 i)) = r (Fin.natAdd 2 j)
            then unforcedLaw2_gap l B Δ π r else 0 := by
      rw [Finset.sum_congr rfl fun π _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_congr rfl fun π _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_congr rfl fun π _ => Finset.sum_comm, Finset.sum_comm]
    rw [hsw]
    have heval : ∀ (i j : Fin 2) (d : ℕ),
        (∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l,
          if (π ^ d) (r (Fin.castAdd 2 i)) = r (Fin.natAdd 2 j)
          then unforcedLaw2_gap l B Δ π r else 0) = 1 / (V l : ℝ) := fun i j d =>
      unforcedLaw2_gap_cross_prob l hB Δ i j (fun σ => σ ^ d) (fun γ σ => conj_pow)
    simp_rw [heval]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.card_Icc, nsmul_eq_mul]
    have hcard : 2 * K + 1 - 1 = 2 * K := by omega
    rw [hcard]
    push_cast
    ring
  have hterm5 : (∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l,
      ∑ i : Fin 2, ∑ j : Fin 2, ∑ d ∈ Finset.Icc 1 (2 * K),
        if ((π⁻¹) ^ d) (r (Fin.castAdd 2 i)) = r (Fin.natAdd 2 j)
        then unforcedLaw2_gap l B Δ π r else 0) =
      8 * (K : ℝ) / (V l : ℝ) := by
    have hsw : (∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l,
        ∑ i : Fin 2, ∑ j : Fin 2, ∑ d ∈ Finset.Icc 1 (2 * K),
          if ((π⁻¹) ^ d) (r (Fin.castAdd 2 i)) = r (Fin.natAdd 2 j)
          then unforcedLaw2_gap l B Δ π r else 0) =
        ∑ i : Fin 2, ∑ j : Fin 2, ∑ d ∈ Finset.Icc 1 (2 * K),
          ∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l,
            if ((π⁻¹) ^ d) (r (Fin.castAdd 2 i)) = r (Fin.natAdd 2 j)
            then unforcedLaw2_gap l B Δ π r else 0 := by
      rw [Finset.sum_congr rfl fun π _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_congr rfl fun π _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_congr rfl fun π _ => Finset.sum_comm, Finset.sum_comm]
    rw [hsw]
    have heval : ∀ (i j : Fin 2) (d : ℕ),
        (∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l,
          if ((π⁻¹) ^ d) (r (Fin.castAdd 2 i)) = r (Fin.natAdd 2 j)
          then unforcedLaw2_gap l B Δ π r else 0) = 1 / (V l : ℝ) := fun i j d =>
      unforcedLaw2_gap_cross_prob l hB Δ i j (fun σ => (σ⁻¹) ^ d) (fun γ σ => by
        have hinv : (γ * σ * γ⁻¹)⁻¹ = γ * σ⁻¹ * γ⁻¹ := by group
        rw [hinv]
        exact conj_pow)
    simp_rw [heval]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.card_Icc, nsmul_eq_mul]
    have hcard : 2 * K + 1 - 1 = 2 * K := by omega
    rw [hcard]
    push_cast
    ring
  rw [hterm1, hterm2, hterm3, hterm4, hterm5] at hsum_le
  have hfrac : 4 / (V l : ℝ) + 8 * (K : ℝ) / (V l : ℝ) + 8 * (K : ℝ) / (V l : ℝ) =
      (16 * (K : ℝ) + 4) / (V l : ℝ) := by ring
  linarith [hsum_le, hfrac]

/-! ### Part 4: Full unforced TV decoupling for m = 1 and m = 2 -/

/-- Unforced m = 1 total variation decoupling: unforcedLaw1 -> Ferro_conj x U_2. -/
theorem unforced_tv_decoupling_m1
    (β : ℕ → ℝ) (hβ : ∀ l, 0 < β l) (har : Ar β) :
    Tendsto (fun l => ∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
      |unforcedLaw1 l (β l) π r - prodRef1 l (β l) π r|)
      atTop (nhds 0) := by
  obtain ⟨K, hK⟩ := exists_trunc_witness β hβ har
  have hdec := good_part_decoupling_m1 β hβ K hK
  have hbad := bad_mass_m1_tendsto β hβ K hK
  have hnn : ∀ l, 0 ≤ ∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
      |unforcedLaw1 l (β l) π r - prodRef1 l (β l) π r| := fun l =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hle : ∀ l, (∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
        |unforcedLaw1 l (β l) π r - prodRef1 l (β l) π r|) ≤
      (∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
        |(if goodRoots (K l) π r then unforcedLaw1 l (β l) π r else 0) -
          goodMarg1 (K l) l (β l) π / (V l : ℝ) ^ 2|) +
      2 * (∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
        if ¬ goodRoots (K l) π r then unforcedLaw1 l (β l) π r else 0) := by
    intro l
    have htri : ∀ (π : Equiv.Perm (X l)) (r : Fin 2 → X l),
        |unforcedLaw1 l (β l) π r - prodRef1 l (β l) π r| ≤
        (if ¬ goodRoots (K l) π r then unforcedLaw1 l (β l) π r else 0) +
        |(if goodRoots (K l) π r then unforcedLaw1 l (β l) π r else 0) -
          goodMarg1 (K l) l (β l) π / (V l : ℝ) ^ 2| +
        (Ferro_conj l (β l) π - goodMarg1 (K l) l (β l) π) / (V l : ℝ) ^ 2 := by
      intro π r
      have h1 : |unforcedLaw1 l (β l) π r -
          (if goodRoots (K l) π r then unforcedLaw1 l (β l) π r else 0)| =
          if ¬ goodRoots (K l) π r then unforcedLaw1 l (β l) π r else 0 := by
        by_cases hg : goodRoots (K l) π r
        · simp [hg]
        · simp only [hg, ite_false, sub_zero, not_false_eq_true, ite_true]
          exact abs_of_nonneg (unforcedLaw1_nonneg l (hβ l).le π r)
      have h3 : |goodMarg1 (K l) l (β l) π / (V l : ℝ) ^ 2 - prodRef1 l (β l) π r| =
          (Ferro_conj l (β l) π - goodMarg1 (K l) l (β l) π) / (V l : ℝ) ^ 2 := by
        unfold prodRef1
        rw [abs_sub_comm, ← sub_div, abs_of_nonneg]
        exact div_nonneg (sub_nonneg.mpr (goodMarg1_le_Ferro_conj (K l) l (hβ l).le π))
          (sq_nonneg _)
      have hsplit : unforcedLaw1 l (β l) π r - prodRef1 l (β l) π r =
          (unforcedLaw1 l (β l) π r -
            (if goodRoots (K l) π r then unforcedLaw1 l (β l) π r else 0)) +
          ((if goodRoots (K l) π r then unforcedLaw1 l (β l) π r else 0) -
            goodMarg1 (K l) l (β l) π / (V l : ℝ) ^ 2) +
          (goodMarg1 (K l) l (β l) π / (V l : ℝ) ^ 2 - prodRef1 l (β l) π r) := by ring
      rw [hsplit]
      have hstep := abs_add3_le
        (unforcedLaw1 l (β l) π r - (if goodRoots (K l) π r then unforcedLaw1 l (β l) π r else 0))
        ((if goodRoots (K l) π r then unforcedLaw1 l (β l) π r else 0) -
          goodMarg1 (K l) l (β l) π / (V l : ℝ) ^ 2)
        (goodMarg1 (K l) l (β l) π / (V l : ℝ) ^ 2 - prodRef1 l (β l) π r)
      rw [h1, h3] at hstep
      exact hstep
    have hsum := Finset.sum_le_sum fun π (_ : π ∈ Finset.univ) =>
      Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => htri π r
    simp_rw [Finset.sum_add_distrib] at hsum
    have hmarg_diff :
        (∑ π : Equiv.Perm (X l), ∑ _r : Fin 2 → X l,
          (Ferro_conj l (β l) π - goodMarg1 (K l) l (β l) π) / (V l : ℝ) ^ 2) =
        ∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
          if ¬ goodRoots (K l) π r then unforcedLaw1 l (β l) π r else 0 := by
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, card_X l, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow]
      have hV2 : (V l : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast (V_pos l).ne')
      rw [mul_div_cancel₀ _ hV2, ← unforcedLaw1_pi_marg l (β l) π]
      unfold goodMarg1
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hg : goodRoots (K l) π r <;> simp [hg]
    rw [hmarg_diff] at hsum
    linarith
  have hrhs : Tendsto (fun l =>
      (∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
        |(if goodRoots (K l) π r then unforcedLaw1 l (β l) π r else 0) -
          goodMarg1 (K l) l (β l) π / (V l : ℝ) ^ 2|) +
      2 * (∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
        if ¬ goodRoots (K l) π r then unforcedLaw1 l (β l) π r else 0)) atTop (nhds 0) := by
    simpa only [mul_zero, add_zero] using hdec.add (hbad.const_mul (2 : ℝ))
  exact squeeze_zero hnn hle hrhs

private lemma unforced_tv_decoupling_m2_gap_uniform
    (β : ℕ → ℝ) (hβ : ∀ l, 0 < β l) (har : Ar β) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ l in atTop, ∀ Δ ∈ Set.Icc (0 : ℝ) (β l),
      (∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l,
        |unforcedLaw2_gap l (β l) Δ π r - prodRef2 l (β l) π r|) < ε := by
  obtain ⟨K, hK⟩ := exists_trunc_witness β hβ har
  have hdec := good_part_decoupling_m2_gap β hβ K hK
  have hbad1 := bad_mass_m1_tendsto β hβ K hK
  intro ε hε
  have hev_dec := hdec (ε / 2) (by positivity)
  have hev_bad1 : ∀ᶠ l in atTop,
      (∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
        if ¬ goodRoots (K l) π r then unforcedLaw1 l (β l) π r else 0) < ε / 32 :=
    hbad1.eventually (gt_mem_nhds (by positivity))
  have hev_K : ∀ᶠ l in atTop, (K l : ℝ) / (V l : ℝ) < ε / 256 :=
    hK.1.eventually (gt_mem_nhds (by positivity))
  have hev_V : ∀ᶠ l in atTop, (1 : ℝ) / (V l : ℝ) < ε / 64 :=
    tendsto_inv_V_zero.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hev_dec, hev_bad1, hev_K, hev_V] with l hdec_l hbad1_l hKV_l hV_l
  have hhalf : ∀ Δ ∈ Set.Icc (0 : ℝ) (β l / 2),
      (∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l,
        |unforcedLaw2_gap l (β l) Δ π r - prodRef2 l (β l) π r|) < ε := by
    intro Δ hΔ
    have hΔ0 : 0 ≤ Δ := hΔ.1
    have hΔB : Δ ≤ β l := hΔ.2.trans (by linarith [hβ l])
    have htri : ∀ (π : Equiv.Perm (X l)) (r : Fin 4 → X l),
        |unforcedLaw2_gap l (β l) Δ π r - prodRef2 l (β l) π r| ≤
        (if ¬ goodRoots (K l) π r then unforcedLaw2_gap l (β l) Δ π r else 0) +
        |(if goodRoots (K l) π r then unforcedLaw2_gap l (β l) Δ π r else 0) -
          goodMarg2_gap (K l) l (β l) Δ π / (V l : ℝ) ^ 4| +
        (Ferro_conj l (β l) π - goodMarg2_gap (K l) l (β l) Δ π) / (V l : ℝ) ^ 4 := by
      intro π r
      have h1 : |unforcedLaw2_gap l (β l) Δ π r -
          (if goodRoots (K l) π r then unforcedLaw2_gap l (β l) Δ π r else 0)| =
          if ¬ goodRoots (K l) π r then unforcedLaw2_gap l (β l) Δ π r else 0 := by
        by_cases hg : goodRoots (K l) π r
        · simp [hg]
        · simp only [hg, ite_false, sub_zero, not_false_eq_true, ite_true]
          exact abs_of_nonneg (unforcedLaw2_gap_nonneg l hΔ0 hΔB π r)
      have h3 : |goodMarg2_gap (K l) l (β l) Δ π / (V l : ℝ) ^ 4 - prodRef2 l (β l) π r| =
          (Ferro_conj l (β l) π - goodMarg2_gap (K l) l (β l) Δ π) / (V l : ℝ) ^ 4 := by
        unfold prodRef2
        rw [abs_sub_comm, ← sub_div, abs_of_nonneg]
        exact div_nonneg (sub_nonneg.mpr (goodMarg2_gap_le_Ferro_conj (K l) l hΔ0 hΔB π))
          (by positivity)
      have hsplit : unforcedLaw2_gap l (β l) Δ π r - prodRef2 l (β l) π r =
          (unforcedLaw2_gap l (β l) Δ π r -
            (if goodRoots (K l) π r then unforcedLaw2_gap l (β l) Δ π r else 0)) +
          ((if goodRoots (K l) π r then unforcedLaw2_gap l (β l) Δ π r else 0) -
            goodMarg2_gap (K l) l (β l) Δ π / (V l : ℝ) ^ 4) +
          (goodMarg2_gap (K l) l (β l) Δ π / (V l : ℝ) ^ 4 - prodRef2 l (β l) π r) := by ring
      rw [hsplit]
      have hstep := abs_add3_le
        (unforcedLaw2_gap l (β l) Δ π r - (if goodRoots (K l) π r then unforcedLaw2_gap l (β l) Δ π r else 0))
        ((if goodRoots (K l) π r then unforcedLaw2_gap l (β l) Δ π r else 0) -
          goodMarg2_gap (K l) l (β l) Δ π / (V l : ℝ) ^ 4)
        (goodMarg2_gap (K l) l (β l) Δ π / (V l : ℝ) ^ 4 - prodRef2 l (β l) π r)
      rw [h1, h3] at hstep
      exact hstep
    have hsum := Finset.sum_le_sum fun π (_ : π ∈ Finset.univ) =>
      Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => htri π r
    simp_rw [Finset.sum_add_distrib] at hsum
    have hmarg_diff :
        (∑ π : Equiv.Perm (X l), ∑ _r : Fin 4 → X l,
          (Ferro_conj l (β l) π - goodMarg2_gap (K l) l (β l) Δ π) / (V l : ℝ) ^ 4) =
        ∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l,
          if ¬ goodRoots (K l) π r then unforcedLaw2_gap l (β l) Δ π r else 0 := by
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, card_X l, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow]
      have hV4 : (V l : ℝ) ^ 4 ≠ 0 := pow_ne_zero 4 (by exact_mod_cast (V_pos l).ne')
      rw [mul_div_cancel₀ _ hV4, ← unforcedLaw2_gap_pi_marg l (β l) Δ π]
      unfold goodMarg2_gap
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hg : goodRoots (K l) π r <;> simp [hg]
    rw [hmarg_diff] at hsum
    have hbad2 := bad_mass_m2_gap_le (K l) l hΔ0 hΔB
    have hkv_term : (16 * (K l : ℝ) + 4) / (V l : ℝ) < ε / 8 := by
      have h1 : (16 * (K l : ℝ) + 4) / (V l : ℝ) =
          16 * ((K l : ℝ) / (V l : ℝ)) + 4 * ((1 : ℝ) / (V l : ℝ)) := by ring
      linarith
    linarith [hsum, hdec_l Δ hΔ, hbad2, hbad1_l, hkv_term]
  intro Δ hΔ
  by_cases hle : Δ ≤ β l / 2
  · exact hhalf Δ ⟨hΔ.1, hle⟩
  · have hsymm :
        (∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l,
          |unforcedLaw2_gap l (β l) Δ π r - prodRef2 l (β l) π r|) =
        ∑ π : Equiv.Perm (X l), ∑ s : Fin 4 → X l,
          |unforcedLaw2_gap l (β l) (β l - Δ) π s - prodRef2 l (β l) π s| := by
      refine Finset.sum_congr rfl fun π _ => ?_
      let phi : (Fin 4 → X l) ≃ (Fin 4 → X l) :=
        { toFun := fun r => ![r 2, r 3, π⁻¹ (r 0), π⁻¹ (r 1)]
          invFun := fun s => ![π (s 2), π (s 3), s 0, s 1]
          left_inv := fun r => by
            funext i; fin_cases i <;> simp [Equiv.Perm.inv_def]
          right_inv := fun s => by
            funext i; fin_cases i <;> simp [Equiv.Perm.inv_def] }
      refine Fintype.sum_equiv phi _ _ fun r => ?_
      dsimp only [phi, Equiv.coe_fn_mk]
      rw [unforcedLaw2_gap_symm l (β l) Δ π r]
      rfl
    rw [hsymm]
    exact hhalf (β l - Δ) ⟨by linarith [hΔ.2], by linarith⟩

/-- Unforced m = 2 total variation decoupling: unforcedLaw2 -> Ferro_conj x U_4. -/
theorem unforced_tv_decoupling_m2
    (β : ℕ → ℝ) (hβ : ∀ l, 0 < β l) (har : Ar β) :
    Tendsto (fun l => ∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l,
      |unforcedLaw2 l (β l) π r - prodRef2 l (β l) π r|)
      atTop (nhds 0) := by
  have hunif := unforced_tv_decoupling_m2_gap_uniform β hβ har
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev := hunif (ε / 2) (by positivity)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨L0, hL0⟩ := hev
  refine ⟨L0, fun l hl => ?_⟩
  have hB_pos : 0 < β l := hβ l
  have hB_nn : 0 ≤ β l := hB_pos.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)]
  have hint_wt : ∫ Δ in (0 : ℝ)..(β l), (β l - Δ) = (β l) ^ 2 / 2 := by
    have hsub := intervalIntegral.integral_sub (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := β l)
      (f := fun _ => β l) (g := fun Δ => Δ)
      intervalIntegrable_const (continuous_id.intervalIntegrable 0 (β l))
    rw [hsub, intervalIntegral.integral_const, integral_id]
    simp only [sub_zero, smul_eq_mul, zero_pow (by norm_num : 2 ≠ 0)]
    ring
  have hprod_eq : ∀ (π : Equiv.Perm (X l)) (r : Fin 4 → X l),
      prodRef2 l (β l) π r =
      (2 / (β l) ^ 2) * ∫ Δ in (0 : ℝ)..(β l), (β l - Δ) * prodRef2 l (β l) π r := by
    intro π r
    rw [intervalIntegral.integral_mul_const, hint_wt]
    have hB2 : (β l) ^ 2 ≠ 0 := pow_ne_zero 2 hB_pos.ne'
    field_simp [hB2]
  have hint_abs : ∀ (π : Equiv.Perm (X l)) (r : Fin 4 → X l),
      IntervalIntegrable
        (fun Δ => (β l - Δ) * |unforcedLaw2_gap l (β l) Δ π r - prodRef2 l (β l) π r|)
        MeasureTheory.volume 0 (β l) := fun π r =>
    ((continuous_const.sub continuous_id).mul
      (((continuous_unforcedLaw2_gap l (β l) π r).sub continuous_const).abs)).intervalIntegrable 0 (β l)
  have hterm_le : ∀ (π : Equiv.Perm (X l)) (r : Fin 4 → X l),
      |unforcedLaw2 l (β l) π r - prodRef2 l (β l) π r| ≤
      (2 / (β l) ^ 2) * ∫ Δ in (0 : ℝ)..(β l),
        (β l - Δ) * |unforcedLaw2_gap l (β l) Δ π r - prodRef2 l (β l) π r| := by
    intro π r
    unfold unforcedLaw2
    conv_lhs => rw [hprod_eq π r]
    have hint1 : IntervalIntegrable
        (fun Δ => (β l - Δ) * unforcedLaw2_gap l (β l) Δ π r) MeasureTheory.volume 0 (β l) :=
      ((continuous_const.sub continuous_id).mul (continuous_unforcedLaw2_gap l (β l) π r)).intervalIntegrable 0 (β l)
    have hint2 : IntervalIntegrable
        (fun Δ => (β l - Δ) * prodRef2 l (β l) π r) MeasureTheory.volume 0 (β l) :=
      ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 (β l)
    rw [← mul_sub, ← intervalIntegral.integral_sub hint1 hint2, abs_mul,
      abs_of_pos (show 0 < 2 / (β l) ^ 2 by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hrew : (fun Δ => (β l - Δ) * unforcedLaw2_gap l (β l) Δ π r -
          (β l - Δ) * prodRef2 l (β l) π r) =
        fun Δ => (β l - Δ) * (unforcedLaw2_gap l (β l) Δ π r - prodRef2 l (β l) π r) := by
      funext Δ; ring
    rw [hrew]
    refine (intervalIntegral.abs_integral_le_integral_abs hB_nn).trans ?_
    have hint_a : IntervalIntegrable
        (fun Δ => |(β l - Δ) * (unforcedLaw2_gap l (β l) Δ π r - prodRef2 l (β l) π r)|)
        MeasureTheory.volume 0 (β l) :=
      (((continuous_const.sub continuous_id).mul
        ((continuous_unforcedLaw2_gap l (β l) π r).sub continuous_const)).abs).intervalIntegrable 0 (β l)
    refine intervalIntegral.integral_mono_on hB_nn hint_a (hint_abs π r) fun Δ hΔ => ?_
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hΔ.2)]
  have hsum_le : (∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l,
        |unforcedLaw2 l (β l) π r - prodRef2 l (β l) π r|) ≤
      (2 / (β l) ^ 2) * ∫ Δ in (0 : ℝ)..(β l),
        (β l - Δ) * (∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l,
          |unforcedLaw2_gap l (β l) Δ π r - prodRef2 l (β l) π r|) := by
    calc (∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l,
            |unforcedLaw2 l (β l) π r - prodRef2 l (β l) π r|)
        ≤ ∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l,
            (2 / (β l) ^ 2) * ∫ Δ in (0 : ℝ)..(β l),
              (β l - Δ) * |unforcedLaw2_gap l (β l) Δ π r - prodRef2 l (β l) π r| :=
          Finset.sum_le_sum fun π _ => Finset.sum_le_sum fun r _ => hterm_le π r
      _ = (2 / (β l) ^ 2) * ∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l,
            ∫ Δ in (0 : ℝ)..(β l),
              (β l - Δ) * |unforcedLaw2_gap l (β l) Δ π r - prodRef2 l (β l) π r| := by
          simp_rw [← Finset.mul_sum]
      _ = (2 / (β l) ^ 2) * ∫ Δ in (0 : ℝ)..(β l),
            ∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l,
              (β l - Δ) * |unforcedLaw2_gap l (β l) Δ π r - prodRef2 l (β l) π r| := by
          congr 1
          have hinner : ∀ π : Equiv.Perm (X l),
              (∑ r : Fin 4 → X l, ∫ Δ in (0 : ℝ)..(β l),
                (β l - Δ) * |unforcedLaw2_gap l (β l) Δ π r - prodRef2 l (β l) π r|) =
              ∫ Δ in (0 : ℝ)..(β l), ∑ r : Fin 4 → X l,
                (β l - Δ) * |unforcedLaw2_gap l (β l) Δ π r - prodRef2 l (β l) π r| := fun π =>
            (intervalIntegral_sum_fun Finset.univ _ 0 (β l) fun r _ => hint_abs π r).symm
          simp_rw [hinner]
          exact (intervalIntegral_sum_fun Finset.univ _ 0 (β l) fun π _ =>
            intervalIntegrable_sum_fun Finset.univ _ 0 (β l) fun r _ => hint_abs π r).symm
      _ = (2 / (β l) ^ 2) * ∫ Δ in (0 : ℝ)..(β l),
            (β l - Δ) * (∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l,
              |unforcedLaw2_gap l (β l) Δ π r - prodRef2 l (β l) π r|) := by
          congr 1
          refine intervalIntegral.integral_congr fun Δ _ => ?_
          simp_rw [← Finset.mul_sum]
  have hint_lhs : IntervalIntegrable
      (fun Δ => (β l - Δ) * (∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l,
        |unforcedLaw2_gap l (β l) Δ π r - prodRef2 l (β l) π r|))
      MeasureTheory.volume 0 (β l) := by
    have hrew : (fun Δ => (β l - Δ) * (∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l,
          |unforcedLaw2_gap l (β l) Δ π r - prodRef2 l (β l) π r|)) =
        fun Δ => ∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l,
          (β l - Δ) * |unforcedLaw2_gap l (β l) Δ π r - prodRef2 l (β l) π r| := by
      funext Δ; simp_rw [Finset.mul_sum]
    rw [hrew]
    exact intervalIntegrable_sum_fun Finset.univ _ 0 (β l) fun π _ =>
      intervalIntegrable_sum_fun Finset.univ _ 0 (β l) fun r _ => hint_abs π r
  have hint_rhs : IntervalIntegrable (fun Δ => (β l - Δ) * (ε / 2)) MeasureTheory.volume 0 (β l) :=
    ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 (β l)
  have hint_bd :
      (∫ Δ in (0 : ℝ)..(β l),
        (β l - Δ) * (∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l,
          |unforcedLaw2_gap l (β l) Δ π r - prodRef2 l (β l) π r|)) ≤
      ∫ Δ in (0 : ℝ)..(β l), (β l - Δ) * (ε / 2) :=
    intervalIntegral.integral_mono_on hB_nn hint_lhs hint_rhs fun Δ hΔ =>
      mul_le_mul_of_nonneg_left (hL0 l hl Δ hΔ).le (sub_nonneg.mpr hΔ.2)
  have heval_rhs : (2 / (β l) ^ 2) * ∫ Δ in (0 : ℝ)..(β l), (β l - Δ) * (ε / 2) = ε / 2 := by
    rw [intervalIntegral.integral_mul_const, hint_wt]
    have hB2 : (β l) ^ 2 ≠ 0 := pow_ne_zero 2 hB_pos.ne'
    field_simp [hB2]
  have hbound : (∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l,
      |unforcedLaw2 l (β l) π r - prodRef2 l (β l) π r|) ≤ ε / 2 :=
    hsum_le.trans ((mul_le_mul_of_nonneg_left hint_bd (by positivity)).trans_eq heval_rhs)
  linarith

/-! ### Part 5: Forced TV decoupling for m = 1 and m = 2 -/

private lemma goodRoots_mul_swap_imp {l : ℕ} (K : ℕ) (π : Equiv.Perm (X l)) (r : Fin 2 → X l)
    (hg : goodRoots K π r) :
    goodRoots K (π * Equiv.swap (r 0) (r 1)) r := by
  let τ := π * Equiv.swap (r 0) (r 1)
  have hpow : ∀ d : ℕ, 1 ≤ d → d ≤ 2 * K →
      (τ ^ d) (r 0) = (π ^ d) (r 1) ∧ (τ ^ d) (r 1) = (π ^ d) (r 0) := by
    intro d
    induction d with
    | zero => intro h1; omega
    | succ d ih =>
      intro hd1 hd2
      cases d with
      | zero =>
        change (τ ^ 1) (r 0) = (π ^ 1) (r 1) ∧ (τ ^ 1) (r 1) = (π ^ 1) (r 0)
        simp [τ]
      | succ m =>
        have ih' := ih (by omega) (by omega)
        have hne00 : (π ^ (m + 1)) (r 1) ≠ r 0 := hg.2 1 0 (m + 1) (by omega) (by omega)
        have hne01 : (π ^ (m + 1)) (r 1) ≠ r 1 := hg.2 1 1 (m + 1) (by omega) (by omega)
        have hne10 : (π ^ (m + 1)) (r 0) ≠ r 0 := hg.2 0 0 (m + 1) (by omega) (by omega)
        have hne11 : (π ^ (m + 1)) (r 0) ≠ r 1 := hg.2 0 1 (m + 1) (by omega) (by omega)
        constructor
        · rw [pow_succ', Equiv.Perm.mul_apply, ih'.1]
          change π (Equiv.swap (r 0) (r 1) ((π ^ (m + 1)) (r 1))) = (π ^ (m + 2)) (r 1)
          rw [Equiv.swap_apply_of_ne_of_ne hne00 hne01, ← Equiv.Perm.mul_apply, ← pow_succ']
        · rw [pow_succ', Equiv.Perm.mul_apply, ih'.2]
          change π (Equiv.swap (r 0) (r 1) ((π ^ (m + 1)) (r 0))) = (π ^ (m + 2)) (r 0)
          rw [Equiv.swap_apply_of_ne_of_ne hne10 hne11, ← Equiv.Perm.mul_apply, ← pow_succ']
  refine ⟨hg.1, fun i j d hd1 hd2 => ?_⟩
  have h := hpow d hd1 hd2
  fin_cases i
  · change (τ ^ d) (r 0) ≠ r j
    rw [h.1]
    exact hg.2 1 j d hd1 hd2
  · change (τ ^ d) (r 1) ≠ r j
    rw [h.2]
    exact hg.2 0 j d hd1 hd2

private lemma goodRoots_mul_swap_iff {l : ℕ} (K : ℕ) (π : Equiv.Perm (X l)) (r : Fin 2 → X l) :
    goodRoots K (π * Equiv.swap (r 0) (r 1)) r ↔ goodRoots K π r := by
  refine ⟨fun h => ?_, goodRoots_mul_swap_imp K π r⟩
  have h2 := goodRoots_mul_swap_imp K (π * Equiv.swap (r 0) (r 1)) r h
  rwa [mul_assoc, Equiv.swap_mul_self, mul_one] at h2

private lemma len_mul_swap_of_short {l : ℕ} (K : ℕ) (π : Equiv.Perm (X l)) (r : Fin 2 → X l)
    (hg : goodRoots K π r) (z : X l) (hz : len π z ≤ K) :
    len (π * Equiv.swap (r 0) (r 1)) z = len π z := by
  have havoid : ∀ d : ℕ, (π ^ d) z ≠ r 0 ∧ (π ^ d) z ≠ r 1 := by
    intro d
    constructor <;> intro h
    · have hsc : π.SameCycle z (r 0) := ⟨(d : ℤ), by simpa using h⟩
      have hlen_eq : len π (r 0) = len π z := by
        rw [len_eq_minimalPeriod, len_eq_minimalPeriod]
        exact (perm_minimalPeriod_of_sameCycle π hsc).symm
      have hp_pos : 1 ≤ len π (r 0) := len_pos π (r 0)
      have hp_le : len π (r 0) ≤ 2 * K := by omega
      have hper : (π ^ (len π (r 0))) (r 0) = r 0 := by
        rw [len_eq_minimalPeriod, Equiv.Perm.coe_pow]
        exact Function.iterate_minimalPeriod (f := ⇑π) (x := r 0)
      exact hg.2 0 0 (len π (r 0)) hp_pos hp_le hper
    · have hsc : π.SameCycle z (r 1) := ⟨(d : ℤ), by simpa using h⟩
      have hlen_eq : len π (r 1) = len π z := by
        rw [len_eq_minimalPeriod, len_eq_minimalPeriod]
        exact (perm_minimalPeriod_of_sameCycle π hsc).symm
      have hp_pos : 1 ≤ len π (r 1) := len_pos π (r 1)
      have hp_le : len π (r 1) ≤ 2 * K := by omega
      have hper : (π ^ (len π (r 1))) (r 1) = r 1 := by
        rw [len_eq_minimalPeriod, Equiv.Perm.coe_pow]
        exact Function.iterate_minimalPeriod (f := ⇑π) (x := r 1)
      exact hg.2 1 1 (len π (r 1)) hp_pos hp_le hper
  have hpow : ∀ d : ℕ, ((π * Equiv.swap (r 0) (r 1)) ^ d) z = (π ^ d) z := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne (havoid d).1 (havoid d).2, pow_succ', Equiv.Perm.mul_apply]
  unfold len
  simp_rw [hpow]

private lemma shortCycleCount_mul_swap_of_goodRoots {l : ℕ} (K : ℕ) (π : Equiv.Perm (X l))
    (r : Fin 2 → X l) (hg : goodRoots K π r) (k : ℕ) (hk : k ≤ K) :
    shortCycleCount l k (π * Equiv.swap (r 0) (r 1)) = shortCycleCount l k π := by
  unfold shortCycleCount
  by_cases hk0 : k = 0
  · simp [hk0]
  · simp only [hk0, ite_false]
    congr 2
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hg' : goodRoots K (π * Equiv.swap (r 0) (r 1)) r := (goodRoots_mul_swap_iff K π r).mpr hg
    constructor
    · intro h
      have h1 := len_mul_swap_of_short K (π * Equiv.swap (r 0) (r 1)) r hg' z (by omega)
      rw [mul_assoc, Equiv.swap_mul_self, mul_one] at h1
      rw [h1, h]
    · intro h
      rw [len_mul_swap_of_short K π r hg z (by omega), h]

private lemma two_zpow_cycCount_mul_swap_le {l : ℕ} (π : Equiv.Perm (X l)) (x y : X l) :
    (2 : ℝ) ^ ((cycCount π : ℤ) - (cycCount (π * Equiv.swap x y) : ℤ)) ≤ 2 := by
  by_cases hxy : x = y
  · subst hxy
    have hsw : Equiv.swap x x = (1 : Equiv.Perm (X l)) := Equiv.swap_self x
    rw [hsw, mul_one, sub_self, zpow_zero]
    norm_num
  · have h := cycCount_mul_swap π hxy
    by_cases hsc : π.SameCycle x y
    · have hc := h.1 hsc
      have hexp : (cycCount π : ℤ) - (cycCount (π * Equiv.swap x y) : ℤ) = -1 := by omega
      rw [hexp]
      norm_num
    · have hc := h.2 hsc
      have hexp : (cycCount π : ℤ) - (cycCount (π * Equiv.swap x y) : ℤ) = 1 := by omega
      rw [hexp]
      norm_num

private lemma two_zpow_mul_Q2_prob (l : ℕ) (π : Equiv.Perm (X l)) (x y : X l) :
    (2 : ℝ) ^ ((cycCount π : ℤ) - (cycCount (π * Equiv.swap x y) : ℤ)) *
      Q2_prob l (π * Equiv.swap x y) = Q2_prob l π := by
  unfold Q2_prob
  rw [wt0_eq_two_pow_cyc, wt0_eq_two_pow_cyc, ← zpow_natCast (2 : ℝ), ← zpow_natCast (2 : ℝ)]
  rw [mul_div_assoc', ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), sub_add_cancel]

private lemma badRoots_uniform_fraction_le (K l : ℕ) (π : Equiv.Perm (X l)) :
    (1 / (V l : ℝ) ^ 2) * (∑ r : Fin 2 → X l, if ¬ goodRoots K π r then (1 : ℝ) else 0) ≤
    (4 * (K : ℝ) + 1) / (V l : ℝ) + 2 * shortCycleMass l (2 * K) π := by
  have hpt : ∀ r : Fin 2 → X l,
      (if ¬ goodRoots K π r then (1 : ℝ) else 0) ≤
      (if r 0 = r 1 then (1 : ℝ) else 0) +
      (∑ d ∈ Finset.Icc 1 (2 * K), if (π ^ d) (r 0) = r 1 then (1 : ℝ) else 0) +
      (∑ d ∈ Finset.Icc 1 (2 * K), if (π ^ d) (r 1) = r 0 then (1 : ℝ) else 0) +
      (if len π (r 0) ≤ 2 * K then (1 : ℝ) else 0) +
      (if len π (r 1) ≤ 2 * K then (1 : ℝ) else 0) := by
    intro r
    have hnn1 : 0 ≤ if r 0 = r 1 then (1 : ℝ) else 0 := by split_ifs <;> norm_num
    have hnn2 : 0 ≤ ∑ d ∈ Finset.Icc 1 (2 * K), if (π ^ d) (r 0) = r 1 then (1 : ℝ) else 0 :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have hnn3 : 0 ≤ ∑ d ∈ Finset.Icc 1 (2 * K), if (π ^ d) (r 1) = r 0 then (1 : ℝ) else 0 :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have hnn4 : 0 ≤ if len π (r 0) ≤ 2 * K then (1 : ℝ) else 0 := by split_ifs <;> norm_num
    have hnn5 : 0 ≤ if len π (r 1) ≤ 2 * K then (1 : ℝ) else 0 := by split_ifs <;> norm_num
    by_cases hg : goodRoots K π r
    · simp only [hg, not_true_eq_false, ite_false]; linarith
    · simp only [hg, not_false_eq_true, ite_true]
      by_cases heq : r 0 = r 1
      · have h1 : (if r 0 = r 1 then (1 : ℝ) else 0) = 1 := by split_ifs; rfl
        rw [h1]; linarith
      · have hinj : Function.Injective r := by
          intro i j hij
          fin_cases i <;> fin_cases j
          · rfl
          · exact absurd hij heq
          · exact absurd hij.symm heq
          · rfl
        have hex : ∃ i j : Fin 2, ∃ d : ℕ, 1 ≤ d ∧ d ≤ 2 * K ∧ (π ^ d) (r i) = r j := by
          by_contra hall; push Not at hall; exact hg ⟨hinj, hall⟩
        obtain ⟨i, j, d, hd1, hd2, hd_eq⟩ := hex
        have hd_mem : d ∈ Finset.Icc 1 (2 * K) := Finset.mem_Icc.mpr ⟨hd1, hd2⟩
        fin_cases i <;> fin_cases j <;> dsimp only at hd_eq
        · have hl : len π (r 0) ≤ 2 * K := by
            rw [len_eq_minimalPeriod]
            have hpt0 : Function.IsPeriodicPt (⇑π) d (r 0) := by
              change (⇑π)^[d] (r 0) = r 0
              rwa [← Equiv.Perm.coe_pow]
            exact (Nat.le_of_dvd (by omega) hpt0.minimalPeriod_dvd).trans hd2
          simp only [hl, ite_true]; linarith
        · have hle2 : (1 : ℝ) ≤ ∑ d' ∈ Finset.Icc 1 (2 * K),
              if (π ^ d') (r 0) = r 1 then (1 : ℝ) else 0 := by
            calc (1 : ℝ)
                = if (π ^ d) (r 0) = r 1 then (1 : ℝ) else 0 := by
                    split_ifs with h
                    · rfl
                    · exact absurd hd_eq h
              _ ≤ _ := Finset.single_le_sum
                  (f := fun d' : ℕ => if (π ^ d') (r 0) = r 1 then (1 : ℝ) else 0)
                  (fun _ _ => by split_ifs <;> norm_num) hd_mem
          linarith
        · have hle3 : (1 : ℝ) ≤ ∑ d' ∈ Finset.Icc 1 (2 * K),
              if (π ^ d') (r 1) = r 0 then (1 : ℝ) else 0 := by
            calc (1 : ℝ)
                = if (π ^ d) (r 1) = r 0 then (1 : ℝ) else 0 := by
                    split_ifs with h
                    · rfl
                    · exact absurd hd_eq h
              _ ≤ _ := Finset.single_le_sum
                  (f := fun d' : ℕ => if (π ^ d') (r 1) = r 0 then (1 : ℝ) else 0)
                  (fun _ _ => by split_ifs <;> norm_num) hd_mem
          linarith
        · have hl : len π (r 1) ≤ 2 * K := by
            rw [len_eq_minimalPeriod]
            have hpt1 : Function.IsPeriodicPt (⇑π) d (r 1) := by
              change (⇑π)^[d] (r 1) = r 1
              rwa [← Equiv.Perm.coe_pow]
            exact (Nat.le_of_dvd (by omega) hpt1.minimalPeriod_dvd).trans hd2
          simp only [hl, ite_true]; linarith
  have hsum := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hpt r
  simp_rw [Finset.sum_add_distrib] at hsum
  let eqv2 : (X l × X l) ≃ (Fin 2 → X l) :=
    { toFun := fun p => ![p.1, p.2]
      invFun := fun r => (r 0, r 1)
      left_inv := fun _ => rfl
      right_inv := fun r => by funext i; fin_cases i <;> rfl }
  have hgraph : ∀ f : X l → X l,
      (∑ r : Fin 2 → X l, if f (r 0) = r 1 then (1 : ℝ) else 0) = (V l : ℝ) := by
    intro f
    rw [← Fintype.sum_equiv eqv2 _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have hinner : ∀ x : X l, (∑ y : X l, if f x = y then (1 : ℝ) else 0) = 1 := fun x => by
      simp
    simp_rw [show ∀ x y : X l, (eqv2 (x, y) 0) = x from fun _ _ => rfl,
      show ∀ x y : X l, (eqv2 (x, y) 1) = y from fun _ _ => rfl, hinner]
    rw [Finset.sum_const, Finset.card_univ, card_X l, nsmul_eq_mul, mul_one]
  have hgraph' : ∀ f : X l → X l,
      (∑ r : Fin 2 → X l, if f (r 1) = r 0 then (1 : ℝ) else 0) = (V l : ℝ) := by
    intro f
    rw [← Fintype.sum_equiv eqv2 _ _ (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_comm]
    have hinner : ∀ y : X l, (∑ x : X l, if f y = x then (1 : ℝ) else 0) = 1 := fun y => by
      simp
    simp_rw [show ∀ x y : X l, (eqv2 (x, y) 0) = x from fun _ _ => rfl,
      show ∀ x y : X l, (eqv2 (x, y) 1) = y from fun _ _ => rfl, hinner]
    rw [Finset.sum_const, Finset.card_univ, card_X l, nsmul_eq_mul, mul_one]
  have ht1 : (∑ r : Fin 2 → X l, if r 0 = r 1 then (1 : ℝ) else 0) = (V l : ℝ) :=
    hgraph id
  have ht2 : (∑ r : Fin 2 → X l, ∑ d ∈ Finset.Icc 1 (2 * K),
      if (π ^ d) (r 0) = r 1 then (1 : ℝ) else 0) = 2 * (K : ℝ) * (V l : ℝ) := by
    rw [Finset.sum_comm]
    simp_rw [fun d => hgraph (⇑(π ^ d))]
    rw [Finset.sum_const, Nat.card_Icc, show 2 * K + 1 - 1 = 2 * K by omega, nsmul_eq_mul]
    push_cast; ring
  have ht3 : (∑ r : Fin 2 → X l, ∑ d ∈ Finset.Icc 1 (2 * K),
      if (π ^ d) (r 1) = r 0 then (1 : ℝ) else 0) = 2 * (K : ℝ) * (V l : ℝ) := by
    rw [Finset.sum_comm]
    simp_rw [fun d => hgraph' (⇑(π ^ d))]
    rw [Finset.sum_const, Nat.card_Icc, show 2 * K + 1 - 1 = 2 * K by omega, nsmul_eq_mul]
    push_cast; ring
  have ht4 : (∑ r : Fin 2 → X l, if len π (r 0) ≤ 2 * K then (1 : ℝ) else 0) =
      (V l : ℝ) ^ 2 * shortCycleMass l (2 * K) π := by
    rw [← Fintype.sum_equiv eqv2 _ _ (fun _ => rfl), Fintype.sum_prod_type]
    simp_rw [show ∀ x y : X l, (eqv2 (x, y) 0) = x from fun _ _ => rfl]
    simp only [Finset.sum_const, Finset.card_univ, card_X l, nsmul_eq_mul, ← Finset.mul_sum]
    unfold shortCycleMass
    have hV : (V l : ℝ) ≠ 0 := by exact_mod_cast (V_pos l).ne'
    field_simp [hV]
  have ht5 : (∑ r : Fin 2 → X l, if len π (r 1) ≤ 2 * K then (1 : ℝ) else 0) =
      (V l : ℝ) ^ 2 * shortCycleMass l (2 * K) π := by
    rw [← Fintype.sum_equiv eqv2 _ _ (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [show ∀ x y : X l, (eqv2 (x, y) 1) = y from fun _ _ => rfl]
    simp only [Finset.sum_const, Finset.card_univ, card_X l, nsmul_eq_mul, ← Finset.mul_sum]
    unfold shortCycleMass
    have hV : (V l : ℝ) ≠ 0 := by exact_mod_cast (V_pos l).ne'
    field_simp [hV]
  rw [ht1, ht2, ht3, ht4, ht5] at hsum
  have hV : (0 : ℝ) < (V l : ℝ) := by exact_mod_cast V_pos l
  calc (1 / (V l : ℝ) ^ 2) * (∑ r : Fin 2 → X l, if ¬ goodRoots K π r then (1 : ℝ) else 0)
      ≤ (1 / (V l : ℝ) ^ 2) *
          ((V l : ℝ) + 2 * (K : ℝ) * (V l : ℝ) + 2 * (K : ℝ) * (V l : ℝ) +
            (V l : ℝ) ^ 2 * shortCycleMass l (2 * K) π +
            (V l : ℝ) ^ 2 * shortCycleMass l (2 * K) π) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (4 * (K : ℝ) + 1) / (V l : ℝ) + 2 * shortCycleMass l (2 * K) π := by
        field_simp [hV.ne']; ring

private lemma forced_prodRef1_tv_le (l K : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (h : Equiv.Perm (X l) → ℝ) (hh_nn : ∀ π, 0 ≤ h π)
    (hh_short : ∀ π₁ π₂, (∀ k ≤ K, shortCycleCount l k π₁ = shortCycleCount l k π₂) →
      h π₁ = h π₂) :
    (∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
      |(2 : ℝ) ^ ((cycCount π : ℤ) - (cycCount (π * Equiv.swap (r 0) (r 1)) : ℤ)) *
          prodRef1 l B (π * Equiv.swap (r 0) (r 1)) r -
        prodRef1 l B π r|) ≤
    6 * (∑ π : Equiv.Perm (X l), |Ferro_conj l B π - h π * Q2_prob l π|) +
    3 * ((4 * (K : ℝ) + 1) / (V l : ℝ) + 2 * av0 l B (shortCycleMass l (2 * K))) := by
  let ν : Equiv.Perm (X l) → (Fin 2 → X l) → ℝ :=
    fun π _ => h π * Q2_prob l π / (V l : ℝ) ^ 2
  let w : Equiv.Perm (X l) → (Fin 2 → X l) → ℝ :=
    fun π r => (2 : ℝ) ^ ((cycCount π : ℤ) - (cycCount (π * Equiv.swap (r 0) (r 1)) : ℤ))
  have hV2 : (V l : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast (V_pos l).ne')
  have htri : ∀ (π : Equiv.Perm (X l)) (r : Fin 2 → X l),
      |w π r * prodRef1 l B (π * Equiv.swap (r 0) (r 1)) r - prodRef1 l B π r| ≤
      |w π r * (prodRef1 l B (π * Equiv.swap (r 0) (r 1)) r -
        ν (π * Equiv.swap (r 0) (r 1)) r)| +
      |w π r * ν (π * Equiv.swap (r 0) (r 1)) r - ν π r| +
      |ν π r - prodRef1 l B π r| := by
    intro π r
    have hsp : w π r * prodRef1 l B (π * Equiv.swap (r 0) (r 1)) r - prodRef1 l B π r =
        (w π r * (prodRef1 l B (π * Equiv.swap (r 0) (r 1)) r -
          ν (π * Equiv.swap (r 0) (r 1)) r)) +
        (w π r * ν (π * Equiv.swap (r 0) (r 1)) r - ν π r) +
        (ν π r - prodRef1 l B π r) := by ring
    rw [hsp]
    exact abs_add3_le _ _ _
  have hsum := Finset.sum_le_sum fun π (_ : π ∈ Finset.univ) =>
    Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => htri π r
  simp_rw [Finset.sum_add_distrib] at hsum
  have hpartC : (∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l, |ν π r - prodRef1 l B π r|) =
      ∑ π : Equiv.Perm (X l), |Ferro_conj l B π - h π * Q2_prob l π| := by
    refine Finset.sum_congr rfl fun π _ => ?_
    have hconst : ∀ r : Fin 2 → X l, |ν π r - prodRef1 l B π r| =
        |Ferro_conj l B π - h π * Q2_prob l π| / (V l : ℝ) ^ 2 := by
      intro r
      dsimp only [ν]; unfold prodRef1
      rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (V l : ℝ) ^ 2), abs_sub_comm]
    simp_rw [hconst]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, card_X l,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, mul_div_cancel₀ _ hV2]
  have hpartA : (∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
      |w π r * (prodRef1 l B (π * Equiv.swap (r 0) (r 1)) r -
        ν (π * Equiv.swap (r 0) (r 1)) r)|) ≤
      2 * ∑ π : Equiv.Perm (X l), |Ferro_conj l B π - h π * Q2_prob l π| := by
    have h1 : (∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
        |w π r * (prodRef1 l B (π * Equiv.swap (r 0) (r 1)) r -
          ν (π * Equiv.swap (r 0) (r 1)) r)|) ≤
        2 * ∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
          |prodRef1 l B (π * Equiv.swap (r 0) (r 1)) r -
            ν (π * Equiv.swap (r 0) (r 1)) r| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun π _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ => ?_
      rw [abs_mul, abs_of_pos (by dsimp only [w]; positivity)]
      exact mul_le_mul_of_nonneg_right (two_zpow_cycCount_mul_swap_le π (r 0) (r 1))
        (abs_nonneg _)
    have h2 : (∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
        |prodRef1 l B (π * Equiv.swap (r 0) (r 1)) r -
          ν (π * Equiv.swap (r 0) (r 1)) r|) =
        ∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l, |ν π r - prodRef1 l B π r| := by
      rw [Finset.sum_comm]
      have hin : ∀ r : Fin 2 → X l,
          (∑ π : Equiv.Perm (X l),
            |prodRef1 l B (π * Equiv.swap (r 0) (r 1)) r -
              ν (π * Equiv.swap (r 0) (r 1)) r|) =
          ∑ π0 : Equiv.Perm (X l), |ν π0 r - prodRef1 l B π0 r| := fun r =>
        Fintype.sum_equiv (Equiv.mulRight (Equiv.swap (r 0) (r 1))) _ _ fun π => abs_sub_comm _ _
      simp_rw [hin]
      rw [Finset.sum_comm]
    linarith [h1, h2, hpartC]
  let termA : ℝ := ∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
    if ¬ goodRoots K π r then h π * Q2_prob l π / (V l : ℝ) ^ 2 else 0
  have hpartB : (∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
      |w π r * ν (π * Equiv.swap (r 0) (r 1)) r - ν π r|) ≤ 3 * termA := by
    have hterm_eq : ∀ (π : Equiv.Perm (X l)) (r : Fin 2 → X l),
        w π r * ν (π * Equiv.swap (r 0) (r 1)) r =
          h (π * Equiv.swap (r 0) (r 1)) * Q2_prob l π / (V l : ℝ) ^ 2 := by
      intro π r
      dsimp only [w, ν]
      rw [mul_div_assoc', mul_left_comm (2 ^ _), two_zpow_mul_Q2_prob l π (r 0) (r 1)]
    have hptB : ∀ (π : Equiv.Perm (X l)) (r : Fin 2 → X l),
        |w π r * ν (π * Equiv.swap (r 0) (r 1)) r - ν π r| ≤
        (if ¬ goodRoots K π r then h π * Q2_prob l π / (V l : ℝ) ^ 2 else 0) +
        (if ¬ goodRoots K π r
          then 2 * (h (π * Equiv.swap (r 0) (r 1)) * Q2_prob l (π * Equiv.swap (r 0) (r 1)) /
            (V l : ℝ) ^ 2) else 0) := by
      intro π r
      by_cases hg : goodRoots K π r
      · have hh_eq : h (π * Equiv.swap (r 0) (r 1)) = h π :=
          hh_short _ _ fun k hk => shortCycleCount_mul_swap_of_goodRoots K π r hg k hk
        rw [hterm_eq, hh_eq]
        simp [ν, hg]
      · simp only [hg, not_false_eq_true, ite_true]
        have ha : 0 ≤ w π r * ν (π * Equiv.swap (r 0) (r 1)) r :=
          mul_nonneg (by dsimp only [w]; positivity)
            (div_nonneg (mul_nonneg (hh_nn _) (Q2_prob_nonneg l _)) (sq_nonneg _))
        have hb : 0 ≤ ν π r :=
          div_nonneg (mul_nonneg (hh_nn _) (Q2_prob_nonneg l _)) (sq_nonneg _)
        have h1 : |w π r * ν (π * Equiv.swap (r 0) (r 1)) r - ν π r| ≤
            w π r * ν (π * Equiv.swap (r 0) (r 1)) r + ν π r := by
          rw [abs_le]; constructor <;> linarith
        have h2 : w π r * ν (π * Equiv.swap (r 0) (r 1)) r ≤
            2 * ν (π * Equiv.swap (r 0) (r 1)) r :=
          mul_le_mul_of_nonneg_right (two_zpow_cycCount_mul_swap_le π (r 0) (r 1))
            (div_nonneg (mul_nonneg (hh_nn _) (Q2_prob_nonneg l _)) (sq_nonneg _))
        dsimp only [ν] at h1 h2
        linarith
    have hsumB := Finset.sum_le_sum fun π (_ : π ∈ Finset.univ) =>
      Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hptB π r
    simp_rw [Finset.sum_add_distrib] at hsumB
    have hswapB :
        (∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
          if ¬ goodRoots K π r
          then 2 * (h (π * Equiv.swap (r 0) (r 1)) * Q2_prob l (π * Equiv.swap (r 0) (r 1)) /
            (V l : ℝ) ^ 2) else 0) = 2 * termA := by
      rw [Finset.sum_comm]
      have hinner : ∀ r : Fin 2 → X l,
          (∑ π : Equiv.Perm (X l),
            if ¬ goodRoots K π r
            then 2 * (h (π * Equiv.swap (r 0) (r 1)) * Q2_prob l (π * Equiv.swap (r 0) (r 1)) /
              (V l : ℝ) ^ 2) else 0) =
          2 * ∑ π0 : Equiv.Perm (X l),
            if ¬ goodRoots K π0 r then h π0 * Q2_prob l π0 / (V l : ℝ) ^ 2 else 0 := by
        intro r
        rw [Finset.mul_sum]
        refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap (r 0) (r 1))) _ _ fun π => ?_
        change (if ¬ goodRoots K π r
            then 2 * (h (π * Equiv.swap (r 0) (r 1)) * Q2_prob l (π * Equiv.swap (r 0) (r 1)) /
              (V l : ℝ) ^ 2) else 0) =
          2 * (if ¬ goodRoots K (π * Equiv.swap (r 0) (r 1)) r
            then h (π * Equiv.swap (r 0) (r 1)) * Q2_prob l (π * Equiv.swap (r 0) (r 1)) /
              (V l : ℝ) ^ 2 else 0)
        have hiff : (¬ goodRoots K π r) ↔ (¬ goodRoots K (π * Equiv.swap (r 0) (r 1)) r) :=
          not_congr (goodRoots_mul_swap_iff K π r).symm
        by_cases hcond : ¬ goodRoots K π r
        · simp only [hcond, hiff.mp hcond, not_false_eq_true, ite_true]
        · simp only [hcond, mt hiff.mpr hcond, ite_false, mul_zero]
      simp_rw [hinner, ← Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [hswapB] at hsumB
    linarith
  have htermA_le : termA ≤
      (∑ π : Equiv.Perm (X l), |Ferro_conj l B π - h π * Q2_prob l π|) +
      ((4 * (K : ℝ) + 1) / (V l : ℝ) + 2 * av0 l B (shortCycleMass l (2 * K))) := by
    let η : Equiv.Perm (X l) → ℝ := fun π =>
      (1 / (V l : ℝ) ^ 2) * ∑ r : Fin 2 → X l, if ¬ goodRoots K π r then (1 : ℝ) else 0
    have hη_nn : ∀ π, 0 ≤ η π := fun π =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
    have hη_le1 : ∀ π, η π ≤ 1 := fun π => by
      dsimp only [η]
      have hs : (∑ r : Fin 2 → X l, if ¬ goodRoots K π r then (1 : ℝ) else 0) ≤ (V l : ℝ) ^ 2 := by
        calc _ ≤ ∑ _r : Fin 2 → X l, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
          _ = (V l : ℝ) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, card_X l,
                Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow]
      rw [one_div, inv_mul_le_iff₀ (by positivity : (0 : ℝ) < (V l : ℝ) ^ 2)]
      linarith
    have hA_eq : termA = ∑ π : Equiv.Perm (X l), (h π * Q2_prob l π) * η π := by
      dsimp only [termA, η]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hg : ¬ goodRoots K π r
      · simp only [hg, not_false_eq_true, ite_true]; ring
      · simp only [hg, ite_false]; ring
    rw [hA_eq]
    have hdiff : (∑ π : Equiv.Perm (X l), (h π * Q2_prob l π) * η π) -
        (∑ π : Equiv.Perm (X l), Ferro_conj l B π * η π) ≤
        ∑ π : Equiv.Perm (X l), |Ferro_conj l B π - h π * Q2_prob l π| := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun π _ => ?_
      rw [← sub_mul]
      calc (h π * Q2_prob l π - Ferro_conj l B π) * η π
          ≤ |h π * Q2_prob l π - Ferro_conj l B π| * η π :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (hη_nn π)
        _ ≤ |h π * Q2_prob l π - Ferro_conj l B π| * 1 :=
            mul_le_mul_of_nonneg_left (hη_le1 π) (abs_nonneg _)
        _ = |Ferro_conj l B π - h π * Q2_prob l π| := by rw [mul_one, abs_sub_comm]
    have hferro_η : (∑ π : Equiv.Perm (X l), Ferro_conj l B π * η π) ≤
        (4 * (K : ℝ) + 1) / (V l : ℝ) + 2 * av0 l B (shortCycleMass l (2 * K)) := by
      calc (∑ π : Equiv.Perm (X l), Ferro_conj l B π * η π)
          ≤ ∑ π : Equiv.Perm (X l), Ferro_conj l B π *
              ((4 * (K : ℝ) + 1) / (V l : ℝ) + 2 * shortCycleMass l (2 * K) π) :=
            Finset.sum_le_sum fun π _ => mul_le_mul_of_nonneg_left
              (badRoots_uniform_fraction_le K l π) (Ferro_conj_nonneg l hB π)
        _ = ((4 * (K : ℝ) + 1) / (V l : ℝ)) * (∑ π : Equiv.Perm (X l), Ferro_conj l B π) +
            2 * ∑ π : Equiv.Perm (X l), Ferro_conj l B π * shortCycleMass l (2 * K) π := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, mul_left_comm _ (2 : ℝ),
              ← Finset.mul_sum]
            ring
        _ = (4 * (K : ℝ) + 1) / (V l : ℝ) + 2 * av0 l B (shortCycleMass l (2 * K)) := by
            rw [Ferro_conj_sum_eq_one l hB, mul_one,
              Ferro_conj_avg_eq l (shortCycleMass l (2 * K)) (badRoot_shortCycleMass_conj l (2 * K))]
    linarith
  linarith [hsum, hpartA, hpartB, hpartC, htermA_le]

private lemma forced_prodRef1_tv_tendsto
    (β : ℕ → ℝ) (hβ : ∀ l, 0 < β l) (har : Ar β) :
    Tendsto (fun l => ∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
      |(2 : ℝ) ^ ((cycCount π : ℤ) - (cycCount (π * Equiv.swap (r 0) (r 1)) : ℤ)) *
          prodRef1 l (β l) (π * Equiv.swap (r 0) (r 1)) r -
        prodRef1 l (β l) π r|)
      atTop (nhds 0) := by
  obtain ⟨K, hK⟩ := exists_trunc_witness β hβ har
  obtain ⟨h, hh_nn, hh_short, hh_tv⟩ := ferro_short_cycle_density β hβ K hK
  have hnn : ∀ l, 0 ≤ ∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
      |(2 : ℝ) ^ ((cycCount π : ℤ) - (cycCount (π * Equiv.swap (r 0) (r 1)) : ℤ)) *
          prodRef1 l (β l) (π * Equiv.swap (r 0) (r 1)) r -
        prodRef1 l (β l) π r| := fun l =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hle : ∀ l,
      (∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
        |(2 : ℝ) ^ ((cycCount π : ℤ) - (cycCount (π * Equiv.swap (r 0) (r 1)) : ℤ)) *
            prodRef1 l (β l) (π * Equiv.swap (r 0) (r 1)) r -
          prodRef1 l (β l) π r|) ≤
      6 * (∑ π : Equiv.Perm (X l), |Ferro_conj l (β l) π - h l π * Q2_prob l π|) +
      3 * ((4 * (K l : ℝ) + 1) / (V l : ℝ) + 2 * av0 l (β l) (shortCycleMass l (2 * K l))) :=
    fun l => forced_prodRef1_tv_le l (K l) (hβ l).le (h l) (hh_nn l) (hh_short l)
  have hrhs : Tendsto (fun l =>
      6 * (∑ π : Equiv.Perm (X l), |Ferro_conj l (β l) π - h l π * Q2_prob l π|) +
      3 * ((4 * (K l : ℝ) + 1) / (V l : ℝ) + 2 * av0 l (β l) (shortCycleMass l (2 * K l))))
      atTop (nhds 0) := by
    have h1 := hh_tv.const_mul (6 : ℝ)
    have hkv : Tendsto (fun l => (4 * (K l : ℝ) + 1) / (V l : ℝ)) atTop (nhds 0) := by
      have ha : Tendsto (fun l => 4 * ((K l : ℝ) / (V l : ℝ)) + (1 : ℝ) / (V l : ℝ)) atTop (nhds 0) := by
        simpa only [mul_zero, add_zero] using (hK.1.const_mul (4 : ℝ)).add tendsto_inv_V_zero
      refine ha.congr fun l => ?_
      ring
    have h2 := (hkv.add (hK.2.1.const_mul (2 : ℝ))).const_mul (3 : ℝ)
    simpa only [mul_zero, add_zero] using h1.add h2
  exact squeeze_zero hnn hle hrhs

/-- Forced m = 1 total variation decoupling: forcedLaw1 -> Ferro_conj x U_2. -/
theorem forced_tv_decoupling_m1
    (β : ℕ → ℝ) (hβ : ∀ l, 0 < β l) (har : Ar β) :
    Tendsto (fun l => ∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
      |forcedLaw1 l (β l) π r - prodRef1 l (β l) π r|)
      atTop (nhds 0) := by
  have hunf := unforced_tv_decoupling_m1 β hβ har
  have href := forced_prodRef1_tv_tendsto β hβ har
  have hnn : ∀ l, 0 ≤ ∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
      |forcedLaw1 l (β l) π r - prodRef1 l (β l) π r| := fun l =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hle : ∀ l,
      (∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
        |forcedLaw1 l (β l) π r - prodRef1 l (β l) π r|) ≤
      2 * (∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
        |unforcedLaw1 l (β l) π r - prodRef1 l (β l) π r|) +
      (∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
        |(2 : ℝ) ^ ((cycCount π : ℤ) - (cycCount (π * Equiv.swap (r 0) (r 1)) : ℤ)) *
            prodRef1 l (β l) (π * Equiv.swap (r 0) (r 1)) r -
          prodRef1 l (β l) π r|) := by
    intro l
    have htri : ∀ (π : Equiv.Perm (X l)) (r : Fin 2 → X l),
        |forcedLaw1 l (β l) π r - prodRef1 l (β l) π r| ≤
        2 * |unforcedLaw1 l (β l) (π * Equiv.swap (r 0) (r 1)) r -
          prodRef1 l (β l) (π * Equiv.swap (r 0) (r 1)) r| +
        |(2 : ℝ) ^ ((cycCount π : ℤ) - (cycCount (π * Equiv.swap (r 0) (r 1)) : ℤ)) *
            prodRef1 l (β l) (π * Equiv.swap (r 0) (r 1)) r -
          prodRef1 l (β l) π r| := by
      intro π r
      unfold forcedLaw1
      dsimp only
      let w : ℝ := (2 : ℝ) ^ ((cycCount π : ℤ) - (cycCount (π * Equiv.swap (r 0) (r 1)) : ℤ))
      have hsp : w * unforcedLaw1 l (β l) (π * Equiv.swap (r 0) (r 1)) r - prodRef1 l (β l) π r =
          w * (unforcedLaw1 l (β l) (π * Equiv.swap (r 0) (r 1)) r -
            prodRef1 l (β l) (π * Equiv.swap (r 0) (r 1)) r) +
          (w * prodRef1 l (β l) (π * Equiv.swap (r 0) (r 1)) r - prodRef1 l (β l) π r) := by ring
      rw [hsp]
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      rw [abs_mul, abs_of_pos (by dsimp only [w]; positivity)]
      exact mul_le_mul_of_nonneg_right (two_zpow_cycCount_mul_swap_le π (r 0) (r 1)) (abs_nonneg _)
    have hsum := Finset.sum_le_sum fun π (_ : π ∈ Finset.univ) =>
      Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => htri π r
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hbij : (∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
        |unforcedLaw1 l (β l) (π * Equiv.swap (r 0) (r 1)) r -
          prodRef1 l (β l) (π * Equiv.swap (r 0) (r 1)) r|) =
        ∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
          |unforcedLaw1 l (β l) π r - prodRef1 l (β l) π r| := by
      rw [Finset.sum_comm]
      have hinner : ∀ r : Fin 2 → X l,
          (∑ π : Equiv.Perm (X l),
            |unforcedLaw1 l (β l) (π * Equiv.swap (r 0) (r 1)) r -
              prodRef1 l (β l) (π * Equiv.swap (r 0) (r 1)) r|) =
          ∑ π0 : Equiv.Perm (X l), |unforcedLaw1 l (β l) π0 r - prodRef1 l (β l) π0 r| := by
        intro r
        exact Fintype.sum_equiv (Equiv.mulRight (Equiv.swap (r 0) (r 1))) _ _ (fun _ => rfl)
      simp_rw [hinner]
      rw [Finset.sum_comm]
    rw [hbij] at hsum
    exact hsum
  have hrhs : Tendsto (fun l =>
      2 * (∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
        |unforcedLaw1 l (β l) π r - prodRef1 l (β l) π r|) +
      (∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
        |(2 : ℝ) ^ ((cycCount π : ℤ) - (cycCount (π * Equiv.swap (r 0) (r 1)) : ℤ)) *
            prodRef1 l (β l) (π * Equiv.swap (r 0) (r 1)) r -
          prodRef1 l (β l) π r|)) atTop (nhds 0) := by
    simpa only [mul_zero, add_zero] using (hunf.const_mul (2 : ℝ)).add href
  exact squeeze_zero hnn hle hrhs

/-- Forced m = 2 total variation decoupling: forcedLaw2 -> Ferro_conj x U_4. -/
theorem forced_tv_decoupling_m2
    (β : ℕ → ℝ) (hβ : ∀ l, 0 < β l) (har : Ar β) :
    Tendsto (fun l => ∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l,
      |forcedLaw2 l (β l) π r - prodRef2 l (β l) π r|)
      atTop (nhds 0) := by
  have hunf := unforced_tv_decoupling_m2 β hβ har
  have href := forced_prodRef1_tv_tendsto β hβ har
  have hnn : ∀ l, 0 ≤ ∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l,
      |forcedLaw2 l (β l) π r - prodRef2 l (β l) π r| := fun l =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hle : ∀ l,
      (∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l,
        |forcedLaw2 l (β l) π r - prodRef2 l (β l) π r|) ≤
      4 * (∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l,
        |unforcedLaw2 l (β l) π r - prodRef2 l (β l) π r|) +
      3 * (∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
        |(2 : ℝ) ^ ((cycCount π : ℤ) - (cycCount (π * Equiv.swap (r 0) (r 1)) : ℤ)) *
            prodRef1 l (β l) (π * Equiv.swap (r 0) (r 1)) r -
          prodRef1 l (β l) π r|) := by
    intro l
    let eqv4 : ((Fin 2 → X l) × (Fin 2 → X l)) ≃ (Fin 4 → X l) :=
      { toFun := fun p => ![p.1 0, p.1 1, p.2 0, p.2 1]
        invFun := fun r => (![r 0, r 1], ![r 2, r 3])
        left_inv := fun ⟨p, q⟩ => by
          apply Prod.ext
          · funext i; fin_cases i <;> rfl
          · funext i; fin_cases i <;> rfl
        right_inv := fun r => by
          funext i; fin_cases i <;> rfl }
    have hV2 : (V l : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast (V_pos l).ne')
    have htri : ∀ (π : Equiv.Perm (X l)) (r : Fin 4 → X l),
        |forcedLaw2 l (β l) π r - prodRef2 l (β l) π r| ≤
        4 * |unforcedLaw2 l (β l) (π * Equiv.swap (r 0) (r 1) * Equiv.swap (r 2) (r 3)) r -
          prodRef2 l (β l) (π * Equiv.swap (r 0) (r 1) * Equiv.swap (r 2) (r 3)) r| +
        2 * |(2 : ℝ) ^ ((cycCount (π * Equiv.swap (r 0) (r 1)) : ℤ) -
              (cycCount (π * Equiv.swap (r 0) (r 1) * Equiv.swap (r 2) (r 3)) : ℤ)) *
            prodRef2 l (β l) (π * Equiv.swap (r 0) (r 1) * Equiv.swap (r 2) (r 3)) r -
          prodRef2 l (β l) (π * Equiv.swap (r 0) (r 1)) r| +
        |(2 : ℝ) ^ ((cycCount π : ℤ) - (cycCount (π * Equiv.swap (r 0) (r 1)) : ℤ)) *
            prodRef2 l (β l) (π * Equiv.swap (r 0) (r 1)) r -
          prodRef2 l (β l) π r| := by
      intro π r
      unfold forcedLaw2
      dsimp only
      let π1 := π * Equiv.swap (r 0) (r 1)
      let π0 := π1 * Equiv.swap (r 2) (r 3)
      let w1 : ℝ := (2 : ℝ) ^ ((cycCount π : ℤ) - (cycCount π1 : ℤ))
      let w2 : ℝ := (2 : ℝ) ^ ((cycCount π1 : ℤ) - (cycCount π0 : ℤ))
      have hw_prod : (2 : ℝ) ^ ((cycCount π : ℤ) - (cycCount π0 : ℤ)) = w1 * w2 := by
        dsimp only [w1, w2]
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; ring
      have hw1_le : w1 ≤ 2 := two_zpow_cycCount_mul_swap_le π (r 0) (r 1)
      have hw2_le : w2 ≤ 2 := two_zpow_cycCount_mul_swap_le π1 (r 2) (r 3)
      have hw1_pos : 0 < w1 := by dsimp only [w1]; positivity
      have hw2_pos : 0 < w2 := by dsimp only [w2]; positivity
      rw [hw_prod]
      have hsp : w1 * w2 * unforcedLaw2 l (β l) π0 r - prodRef2 l (β l) π r =
          (w1 * w2) * (unforcedLaw2 l (β l) π0 r - prodRef2 l (β l) π0 r) +
          w1 * (w2 * prodRef2 l (β l) π0 r - prodRef2 l (β l) π1 r) +
          (w1 * prodRef2 l (β l) π1 r - prodRef2 l (β l) π r) := by ring
      rw [hsp]
      have hstep := abs_add3_le
        ((w1 * w2) * (unforcedLaw2 l (β l) π0 r - prodRef2 l (β l) π0 r))
        (w1 * (w2 * prodRef2 l (β l) π0 r - prodRef2 l (β l) π1 r))
        (w1 * prodRef2 l (β l) π1 r - prodRef2 l (β l) π r)
      have ha : |(w1 * w2) * (unforcedLaw2 l (β l) π0 r - prodRef2 l (β l) π0 r)| ≤
          4 * |unforcedLaw2 l (β l) π0 r - prodRef2 l (β l) π0 r| := by
        rw [abs_mul, abs_of_pos (mul_pos hw1_pos hw2_pos)]
        exact mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _)
      have hb : |w1 * (w2 * prodRef2 l (β l) π0 r - prodRef2 l (β l) π1 r)| ≤
          2 * |w2 * prodRef2 l (β l) π0 r - prodRef2 l (β l) π1 r| := by
        rw [abs_mul, abs_of_pos hw1_pos]
        exact mul_le_mul_of_nonneg_right hw1_le (abs_nonneg _)
      linarith
    have hsum := Finset.sum_le_sum fun π (_ : π ∈ Finset.univ) =>
      Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => htri π r
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have h1 : (∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l,
        |unforcedLaw2 l (β l) (π * Equiv.swap (r 0) (r 1) * Equiv.swap (r 2) (r 3)) r -
          prodRef2 l (β l) (π * Equiv.swap (r 0) (r 1) * Equiv.swap (r 2) (r 3)) r|) =
        ∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l,
          |unforcedLaw2 l (β l) π r - prodRef2 l (β l) π r| := by
      rw [Finset.sum_comm]
      have hinner : ∀ r : Fin 4 → X l,
          (∑ π : Equiv.Perm (X l),
            |unforcedLaw2 l (β l) (π * Equiv.swap (r 0) (r 1) * Equiv.swap (r 2) (r 3)) r -
              prodRef2 l (β l) (π * Equiv.swap (r 0) (r 1) * Equiv.swap (r 2) (r 3)) r|) =
          ∑ π0 : Equiv.Perm (X l), |unforcedLaw2 l (β l) π0 r - prodRef2 l (β l) π0 r| := by
        intro r
        have hassoc : ∀ π : Equiv.Perm (X l),
            π * Equiv.swap (r 0) (r 1) * Equiv.swap (r 2) (r 3) =
            π * (Equiv.swap (r 0) (r 1) * Equiv.swap (r 2) (r 3)) := fun π => mul_assoc _ _ _
        simp_rw [hassoc]
        exact Fintype.sum_equiv (Equiv.mulRight (Equiv.swap (r 0) (r 1) * Equiv.swap (r 2) (r 3)))
          _ _ (fun _ => rfl)
      simp_rw [hinner]
      rw [Finset.sum_comm]
    have h2 : (∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l,
        |(2 : ℝ) ^ ((cycCount (π * Equiv.swap (r 0) (r 1)) : ℤ) -
              (cycCount (π * Equiv.swap (r 0) (r 1) * Equiv.swap (r 2) (r 3)) : ℤ)) *
            prodRef2 l (β l) (π * Equiv.swap (r 0) (r 1) * Equiv.swap (r 2) (r 3)) r -
          prodRef2 l (β l) (π * Equiv.swap (r 0) (r 1)) r|) =
        ∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
          |(2 : ℝ) ^ ((cycCount π : ℤ) - (cycCount (π * Equiv.swap (r 0) (r 1)) : ℤ)) *
              prodRef1 l (β l) (π * Equiv.swap (r 0) (r 1)) r -
            prodRef1 l (β l) π r| := by
      rw [Finset.sum_comm]
      have hshift : ∀ r : Fin 4 → X l,
          (∑ π : Equiv.Perm (X l),
            |(2 : ℝ) ^ ((cycCount (π * Equiv.swap (r 0) (r 1)) : ℤ) -
                  (cycCount (π * Equiv.swap (r 0) (r 1) * Equiv.swap (r 2) (r 3)) : ℤ)) *
                prodRef2 l (β l) (π * Equiv.swap (r 0) (r 1) * Equiv.swap (r 2) (r 3)) r -
              prodRef2 l (β l) (π * Equiv.swap (r 0) (r 1)) r|) =
          ∑ π1 : Equiv.Perm (X l),
            |(2 : ℝ) ^ ((cycCount π1 : ℤ) - (cycCount (π1 * Equiv.swap (r 2) (r 3)) : ℤ)) *
                prodRef2 l (β l) (π1 * Equiv.swap (r 2) (r 3)) r -
              prodRef2 l (β l) π1 r| := fun r =>
        Fintype.sum_equiv (Equiv.mulRight (Equiv.swap (r 0) (r 1))) _ _ (fun _ => rfl)
      simp_rw [hshift]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [← Fintype.sum_equiv eqv4 _ _ (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r23 _ => ?_
      have hconst : ∀ r01 : Fin 2 → X l,
          |(2 : ℝ) ^ ((cycCount π : ℤ) -
                (cycCount (π * Equiv.swap (eqv4 (r01, r23) 2) (eqv4 (r01, r23) 3)) : ℤ)) *
              prodRef2 l (β l) (π * Equiv.swap (eqv4 (r01, r23) 2) (eqv4 (r01, r23) 3)) (eqv4 (r01, r23)) -
            prodRef2 l (β l) π (eqv4 (r01, r23))| =
          |(2 : ℝ) ^ ((cycCount π : ℤ) - (cycCount (π * Equiv.swap (r23 0) (r23 1)) : ℤ)) *
              prodRef1 l (β l) (π * Equiv.swap (r23 0) (r23 1)) r23 -
            prodRef1 l (β l) π r23| / (V l : ℝ) ^ 2 := by
        intro r01
        change |(2 : ℝ) ^ ((cycCount π : ℤ) - (cycCount (π * Equiv.swap (r23 0) (r23 1)) : ℤ)) *
              (Ferro_conj l (β l) (π * Equiv.swap (r23 0) (r23 1)) / (V l : ℝ) ^ 4) -
            Ferro_conj l (β l) π / (V l : ℝ) ^ 4| = _
        unfold prodRef1
        have hrew : (2 : ℝ) ^ ((cycCount π : ℤ) - (cycCount (π * Equiv.swap (r23 0) (r23 1)) : ℤ)) *
              (Ferro_conj l (β l) (π * Equiv.swap (r23 0) (r23 1)) / (V l : ℝ) ^ 4) -
            Ferro_conj l (β l) π / (V l : ℝ) ^ 4 =
            ((2 : ℝ) ^ ((cycCount π : ℤ) - (cycCount (π * Equiv.swap (r23 0) (r23 1)) : ℤ)) *
              (Ferro_conj l (β l) (π * Equiv.swap (r23 0) (r23 1)) / (V l : ℝ) ^ 2) -
            Ferro_conj l (β l) π / (V l : ℝ) ^ 2) / (V l : ℝ) ^ 2 := by ring
        rw [hrew, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (V l : ℝ) ^ 2)]
      simp_rw [hconst]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, card_X l,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, mul_div_cancel₀ _ hV2]
    have h3 : (∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l,
        |(2 : ℝ) ^ ((cycCount π : ℤ) - (cycCount (π * Equiv.swap (r 0) (r 1)) : ℤ)) *
            prodRef2 l (β l) (π * Equiv.swap (r 0) (r 1)) r -
          prodRef2 l (β l) π r|) =
        ∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
          |(2 : ℝ) ^ ((cycCount π : ℤ) - (cycCount (π * Equiv.swap (r 0) (r 1)) : ℤ)) *
              prodRef1 l (β l) (π * Equiv.swap (r 0) (r 1)) r -
            prodRef1 l (β l) π r| := by
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [← Fintype.sum_equiv eqv4 _ _ (fun _ => rfl), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r01 _ => ?_
      have hconst : ∀ r23 : Fin 2 → X l,
          |(2 : ℝ) ^ ((cycCount π : ℤ) -
                (cycCount (π * Equiv.swap (eqv4 (r01, r23) 0) (eqv4 (r01, r23) 1)) : ℤ)) *
              prodRef2 l (β l) (π * Equiv.swap (eqv4 (r01, r23) 0) (eqv4 (r01, r23) 1)) (eqv4 (r01, r23)) -
            prodRef2 l (β l) π (eqv4 (r01, r23))| =
          |(2 : ℝ) ^ ((cycCount π : ℤ) - (cycCount (π * Equiv.swap (r01 0) (r01 1)) : ℤ)) *
              prodRef1 l (β l) (π * Equiv.swap (r01 0) (r01 1)) r01 -
            prodRef1 l (β l) π r01| / (V l : ℝ) ^ 2 := by
        intro r23
        change |(2 : ℝ) ^ ((cycCount π : ℤ) - (cycCount (π * Equiv.swap (r01 0) (r01 1)) : ℤ)) *
              (Ferro_conj l (β l) (π * Equiv.swap (r01 0) (r01 1)) / (V l : ℝ) ^ 4) -
            Ferro_conj l (β l) π / (V l : ℝ) ^ 4| = _
        unfold prodRef1
        have hrew : (2 : ℝ) ^ ((cycCount π : ℤ) - (cycCount (π * Equiv.swap (r01 0) (r01 1)) : ℤ)) *
              (Ferro_conj l (β l) (π * Equiv.swap (r01 0) (r01 1)) / (V l : ℝ) ^ 4) -
            Ferro_conj l (β l) π / (V l : ℝ) ^ 4 =
            ((2 : ℝ) ^ ((cycCount π : ℤ) - (cycCount (π * Equiv.swap (r01 0) (r01 1)) : ℤ)) *
              (Ferro_conj l (β l) (π * Equiv.swap (r01 0) (r01 1)) / (V l : ℝ) ^ 2) -
            Ferro_conj l (β l) π / (V l : ℝ) ^ 2) / (V l : ℝ) ^ 2 := by ring
        rw [hrew, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (V l : ℝ) ^ 2)]
      simp_rw [hconst]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, card_X l,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, mul_div_cancel₀ _ hV2]
    rw [h1, h2, h3] at hsum
    linarith
  have hrhs : Tendsto (fun l =>
      4 * (∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l,
        |unforcedLaw2 l (β l) π r - prodRef2 l (β l) π r|) +
      3 * (∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
        |(2 : ℝ) ^ ((cycCount π : ℤ) - (cycCount (π * Equiv.swap (r 0) (r 1)) : ℤ)) *
            prodRef1 l (β l) (π * Equiv.swap (r 0) (r 1)) r -
          prodRef1 l (β l) π r|)) atTop (nhds 0) := by
    simpa only [mul_zero, add_zero] using (hunf.const_mul (4 : ℝ)).add (href.const_mul (3 : ℝ))
  exact squeeze_zero hnn hle hrhs

end FerroBridge
