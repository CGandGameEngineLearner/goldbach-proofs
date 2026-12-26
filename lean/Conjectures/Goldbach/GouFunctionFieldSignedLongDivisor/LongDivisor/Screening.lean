import Conjectures.Goldbach.GouFunctionFieldSignedLongDivisor.Common.DPart7

/-!
# Sharp Coprimality Screening for `maskedMix` (`1.00001^d` instead of `2^d`)

Upgrades `GFGStep.Label.mask_bound` (`DPart7.lean`, which paid `2^N.natDegree`) to an
abstract, pluggable screening theorem `sharp_mask_bound` with per-degree multiplier
`λ := (100001 : ℝ) / 100000` (`= 1.00001`), valid for EVERY finite field `K` with
`10^12 ≤ q K` (so `10^6 ≤ √(q K)`) and ANY uniform unmasked `mixed` upper bound
`B * √(q K)^(n - g.natDegree)` (provided `2^g.natDegree ≤ B` for the trivial base case
`n ≤ g.natDegree`).

At `q ≥ 10^12`, `1.00001^d` costs less than `5 × 10^{-6} d` in `log_q`, completely
eliminating the `2^d` screening overhead from `mixed_grid`.
-/

noncomputable section
open scoped Classical BigOperators
open Polynomial Finset GFG GFGStep GFGStep.Label UniqueFactorizationMonoid

namespace LongDivisor

/-- Per-degree screening factor `1.00001` for `q ≥ 10^12` (`√q ≥ 10^6`). -/
def screenBase : ℝ := 100001 / 100000

theorem screenBase_gt_one : (1 : ℝ) < screenBase := by
  unfold screenBase; norm_num

theorem screenBase_pos : (0 : ℝ) < screenBase := by
  unfold screenBase; norm_num

/-- Sharp screening price for `maskedMix n j g a b N` given an unmasked bound `B`. -/
def sharpSlicePrice (B : ℝ) (w n m : ℕ) (r : ℝ) : ℝ :=
  screenBase ^ w * (B * Real.sqrt r ^ (n - m))

theorem sharpSlicePrice_nonneg {B r : ℝ} (hB : 0 ≤ B) (w n m : ℕ) :
    0 ≤ sharpSlicePrice B w n m r := by
  unfold sharpSlicePrice
  have h1 : 0 ≤ screenBase := screenBase_pos.le
  positivity

theorem sharp_mask_step {r : ℝ} (hq : (10 : ℝ) ^ 12 ≤ r) {B : ℝ} (hB : 0 ≤ B)
    {n m w t : ℕ} (hm : m < n) (ht : 1 ≤ t) (_htn : t ≤ n) :
    sharpSlicePrice B w n m r +
      sharpSlicePrice B w (n - t) m r +
      sharpSlicePrice B (w + t) (n - t) m r ≤
      sharpSlicePrice B (w + t) n m r := by
  have hr0 : 0 ≤ r := by linarith
  have hsq : (10 : ℝ) ^ 6 ≤ Real.sqrt r := by
    rw [Real.le_sqrt (by norm_num) hr0]
    linarith
  have hsq1 : (1 : ℝ) ≤ Real.sqrt r := by linarith
  have hsq_pos : (0 : ℝ) < Real.sqrt r := by linarith
  have hdrop : Real.sqrt r ^ (n - t - m) ≤ (1 / (10 : ℝ) ^ 6) * Real.sqrt r ^ (n - m) := by
    have hpow_le : Real.sqrt r ^ (n - t - m + 1) ≤ Real.sqrt r ^ (n - m) :=
      pow_le_pow_right₀ hsq1 (by omega)
    rw [pow_succ] at hpow_le
    have h1 : Real.sqrt r ^ (n - t - m) * (10 : ℝ) ^ 6 ≤ Real.sqrt r ^ (n - m) :=
      (mul_le_mul_of_nonneg_left hsq (by positivity)).trans hpow_le
    linarith
  have hlam : screenBase ≤ screenBase ^ t := by
    simpa only [pow_one] using pow_le_pow_right₀ screenBase_gt_one.le ht
  have hcoeff : (1 : ℝ) + 1 / (10 : ℝ) ^ 6 + screenBase ^ t * (1 / (10 : ℝ) ^ 6) ≤
      screenBase ^ t := by
    have hsub : (1 : ℝ) + 1 / (10 : ℝ) ^ 6 ≤ (1 - 1 / (10 : ℝ) ^ 6) * screenBase := by
      unfold screenBase; norm_num
    have hsub' : (1 : ℝ) + 1 / (10 : ℝ) ^ 6 ≤ (1 - 1 / (10 : ℝ) ^ 6) * screenBase ^ t :=
      hsub.trans (mul_le_mul_of_nonneg_left hlam (by norm_num))
    linarith
  have hsb0 : 0 ≤ screenBase := screenBase_pos.le
  unfold sharpSlicePrice
  rw [pow_add]
  have hterm1 : screenBase ^ w * (B * Real.sqrt r ^ (n - t - m)) ≤
      screenBase ^ w * (B * ((1 / (10 : ℝ) ^ 6) * Real.sqrt r ^ (n - m))) := by
    gcongr
  have hterm2 : screenBase ^ w * screenBase ^ t * (B * Real.sqrt r ^ (n - t - m)) ≤
      screenBase ^ w * screenBase ^ t * (B * ((1 / (10 : ℝ) ^ 6) * Real.sqrt r ^ (n - m))) := by
    gcongr
  have hfac : screenBase ^ w * (B * Real.sqrt r ^ (n - m)) +
      screenBase ^ w * (B * ((1 / (10 : ℝ) ^ 6) * Real.sqrt r ^ (n - m))) +
      screenBase ^ w * screenBase ^ t * (B * ((1 / (10 : ℝ) ^ 6) * Real.sqrt r ^ (n - m))) =
      (1 + 1 / (10 : ℝ) ^ 6 + screenBase ^ t * (1 / (10 : ℝ) ^ 6)) *
        (screenBase ^ w * (B * Real.sqrt r ^ (n - m))) := by ring
  have hrhs : screenBase ^ w * screenBase ^ t * (B * Real.sqrt r ^ (n - m)) =
      screenBase ^ t * (screenBase ^ w * (B * Real.sqrt r ^ (n - m))) := by ring
  calc
    screenBase ^ w * (B * Real.sqrt r ^ (n - m)) +
        screenBase ^ w * (B * Real.sqrt r ^ (n - t - m)) +
        screenBase ^ w * screenBase ^ t * (B * Real.sqrt r ^ (n - t - m))
      ≤ screenBase ^ w * (B * Real.sqrt r ^ (n - m)) +
        screenBase ^ w * (B * ((1 / (10 : ℝ) ^ 6) * Real.sqrt r ^ (n - m))) +
        screenBase ^ w * screenBase ^ t * (B * ((1 / (10 : ℝ) ^ 6) * Real.sqrt r ^ (n - m))) := by
          linarith
    _ = (1 + 1 / (10 : ℝ) ^ 6 + screenBase ^ t * (1 / (10 : ℝ) ^ 6)) *
          (screenBase ^ w * (B * Real.sqrt r ^ (n - m))) := hfac
    _ ≤ screenBase ^ t * (screenBase ^ w * (B * Real.sqrt r ^ (n - m))) :=
          mul_le_mul_of_nonneg_right hcoeff (by have := screenBase_pos; positivity)
    _ = screenBase ^ w * screenBase ^ t * (B * Real.sqrt r ^ (n - m)) := hrhs.symm

set_option maxRecDepth 4096 in
/-- Abstract sharp coprimality screening theorem for `maskedMix`.
Given ANY uniform unmasked bound `|mixed n' j' g a' b'| ≤ B * √(q K)^(n' - g.natDegree)`
for all `n' ≤ D`, `j'` with `n' - j' + 1 ≤ g.natDegree`, `IsCoprime a' g`, and `b' : K`,
with `2 ^ g.natDegree ≤ B` and `10^12 ≤ q K`, the coprime-screened sum `maskedMix` loses
ONLY a factor `screenBase ^ N.natDegree = (1.00001) ^ N.natDegree`. -/
theorem sharp_mask_bound_gap {K : Type} [Field K] [Fintype K]
    {g a N : K[X]} {n j D G : ℕ} {b : K} {B : ℝ}
    (hq : (10 : ℝ) ^ 12 ≤ GFG.q K)
    (hB_ge : (2 : ℝ) ^ g.natDegree ≤ B)
    (hunmasked : ∀ (n' j' : ℕ) (a' : K[X]) (b' : K),
      n' ≤ D → n' - j' + 1 ≤ g.natDegree → n' - j' ≤ G → IsCoprime a' g →
      |GFGStep.Label.mixed n' j' g a' b'| ≤ B * Real.sqrt (GFG.q K) ^ (n' - g.natDegree))
    (hgap : n - j + 1 ≤ g.natDegree) (hG : n - j ≤ G) (ha : IsCoprime a g) (hN : N.Monic) (hD : n ≤ D) :
    |GFGStep.Label.maskedMix n j g a b N| ≤
      sharpSlicePrice B N.natDegree n g.natDegree (GFG.q K) := by
  have hB : 0 ≤ B := le_trans (by positivity) hB_ge
  generalize ht : n + N.natDegree = t
  induction t using Nat.strong_induction_on generalizing n j a b N with
  | ind t ih =>
    by_cases hn : n ≤ g.natDegree
    · refine (GFGStep.Label.mask_last hn j a b).trans ?_
      unfold sharpSlicePrice
      rw [Nat.sub_eq_zero_of_le hn, pow_zero, mul_one]
      have h1 : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ g.natDegree :=
        pow_le_pow_right₀ (by norm_num) hn
      have h2 : (1 : ℝ) ≤ screenBase ^ N.natDegree :=
        one_le_pow₀ screenBase_gt_one.le
      calc
        (2 : ℝ) ^ n ≤ B := h1.trans hB_ge
        _ = 1 * B := (one_mul B).symm
        _ ≤ screenBase ^ N.natDegree * B := mul_le_mul_of_nonneg_right h2 hB
    · have hm_lt : g.natDegree < n := Nat.lt_of_not_ge hn
      by_cases hu : IsUnit N
      · rw [hN.eq_one_of_isUnit hu]
        simp only [GFGStep.Label.maskedMix, isCoprime_one_right, ite_true,
          sharpSlicePrice, natDegree_one, pow_zero, one_mul]
        exact hunmasked n j a b hD hgap hG ha
      · obtain ⟨P, hP, hp, T, rfl⟩ := exists_monic_irreducible_factor N hu
        have hpp : GFGSeries.Good P := ⟨hP, hp⟩
        have hT := hP.of_mul_monic_left hN
        have hdegPT : (P * T).natDegree = T.natDegree + P.natDegree := by
          rw [hP.natDegree_mul hT, add_comm]
        have hPpos : 1 ≤ P.natDegree := hpp.pos
        have hTlt : n + T.natDegree < t := by omega
        have hbase := ih (n + T.natDegree) hTlt (b := b) hgap hG ha hT hD rfl
        have hdiff_tri : |GFGStep.Label.maskedMix n j g a b (P * T)| ≤
            |GFGStep.Label.maskedMix n j g a b T| +
            |GFGStep.Label.maskedMix n j g a b T - GFGStep.Label.maskedMix n j g a b (P * T)| := by
          have := abs_sub (GFGStep.Label.maskedMix n j g a b T)
            (GFGStep.Label.maskedMix n j g a b T - GFGStep.Label.maskedMix n j g a b (P * T))
          rw [sub_sub_cancel] at this
          exact this
        by_cases hc : IsCoprime g P ∧ P.natDegree ≤ n
        · obtain ⟨c, hc', he⟩ := GFGStep.Label.inverse_class ha hc.1
          have hmc := GFGStep.Label.mask_change hpp he (n - P.natDegree) j b T
          rw [Nat.add_sub_of_le hc.2] at hmc
          have hstep : |GFGStep.Label.maskedMix n j g a b T -
                GFGStep.Label.maskedMix n j g a b (P * T)| ≤
              sharpSlicePrice B T.natDegree (n - P.natDegree) g.natDegree (GFG.q K) +
              sharpSlicePrice B (T.natDegree + P.natDegree) (n - P.natDegree) g.natDegree (GFG.q K) := by
            rw [hmc]
            split_ifs with hPT hPj
            · have hrec1 := ih (n - P.natDegree + T.natDegree) (by omega)
                (b := b - P.nextCoeff)
                (by omega : n - P.natDegree - j + 1 ≤ g.natDegree)
                (by omega : n - P.natDegree - j ≤ G) hc' hT (by omega) rfl
              have hrec2 := ih (n - P.natDegree + (P * T).natDegree) (by omega)
                (b := b - P.nextCoeff)
                (by omega : n - P.natDegree - (j - P.natDegree) + 1 ≤ g.natDegree)
                (by omega : n - P.natDegree - (j - P.natDegree) ≤ G)
                hc' hN (by omega) rfl
              rw [hdegPT] at hrec2
              exact (abs_sub _ _).trans (add_le_add hrec1 hrec2)
            · rw [sub_zero]
              have hrec1 := ih (n - P.natDegree + T.natDegree) (by omega)
                (b := b - P.nextCoeff)
                (by omega : n - P.natDegree - j + 1 ≤ g.natDegree)
                (by omega : n - P.natDegree - j ≤ G) hc' hT (by omega) rfl
              have hnn := sharpSlicePrice_nonneg (r := GFG.q K) hB (T.natDegree + P.natDegree)
                (n - P.natDegree) g.natDegree
              linarith
            · rw [abs_zero]
              exact add_nonneg
                (sharpSlicePrice_nonneg (r := GFG.q K) hB T.natDegree (n - P.natDegree) g.natDegree)
                (sharpSlicePrice_nonneg (r := GFG.q K) hB (T.natDegree + P.natDegree) (n - P.natDegree) g.natDegree)
          rw [hdegPT]
          exact hdiff_tri.trans ((add_le_add hbase hstep).trans
            (by rw [← add_assoc]; exact sharp_mask_step hq hB hm_lt hPpos hc.2))
        · rw [GFGStep.Label.maskedMix_same hpp ha hc, abs_zero, add_zero] at hdiff_tri
          refine hdiff_tri.trans (hbase.trans ?_)
          unfold sharpSlicePrice
          rw [hdegPT, pow_add]
          have h1 : (1 : ℝ) ≤ screenBase ^ P.natDegree := one_le_pow₀ screenBase_gt_one.le
          have hnn : 0 ≤ screenBase ^ T.natDegree * (B * Real.sqrt (GFG.q K) ^ (n - g.natDegree)) := by
            have := screenBase_pos; positivity
          calc
            screenBase ^ T.natDegree * (B * Real.sqrt (GFG.q K) ^ (n - g.natDegree))
              = 1 * (screenBase ^ T.natDegree * (B * Real.sqrt (GFG.q K) ^ (n - g.natDegree))) :=
                (one_mul _).symm
            _ ≤ screenBase ^ P.natDegree *
                  (screenBase ^ T.natDegree * (B * Real.sqrt (GFG.q K) ^ (n - g.natDegree))) :=
                mul_le_mul_of_nonneg_right h1 hnn
            _ = screenBase ^ T.natDegree * screenBase ^ P.natDegree *
                  (B * Real.sqrt (GFG.q K) ^ (n - g.natDegree)) := by ring

theorem sharp_mask_bound {K : Type} [Field K] [Fintype K]
    {g a N : K[X]} {n j D : ℕ} {b : K} {B : ℝ}
    (hq : (10 : ℝ) ^ 12 ≤ GFG.q K)
    (hB_ge : (2 : ℝ) ^ g.natDegree ≤ B)
    (hunmasked : ∀ (n' j' : ℕ) (a' : K[X]) (b' : K),
      n' ≤ D → n' - j' + 1 ≤ g.natDegree → IsCoprime a' g →
      |GFGStep.Label.mixed n' j' g a' b'| ≤ B * Real.sqrt (GFG.q K) ^ (n' - g.natDegree))
    (hgap : n - j + 1 ≤ g.natDegree) (ha : IsCoprime a g) (hN : N.Monic) (hD : n ≤ D) :
    |GFGStep.Label.maskedMix n j g a b N| ≤
      sharpSlicePrice B N.natDegree n g.natDegree (GFG.q K) :=
  sharp_mask_bound_gap hq hB_ge (fun n' j' a' b' hn' hgap' _ ha' => hunmasked n' j' a' b' hn' hgap' ha')
    hgap le_rfl ha hN hD

end LongDivisor
