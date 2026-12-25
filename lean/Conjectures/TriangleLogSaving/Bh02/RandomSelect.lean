import Conjectures.TriangleLogSaving.Bh02.RandomSet

noncomputable section
namespace Bh02Proof
open Filter Topology Finset

def P0 : ℕ := 2 ^ 20

lemma P0_ge : 4096 ≤ P0 := by unfold P0; norm_num

def qProb (β : ℝ) (p : ℕ) : ℝ :=
  if p.Prime ∧ P0 ≤ p then (p : ℝ) ^ (β - 1) else 0

def gCoef (β : ℝ) (Q : ℕ → Bool) (e : ℕ) : ℝ :=
  if e = 0 ∨ ∃ p ∈ e.primeFactors, p < P0 then 0
  else ∏ p ∈ e.primeFactors,
    (-xiBool (qProb β p) (Q p)) * (qProb β p) ^ (e.factorization p - 1)

def fModel (β : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0
  else ∏ p ∈ n.primeFactors, if P0 ≤ p then 1 - qProb β p else 1

def dOne (Q : ℕ → Bool) (n : ℕ) : ℝ :=
  if n = 0 then 0
  else if ∀ p ∈ n.primeFactors, Q p = false then 1 else 0

lemma tail_rpow_sum_le {γ : ℝ} (hγ : 1 < γ) {K : ℕ} (hK : 2 ≤ K) :
    (∑' n : ℕ, ((n + K : ℕ) : ℝ) ^ (-γ)) ≤ ((K - 1 : ℕ) : ℝ) ^ (1 - γ) / (γ - 1) := by
  have hK1 : (1 : ℝ) ≤ (K - 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ K - 1)
  have hK1_pos : (0 : ℝ) < (K - 1 : ℕ) := by linarith
  have hsumm : Summable (fun n : ℕ => ((n + K : ℕ) : ℝ) ^ (-γ)) :=
    (summable_nat_add_iff K).mpr (Real.summable_nat_rpow.mpr (by linarith))
  refine hsumm.tsum_le_of_sum_range_le fun N => ?_
  calc (∑ n ∈ Finset.range N, ((n + K : ℕ) : ℝ) ^ (-γ))
      ≤ ∑ n ∈ Finset.range N, ∫ u in ((n + K - 1 : ℕ) : ℝ)..((n + K : ℕ) : ℝ), u ^ (-γ) := by
        refine Finset.sum_le_sum fun n _ => ?_
        have ha : (0 : ℝ) < (n + K - 1 : ℕ) := by exact_mod_cast (by omega : 0 < n + K - 1)
        have hle : ((n + K - 1 : ℕ) : ℝ) ≤ (n + K : ℕ) := by exact_mod_cast (by omega : n + K - 1 ≤ n + K)
        have hcont : ContinuousOn (fun u : ℝ => u ^ (-γ))
            (Set.uIcc ((n + K - 1 : ℕ) : ℝ) ((n + K : ℕ) : ℝ)) := by
          rw [Set.uIcc_of_le hle]
          intro u hu
          exact (Real.continuousAt_rpow_const _ _ (Or.inl (ha.trans_le hu.1).ne')).continuousWithinAt
        have hlen : ((n + K : ℕ) : ℝ) - ((n + K - 1 : ℕ) : ℝ) = 1 := by
          rw [show n + K = (n + K - 1) + 1 by omega]; push_cast; ring
        have hconst : ((n + K : ℕ) : ℝ) ^ (-γ) =
            ∫ _u in ((n + K - 1 : ℕ) : ℝ)..((n + K : ℕ) : ℝ), ((n + K : ℕ) : ℝ) ^ (-γ) := by
          rw [intervalIntegral.integral_const, hlen, smul_eq_mul, one_mul]
        rw [hconst]
        refine intervalIntegral.integral_mono_on hle intervalIntegrable_const hcont.intervalIntegrable ?_
        intro u hu
        exact Real.rpow_le_rpow_of_nonpos (ha.trans_le hu.1) hu.2 (by linarith)
    _ = ∫ u in ((K - 1 : ℕ) : ℝ)..((N + K - 1 : ℕ) : ℝ), u ^ (-γ) := by
        induction N with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          have h1 : (0 : ℝ) < (K - 1 : ℕ) := hK1_pos
          have h2 : ((K - 1 : ℕ) : ℝ) ≤ (m + K - 1 : ℕ) := by exact_mod_cast (by omega : K - 1 ≤ m + K - 1)
          have h3 : ((m + K - 1 : ℕ) : ℝ) ≤ (m + K : ℕ) := by exact_mod_cast (by omega : m + K - 1 ≤ m + K)
          have hc1 : ContinuousOn (fun u : ℝ => u ^ (-γ))
              (Set.uIcc ((K - 1 : ℕ) : ℝ) ((m + K - 1 : ℕ) : ℝ)) := by
            rw [Set.uIcc_of_le h2]
            intro u hu; exact (Real.continuousAt_rpow_const _ _ (Or.inl (h1.trans_le hu.1).ne')).continuousWithinAt
          have hc2 : ContinuousOn (fun u : ℝ => u ^ (-γ))
              (Set.uIcc ((m + K - 1 : ℕ) : ℝ) ((m + K : ℕ) : ℝ)) := by
            rw [Set.uIcc_of_le h3]
            intro u hu; exact (Real.continuousAt_rpow_const _ _
              (Or.inl ((h1.trans_le h2).trans_le hu.1).ne')).continuousWithinAt
          have hadd := intervalIntegral.integral_add_adjacent_intervals
            (μ := MeasureTheory.volume) hc1.intervalIntegrable hc2.intervalIntegrable
          rw [show m + 1 + K - 1 = m + K by omega]
          exact hadd
    _ = (((N + K - 1 : ℕ) : ℝ) ^ (1 - γ) - ((K - 1 : ℕ) : ℝ) ^ (1 - γ)) / (1 - γ) := by
        rw [integral_rpow (Or.inr ⟨by linarith, fun h => by
          have hle : ((K - 1 : ℕ) : ℝ) ≤ (N + K - 1 : ℕ) := by exact_mod_cast (by omega : K - 1 ≤ N + K - 1)
          rw [Set.uIcc_of_le hle] at h; linarith [h.1]⟩)]
        rw [show -γ + 1 = 1 - γ by ring]
    _ ≤ ((K - 1 : ℕ) : ℝ) ^ (1 - γ) / (γ - 1) := by
        have hnn : 0 ≤ ((N + K - 1 : ℕ) : ℝ) ^ (1 - γ) := by positivity
        have hne1 : 1 - γ ≠ 0 := by linarith
        have hne2 : γ - 1 ≠ 0 := by linarith
        have heq : (((N + K - 1 : ℕ) : ℝ) ^ (1 - γ) - ((K - 1 : ℕ) : ℝ) ^ (1 - γ)) / (1 - γ) =
            (((K - 1 : ℕ) : ℝ) ^ (1 - γ) - ((N + K - 1 : ℕ) : ℝ) ^ (1 - γ)) / (γ - 1) := by
          field_simp [hne1, hne2]; ring
        rw [heq]
        exact div_le_div_of_nonneg_right (by linarith) (by linarith)

lemma qProb_bounds {β δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 20) (hβ : β = 2 / 5 - 2 * δ) (p : ℕ) :
    0 ≤ qProb β p ∧ qProb β p ≤ 1 / 2 := by
  unfold qProb
  split_ifs with hp
  · have hp0 : (0 : ℝ) < p := by exact_mod_cast (by have := hp.2; unfold P0 at this; omega : 0 < p)
    have hp1 : (4096 : ℝ) ≤ (p : ℝ) := by exact_mod_cast P0_ge.trans hp.2
    refine ⟨by positivity, ?_⟩
    calc (p : ℝ) ^ (β - 1) ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ ≤ (4096 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_nonpos (by norm_num) hp1 (by norm_num)
      _ ≤ 1 / 2 := by
          rw [show (4096 : ℝ) = 64 ^ 2 by norm_num, ← Real.rpow_natCast (64 : ℝ) 2,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 64)]
          norm_num
  · norm_num

lemma qProb_div_le {β δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 20) (hβ : β = 2 / 5 - 2 * δ)
    (p : ℕ) (hp : P0 ≤ p) :
    qProb β p / (p : ℝ) ≤ (p : ℝ) ^ (-(8 / 5 : ℝ)) := by
  unfold qProb
  split_ifs
  · have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by unfold P0 at hp; omega : 1 ≤ p)
    have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hp0]
    exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
  · rw [zero_div]; exact Real.rpow_nonneg (Nat.cast_nonneg p) _

lemma sum_inv_eight_fifth_le {j : ℕ} (hj : 20 ≤ j) :
    (∑' n : ℕ, ((n + 2 ^ j : ℕ) : ℝ) ^ (-(8 / 5 : ℝ))) ≤ 2 * ((2 : ℝ) ^ j) ^ (-(3 / 5 : ℝ)) := by
  have h2j : 2 ≤ 2 ^ j := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
  have ht := tail_rpow_sum_le (γ := 8 / 5) (by norm_num) h2j
  refine ht.trans ?_
  have h910 : (9 / 10 : ℝ) * (2 : ℝ) ^ j ≤ ((2 ^ j - 1 : ℕ) : ℝ) := by
    have h20 : 10 ≤ 2 ^ j := by
      calc 10 ≤ 2 ^ 20 := by norm_num
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
    have hnat : 9 * 2 ^ j ≤ 10 * (2 ^ j - 1) := by omega
    have hR : 9 * (2 : ℝ) ^ j ≤ 10 * ((2 ^ j - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hpow : ((2 ^ j - 1 : ℕ) : ℝ) ^ (1 - (8 / 5 : ℝ)) ≤
      ((9 / 10 : ℝ) * (2 : ℝ) ^ j) ^ (-(3 / 5 : ℝ)) := by
    rw [show (1 : ℝ) - 8 / 5 = -(3 / 5 : ℝ) by norm_num]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) h910 (by norm_num)
  have hc : (10 / 9 : ℝ) ^ (3 / 5 : ℝ) / (3 / 5) ≤ 2 := by
    have h1 : (10 / 9 : ℝ) ^ (3 / 5 : ℝ) ≤ (10 / 9 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    rw [Real.rpow_one] at h1
    linarith
  calc ((2 ^ j - 1 : ℕ) : ℝ) ^ (1 - (8 / 5 : ℝ)) / (8 / 5 - 1)
      ≤ ((9 / 10 : ℝ) * (2 : ℝ) ^ j) ^ (-(3 / 5 : ℝ)) / (3 / 5) := by
        gcongr; norm_num
    _ = ((10 / 9 : ℝ) ^ (3 / 5 : ℝ) / (3 / 5)) * ((2 : ℝ) ^ j) ^ (-(3 / 5 : ℝ)) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 9 / 10) (by positivity),
          show (9 / 10 : ℝ) = (10 / 9 : ℝ)⁻¹ by norm_num,
          Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 10 / 9),
          ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 10 / 9), neg_neg]
        ring
    _ ≤ 2 * ((2 : ℝ) ^ j) ^ (-(3 / 5 : ℝ)) := by gcongr

end Bh02Proof
