import Conjectures.TriangleLogSaving.Dy15.PairBounds
import Conjectures.TriangleLogSaving.Dy15.RoughFamily
import Conjectures.TriangleLogSaving.Dy14.PrimeMoments
import Conjectures.TriangleLogSaving.Dy14.Transfer

/-! Truncating the larger prime at exponent one half minus four s
    forces both primes to exceed N to the power two s and keeps
    the number of pairs within the error budget. -/

namespace TriangleDensity
open Finset Filter KcSieveInterior
noncomputable section

def pairCut (s : ℝ) : ℝ := 1 / 2 - 4 * s

def pairTest (N : ℕ) (b : ℝ) (n : ℕ) : ℝ :=
  if 1 ≤ n ∧ n ≤ N then (pairScore N b n - pairMass N b) / 2 else 0

variable {s b : ℝ} {N : ℕ}

theorem pair_family (N : ℕ) (b : ℝ) :
    FamilyTest N (pairSet N b) (fun z => z.1 * z.2)
      (fun z => pairWeight N z.1 z.2 / 2) (pairTest N b) := by
  intro n hn hnN
  rw [pairTest, ite_eq_left ⟨hn,hnN⟩, pairScore, pairMass, ← sum_sub_distrib, sum_div]
  refine sum_congr rfl fun z _ => ?_
  dsimp only
  split_ifs <;> ring

theorem pair_count (hN : Dyadic N) (hs : 0 < s) :
    ((pairSet N (pairCut s)).card : ℝ) ≤ (N : ℝ) ^ (1 - 6 * s) := by
  have hb : ((upto N (pairCut s)).card : ℝ) ≤ (N : ℝ) ^ pairCut s :=
    scale_card (by positivity) fun p hp =>
      ⟨(mem_upto.mp hp).1.one_le, (mem_upto.mp hp).2⟩
  have h1 : 1 ≤ (N : ℝ) := by
    have h := hN.large
    exact_mod_cast (show 1 ≤ N by omega)
  unfold pairSet
  apply le_trans (Nat.cast_le.mpr (card_filter_le _ _))
  rw [card_product, Nat.cast_mul]
  refine (mul_le_mul hb hb (by positivity) (by positivity)).trans ?_
  rw [← Real.rpow_add hN.pos]
  exact Real.rpow_le_rpow_of_exponent_le h1 (by unfold pairCut; linarith)

theorem pair_rough (hN : Dyadic N) (hs : 0 < s) :
    RoughFamily s N (pairSet N (pairCut s)) (fun z => z.1 * z.2) := by
  rintro ⟨p, q⟩ h
  obtain ⟨⟨hp, hq⟩, hpq, hprod⟩ := mem_pairSet.mp h
  obtain ⟨hp', _⟩ := mem_upto.mp hp
  obtain ⟨hq', hqle⟩ := mem_upto.mp hq
  have h1 : 1 ≤ (N : ℝ) := by
    have h := hN.large
    exact_mod_cast (show 1 ≤ N by omega)
  have hpgt : (N : ℝ) ^ (2 * s) < p := by
    by_contra! hle
    have hprod' : (N : ℝ) < ((p : ℝ) * q) ^ 2 := by exact_mod_cast hprod
    have hbound := mul_le_mul hle hqle (Nat.cast_nonneg q) (by positivity)
    rw [← Real.rpow_add hN.pos] at hbound
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (p : ℝ) * q) hbound 2
    rw [sq ((N : ℝ) ^ _), ← Real.rpow_add hN.pos] at hsq
    apply hprod'.not_ge
    exact hsq.trans ((Real.rpow_le_rpow_of_exponent_le h1
      (show 2 * s + pairCut s + (2 * s + pairCut s) ≤ 1 by unfold pairCut; linarith)).trans_eq
      (Real.rpow_one _))
  refine ⟨Nat.mul_pos hp'.pos hq'.pos, fun r hr hd => ?_⟩
  rcases hr.dvd_mul.mp hd with h | h
  · rw [(Nat.prime_dvd_prime_iff_eq hr hp').mp h]
    exact hpgt
  · rw [(Nat.prime_dvd_prime_iff_eq hr hq').mp h]
    exact hpgt.trans (Nat.cast_lt.mpr hpq)

theorem pairTest_bound (hN : Dyadic N) (hb : b ≤ 1 / 2) (hM : pairAbsMass N b ≤ 1) :
    ∀ n, |pairTest N b n| ≤ 1 := by
  have hmass : |pairMass N b| ≤ 1 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp only [abs_div, Nat.abs_cast]
    exact hM
  intro n
  rw [pairTest]
  split_ifs with h
  · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    exact (abs_sub _ _).trans ((add_le_add (pair_score_le hN hb h.1 h.2) hmass).trans (by norm_num))
  simp

theorem half_mass_le_one :
    ∀ᶠ N : ℕ in atTop, mass (upto N (1 / 2)) (tp N) ≤ 1 := by
  filter_upwards [moment_close 0 (show (0 : ℝ) < 1 / 2 by norm_num)] with N h
  have h' := h (1 / 2) (by norm_num) (by norm_num)
  simp only [Nat.cast_zero, zero_add, pow_one, div_one] at h'
  linarith [(abs_le.mp h').2]

theorem pair_transfer (hc : Comparison) (hs : 0 < s) (hs' : s ≤ 1 / 4000) :
    ∀ᶠ N : ℕ in atTop, Dyadic N →
      |mean N (pairScore N (pairCut s)) - pairMass N (pairCut s) * density N| ≤ 2 * s := by
  let b := pairCut s
  have hb : b ≤ 1 / 2 := by unfold b pairCut; linarith
  have ht : 0 < 2 * s := by positivity
  have htst : SmallMean (fun N => pairTest N b) := by
    apply hc hs hs'
    filter_upwards [half_mass_le_one, rough_small ht, family_control (ι := ℕ × ℕ) hs]
      with N hM hz hlocal
    intro hd
    have h0 : 0 ≤ mass (upto N (1 / 2)) (tp N) :=
      mass_nonneg fun p _ => div_nonneg (Real.log_natCast_nonneg p) hd.log_pos.le
    have hbound := (pair_abs_mass hd hb).trans (pow_le_one₀ h0 hM)
    have hrough := pair_rough hd hs
    refine ⟨pairTest_bound hd hb hbound, family_stable hz hrough (pair_family N b),
      hlocal hd _ _ _ _ hrough (pair_count hd hs) ?_ ?_ (pair_family N b)⟩
    · rintro ⟨p,q⟩ hpq
      obtain ⟨⟨hp,hq⟩, _⟩ := mem_pairSet.mp hpq
      dsimp only
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact (div_le_self (abs_nonneg _) (by norm_num)).trans (pair_weight_le hd hb hp hq)
    · apply le_trans _ hbound
      refine sum_le_sum fun z _ => div_le_div_of_nonneg_right ?_ (by positivity)
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact div_le_self (abs_nonneg _) (by norm_num)
  filter_upwards [htst s hs] with N h
  intro hd
  have he : mean N (pairTest N b) =
      (1 / 2) * (mean N (pairScore N b) - pairMass N b * density N) := by
    rw [← mean_const, ← mean_sub, ← mean_mul]
    apply mean_congr hd
    intro n hn
    obtain ⟨h1, h2⟩ := central_range hd hn
    rw [pairTest, ite_eq_left ⟨h1, h2.le⟩]
    ring
  have h' : |mean N (pairTest N b)| ≤ s := h hd
  rw [he, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h'
  change |mean N (pairScore N b) - pairMass N b * density N| ≤ 2 * s
  linarith

end
end TriangleDensity
