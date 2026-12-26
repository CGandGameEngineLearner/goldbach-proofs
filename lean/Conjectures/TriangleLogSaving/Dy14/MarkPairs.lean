import Conjectures.TriangleLogSaving.Dy14.Defs
import Conjectures.Goldbach.KcTargetThm12Existence.InteriorAFacts
import Conjectures.Goldbach.BinaryShiftShortMixedEnergy

/-!
Pair sums for marks in fixed prime windows.

We use KcTargetThm12Existence.InteriorArithmetic and InteriorAFacts
from the Goldbach project, adapted there from zicanc (Apache-2.0).
The reciprocal prime estimate is from BinaryShiftShortMixedEnergy,
following Sushaan Kandukoori, erdos-straus-lean (Apache-2.0).
-/

namespace TriangleDensity

open Finset Filter KcSieveInterior
open scoped Classical
noncomputable section

open ErdosStraus.PrimeEstimates.Mertens in
/-- Mertens at the two endpoints gives a uniform estimate, including
windows truncated by the upper bound on the multipliers. -/
private theorem mark_window_mass :
    ∃ C : ℝ, 0 < C ∧ ∀ (y : ℝ) (S : Finset ℕ), 0 < y →
      (∀ p ∈ S, p.Prime ∧ y < (p : ℝ) ∧ (p : ℝ) ≤ y ^ 2) →
      (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ≤ C := by
  obtain ⟨D, hD, hM⟩ := mertensSecond
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K := Real.log 2 + 2 * (D / Real.log 2)
  have hK : 0 < K := by unfold K; positivity
  refine ⟨max (primeReciprocalSum 4) K, hK.trans_le (le_max_right _ _), ?_⟩
  intro y S hy hS
  rcases le_total y 2 with hs | hlarg
  · refine le_trans ?_ (le_max_left _ _)
    unfold primeReciprocalSum
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => by positivity)
    intro p hp
    have h4 : (p : ℝ) ≤ 4 := by nlinarith [(hS p hp).2.2]
    exact mem_primesUpTo.mpr ⟨(hS p hp).1, by exact_mod_cast h4⟩
  have hy2 : y ≤ y ^ 2 := by nlinarith
  have hsub : primesUpTo ⌊y⌋₊ ⊆ primesUpTo ⌊y ^ 2⌋₊ := by
    intro p hp
    obtain ⟨hprime, hle⟩ := mem_primesUpTo.mp hp
    exact mem_primesUpTo.mpr ⟨hprime, hle.trans (Nat.floor_mono hy2)⟩
  have hwin : S ⊆ primesUpTo ⌊y ^ 2⌋₊ \ primesUpTo ⌊y⌋₊ := by
    intro p hp
    obtain ⟨hprime, hlo, hhi⟩ := hS p hp
    refine mem_sdiff.mpr ⟨mem_primesUpTo.mpr ⟨hprime, Nat.le_floor hhi⟩, ?_⟩
    intro h
    exact hlo.not_ge ((Nat.le_floor_iff hy.le).mp (mem_primesUpTo.mp h).2)
  have herror (x : ℝ) (hx : 2 ≤ x) :
      |primeReciprocalSum ⌊x⌋₊ - (Real.log (Real.log x) + mertensSecondConstant)| ≤
        D / Real.log 2 :=
    (hM x hx).trans (div_le_div_of_nonneg_left hD.le hl (Real.log_le_log (by norm_num) hx))
  have hlog : Real.log (Real.log (y ^ 2)) = Real.log 2 + Real.log (Real.log y) := by
    have hly : 0 < Real.log y := Real.log_pos (by linarith)
    rw [Real.log_pow, Nat.cast_ofNat, Real.log_mul (by norm_num) hly.ne']
  calc
    _ ≤ ∑ p ∈ primesUpTo ⌊y ^ 2⌋₊ \ primesUpTo ⌊y⌋₊, (1 : ℝ) / (p : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hwin (fun p _ _ => by positivity)
    _ = primeReciprocalSum ⌊y ^ 2⌋₊ - primeReciprocalSum ⌊y⌋₊ :=
      sum_sdiff_eq_sub hsub
    _ ≤ K := by
      have hlo := (abs_le.mp (herror y hlarg)).1
      have hhi := (abs_le.mp (herror (y ^ 2) (hlarg.trans hy2))).2
      rw [hlog] at hhi
      unfold K
      linarith only [hlo, hhi]
    _ ≤ _ := le_max_right _ _

private def markPrimeCost (p : ℕ) : ℝ := 1 / ((p - 1 : ℕ) : ℝ)

private theorem markPrimeCost_le {p : ℕ} (hp : p.Prime) :
    markPrimeCost p ≤ 2 * (1 / (p : ℝ)) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  unfold markPrimeCost
  rw [Nat.cast_sub hp.one_le, Nat.cast_one, mul_one_div,
    div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

private theorem markPrimeCost_prod (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    (∏ p ∈ T, markPrimeCost p) = 1 / (Nat.totient (∏ p ∈ T, p) : ℝ) := by
  unfold markPrimeCost
  rw [sieveP_totient_prod T hT, Nat.cast_prod, prod_div_distrib, prod_const_one]

/-- A prime already present in the first mark contributes a factor of one. -/
private def markExtraCost (a p : ℕ) : ℝ := if ¬ p ∣ a then markPrimeCost p else 1

private theorem markExtraCost_nonneg (a p : ℕ) : 0 ≤ markExtraCost a p := by
  unfold markExtraCost markPrimeCost
  split <;> positivity

private theorem mark_lcm_cost (a : ℕ) {b : ℕ} (hb : Squarefree b) :
    (1 : ℝ) / (Nat.totient (Nat.lcm a b) : ℝ) =
      1 / (Nat.totient a : ℝ) * ∏ p ∈ b.primeFactors, markExtraCost a p := by
  let T := b.primeFactors.filter (fun p => ¬ p ∣ a)
  have hT : ∀ p ∈ T, p.Prime :=
    fun p hp => Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
  have hcop : a.Coprime (∏ p ∈ T, p) := by
    refine Nat.Coprime.prod_right (fun p hp => ?_)
    exact ((hT p hp).coprime_iff_not_dvd.mpr (mem_filter.mp hp).2).symm
  have hd : (∏ p ∈ T, p) ∣ b :=
    (sieveM_prod_dvd_iff T hT b).mpr fun p hp =>
      Nat.dvd_of_mem_primeFactors (mem_filter.mp hp).1
  have hbdiv : b ∣ a * ∏ p ∈ T, p := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hb]
    refine (sieveM_prod_dvd_iff b.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
      _).mpr ?_
    intro p hp
    by_cases hpa : p ∣ a
    · exact hpa.trans (dvd_mul_right _ _)
    · have ht : p ∈ T := mem_filter.mpr ⟨hp, hpa⟩
      exact (dvd_prod_of_mem (fun q => q) ht).trans (dvd_mul_left _ _)
  have heq : Nat.lcm a b = a * ∏ p ∈ T, p :=
    Nat.dvd_antisymm (Nat.lcm_dvd (dvd_mul_right _ _) hbdiv)
      (hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_lcm_left _ _) (hd.trans (Nat.dvd_lcm_right _ _)))
  have hprod : (∏ p ∈ b.primeFactors, markExtraCost a p) = ∏ p ∈ T, markPrimeCost p := by
    unfold T markExtraCost
    rw [prod_filter]
  rw [heq, Nat.totient_mul hcop, Nat.cast_mul, hprod, markPrimeCost_prod T hT,
    div_mul_div_comm, mul_one]

/-- Each mark uses exactly one prime in each window. -/
private theorem mark_overlap_card {e : ℝ} {N k a : ℕ} (ha : a ∈ Aset e N k) (i : Fin k) :
    ((Pset e N k i).filter (fun p => p ∣ a)).card = 1 := by
  have heq : (Pset e N k i).filter (fun p => p ∣ a) =
      a.primeFactors.filter (fun p => p ∈ Pset e N k i) := by
    ext p
    rw [mem_filter, mem_filter]
    constructor
    · rintro ⟨hp, hpa⟩
      exact ⟨Nat.mem_primeFactors.mpr ⟨(aFacts_mem_Pset.mp hp).2.1, hpa,
        Nat.pos_iff_ne_zero.mp (Aset_pos ha)⟩, hp⟩
    · rintro ⟨hp, hpi⟩
      exact ⟨hpi, Nat.dvd_of_mem_primeFactors hp⟩
  rw [heq]
  exact (mem_Aset.mp ha).2.2.2 i

private theorem mark_window_extra {e C : ℝ} {N k a : ℕ} (ha : a ∈ Aset e N k)
    (i : Fin k) (hC : (∑ p ∈ Pset e N k i, (1 : ℝ) / (p : ℝ)) ≤ C) :
    (∑ p ∈ Pset e N k i, markExtraCost a p) ≤ 1 + 2 * C := by
  calc
    _ ≤ ∑ p ∈ Pset e N k i, ((if p ∣ a then (1 : ℝ) else 0) + 2 * (1 / (p : ℝ))) := by
      refine sum_le_sum fun p hp => ?_
      by_cases hpa : p ∣ a
      · rw [markExtraCost, ite_eq_right (not_not.mpr hpa), ite_eq_left hpa]
        exact le_add_of_nonneg_right (by positivity)
      · rw [markExtraCost, ite_eq_left hpa, ite_eq_right hpa, zero_add]
        exact markPrimeCost_le (aFacts_mem_Pset.mp hp).2.1
    _ = 1 + 2 * ∑ p ∈ Pset e N k i, (1 : ℝ) / (p : ℝ) := by
      rw [sum_add_distrib, sum_boole, mark_overlap_card ha i, Nat.cast_one, ← mul_sum]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hC (by norm_num))

private theorem mark_pair_row {e C : ℝ} {N k a : ℕ} (hA : AGood zeta e N k)
    (ha : a ∈ Aset e N k) (hC : ∀ i : Fin k, (∑ p ∈ Pset e N k i, (1 : ℝ) / (p : ℝ)) ≤ C) :
    (∑ b ∈ Aset e N k, (1 : ℝ) / (Nat.totient (Nat.lcm a b) : ℝ)) ≤
      1 / (Nat.totient a : ℝ) * (1 + 2 * C) ^ k := by
  calc
    _ = 1 / (Nat.totient a : ℝ) *
        ∑ b ∈ Aset e N k, ∏ p ∈ b.primeFactors, markExtraCost a p := by
      rw [mul_sum]
      exact sum_congr rfl fun b hb => mark_lcm_cost a (Aset_squarefree hb)
    _ = 1 / (Nat.totient a : ℝ) *
        ∏ i : Fin k, ∑ p ∈ Pset e N k i, markExtraCost a p := by
      rw [hA.prod_formula (markExtraCost a)]
    _ ≤ 1 / (Nat.totient a : ℝ) * ∏ _i : Fin k, (1 + 2 * C) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact prod_le_prod₀ (fun i _ => sum_nonneg fun p _ => markExtraCost_nonneg a p)
        (fun i _ => mark_window_extra ha i (hC i))
    _ = _ := by rw [prod_const, card_univ, Fintype.card_fin]

private theorem mark_totient_sum {e : ℝ} {N k : ℕ} (hA : AGood zeta e N k) :
    (∑ a ∈ Aset e N k, (1 : ℝ) / (Nat.totient a : ℝ)) ≤ 2 ^ k := by
  calc
    _ ≤ ∑ a ∈ Aset e N k, (2 : ℝ) ^ k * (1 / (a : ℝ)) := by
      refine sum_le_sum fun a ha => ?_
      have hs := Aset_squarefree ha
      have hprod := markPrimeCost_prod a.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
      rw [Nat.prod_primeFactors_of_squarefree hs] at hprod
      calc
        _ = ∏ p ∈ a.primeFactors, markPrimeCost p := hprod.symm
        _ ≤ ∏ p ∈ a.primeFactors, 2 * (1 / (p : ℝ)) :=
          prod_le_prod₀ (fun p _ => by unfold markPrimeCost; positivity)
            (fun p hp => markPrimeCost_le (Nat.prime_of_mem_primeFactors hp))
        _ = _ := by
          rw [prod_mul_distrib, prod_const, Aset_card_primeFactors ha,
            prod_div_distrib, prod_const_one, ← aFacts_cast_eq_prod hs]
    _ = 2 ^ k * Vn e N k := by rw [← mul_sum, hA.sum_inv]
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hA.V_hi

/-- Uniform second moment of a family of marks at a single scale. -/
theorem same_pair_bound : ∃ B : ℝ, 0 < B ∧ ∀ (e : ℝ) (N : ℕ), 0 < lg N → AGood zeta e N bands →
    (∑ a ∈ Aset e N bands, ∑ b ∈ Aset e N bands,
      (1 : ℝ) / (Nat.totient (Nat.lcm a b) : ℝ)) ≤ B := by
  obtain ⟨C, hC, hwin⟩ := mark_window_mass
  refine ⟨2 ^ bands * (1 + 2 * C) ^ bands, by positivity, ?_⟩
  intro e N _ hA
  have hmass : ∀ i : Fin bands, (∑ p ∈ Pset e N bands i, (1 : ℝ) / (p : ℝ)) ≤ C := by
    intro i
    refine hwin (Real.exp (lam e N ((i : ℕ) + 1))) _ (Real.exp_pos _) ?_
    intro p hp
    obtain ⟨_, hprime, _, hlo, hhi⟩ := aFacts_mem_Pset.mp hp
    rw [two_mul, Real.exp_add, ← pow_two] at hhi
    exact ⟨hprime, hlo, hhi⟩
  refine (sum_le_sum (fun a ha => mark_pair_row hA ha hmass)).trans ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (mark_totient_sum hA) (by positivity)

/-- For ordered exponents the last smaller window ends before the first
larger window begins. -/
private theorem ordered_marks {e d : ℝ} (he : e ∈ Set.Ioo (0 : ℝ) (1 / 10)) (hed : e < d) :
    ∀ᶠ N : ℕ in atTop, ∀ a ∈ Aset e N bands, ∀ b ∈ Aset d N bands, a.Coprime b := by
  obtain ⟨N₀, hN₀⟩ := aFacts_eventually_scales (ζ := d / 2) e
    (he.2.trans (by norm_num)) (by linarith) bands
  refine eventually_atTop.mpr ⟨N₀, ?_⟩
  intro N hN a ha b hb
  obtain ⟨hL1, hscale, _, _⟩ := hN₀ N hN
  have hL : 0 < Real.log (N : ℝ) := zero_lt_one.trans hL1
  refine sieveM_coprime_smooth_rough (ζ := d / 2) (N := N) (Aset_pos ha) (Aset_pos hb) ?_ ?_
  · intro p hp
    obtain ⟨i, hi⟩ := aFacts_primeFactor_mem (aFacts_Pset_disjoint e N bands hL) ha hp
    exact (aFacts_Pset_bounds hL hi).2.2.2.trans (Real.exp_le_exp.mpr hscale)
  · intro p hp
    obtain ⟨i, hi⟩ := aFacts_primeFactor_mem (aFacts_Pset_disjoint d N bands hL) hb hp
    exact (aFacts_Pset_bounds hL hi).2.2.1

theorem different_marks {e d : ℝ} (he : 0 < e) (he' : e < 1 / 10) (hd : 0 < d)
    (hd' : d < 1 / 10) (hne : e ≠ d) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ a ∈ Aset e N bands, ∀ b ∈ Aset d N bands, a.Coprime b := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact ordered_marks ⟨he, he'⟩ h
  · filter_upwards [ordered_marks ⟨hd, hd'⟩ h] with N hN
    exact fun a ha b hb => (hN b hb a ha).symm

end
end TriangleDensity
