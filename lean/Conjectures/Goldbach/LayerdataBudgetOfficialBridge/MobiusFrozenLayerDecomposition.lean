import Mathlib
import Conjectures.Goldbach.LayerdataBudgetOfficialBridge.MobiusLeastFactorArithmetic

/-! Exact finite sets of the official task. The missing analytic estimate is not asserted. -/
namespace MobiusFrozenLayer20261215

open scoped BigOperators

def centralI (N : ℕ) : Finset ℕ :=
  ((Finset.range N).filter Nat.Prime).filter
    (fun p => N < 3 * p ∧ 3 * p < 2 * N ∧ 1 < N - p)

def stripF (N : ℕ) : Finset ℕ :=
  (Finset.Icc 2 N).filter (fun s => s.Prime ∧ N < s ^ 6 ∧ s ^ 5 ≤ N)

def layer (N s : ℕ) : Finset ℕ :=
  (centralI N).filter (fun p => (N - p).minFac = s)

def quotientClass (N s j : ℕ) : Finset ℕ :=
  (layer N s).filter (fun p =>
    Squarefree (N - p) ∧ ArithmeticFunction.cardFactors ((N - p) / s) = j)

theorem actual_layer_quotient_data
    (N p s : ℕ) (hp : p ∈ layer N s) (hs : s ∈ stripF N)
    (hsf : Squarefree (N - p)) :
    let b := (N - p) / s
    1 < b ∧ Squarefree b ∧ s < b.minFac ∧
      1 ≤ ArithmeticFunction.cardFactors b ∧
      ArithmeticFunction.cardFactors b ≤ 4 ∧
      -(ArithmeticFunction.moebius (N - p)) = ArithmeticFunction.moebius b := by
  dsimp only
  obtain ⟨hpI, hmin⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpP, hleft, hright, hn1⟩ := Finset.mem_filter.mp hpI
  obtain ⟨hprange, hpprime⟩ := Finset.mem_filter.mp hpP
  have hpN : p < N := Finset.mem_range.mp hprange
  obtain ⟨hsIcc, hsprime, hN6, hs5N⟩ := Finset.mem_filter.mp hs
  have hs2 : 2 ≤ s := hsprime.two_le
  have hs4 : 3 ≤ s ^ 4 := by
    have h16 := Nat.pow_le_pow_left hs2 4
    norm_num at h16
    omega
  have hs5 : 3 * s ≤ s ^ 5 := by
    calc
      3 * s ≤ s ^ 4 * s := Nat.mul_le_mul_right s hs4
      _ = s ^ 5 := by ring
  have hsn : s < N - p := by omega
  have hdiv : s ∣ N - p := hmin ▸ Nat.minFac_dvd (N - p)
  have hn : N - p = s * ((N - p) / s) := (Nat.mul_div_cancel' hdiv).symm
  have hb : 1 < (N - p) / s := by
    by_contra h
    have hmul := Nat.mul_le_mul_left s (le_of_not_gt h)
    rw [← hn] at hmul
    omega
  obtain ⟨hsp, hbSq, hminb, hcountpos, hcountle, hmu⟩ :=
    MobiusLeastFactorArithmetic20261215.squarefree_layer_arithmetic
      N (N - p) s ((N - p) / s) hn hmin hsf hb (by omega) hN6
  exact ⟨hb, hbSq, hminb, hcountpos, hcountle, hmu⟩

theorem actual_layer_empty_if_factor_divides_N
    (N s : ℕ) (hs : s ∈ stripF N) (hsN : s ∣ N) :
    layer N s = ∅ := by
  classical
  apply Finset.eq_empty_of_forall_notMem
  intro p hp
  obtain ⟨hpI, hmin⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpP, hleft, hright, hn1⟩ := Finset.mem_filter.mp hpI
  obtain ⟨hprange, hpprime⟩ := Finset.mem_filter.mp hpP
  have hpN : p < N := Finset.mem_range.mp hprange
  obtain ⟨hsIcc, hsprime, hN6, hs5N⟩ := Finset.mem_filter.mp hs
  have hs2 : 2 ≤ s := hsprime.two_le
  have hs4 : 3 ≤ s ^ 4 := by
    have h16 := Nat.pow_le_pow_left hs2 4
    norm_num at h16
    omega
  have hs5 : 3 * s ≤ s ^ 5 := by
    calc
      3 * s ≤ s ^ 4 * s := Nat.mul_le_mul_right s hs4
      _ = s ^ 5 := by ring
  have hsp : s < p := by omega
  have hdiv : s ∣ N - p := hmin ▸ Nat.minFac_dvd (N - p)
  have hfactor : N = p + s * ((N - p) / s) := by
    have hmul : N - p = s * ((N - p) / s) := (Nat.mul_div_cancel' hdiv).symm
    omega
  exact MobiusLeastFactorArithmetic20261215.layer_empty_if_factor_divides_N
    N p s ((N - p) / s) hfactor hpprime hsprime hsp hsN

theorem layer_element_moebius_classes
    (N p s : ℕ) (hp : p ∈ layer N s) (hs : s ∈ stripF N) :
    -(ArithmeticFunction.moebius (N - p) : ℝ) =
      -(if p ∈ quotientClass N s 1 then 1 else 0) +
       (if p ∈ quotientClass N s 2 then 1 else 0) -
       (if p ∈ quotientClass N s 3 then 1 else 0) +
       (if p ∈ quotientClass N s 4 then 1 else 0) := by
  classical
  by_cases hsf : Squarefree (N - p)
  · obtain ⟨hb, hbSq, hminb, hlo, hhi, hmu⟩ :=
      actual_layer_quotient_data N p s hp hs hsf
    have hreal : -(ArithmeticFunction.moebius (N - p) : ℝ) =
        ((-1 : ℤ) ^ ArithmeticFunction.cardFactors ((N - p) / s) : ℝ) := by
      exact_mod_cast hmu.trans (ArithmeticFunction.moebius_apply_of_squarefree hbSq)
    rw [hreal]
    simp only [quotientClass, Finset.mem_filter, hp, hsf, true_and]
    interval_cases hj : ArithmeticFunction.cardFactors ((N - p) / s) <;> norm_num [hj]
  · have hzero : ArithmeticFunction.moebius (N - p) = 0 := by
      by_contra hne
      exact hsf (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hne)
    simp [quotientClass, hsf, hzero]

theorem actual_layer_signed_sum
    (N s : ℕ) (hs : s ∈ stripF N) :
    -(∑ p ∈ layer N s, (ArithmeticFunction.moebius (N - p) : ℝ)) =
      -((quotientClass N s 1).card : ℝ) +
       ((quotientClass N s 2).card : ℝ) -
       ((quotientClass N s 3).card : ℝ) +
       ((quotientClass N s 4).card : ℝ) := by
  classical
  calc
    -(∑ p ∈ layer N s, (ArithmeticFunction.moebius (N - p) : ℝ)) =
        ∑ p ∈ layer N s, -(ArithmeticFunction.moebius (N - p) : ℝ) :=
      (Finset.sum_neg_distrib _).symm
    _ = ∑ p ∈ layer N s,
        (-(if p ∈ quotientClass N s 1 then 1 else 0) +
          (if p ∈ quotientClass N s 2 then 1 else 0) -
          (if p ∈ quotientClass N s 3 then 1 else 0) +
          (if p ∈ quotientClass N s 4 then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro p hp
      exact layer_element_moebius_classes N p s hp hs
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      have hc (j : ℕ) :
          (∑ p ∈ layer N s, (if p ∈ quotientClass N s j then (1 : ℝ) else 0)) =
          ((quotientClass N s j).card : ℝ) := by
        rw [← Finset.sum_filter]
        have hf : (layer N s).filter (fun p => p ∈ quotientClass N s j) =
            quotientClass N s j := by
          ext p
          simp [quotientClass, and_left_comm]
        rw [hf]
        simp
      rw [hc 1, hc 2, hc 3, hc 4]

def evenMass (N s : ℕ) : ℝ :=
  ((quotientClass N s 2).card : ℝ) + ((quotientClass N s 4).card : ℝ)

def oddMass (N s : ℕ) : ℝ :=
  ((quotientClass N s 1).card : ℝ) + ((quotientClass N s 3).card : ℝ)

def totalEven (N : ℕ) : ℝ := ∑ s ∈ stripF N, evenMass N s

def totalOverlap (N : ℕ) : ℝ :=
  ∑ s ∈ stripF N, min (evenMass N s) (oddMass N s)

def actualM (N : ℕ) : ℕ :=
  ((centralI N).filter (fun p => N < (N - p).minFac ^ 5)).card

def layerSignedSum (N s : ℕ) : ℝ :=
  -(∑ p ∈ layer N s, (ArithmeticFunction.moebius (N - p) : ℝ))

def totalSigned (N : ℕ) : ℝ :=
  ∑ s ∈ stripF N, layerSignedSum N s

def totalVariation (N : ℕ) : ℝ :=
  ∑ s ∈ stripF N, |layerSignedSum N s|

theorem max_zero_eq_half_signed_abs (x : ℝ) :
    max 0 x = (x + |x|) / 2 := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_right hx, abs_of_nonneg hx]
    ring
  · have hx' : x < 0 := lt_of_not_ge hx
    rw [max_eq_left (le_of_lt hx'), abs_of_neg hx']
    ring

theorem max_zero_sub_eq_sub_min (a b : ℝ) :
    max 0 (a - b) = a - min a b := by
  by_cases hab : a ≤ b
  · rw [max_eq_left (sub_nonpos.mpr hab), min_eq_left hab]
    ring
  · have hba : b ≤ a := le_of_not_ge hab
    rw [max_eq_right (sub_nonneg.mpr hba), min_eq_right hba]

theorem actual_loss_eq_even_sub_overlap (N : ℕ) :
    (∑ s ∈ stripF N,
      max 0 (-(∑ p ∈ layer N s, (ArithmeticFunction.moebius (N - p) : ℝ)))) =
      totalEven N - totalOverlap N := by
  classical
  unfold totalEven totalOverlap
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  rw [actual_layer_signed_sum N s hs]
  have heq :
      -((quotientClass N s 1).card : ℝ) +
        ((quotientClass N s 2).card : ℝ) -
        ((quotientClass N s 3).card : ℝ) +
        ((quotientClass N s 4).card : ℝ) = evenMass N s - oddMass N s := by
    unfold evenMass oddMass
    ring
  rw [heq, max_zero_sub_eq_sub_min]

theorem actual_loss_eq_signed_total_add_variation (N : ℕ) :
    (∑ s ∈ stripF N, max 0 (layerSignedSum N s)) =
      (totalSigned N + totalVariation N) / 2 := by
  classical
  unfold totalSigned totalVariation
  calc
    (∑ s ∈ stripF N, max 0 (layerSignedSum N s)) =
        ∑ s ∈ stripF N, (layerSignedSum N s + |layerSignedSum N s|) / 2 := by
      apply Finset.sum_congr rfl
      intro s hs
      exact max_zero_eq_half_signed_abs (layerSignedSum N s)
    _ = (∑ s ∈ stripF N, layerSignedSum N s +
          ∑ s ∈ stripF N, |layerSignedSum N s|) / 2 := by
      calc
        _ = ∑ s ∈ stripF N,
              ((layerSignedSum N s + |layerSignedSum N s|) * (2 : ℝ)⁻¹) := by
          simp only [div_eq_mul_inv]
        _ = (∑ s ∈ stripF N,
              (layerSignedSum N s + |layerSignedSum N s|)) * (2 : ℝ)⁻¹ := by
          rw [Finset.sum_mul]
        _ = ((∑ s ∈ stripF N, layerSignedSum N s) +
              ∑ s ∈ stripF N, |layerSignedSum N s|) * (2 : ℝ)⁻¹ := by
          rw [Finset.sum_add_distrib]
        _ = _ := by ring

theorem official_finite_goal_iff_signed_variation (N : ℕ) :
    ((∑ s ∈ stripF N,
      max 0 (-(∑ p ∈ layer N s, (ArithmeticFunction.moebius (N - p) : ℝ)))) ≤
        (actualM N : ℝ) / 6) ↔
      totalSigned N + totalVariation N ≤ (actualM N : ℝ) / 3 := by
  change ((∑ s ∈ stripF N, max 0 (layerSignedSum N s)) ≤
      (actualM N : ℝ) / 6) ↔ _
  rw [actual_loss_eq_signed_total_add_variation]
  constructor <;> intro h <;> linarith

theorem official_finite_goal_iff_overlap (N : ℕ) :
    ((∑ s ∈ stripF N,
      max 0 (-(∑ p ∈ (centralI N).filter (fun p => (N - p).minFac = s),
        (ArithmeticFunction.moebius (N - p) : ℝ)))) ≤ (actualM N : ℝ) / 6) ↔
      totalEven N - (actualM N : ℝ) / 6 ≤ totalOverlap N := by
  change ((∑ s ∈ stripF N,
    max 0 (-(∑ p ∈ layer N s, (ArithmeticFunction.moebius (N - p) : ℝ)))) ≤
      (actualM N : ℝ) / 6) ↔ _
  rw [actual_loss_eq_even_sub_overlap]
  constructor <;> intro h <;> linarith

theorem actual_loss_eq_strip_without_divisors (N : ℕ) :
    (∑ s ∈ stripF N,
      max 0 (-(∑ p ∈ layer N s, (ArithmeticFunction.moebius (N - p) : ℝ)))) =
    ∑ s ∈ (stripF N).filter (fun s => ¬ s ∣ N),
      max 0 (-(∑ p ∈ layer N s, (ArithmeticFunction.moebius (N - p) : ℝ))) := by
  classical
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro s hs
  by_cases hd : s ∣ N
  · simp [hd, actual_layer_empty_if_factor_divides_N N s hs hd]
  · simp [hd]

def OfficialTarget : Prop :=
  ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
    let P := (Finset.range N).filter Nat.Prime
    let I := P.filter (fun p => N < 3*p ∧ 3*p < 2*N ∧ 1 < N-p)
    let M := (I.filter (fun p => N < (N-p).minFac^5)).card
    let F := (Finset.Icc 2 N).filter (fun s => s.Prime ∧ N < s^6 ∧ s^5 ≤ N)
    (∑ s ∈ F, max 0 (-(∑ p ∈ I.filter (fun p => (N-p).minFac = s),
      (ArithmeticFunction.moebius (N-p) : ℝ)))) ≤ (M : ℝ)/6

theorem official_eventual_goal_iff_overlap :
    OfficialTarget ↔
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
      totalEven N - (actualM N : ℝ) / 6 ≤ totalOverlap N := by
  constructor
  · rintro ⟨N₀, h4, hN⟩
    refine ⟨N₀, h4, ?_⟩
    intro N hge heven
    exact (official_finite_goal_iff_overlap N).mp (hN N hge heven)
  · rintro ⟨N₀, h4, hN⟩
    refine ⟨N₀, h4, ?_⟩
    intro N hge heven
    exact (official_finite_goal_iff_overlap N).mpr (hN N hge heven)


end MobiusFrozenLayer20261215

