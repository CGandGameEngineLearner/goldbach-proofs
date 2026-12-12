import ModulusSum
import Conjectures.Cuts.Taska9bd12d612935d50939c1bca

/-!
# Conditional distribution of primes for all moduli below level three fifths

The sole hypothesis is the small-square-divisor premise of
`Cut1cc83cafa36016d286154ff7` (task `79a7f66417016c67f2ca8c79`).
The large-square-divisor estimate is the proved companion theorem.
-/

namespace BVModulusLift

open Filter Finset Real

noncomputable section

/-- The frozen premise, with its existential majorant on the original modulus set. -/
def SmallSquareEstimate : Prop :=
  let R := fun X : ℕ => (Icc 1 ⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊).filter (fun q => ¬ Squarefree q)
  let E := fun (X q a : ℕ) => |psi X q a - (X : ℝ) / q.totient|
  let big := fun (L q : ℕ) => (q.divisors.filter (fun d => L < d ∧ d ^ 2 ∣ q)).Nonempty
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∃ T : ℕ, 0 < C ∧ ∀ X ≥ T,
    let L := ⌈(log (X : ℝ)) ^ (A + 2)⌉₊
    let S := (R X).filter (fun q => ¬ big L q)
    ∃ B : ℕ → ℝ, (∀ q ∈ S, ∀ a : ℕ, a.Coprime q → E X q a ≤ B q) ∧
      ∑ q ∈ S, B q ≤ C * (X : ℝ) / (log (X : ℝ)) ^ A

private theorem eventually_cutoff_cost (A : ℝ) :
    ∀ᶠ X : ℕ in atTop, (⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊ : ℝ) * log X ≤
      (X : ℝ) / (log (X : ℝ)) ^ A := by
  have hlog : ∀ᶠ x : ℝ in atTop, (log x) ^ (A + 1) ≤ x ^ (2 / 5 : ℝ) := by
    filter_upwards [(isLittleO_log_rpow_rpow_atTop (A + 1)
      (by norm_num : (0 : ℝ) < 2 / 5)).bound (by norm_num : (0 : ℝ) < 1),
      eventually_ge_atTop (1 : ℝ)] with x h hx
    simpa only [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (log_nonneg hx) _),
      abs_of_nonneg (rpow_nonneg (by linarith : 0 ≤ x) _), one_mul] using h
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hlog,
    eventually_ge_atTop (2 : ℕ)] with X h hX
  have hx : (1 : ℝ) < X := by exact_mod_cast hX
  have hp := log_pos hx
  apply (le_div_iff₀ (rpow_pos_of_pos hp A)).2
  calc
    _ = (⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊ : ℝ) * (log X) ^ (A + 1) := by
      rw [rpow_add hp, rpow_one]; ring
    _ ≤ (X : ℝ) ^ (3 / 5 : ℝ) * (X : ℝ) ^ (2 / 5 : ℝ) :=
      mul_le_mul (Nat.floor_le (by positivity)) h (rpow_nonneg hp.le _) (by positivity)
    _ = X := by rw [← rpow_add (by linarith : (0 : ℝ) < X)]; norm_num

/-- All positive moduli up to one quarter of the three-fifths cutoff,
with an arbitrary fixed positive logarithmic saving. -/
theorem sum_worst_quarter_distribution (hSmall : SmallSquareEstimate) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∃ T : ℕ, 0 < C ∧ ∀ X ≥ T,
      ∑ q ∈ Icc 1 (⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊ / 4), worst X q ≤
        C * (X : ℝ) / (log (X : ℝ)) ^ A := by
  intro A hA
  obtain ⟨C, T, hC, hB⟩ := hSmall A hA
  obtain ⟨U, hU⟩ := eventually_atTop.1 (eventually_cutoff_cost A)
  refine ⟨5 * C + 13, max 4 (max T U), by linarith, ?_⟩
  intro X hX
  let Q := ⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊
  let t := log (X : ℝ)
  let L := ⌈t ^ (A + 2)⌉₊
  have h4 : 4 ≤ X := by omega
  have hx : (4 : ℝ) ≤ X := by exact_mod_cast h4
  have ht : 1 < t := by
    calc 1 = log (exp 1) := (log_exp 1).symm
         _ < log (X : ℝ) := log_lt_log (exp_pos _) (exp_one_lt_three.trans (by linarith))
  have ht0 : 0 < t := by linarith
  have hceil : t ^ (A + 2) ≤ (L : ℝ) := Nat.le_ceil _
  have hL : 2 ≤ L := by
    have h := (one_lt_rpow ht (by linarith : 0 < A + 2)).trans_le hceil
    exact_mod_cast h
  have hQ : Q ≤ X := Nat.floor_le_of_le (by
    calc (X : ℝ) ^ (3 / 5 : ℝ) ≤ (X : ℝ) ^ (1 : ℝ) :=
           rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
         _ = _ := rpow_one _)
  obtain ⟨B, hpoint, hsum⟩ := hB X (by omega)
  let S := ((Icc 1 Q).filter (fun q => ¬ Squarefree q)).filter (fun q =>
    ¬ (q.divisors.filter (fun d => L < d ∧ d ^ 2 ∣ q)).Nonempty)
  have hset : smallModuli Q L = S := by
    unfold smallModuli S hasLargeSquare
    congr
  change ∀ q ∈ S, ∀ a : ℕ, a.Coprime q → |psi X q a - (X : ℝ) / q.totient| ≤ B q at hpoint
  change ∑ q ∈ S, B q ≤ C * (X : ℝ) / t ^ A at hsum
  rw [← hset] at hpoint hsum
  obtain ⟨hlarge, htail⟩ := Conjectures.Cuts.Taska9bd12d612935d50939c1bca X L h4 (by omega)
  have htail' : ∑ q ∈ largeModuli X L, 6 * (X : ℝ) * log X / q ≤
      12 * (X : ℝ) * (log X) ^ 2 / L := by
    convert htail using 2
    ext q
    simp [largeModuli, hasLargeSquare]
  have hfinite := sum_worst_explicit_tail (Q := Q) (L := L) (by omega : 1 ≤ X) hQ hL B
    (C * (X : ℝ) / t ^ A) hpoint hsum hlarge htail'
  have hslack : 12 * (X : ℝ) * t ^ 2 / L ≤ 12 * (X : ℝ) / t ^ A := by
    apply (div_le_div_iff₀ (by exact_mod_cast (show 0 < L by omega)) (rpow_pos_of_pos ht0 A)).2
    rw [rpow_add ht0, rpow_two] at hceil
    nlinarith only [mul_le_mul_of_nonneg_left hceil (show 0 ≤ 12 * (X : ℝ) by positivity)]
  have hcost : (Q : ℝ) * t ≤ (X : ℝ) / t ^ A := hU X (by omega)
  calc
    _ ≤ 5 * (C * (X : ℝ) / t ^ A) + 12 * (X : ℝ) * t ^ 2 / L + (Q : ℝ) * t := hfinite
    _ ≤ 5 * (C * (X : ℝ) / t ^ A) + 12 * (X : ℝ) / t ^ A + (X : ℝ) / t ^ A :=
      add_le_add (add_le_add_right hslack _) hcost
    _ = _ := by dsimp [t]; ring

/-- At every fixed real exponent strictly below three fifths the quarter factor
is eventually absorbed, even after taking the integer cutoffs. -/
theorem sum_worst_subcritical_distribution (hSmall : SmallSquareEstimate)
    (σ : ℝ) (hσ : σ < 3 / 5) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∃ T : ℕ, 0 < C ∧ ∀ X ≥ T,
      ∑ q ∈ Icc 1 ⌊(X : ℝ) ^ σ⌋₊, worst X q ≤ C * (X : ℝ) / (log (X : ℝ)) ^ A := by
  intro A hA
  obtain ⟨C, T, hC, hbudget⟩ := sum_worst_quarter_distribution hSmall A hA
  have hgrowth : ∀ᶠ X : ℕ in atTop, (4 : ℝ) ≤ (X : ℝ) ^ (3 / 5 - σ) :=
    (tendsto_rpow_atTop (sub_pos.mpr hσ) |>.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 4
  obtain ⟨U, hU⟩ := eventually_atTop.1 hgrowth
  refine ⟨C, max 1 (max T U), hC, ?_⟩
  intro X hX
  have hx : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hcut : ⌊(X : ℝ) ^ σ⌋₊ * 4 ≤ ⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊ := by
    apply Nat.le_floor
    push_cast
    calc
      _ ≤ (X : ℝ) ^ σ * (X : ℝ) ^ (3 / 5 - σ) :=
        mul_le_mul (Nat.floor_le (rpow_nonneg hx.le _)) (hU X (by omega)) (by norm_num)
          (rpow_nonneg hx.le _)
      _ = _ := by rw [← rpow_add hx]; ring_nf
  apply le_trans _ (hbudget X (by omega))
  apply sum_le_sum_of_subset_of_nonneg
  · intro q hq
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hq
    exact mem_Icc.mpr ⟨hlo, by omega⟩
  · intro q hq _
    exact (abs_nonneg _).trans (error_le_worst (by have := (mem_Icc.mp hq).1; omega)
      (Nat.coprime_one_left q))

end

end BVModulusLift
