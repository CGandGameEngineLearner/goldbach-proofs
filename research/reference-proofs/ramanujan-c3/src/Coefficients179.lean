import Annular178
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
open Filter Topology PowerSeries
noncomputable section
variable {k K : Type} [Field k] [Finite k] [NormedField K] [CompleteSpace K]
  [IsUltrametricDist K] (j : k →+* K) (f : PowerSeries k) (u : K)

omit [CompleteSpace K] [IsUltrametricDist K] in
theorem constant_norm {a : k} (ha : a ≠ 0) : ‖j a‖ = 1 := by
  let _ := Fintype.ofFinite k
  have h : 1 < Fintype.card k := Fintype.one_lt_card
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (Nat.sub_ne_zero_of_lt h)).mp
  rw [← norm_pow, ← map_pow, FiniteField.pow_card_sub_one_eq_one a ha, map_one, norm_one, one_pow]

def term (n : ℕ) : K := j (coeff n f) * u ^ n
def substValue : K := ∑' n, term j f u n

omit [CompleteSpace K] [IsUltrametricDist K] in
theorem term_bound (n : ℕ) : ‖term j f u n‖ ≤ ‖u‖^n := by
  unfold term
  rw [norm_mul, norm_pow]
  by_cases h : coeff n f = 0
  · rw [h,map_zero,norm_zero,zero_mul]
    positivity
  rw [constant_norm j h,one_mul]

omit [IsUltrametricDist K] in
theorem term_summable (hu : ‖u‖ < 1) : Summable (term j f u) :=
  (summable_geometric_of_lt_one (norm_nonneg _) hu).of_norm_bounded (term_bound j f u)
#print axioms term_summable
