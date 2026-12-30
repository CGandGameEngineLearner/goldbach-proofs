import Leading179
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
open Filter Topology PowerSeries
noncomputable section
variable {k K : Type} [Field k] [Finite k] [NormedField K] [CompleteSpace K]
  [IsUltrametricDist K] (j : k →+* K) (f : PowerSeries k) (u : K)

omit [IsUltrametricDist K] in
theorem subst_mul (g : PowerSeries k) (hu : ‖u‖ < 1) :
    substValue j (f*g) u = substValue j f u * substValue j g u := by
  have hs (p : PowerSeries k) : Summable (fun n => ‖term j p u n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (term_bound j p u)
      (summable_geometric_of_lt_one (norm_nonneg _) hu)
  unfold substValue
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hs f) (hs g)]
  apply tsum_congr
  intro n
  rw [term,coeff_mul,map_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have h : i.1 + i.2 = n := by simpa using hi
  rw [map_mul,← h,pow_add,term,term,mul_mul_mul_comm]

def substHom (hu : ‖u‖ < 1) : PowerSeries k →+* K where
  toFun p := substValue j p u
  map_zero' := by simp [substValue,term]
  map_one' := by
    unfold substValue
    rw [tsum_eq_single 0]
    · simp [term]
    intro n hn
    simp [term,coeff_one,hn]
  map_add' p q := by
    unfold substValue
    rw [← (term_summable j p u hu).tsum_add (term_summable j q u hu)]
    simp [term,add_mul]
  map_mul' p q := subst_mul j p u q hu
#print axioms substHom
