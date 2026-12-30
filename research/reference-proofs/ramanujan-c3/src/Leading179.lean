import Coefficients179
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
open Filter Topology PowerSeries
noncomputable section
variable {k K : Type} [Field k] [Finite k] [NormedField K] [CompleteSpace K]
  [IsUltrametricDist K] (j : k →+* K) (f : PowerSeries k) (u : K)

omit [CompleteSpace K] in
theorem tail_bound (hu : ‖u‖ < 1) (d : ℕ) :
    ‖∑' n, term j f u (n+d)‖ ≤ ‖u‖^d := by
  apply IsUltrametricDist.norm_tsum_le_of_forall_le
  intro i
  exact (term_bound j f u _).trans
    (pow_le_pow_of_le_one (norm_nonneg _) hu.le (Nat.le_add_left _ _))

theorem substitution_norm (hf : f ≠ 0) (hu : ‖u‖ < 1) (hp : 0 < ‖u‖) :
    ‖substValue j f u‖ = ‖u‖ ^ f.order.toNat := by
  let d := f.order.toNat
  have hz : ∑ i ∈ Finset.range d, term j f u i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [term,coeff_of_lt_order_toNat i (Finset.mem_range.mp hi),map_zero,zero_mul]
  have hd : ‖term j f u d‖ = ‖u‖^d := by
    rw [term,norm_mul,constant_norm j (coeff_order hf),one_mul,norm_pow]
  have ht : ‖∑' n, term j f u (n+(d+1))‖ < ‖term j f u d‖ := by
    rw [hd]
    apply lt_of_le_of_lt (tail_bound j f u hu _)
    rw [pow_succ]
    exact mul_lt_of_lt_one_right (pow_pos hp _) hu
  rw [substValue,← (term_summable j f u hu).sum_add_tsum_nat_add (d+1),
    Finset.sum_range_succ,hz,zero_add,
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm ht.ne',max_eq_left ht.le,hd]
#print axioms substitution_norm
