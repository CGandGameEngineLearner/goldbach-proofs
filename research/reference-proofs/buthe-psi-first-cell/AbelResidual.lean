import WeightLink

open Finset
namespace ButheAnchor.Seven

noncomputable def discrepancy (q : ℕ) : ℤ := mertens (A/q)-largeValue q

/-- Discrete summation by parts with the exact endpoint term. -/
theorem factorial_abel (d : ℕ → ℤ) (k : ℕ) :
    (∑ j ∈ range k, ((d (j+1)-d (j+2):ℤ):ℝ)*Real.log (j+1).factorial) =
    (∑ j ∈ range k, (d (j+1):ℝ)*Real.log (j+1:ℕ)) -
      (d (k+1):ℝ)*Real.log k.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,sum_range_succ,ih]
    have expand : Real.log (k+1).factorial=Real.log (k+1:ℕ)+Real.log k.factorial := by
      rw [Nat.factorial_succ,Nat.cast_mul,Real.log_mul (by exact_mod_cast Nat.succ_ne_zero k)
        (by exact_mod_cast Nat.factorial_ne_zero k)]
    rw [expand,Int.cast_sub]
    ring

theorem residual_formula {tbl : ℕ → ℤ}
    (high : ∀ i < R, tbl i=coeff i)
    (low : ∀ q, 0<q → q<R → tbl (R+q-1)=largeValue q-largeValue (q+1))
    (base : largeValue R=mertens (A/R)) :
    Chebyshev.psi (A:ℝ)-logSum tbl =
    ∑ j ∈ range 999999, (discrepancy (j+1):ℝ)*Real.log (j+1:ℕ) := by
  rw [exact_anchor_sum]
  change logSum coeff-logSum tbl=_
  unfold logSum
  rw [←sum_sub_distrib]
  let f := fun i => (coeff i:ℝ)*Real.log (arg i).factorial - (tbl i:ℝ)*Real.log (arg i).factorial
  change (∑ i ∈ range (R+999999), f i)=_
  rw [sum_range_add]
  have head : (∑ i ∈ range R, f i)=0 := by
    apply sum_eq_zero
    intro i hi
    simp only [f,high i (mem_range.mp hi),sub_self]
  rw [head,zero_add]
  have tail : (∑ j ∈ range 999999, f (R+j)) =
      ∑ j ∈ range 999999, ((discrepancy (j+1)-discrepancy (j+2):ℤ):ℝ)*Real.log (j+1).factorial := by
    apply sum_congr rfl
    intro j hj
    have pos : j+1 < R := by have hit := mem_range.mp hj; dsimp [R]; omega
    have h := low (j+1) (by omega) pos
    rw [show R+(j+1)-1=R+j by omega] at h
    simp only [f,coeff,arg,show ¬ R+j < R by omega,ite_false,Nat.add_sub_cancel_left,h,discrepancy]
    push_cast; ring
  rw [tail,factorial_abel]
  have d : discrepancy (999999+1)=0 := sub_eq_zero.mpr base.symm
  rw [d,Int.cast_zero,zero_mul,sub_zero]

end ButheAnchor.Seven
