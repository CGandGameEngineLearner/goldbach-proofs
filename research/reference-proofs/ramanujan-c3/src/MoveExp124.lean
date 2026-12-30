import TensorSides124
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Integration TensorProduct
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem slide_pow (L R : End ℂ V) (h : Commute L R) (y : V) (hy : L y = R y)
    (k : ℕ) : (L^k) y = (R^k) y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',pow_succ R,mul_apply_eq_comp,ih,← mul_apply_eq_comp,(h.pow_right k).eq,
      mul_apply_eq_comp,hy,mul_apply_eq_comp]

theorem slide_exp (N : End ℂ V) (y : V ⊗[ℂ] V) (hy : nilSquare N y = 0)
    (n : ℕ) (t : ℂ) :
    sideL (truncated n N t) y = sideR (truncated n N (-t)) y := by
  have h : sideL N y = (-sideR N) y := eq_neg_of_add_eq_zero_left hy
  unfold truncated
  rw [map_sum,map_sum,LinearMap.sum_apply,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_smul,map_pow,map_pow,LinearMap.smul_apply,LinearMap.smul_apply,
    slide_pow _ _ (sides_commute N N).neg_right y h]
  rcases Nat.even_or_odd i with hi|hi
  · rw [hi.neg_pow,hi.neg_pow]
  · rw [hi.neg_pow,hi.neg_pow,LinearMap.neg_apply,neg_div,neg_smul,smul_neg]

#print axioms slide_exp
