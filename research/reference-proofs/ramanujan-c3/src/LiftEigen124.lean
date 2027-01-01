import SquareUnipotent124
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Integration TensorProduct
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem lift_eigen_kernel {A L u : End ℂ V} (hu : IsNilpotent (u-1))
    (ha : Commute A u) (hl : Commute L u) {z : ℂ}
    (x : V) (hx : x ≠ 0) (he : A x = z • x) (hk : L x = 0) :
    ∃ y : V, y ≠ 0 ∧ L y = 0 ∧ (A*u) y = z • y := by
  obtain ⟨n,hn⟩ := hu
  have hh : ((u-1)^n) x = 0 := by rw [hn];rfl
  clear hn
  induction n generalizing x with
  | zero => exact (hx hh).elim
  | succ n ih =>
    by_cases h : (u-1) x = 0
    · have h0 : u x = x := sub_eq_zero.mp h
      exact ⟨x,hx,hk,by rw [mul_apply_eq_comp,h0,he]⟩
    rw [pow_succ,mul_apply_eq_comp] at hh
    refine ih _ h ?_ ?_ hh
    · rw [← mul_apply_eq_comp,(ha.sub_right (Commute.one_right _)).eq,
        mul_apply_eq_comp,he,map_smul]
    · rw [← mul_apply_eq_comp,(hl.sub_right (Commute.one_right _)).eq,
        mul_apply_eq_comp,hk,map_zero]

theorem nil_square_commute {N u : End ℂ V} (h : Commute N u) :
    Commute (nilSquare N) (TensorProduct.map u u) := by
  change (nilSquare N) * TensorProduct.map u u = TensorProduct.map u u * (nilSquare N)
  have he (x : V) : N (u x) = u (N x) := DFunLike.congr_fun h.eq x
  ext x y
  simp [nilSquare,he]

#print axioms lift_eigen_kernel
#print axioms nil_square_commute
