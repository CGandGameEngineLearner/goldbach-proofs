import Mathlib

namespace UniformRad

variable {E : Type} [Field E] {n : ℕ}
    {H : Subgroup (Matrix (Fin n) (Fin n) E)ˣ}

theorem diag_pow (x : H) (t : Eˣ) (a : Fin n → ℤ)
    (hx : x.val.val = Matrix.diagonal (fun i => t.val ^ a i)) (m : ℕ) :
    (x ^ m).val.val = Matrix.diagonal (fun i => t.val ^ ((m : ℤ) * a i)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    change (x ^ m).val.val * x.val.val = _
    rw [ih, hx, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    rw [Nat.cast_succ, add_mul, one_mul, zpow_add₀ t.ne_zero]

theorem diag_inv (x : H) (t : Eˣ) (a : Fin n → ℤ)
    (hx : x.val.val = Matrix.diagonal (fun i => t.val ^ a i)) :
    (x⁻¹).val.val = Matrix.diagonal (fun i => t.val ^ (-(a i))) := by
  let y := Matrix.diagonal (fun i => t.val ^ (-(a i)))
  have hxy : x.val.val * y = 1 := by
    unfold y
    rw [hx, Matrix.diagonal_mul_diagonal]
    simp only [← zpow_add₀ t.ne_zero, add_neg_cancel, zpow_zero, Matrix.diagonal_one]
  calc
    (x⁻¹).val.val = x.val.inv * (x.val.val * y) := by rw [hxy, Matrix.mul_one]; rfl
    _ = y := by rw [← Matrix.mul_assoc, x.val.inv_val, Matrix.one_mul]

theorem diag_conj (x : H) (t : Eˣ) (a : Fin n → ℤ)
    (hx : x.val.val = Matrix.diagonal (fun i => t.val ^ a i))
    (z : H) (i j : Fin n) :
    (x * z * x⁻¹).val.val i j = t.val ^ (a i - a j) * z.val.val i j := by
  change (x.val.val * z.val.val * (x⁻¹).val.val) i j = _
  rw [hx, diag_inv x t a hx, Matrix.mul_diagonal, Matrix.diagonal_mul, sub_eq_add_neg,
    zpow_add₀ t.ne_zero]
  ring

def rad (d : Fin n → ℤ) (z : H) : Prop :=
  ∀ i j, d i ≤ d j → z.val.val i j = (1 : Matrix (Fin n) (Fin n) E) i j

private lemma rad_tri {d : Fin n → ℤ} {z : H} (hz : rad d z) :
    z.val.val.BlockTriangular (-d) := by
  intro i j hij
  have h : d i < d j := neg_lt_neg_iff.mp hij
  rw [hz _ _ h.le, Matrix.one_apply_ne (fun e => h.ne (congrArg d e))]

private lemma rad_left {d : Fin n → ℤ} {y z : H} (hy : rad d y)
    (ht : z.val.val.BlockTriangular (-d)) (i j : Fin n) (hij : d i ≤ d j) :
    (y * z).val.val i j = z.val.val i j := by
  change (y.val.val * z.val.val) i j = _
  conv_rhs => rw [← Matrix.one_mul z.val.val]
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : d i ≤ d k
  · rw [hy _ _ hk]
  have hkj : (-d) j < (-d) k := neg_lt_neg (lt_of_not_ge hk |>.trans_le hij)
  rw [ht hkj, mul_zero, mul_zero]

theorem rad_inv {d : Fin n → ℤ} {z : H} (hz : rad d z) : rad d z⁻¹ := by
  letI := z.val.isUnit.invertible
  have ht : (z⁻¹).val.val.BlockTriangular (-d) := by
    have h := Matrix.blockTriangular_inv_of_blockTriangular (rad_tri hz)
    rw [Matrix.inv_eq_right_inv z.val.val_inv] at h
    exact h
  intro i j hij
  rw [← rad_left hz ht i j hij, mul_inv_cancel]
  rfl

theorem rad_mul {d : Fin n → ℤ} {y z : H} (hy : rad d y) (hz : rad d z) :
    rad d (y * z) := by
  intro i j hij
  exact (rad_left hy (rad_tri hz) i j hij).trans (hz _ _ hij)

theorem rad_conj (x : H) (t : Eˣ) (a : Fin n → ℤ)
    (hx : x.val.val = Matrix.diagonal (fun i => t.val ^ a i))
    {d : Fin n → ℤ} {z : H} (hz : rad d z) : rad d (x * z * x⁻¹) := by
  intro i j hij
  rw [diag_conj x t a hx z, hz _ _ hij]
  by_cases e : i = j
  · subst j
    rw [sub_self, zpow_zero, one_mul]
  · rw [Matrix.one_apply_ne e, mul_zero]

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] [Valued E Γ]

theorem conj_mem (K : Subgroup H)
    (hK : ∀ z : H, z ∈ K ↔ ∀ i j,
      z.val.val i j ∈ (Valued.v (R := E)).valuationSubring ∧
      z.val.inv i j ∈ (Valued.v (R := E)).valuationSubring)
    (x : H) (t : Eˣ) (d : Fin n → ℤ)
    (hx : x.val.val = Matrix.diagonal (fun i => t.val ^ d i))
    (ht : Valued.v t.val ≤ 1) {z : H} (hz : z ∈ K) (hr : rad d z) :
    x * z * x⁻¹ ∈ K := by
  let O := (Valued.v (R := E)).valuationSubring
  have haux (g : H) (hg : g ∈ K) (hgr : rad d g) (i j : Fin n) :
      (x * g * x⁻¹).val.val i j ∈ O := by
    by_cases he : d i ≤ d j
    · rw [rad_conj x t d hx hgr i j he, Matrix.one_apply]
      split
      · exact O.one_mem
      · exact O.zero_mem
    rw [diag_conj x t d hx, ← Int.toNat_of_nonneg (sub_nonneg.mpr (not_le.mp he).le),
        zpow_natCast]
    exact O.toSubring.mul_mem (O.pow_mem (show t.val ∈ O from ht) _) (((hK g).mp hg i j).1)
  apply (hK _).mpr
  intro i j
  refine ⟨haux z hz hr i j, ?_⟩
  change ((x * z * x⁻¹)⁻¹).val.val i j ∈ O
  rw [mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc]
  exact haux z⁻¹ (K.inv_mem hz) (rad_inv hr) i j

end UniformRad
