import Mathlib

namespace SB
open Matrix

variable {k Γ I J : Type} [Field k] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem blockCoords (P : Matrix I I k) (hne : P ≠ 0) (hp : P*P=P) :
    ∃ (t : ℕ) (u : Matrix I (Fin t) k) (v : Matrix (Fin t) I k),
      0 < t ∧ u*v = P ∧ v*u = 1 := by
  classical
  let W := LinearMap.range P.mulVecLin
  let t := Module.finrank k W
  let e : W ≃ₗ[k] (Fin t → k) := (Module.finBasis k W).equivFun
  let u := LinearMap.toMatrix' (W.subtype.comp e.symm.toLinearMap)
  let v := LinearMap.toMatrix' (e.toLinearMap.comp P.mulVecLin.rangeRestrict)
  have hu (x : Fin t → k) : u.mulVec x = (e.symm x).val := by
    unfold u
    rw [LinearMap.toMatrix'_mulVec]
    rfl
  have hv (x : I → k) : v.mulVec x = e (P.mulVecLin.rangeRestrict x) := by
    unfold v
    rw [LinearMap.toMatrix'_mulVec]
    rfl
  have huv : u * v = P := by
    apply Matrix.ext_iff_mulVec.mpr
    intro x
    rw [← Matrix.mulVec_mulVec, hu, hv, e.symm_apply_apply]
    rfl
  have hvu : v * u = 1 := by
    apply Matrix.ext_iff_mulVec.mpr
    intro x
    rw [← Matrix.mulVec_mulVec, hv, hu, Matrix.one_mulVec]
    have hfix (z : W) : P.mulVecLin.rangeRestrict z.val = z := by
      apply Subtype.ext
      change P.mulVec z.val = z.val
      obtain ⟨y,hy⟩ := z.property
      rw [← hy, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hp]
    rw [hfix, e.apply_symm_apply]
  refine ⟨t,u,v,?_,huv,hvu⟩
  by_contra! ht
  have : IsEmpty (Fin t) := ⟨fun i => (Nat.not_lt_of_ge (Nat.zero_le i.val)) (lt_of_lt_of_le i.isLt ht)⟩
  apply hne
  rw [← huv]
  ext i j
  simp [Matrix.mul_apply]

theorem restrictForm (B P : Matrix I I k) (ht : B.transpose = -B) (hB : IsUnit B)
    (ha : P.transpose * B = B * P) (u : Matrix I J k) (v : Matrix J I k)
    (huv : u*v=P) (hvu : v*u=1) :
    IsUnit (u.transpose * B * u) ∧ (u.transpose * B * u).transpose = -(u.transpose * B * u) := by
  constructor
  · have hpu : P * u = u := by rw [← huv, Matrix.mul_assoc, hvu, Matrix.mul_one]
    have hu : u.transpose * B * P = u.transpose * B := by
      rw [Matrix.mul_assoc, ← ha, ← Matrix.mul_assoc, ← Matrix.transpose_mul, hpu]
    have hi : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hB)
    apply IsUnit.of_mul_eq_one (v * B⁻¹ * v.transpose)
    calc
      _ = (u.transpose * B * (u * v)) * B⁻¹ * v.transpose := by simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [huv,hu, Matrix.mul_assoc u.transpose B B⁻¹, hi, Matrix.mul_one,
          ← Matrix.transpose_mul, hvu, Matrix.transpose_one]
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, ht,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]

theorem dims [CharZero k] (B P : Matrix I I k) (ht : B.transpose = -B) (hB : IsUnit B)
    (ha : P.transpose * B = B * P) (hne : P ≠ 0) (hp : P*P=P) :
    ∃ (r : ℕ) (u : Matrix I (Fin (2*r)) k) (v : Matrix (Fin (2*r)) I k),
      0 < r ∧ u*v = P ∧ v*u = 1 := by
  obtain ⟨t,u,v,htp,hu,hv⟩ := blockCoords P hne hp
  obtain ⟨hc,hs⟩ := restrictForm B P ht hB ha u v hu hv
  have he : Even (Fintype.card (Fin t)) := by
    have hh := congrArg Matrix.det hs
    rw [Matrix.det_transpose,Matrix.det_neg] at hh
    apply (neg_one_pow_eq_one_iff_even (show (-1:k) ≠ 1 by norm_num)).mp
    apply ((Matrix.isUnit_iff_isUnit_det _).mp hc).mul_right_cancel
    rw [one_mul,← hh]
  rw [Fintype.card_fin, even_iff_two_dvd] at he
  obtain ⟨r,rfl⟩ := he
  exact ⟨r,u,v,by omega,hu,hv⟩

end SB
