import Lib.GroupScheme.Tate.NormedLogarithm
import Mathlib

/-!
# An idempotent matrix over a local ring factors through a free module (node H1.LA1)

Let `e` be a square matrix over a commutative local ring with `e * e = e`. The image of `e` is a
direct summand of a finite free module, hence finite and projective, hence free. Choosing a basis
of the image gives matrices `U` and `V` with `U * V = 1` and `V * U = e`.

## Main results

* `exists_factor`: an idempotent matrix `e` over a commutative local ring is `V * U` with
  `U * V = 1`.
* `isLocalRing_unitBall`: the closed unit ball of a field with an ultrametric norm is a local
  ring. It is a theorem, not an instance.
* `exists_integral_factor`: an idempotent matrix `e` with entries of norm `≤ 1` over a field with
  an ultrametric norm is `V * U` with `U * V = 1`, where `U` and `V` have entries of norm `≤ 1`.
* `mul_idempotent_eq`, `mul_one_sub_idempotent_eq`: if `Uw * Vw = 1` then `Uw * (Vw * Uw) = Uw`;
  if `U' * V' = 1` and `V' * U' = 1 - e` then `U' * (1 - e) = U'`.
* `block_inverse`: if `Uw * Vw = 1`, `U' * V' = 1` and `V' * U' = 1 - Vw * Uw`, then the matrix
  with the rows of `Uw` followed by the rows of `U'` and the matrix with the columns of `Vw`
  followed by the columns of `V'` are inverse to each other.
-/

open Matrix Tate.NormedLogarithm

namespace Tate.IdempotentFactor

/-! ### The factorisation over a local ring -/

/-- An idempotent square matrix `e` over a commutative local ring factors through a free module:
there are a natural number `r` and matrices `U` (`r` rows) and `V` (`r` columns) with `U * V = 1`
and `V * U = e`. The image of `e` is a direct summand of a finite free module, so it is finite and
projective, hence free; `U` is `e` followed by the coordinates in a basis of the image, and `V` is
the inclusion of the image written in that basis. -/
theorem exists_factor {R ι : Type*} [CommRing R] [IsLocalRing R] [Fintype ι] [DecidableEq ι]
    (e : Matrix ι ι R) (he : e * e = e) :
    ∃ (r : ℕ) (U : Matrix (Fin r) ι R) (V : Matrix ι (Fin r) R), U * V = 1 ∧ V * U = e := by
  set f : (ι → R) →ₗ[R] (ι → R) := Matrix.toLin' e with hf
  have hff : ∀ x, f (f x) = f x := by
    intro x
    rw [hf, ← LinearMap.comp_apply, ← Matrix.toLin'_mul, he]
  have hsplit : f.rangeRestrict ∘ₗ (LinearMap.range f).subtype = LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨x, y, rfl⟩
    exact Subtype.ext (hff y)
  have : Module.Projective R (LinearMap.range f) := Module.Projective.of_split _ _ hsplit
  have : Module.Free R (LinearMap.range f) := Module.free_of_flat_of_isLocalRing
  let b := Module.finBasis R (LinearMap.range f)
  refine ⟨Module.finrank R (LinearMap.range f),
    LinearMap.toMatrix' (b.equivFun.toLinearMap ∘ₗ f.rangeRestrict),
    LinearMap.toMatrix' ((LinearMap.range f).subtype ∘ₗ b.equivFun.symm.toLinearMap), ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    congr 1
    apply LinearMap.ext
    intro x
    change b.equivFun (f.rangeRestrict ((LinearMap.range f).subtype (b.equivFun.symm x))) = x
    rw [show f.rangeRestrict ((LinearMap.range f).subtype (b.equivFun.symm x)) =
      b.equivFun.symm x from LinearMap.congr_fun hsplit _, LinearEquiv.apply_symm_apply]
  · rw [← LinearMap.toMatrix'_comp]
    conv_rhs => rw [← LinearMap.toMatrix'_toLin' e]
    congr 1
    apply LinearMap.ext
    intro x
    change ((b.equivFun.symm (b.equivFun (f.rangeRestrict x)) : LinearMap.range f) : ι → R) =
      Matrix.toLin' e x
    rw [LinearEquiv.symm_apply_apply]
    rfl

/-! ### The unit ball is a local ring -/

section Normed

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

variable (K) in
/-- The closed unit ball of a field with an ultrametric norm is a local ring: an element `a` of
norm `1` has its inverse in the ball, and if `a` has norm `< 1` then `1 - a` is a unit. This is a
theorem, not an instance. -/
theorem isLocalRing_unitBall : IsLocalRing (unitBall K) := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a ↦ ?_
  rcases lt_or_eq_of_le (mem_unitBall.mp a.2) with hlt | h1
  · right
    have hj := mem_jacobson_of_norm_lt_one hlt
    rw [Ideal.jacobson_bot, Ring.mem_jacobson_iff] at hj
    have h := hj (-1)
    rwa [mul_neg, mul_one, neg_add_eq_sub] at h
  · left
    have hne : (a : K) ≠ 0 := fun h ↦ by
      rw [h, norm_zero] at h1
      exact zero_ne_one h1
    have hinv : (a : K)⁻¹ ∈ unitBall K := by
      rw [mem_unitBall, norm_inv, h1, inv_one]
    exact isUnit_iff_exists_inv.mpr ⟨⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ hne)⟩

/-! ### The factorisation in norm form -/

/-- An idempotent square matrix `e` with entries of norm `≤ 1` over a field with an ultrametric
norm factors through a free module over the unit ball: there are a natural number `r` and
matrices `U` (`r` rows) and `V` (`r` columns) with entries of norm `≤ 1` such that `U * V = 1` and
`V * U = e`. -/
theorem exists_integral_factor {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Matrix ι ι K)
    (hint : ∀ i j, ‖e i j‖ ≤ 1) (he : e * e = e) :
    ∃ (r : ℕ) (U : Matrix (Fin r) ι K) (V : Matrix ι (Fin r) K),
      (∀ i j, ‖U i j‖ ≤ 1) ∧ (∀ i j, ‖V i j‖ ≤ 1) ∧ U * V = 1 ∧ V * U = e := by
  have : IsLocalRing (unitBall K) := isLocalRing_unitBall K
  have hinj : Function.Injective
      (fun M : Matrix ι ι (unitBall K) ↦ M.map (unitBall K).subtype) :=
    Matrix.map_injective (unitBall K).subtype_injective
  have he' : liftMatrix e * liftMatrix e = liftMatrix e := by
    apply hinj
    change (liftMatrix e * liftMatrix e).map (unitBall K).subtype =
      (liftMatrix e).map (unitBall K).subtype
    rw [Matrix.map_mul, map_liftMatrix hint, he]
  obtain ⟨r, U, V, hUV, hVU⟩ := exists_factor (liftMatrix e) he'
  refine ⟨r, U.map (unitBall K).subtype, V.map (unitBall K).subtype, fun i j ↦ (U i j).2,
    fun i j ↦ (V i j).2, ?_, ?_⟩
  · rw [← Matrix.map_mul, hUV, Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [← Matrix.map_mul, hVU, map_liftMatrix hint]

end Normed

/-! ### The block inverse -/

section Block

variable {R σ ι ρ : Type*} [CommRing R] [Fintype σ] [Fintype ι] [Fintype ρ]
  [DecidableEq σ] [DecidableEq ι] [DecidableEq ρ]

omit [DecidableEq ι] in
/-- If `Uw * Vw = 1` then `Uw * e = Uw` for the idempotent `e = Vw * Uw`. -/
theorem mul_idempotent_eq (Uw : Matrix σ ι R) (Vw : Matrix ι σ R) (h : Uw * Vw = 1) :
    Uw * (Vw * Uw) = Uw := by
  rw [← Matrix.mul_assoc, h, Matrix.one_mul]

/-- If `U' * V' = 1` and `V' * U' = 1 - e` then `U' * (1 - e) = U'`. -/
theorem mul_one_sub_idempotent_eq (e : Matrix ι ι R) (U' : Matrix ρ ι R) (V' : Matrix ι ρ R)
    (h : U' * V' = 1) (h' : V' * U' = 1 - e) : U' * (1 - e) = U' := by
  rw [← h', ← Matrix.mul_assoc, h, Matrix.one_mul]

/-- The block inverse. Let `Uw * Vw = 1`, `U' * V' = 1` and `V' * U' = 1 - Vw * Uw`. Then the
matrix with the rows of `Uw` followed by the rows of `U'` and the matrix with the columns of `Vw`
followed by the columns of `V'` are inverse to each other. -/
theorem block_inverse (Uw : Matrix σ ι R) (Vw : Matrix ι σ R) (U' : Matrix ρ ι R)
    (V' : Matrix ι ρ R) (hw : Uw * Vw = 1) (h : U' * V' = 1) (h' : V' * U' = 1 - Vw * Uw) :
    (Matrix.of (Sum.elim Uw U') : Matrix (σ ⊕ ρ) ι R) *
        (Matrix.of fun z ↦ Sum.elim (Vw z) (V' z) : Matrix ι (σ ⊕ ρ) R) = 1 ∧
      (Matrix.of fun z ↦ Sum.elim (Vw z) (V' z) : Matrix ι (σ ⊕ ρ) R) *
        (Matrix.of (Sum.elim Uw U') : Matrix (σ ⊕ ρ) ι R) = 1 := by
  have hV' : (1 - Vw * Uw) * V' = V' := by
    rw [← h', Matrix.mul_assoc, h, Matrix.mul_one]
  have hUV' : Uw * V' = 0 := by
    rw [← hV', ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, mul_idempotent_eq Uw Vw hw,
      sub_self, Matrix.zero_mul]
  have hU'V : U' * Vw = 0 := by
    rw [← mul_one_sub_idempotent_eq (Vw * Uw) U' V' h h', Matrix.mul_assoc, Matrix.sub_mul,
      Matrix.one_mul, Matrix.mul_assoc, hw, Matrix.mul_one, sub_self, Matrix.mul_zero]
  constructor
  · ext (s | r) (t | q)
    · exact (congrFun (congrFun hw s) t).trans (by simp [Matrix.one_apply])
    · exact (congrFun (congrFun hUV' s) q).trans (by simp)
    · exact (congrFun (congrFun hU'V r) t).trans (by simp)
    · exact (congrFun (congrFun h r) q).trans (by simp [Matrix.one_apply])
  · have hsum : Vw * Uw + V' * U' = 1 := by
      rw [h', add_sub_cancel]
    ext i j
    rw [← hsum, Matrix.mul_apply, Fintype.sum_sum_type]
    rfl

end Block

end Tate.IdempotentFactor
