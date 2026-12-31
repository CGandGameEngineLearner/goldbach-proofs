import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

/-!
# Two-block radicals and their Levi action

Both index types can be arbitrary finite types.  In particular the determinant
identities include empty blocks and remain valid over commutative rings.
-/

noncomputable section

open Matrix

namespace LFInfra.RepAuto.BlockUnipotent

variable {a b R : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
  [CommRing R]

/-- The upper block unipotent with coordinate `X`. -/
def n (X : Matrix a b R) : GL (a ⊕ b) R where
  val := fromBlocks 1 X 0 1
  inv := fromBlocks 1 (-X) 0 1
  val_inv := by simp [fromBlocks_multiply, fromBlocks_one]
  inv_val := by simp [fromBlocks_multiply, fromBlocks_one]

theorem n_injective : Function.Injective (n (a := a) (b := b) (R := R)) := by
  intro X Y h
  exact congrArg (fun g : GL (a ⊕ b) R => toBlocks₁₂ g.val) h

theorem n_add (X Y : Matrix a b R) : n (X + Y) = n X * n Y := by
  apply Units.ext
  change fromBlocks 1 (X + Y) 0 1 = fromBlocks 1 X 0 1 * fromBlocks 1 Y 0 1
  simp [fromBlocks_multiply, add_comm]

theorem n_zero : n (0 : Matrix a b R) = 1 := Units.ext fromBlocks_one

theorem n_neg (X : Matrix a b R) : n (-X) = (n X)⁻¹ := Units.ext rfl

/-- The actual upper unipotent radical inside the ambient general linear group. -/
def radical (a b R : Type*) [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    [CommRing R] : Subgroup (GL (a ⊕ b) R) where
  carrier := Set.range n
  one_mem' := ⟨0, n_zero⟩
  mul_mem' := by
    rintro _ _ ⟨X, rfl⟩ ⟨Y, rfl⟩
    exact ⟨X + Y, n_add X Y⟩
  inv_mem' := by
    rintro _ ⟨X, rfl⟩
    exact ⟨-X, n_neg X⟩

/-- The block diagonal Levi element. -/
def diag (A : GL a R) (B : GL b R) : GL (a ⊕ b) R where
  val := fromBlocks A.val 0 0 B.val
  inv := fromBlocks (A⁻¹).val 0 0 (B⁻¹).val
  val_inv := by simp [fromBlocks_multiply, fromBlocks_one]
  inv_val := by simp [fromBlocks_multiply, fromBlocks_one]

theorem conjugate (A : GL a R) (B : GL b R) (X : Matrix a b R) :
    diag A B * n X * (diag A B)⁻¹ = n (A.val * X * (B⁻¹).val) := by
  apply Units.ext
  change fromBlocks A.val 0 0 B.val * fromBlocks 1 X 0 1 *
    fromBlocks (A⁻¹).val 0 0 (B⁻¹).val = fromBlocks 1 _ 0 1
  simp [fromBlocks_multiply]

/-- Right multiplication acts on the row coordinates by the transpose. -/
theorem det_mul_right (a : Type*) [Fintype a] (B : Matrix b b R) :
    LinearMap.det (mulRightLinearMap a R B) = B.det ^ Fintype.card a := by
  let e := rowLinearEquiv a b R R
  have h : e.toLinearMap ∘ₗ mulRightLinearMap a R B ∘ₗ e.symm.toLinearMap =
      LinearMap.pi fun i : a => (toLin' Bᵀ) ∘ₗ LinearMap.proj i := by
    apply LinearMap.ext
    intro X
    funext i
    change _ = toLin' Bᵀ (X i)
    rw [toLin'_apply, mulVec_transpose]
    rfl
  rw [← LinearMap.det_conj _ e, h, LinearMap.det_pi]
  simp [LinearMap.det_toLin']

/-- Left multiplication acts independently on every column. -/
theorem det_mul_left (b : Type*) [Fintype b] (A : Matrix a a R) :
    LinearMap.det (mulLeftLinearMap b R A) = A.det ^ Fintype.card b := by
  let e := colLinearEquiv a b R R
  have h : e.toLinearMap ∘ₗ mulLeftLinearMap b R A ∘ₗ e.symm.toLinearMap =
      LinearMap.pi fun i : b => (toLin' A) ∘ₗ LinearMap.proj i := by
    rfl
  rw [← LinearMap.det_conj _ e, h, LinearMap.det_pi]
  simp [LinearMap.det_toLin']

/-- The action on coordinates, with the second Levi element inverted. -/
def action (A : GL a R) (B : GL b R) : Matrix a b R ≃ₗ[R] Matrix a b R :=
  LinearEquiv.ofLinearMap
    (mulRightLinearMap a R (B⁻¹).val ∘ₗ mulLeftLinearMap b R A.val)
    (mulRightLinearMap a R B.val ∘ₗ mulLeftLinearMap b R (A⁻¹).val)
    (by
      apply LinearMap.ext
      intro X
      change A.val * ((A⁻¹).val * X * B.val) * (B⁻¹).val = X
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul,
        Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one])
    (by
      apply LinearMap.ext
      intro X
      change (A⁻¹).val * (A.val * X * (B⁻¹).val) * B.val = X
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul,
        Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one])

theorem action_apply (A : GL a R) (B : GL b R) (X : Matrix a b R) :
    action A B X = A.val * X * (B⁻¹).val := rfl

theorem diag_normalizes (A : GL a R) (B : GL b R) :
    diag A B ∈ Subgroup.normalizer (radical a b R : Set (GL (a ⊕ b) R)) := by
  rw [Subgroup.mem_normalizer_iff]
  intro g
  constructor
  · rintro ⟨X, rfl⟩
    exact ⟨action A B X, (conjugate A B X).symm⟩
  · rintro ⟨Y, hY⟩
    obtain ⟨X, rfl⟩ := (action A B).surjective Y
    refine ⟨X, mul_left_cancel (a := diag A B) (mul_right_cancel (b := (diag A B)⁻¹) ?_)⟩
    rw [conjugate]
    exact hY

/-- The determinant as a unit, so no field or domain hypothesis is required. -/
theorem det_action (A : GL a R) (B : GL b R) :
    (action A B).det = GeneralLinearGroup.det A ^ Fintype.card b *
      (GeneralLinearGroup.det B)⁻¹ ^ Fintype.card a := by
  apply Units.ext
  rw [LinearEquiv.coe_det, ← map_inv]
  change LinearMap.det (mulRightLinearMap a R (B⁻¹).val ∘ₗ mulLeftLinearMap b R A.val) =
    A.val.det ^ Fintype.card b * (B⁻¹).val.det ^ Fintype.card a
  rw [LinearMap.det_comp, det_mul_left, det_mul_right, mul_comm]

end LFInfra.RepAuto.BlockUnipotent
