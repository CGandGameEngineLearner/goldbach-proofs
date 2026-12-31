
import Conjectures.Langlands.GeometricSatakeAndSixFunctors.GeoCorr.Correspondences

/-! Three stages of finite pull-push. Both maps below act on individual paths. -/
noncomputable section
namespace LFInfra.GeoCorr.Span
variable {X Y Z T U V W : Type*}
    (A : Span X Y U) (B : Span Y Z V) (C : Span Z T W)

def assoc : (A.comp B).Pull C ≃ A.Pull (B.comp C) where
  toFun r := ⟨(r.val.1.val.1, ⟨(r.val.1.val.2, r.val.2), r.property⟩), r.val.1.property⟩
  invFun r := ⟨(⟨(r.val.1, r.val.2.val.1), r.property⟩, r.val.2.val.2), r.val.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem endpoints (r : (A.comp B).Pull C) :
    (A.comp (B.comp C)).p (A.assoc B C r) = ((A.comp B).comp C).p r ∧
    (A.comp (B.comp C)).q (A.assoc B C r) = ((A.comp B).comp C).q r :=
  ⟨rfl, rfl⟩

def assocFiber (t : T) :
    ((A.comp B).comp C).Fiber t ≃ (A.comp (B.comp C)).Fiber t where
  toFun r := ⟨A.assoc B C r.val, r.property⟩
  invFun r := ⟨(A.assoc B C).symm r.val, r.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (K : Type*) [CommSemiring K] (E : X → Type*) [∀ x, AddCommMonoid (E x)]
    [∀ x, Module K (E x)]

def reassociate (t : T) :
    ((A.comp B).comp C).Push E t ≃ₗ[K] (A.comp (B.comp C)).Push E t where
  toFun x r := x ((A.assocFiber B C t).symm r)
  invFun x r := x (A.assocFiber B C t r)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The two base-change paths coincide before passing to numerical kernels. -/
theorem triple_exchange (t : T) :
    (A.reassociate B C K E t).toLinearMap ∘ₗ
      ((A.comp B).flatten C K E t).toLinearMap ∘ₗ
        C.pushMap (fun z => (A.flatten B K E z).toLinearMap) t =
    (A.flatten (B.comp C) K E t).toLinearMap ∘ₗ
      (B.flatten C K (A.Push E) t).toLinearMap := by
  apply LinearMap.ext
  intro x
  funext r
  rfl

variable {R : Type*} [Semiring R] (a : U → R) (b : V → R) (c : W → R)

def weights (r : A.Pull B) := b r.val.2 * a r.val.1

theorem label_assoc (r : (A.comp B).Pull C) :
    (A.comp B).weights C (A.weights B a b) c r =
      A.weights (B.comp C) a (B.weights C b c) (A.assoc B C r) :=
  (mul_assoc _ _ _).symm

variable [Fintype U] [Fintype V] [Fintype W] [DecidableEq X] [DecidableEq Y]
    [DecidableEq Z] [DecidableEq T]

theorem kernel_assoc :
    ((A.comp B).comp C).kernel ((A.comp B).weights C (A.weights B a b) c) =
      (A.comp (B.comp C)).kernel (A.weights (B.comp C) a (B.weights C b c)) := by
  funext t x
  apply Fintype.sum_equiv (A.assoc B C)
  intro r
  rw [label_assoc, (A.endpoints B C r).1, (A.endpoints B C r).2]

theorem triple_kernel [Fintype Y] [Fintype Z] (t : T) (x : X) :
    ((A.comp B).comp C).kernel ((A.comp B).weights C (A.weights B a b) c) t x =
      ∑ z, ∑ y, C.kernel c t z * (B.kernel b z y * A.kernel a y x) := by
  refine ((A.comp B).kernel_mul C (A.weights B a b) c t x).trans ?_
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.mul_sum]
  exact congrArg (C.kernel c t z * ·) (A.kernel_mul B a b z x)

end LFInfra.GeoCorr.Span
