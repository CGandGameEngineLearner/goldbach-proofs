
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Pullback labels, base change for families of modules, and convolution. -/
noncomputable section
namespace LFInfra.GeoCorr
variable {X Y Z U V : Type*}

/-- The label type is kept explicit so that multiplicities survive composition. -/
structure Span (X Y U : Type*) where
  p : U → X
  q : U → Y

namespace Span
variable (A : Span X Y U) (B : Span Y Z V)

abbrev Pull := {r : U × V // A.q r.1 = B.p r.2}

def comp : Span X Z (A.Pull B) :=
  ⟨fun r => A.p r.val.1, fun r => B.q r.val.2⟩

abbrev Fiber (y : Y) := {u // A.q u = y}

/-- Base change of the push along q by the pull along p, at v. -/
def exchange (v : V) : A.Fiber (B.p v) ≃ {r : A.Pull B // r.val.2 = v} where
  toFun u := ⟨⟨(u.val, v), u.property⟩, rfl⟩
  invFun r := ⟨r.val.val.1, r.val.property.trans (congrArg B.p r.property)⟩
  left_inv _ := rfl
  right_inv r := by
    rcases r with ⟨⟨⟨u,w⟩,h⟩,e⟩
    change w = v at e
    subst w
    rfl

variable (K : Type*) [CommSemiring K] (E : X → Type*) [∀ x, AddCommMonoid (E x)]
    [∀ x, Module K (E x)]

/-- The value at y of the finite biproduct push of the pull of E. -/
abbrev Push (y : Y) := ∀ u : A.Fiber y, E (A.p u.val)

def baseChange (v : V) : A.Push E (B.p v) ≃ₗ[K]
    ∀ r : {r : A.Pull B // r.val.2 = v}, E (A.p r.val.val.1) :=
  LinearEquiv.piCongrLeft K (fun r => E (A.p r.val.val.1)) (A.exchange B v)

/-- Uncurrying along the last leg gives the entire composite biproduct. -/
def paths (z : Z) : (Σ v : B.Fiber z, A.Fiber (B.p v.val)) ≃ (A.comp B).Fiber z where
  toFun r := ⟨⟨(r.2.val, r.1.val), r.2.property⟩, r.1.property⟩
  invFun r := ⟨⟨r.val.val.2, r.property⟩, ⟨r.val.val.1, r.val.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

def flatten (z : Z) :
    B.Push (A.Push E) z ≃ₗ[K] (A.comp B).Push E z where
  toFun x r := x ((A.paths B z).symm r).1 ((A.paths B z).symm r).2
  invFun x v u := x (A.paths B z ⟨v, u⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem flatten_apply (z : Z) (x : B.Push (A.Push E) z) (r : (A.comp B).Fiber z) :
    A.flatten B K E z x r =
      x ⟨r.val.val.2, r.property⟩ ⟨r.val.val.1, r.val.property⟩ := rfl

variable {K E} {E' : X → Type*} [∀ x, AddCommMonoid (E' x)] [∀ x, Module K (E' x)]

def pushMap (f : ∀ x, E x →ₗ[K] E' x) (y : Y) : A.Push E y →ₗ[K] A.Push E' y :=
  LinearMap.pi fun u => f (A.p u.val) ∘ₗ LinearMap.proj u

theorem pushMap_id (y : Y) :
    A.pushMap (fun x => (LinearMap.id : E x →ₗ[K] E x)) y = LinearMap.id := by
  apply LinearMap.ext
  intro x
  funext u
  rfl

theorem pushMap_comp {E'' : X → Type*} [∀ x, AddCommMonoid (E'' x)] [∀ x, Module K (E'' x)]
    (f : ∀ x, E x →ₗ[K] E' x) (g : ∀ x, E' x →ₗ[K] E'' x) (y : Y) :
    A.pushMap (fun x => g x ∘ₗ f x) y = A.pushMap g y ∘ₗ A.pushMap f y := by
  apply LinearMap.ext
  intro x
  funext u
  rfl

theorem baseChange_natural (f : ∀ x, E x →ₗ[K] E' x) (v : V)
    (x : A.Push E (B.p v)) :
    A.baseChange B K E' v (A.pushMap f (B.p v) x) =
    fun r => f (A.p r.val.val.1) (A.baseChange B K E v x r) := by
  apply (A.baseChange B K E' v).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  funext u
  change f (A.p u.val) (x u) =
    f (A.p u.val) ((A.baseChange B K E v).symm (A.baseChange B K E v x) u)
  rw [LinearEquiv.symm_apply_apply]

theorem flatten_natural (f : ∀ x, E x →ₗ[K] E' x) (z : Z) :
    (A.flatten B K E' z).toLinearMap ∘ₗ B.pushMap (A.pushMap f) z =
      (A.comp B).pushMap f z ∘ₗ (A.flatten B K E z).toLinearMap := by
  apply LinearMap.ext
  intro x
  funext r
  rfl

section Kernels
variable {L M N : Type*} [AddCommMonoid L] [AddCommMonoid M] [AddCommMonoid N]
    [Fintype U] [Fintype V] [DecidableEq Y]

theorem sum_pull (f : U → V → L) :
    (∑ r : A.Pull B, f r.val.1 r.val.2) =
    ∑ v, ∑ u, if A.q u = B.p v then f u v else 0 := by
  let p (r : U × V) := A.q r.1 = B.p r.2
  have e := Finset.sum_subtype (p := p) (F := inferInstanceAs (Fintype (A.Pull B))) (Finset.univ.filter p)
    (by simp) (fun r => f r.1 r.2)
  rw [← e, Finset.sum_filter, Fintype.sum_prod_type_right]

variable [DecidableEq X] [DecidableEq Z]

def kernel (a : U → M) (y : Y) (x : X) : M :=
  ∑ u, if A.q u = y ∧ A.p u = x then a u else 0

variable [Fintype Y]

/-- Bilinear pairing of the two labels in traversal order. -/
theorem kernel_pair (a : U → M) (b : V → N) (m : N →+ M →+ L) (z : Z) (x : X) :
    (A.comp B).kernel (fun r => m (b r.val.2) (a r.val.1)) z x =
    ∑ y, m (B.kernel b z y) (A.kernel a y x) := by
  refine (A.sum_pull B (fun u v => if B.q v = z ∧ A.p u = x then m (b v) (a u) else 0)).trans ?_
  unfold kernel
  have expansion (f : V → N) (g : U → M) :
      m (∑ v, f v) (∑ u, g u) = ∑ v, ∑ u, m (f v) (g u) := by
    rw [← AddMonoidHom.flip_apply, map_sum (m.flip (∑ u, g u))]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [AddMonoidHom.flip_apply, map_sum]
  simp only [expansion]
  rw [Finset.sum_comm (s := (Finset.univ : Finset Y))]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset Y))]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single (B.p v)]
  · by_cases h : A.q u = B.p v <;> by_cases k : B.q v = z <;>
      by_cases l : A.p u = x <;> simp [h, k, l]
  · intro y _ h
    simp [Ne.symm h]
  · simp

theorem kernel_mul {R : Type*} [Semiring R] (a : U → R) (b : V → R) (z : Z) (x : X) :
    (A.comp B).kernel (fun r => b r.val.2 * a r.val.1) z x =
    ∑ y, B.kernel b z y * A.kernel a y x :=
  A.kernel_pair B a b AddMonoidHom.mul z x

theorem kernel_comp {k I J H : Type*} [Field k]
    [AddCommGroup I] [Module k I] [AddCommGroup J] [Module k J]
    [AddCommGroup H] [Module k H] (a : U → I →ₗ[k] J) (b : V → J →ₗ[k] H) (z : Z) (x : X) :
    (A.comp B).kernel (fun r => b r.val.2 ∘ₗ a r.val.1) z x =
    ∑ y, B.kernel b z y ∘ₗ A.kernel a y x := by
  let m : (J →ₗ[k] H) →+ (I →ₗ[k] J) →+ (I →ₗ[k] H) :=
    { toFun := fun f => (LinearMap.llcomp k I J H f).toAddMonoidHom
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  exact A.kernel_pair B a b m z x
end Kernels
end Span
end LFInfra.GeoCorr
