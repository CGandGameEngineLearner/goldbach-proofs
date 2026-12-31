import Conjectures.LanglandsBridges.Assembly.Core.TwistScale
import Conjectures.LanglandsBridges.Assembly.Core.Specialize

noncomputable section
namespace LiuTrace
variable {k K R : Type} [Field k] [Fintype k] [Field K] [Algebra k K]
  [Algebra.IsAlgebraic k K] [CommRing R] [Algebra k R]
local notation "X" => (R →ₐ[k] K)

structure GradedStalk where
  V : Type
  [add : AddCommGroup V]
  [mod : Module ℂ V]
  [fin : FiniteDimensional ℂ V]
  parity : Module.End ℂ V
  invol : parity * parity = 1

attribute [instance] GradedStalk.add GradedStalk.mod GradedStalk.fin

/-- Cohomology stalks, with the composition and Frobenius squares written
using target equalities to allow different dimensions on different orbits. -/
structure EquivariantStalk (A : Scaling k K (R := R)) where
  H : X → GradedStalk
  move : ∀ (c : Kˣ) (x y : X), A.act c x = y → (H x).V ≃ₗ[ℂ] (H y).V
  fr : ∀ (x y : X), geo k x = y → (H x).V ≃ₗ[ℂ] (H y).V
  graded : ∀ c x y h v, (H y).parity (move c x y h v) = move c x y h ((H x).parity v)
  comp : ∀ c t d, d = c*t → ∀ x y z h i j v,
    move d x z h v = move c y z i (move t x y j v)
  natural : ∀ c x y u z h i j l v,
    fr y z h (move c x y i v) = move (geomUnit k K c) u z j (fr x u l v)

namespace EquivariantStalk
variable {A : Scaling k K (R := R)} (E : EquivariantStalk A)

def twisted (t : Kˣ) (x : X) (hx : A.act t (geo k x) = x) : Module.End ℂ (E.H x).V :=
  (E.H x).parity ∘ₗ (E.move t _ _ hx).toLinearMap ∘ₗ (E.fr x _ rfl).toLinearMap

def ordinary (y : X) (hy : geo k y = y) : Module.End ℂ (E.H y).V :=
  (E.H y).parity ∘ₗ (E.fr y _ hy).toLinearMap

theorem compare (t : Kˣ) (x : X) (hx : A.act t (geo k x) = x)
    (c : Kˣ) (hc : geomUnit k K c = c * t) (y : X)
    (h : A.act c x = y) (hy : geo k y = y) :
    LinearMap.trace ℂ _ (E.twisted t x hx) = LinearMap.trace ℂ _ (E.ordinary y hy) := by
  have j : A.act (geomUnit k K c) (geo k x) = y := by rw [← A.compat,h,hy]
  let e := E.move c x y h
  rw [← LinearMap.trace_conj' (E.twisted t x hx) e]
  congr 1
  ext w
  obtain ⟨v,rfl⟩ := e.surjective w
  rw [LinearEquiv.conj_apply]
  change e (E.twisted t x hx (e.symm (e v))) = _
  rw [LinearEquiv.symm_apply_apply]
  change E.move c x y h ((E.H x).parity (E.move t _ _ hx (E.fr x _ rfl v))) =
    (E.H y).parity (E.fr y y hy (E.move c x y h v))
  rw [E.natural c x y _ y hy h j rfl v,E.comp c t _ hc _ x y j h hx,E.graded c x y h]

theorem rational_trace [IsAlgClosed K] (t : Kˣ) (x : X) (hx : A.act t (geo k x) = x) :
    ∃ (y : R →ₐ[k] k) (hy : geo k (basePoint k K y) = basePoint k K y),
    LinearMap.trace ℂ _ (E.twisted t x hx) =
      LinearMap.trace ℂ _ (E.ordinary (basePoint k K y) hy) := by
  obtain ⟨c,y,hc,h,hy⟩ := A.untwist t x hx
  exact ⟨y,hy,E.compare t x hx c hc _ h hy⟩
end EquivariantStalk
end LiuTrace
#print axioms LiuTrace.EquivariantStalk.rational_trace
