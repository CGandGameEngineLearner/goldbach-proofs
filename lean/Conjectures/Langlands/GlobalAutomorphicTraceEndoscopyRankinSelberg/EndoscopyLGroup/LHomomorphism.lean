
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.EndoscopyLGroup.LGroup
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.Algebra.Subalgebra.Pi
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Operations

noncomputable section
namespace LanglandsGroups.EndoscopyLGroup

variable {T U V : Type}

/-- Weyl generators act by substitutions. Invariance on generators suffices. -/
structure Spectrum (T : Type) where
  regular : Subalgebra ℂ (T → ℂ)
  moves : Set (T → T)

def invariants (W : Set (T → T)) : Subalgebra ℂ (T → ℂ) :=
  { carrier := { f | ∀ w ∈ W, ∀ t, f (w t) = f t }, mul_mem' := fun ha hb w hw t => by simp only [Pi.mul_apply, ha w hw, hb w hw], add_mem' := fun ha hb w hw t => by simp only [Pi.add_apply, ha w hw, hb w hw],
    algebraMap_mem' := fun _ _ _ _ => rfl }

def Satake (S : Spectrum T) := S.regular ⊓ invariants S.moves

def pre (f : U → T) : (T → ℂ) →ₐ[ℂ] (U → ℂ) where
  toFun p := p ∘ f
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

/-- The transporter can depend on the point, in particular at singular points. -/
structure SpectralMap (S : Spectrum U) (D : Spectrum T) where
  point : U → T
  reg : D.regular ≤ S.regular.comap (pre point)
  orbit : ∀ w ∈ S.moves, ∀ t, ∃ v ∈ D.moves, point (w t) = v (point t)

namespace SpectralMap
variable {S : Spectrum U} {D : Spectrum T} {R : Spectrum V}

def pull (u : SpectralMap S D) : Satake D →ₐ[ℂ] Satake S :=
  ((pre u.point).comp (Satake D).val).codRestrict (Satake S) (by
    intro p
    refine ⟨u.reg p.property.1, ?_⟩
    intro w hw t
    obtain ⟨v,hv,e⟩ := u.orbit w hw t
    change p.val (u.point (w t)) = p.val (u.point t)
    rw [e, p.property.2 v hv])

theorem eval (u : SpectralMap S D) (p : Satake D) (t : U) :
    (u.pull p).val t = p.val (u.point t) := rfl

def ident (D : Spectrum T) : SpectralMap D D :=
  ⟨id, fun _ h => h, fun w hw _ => ⟨w,hw,rfl⟩⟩

def comp (u : SpectralMap S D) (v : SpectralMap R S) : SpectralMap R D where
  point := u.point ∘ v.point
  reg := fun _ h => v.reg (u.reg h)
  orbit w hw t := by
    obtain ⟨i,hi,e⟩ := v.orbit w hw t
    obtain ⟨j,hj,d⟩ := u.orbit i hi (v.point t)
    exact ⟨j,hj,(congrArg u.point e).trans d⟩

theorem pull_comp (u : SpectralMap S D) (v : SpectralMap R S) :
    (u.comp v).pull = v.pull.comp u.pull := rfl

theorem pull_id (D : Spectrum T) : (ident D).pull = AlgHom.id ℂ (Satake D) := rfl

variable {A B C : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  [CommRing C] [Algebra ℂ C]

def hecke (u : SpectralMap S D) (sG : A ≃ₐ[ℂ] Satake D) (sH : B ≃ₐ[ℂ] Satake S) :
    A →ₐ[ℂ] B := sH.symm.toAlgHom.comp (u.pull.comp sG.toAlgHom)

theorem hecke_eval (u : SpectralMap S D) (sG : A ≃ₐ[ℂ] Satake D)
    (sH : B ≃ₐ[ℂ] Satake S) (p : A) (t : U) :
    (sH (u.hecke sG sH p)).val t = (sG p).val (u.point t) := by
  change (sH (sH.symm _)).val t = _
  rw [sH.apply_symm_apply]
  rfl

theorem hecke_comp (u : SpectralMap S D) (v : SpectralMap R S)
    (sG : A ≃ₐ[ℂ] Satake D) (sH : B ≃ₐ[ℂ] Satake S) (sJ : C ≃ₐ[ℂ] Satake R) :
    (u.comp v).hecke sG sJ = (v.hecke sH sJ).comp (u.hecke sG sH) := by
  apply AlgHom.ext
  intro p
  apply sJ.injective
  apply Subtype.ext
  funext t
  rw [AlgHom.comp_apply, hecke_eval, hecke_eval, hecke_eval]
  rfl

end SpectralMap

variable {Γ G H : Type} [Group Γ] [Group G] [Group H]
  {a : Γ →* MulAut H} {b : Γ →* MulAut G}

/-- Torus restriction on the selected Frobenius slice, including the cocycle. -/
structure Unramified (u : LHom a b) (σ : Γ) (i : U → H) (j : T → G)
    (S : Spectrum U) (D : Spectrum T) extends SpectralMap S D where
  restrict : ∀ t, u.dual (i t) * u.cocycle σ = j (point t)

theorem Unramified.slice {u : LHom a b} {σ : Γ} {i : U → H} {j : T → G}
    {S : Spectrum U} {D : Spectrum T} (m : Unramified u σ i j S D) (t : U) :
    u.hom ⟨i t,σ⟩ = ⟨j (m.point t),σ⟩ := by
  rw [SemidirectProduct.mk_eq_inl_mul_inr, map_mul, u.fiber]
  ext
  · simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, map_one, MulAut.one_apply]
    exact m.restrict t
  · simp only [SemidirectProduct.mul_right, SemidirectProduct.right_inl, u.over,
      SemidirectProduct.right_inr, one_mul]

end LanglandsGroups.EndoscopyLGroup
