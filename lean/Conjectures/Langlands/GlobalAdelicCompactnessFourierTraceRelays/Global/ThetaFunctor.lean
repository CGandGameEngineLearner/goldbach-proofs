import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.BigTheta

namespace LanglandsBCKit.GlobalInterfaces

/-! Descent of an equivariant bilinear kernel to the big theta quotient,
and functoriality in the test representation in ordinary categories. -/

noncomputable section
namespace LanglandsBCGlobal.Theta

open Representation
open scoped CategoryTheory TensorProduct
universe u v w
variable {G : Type u} {H : Type v} [Group G] [Group H]
  {V X Y : Type w} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y]
  {Ω : Representation ℂ (G × H) V} {τ : Representation ℂ G X} {σ : Representation ℂ H Y}

def Kernel (Ω : Representation ℂ (G × H) V) (τ : Representation ℂ G X)
    (σ : Representation ℂ H Y) :=
  {form : V →ₗ[ℂ] X →ₗ[ℂ] Y //
    (∀ g v x, form (left Ω g v) (τ g x) = form v x) ∧
      ∀ h v x, form (right Ω h v) x = σ h (form v x)}

namespace Kernel

variable (d : Kernel Ω τ σ)

abbrev form : V →ₗ[ℂ] X →ₗ[ℂ] Y := d.1

theorem balanced (g : G) (v : V) (x : X) :
    d.form (left Ω g v) (τ g x) = d.form v x := d.2.1 g v x

theorem equivariant (h : H) (v : V) (x : X) :
    d.form (right Ω h v) x = σ h (d.form v x) := d.2.2 h v x

def contract : Space Ω τ →ₗ[ℂ] Y :=
  Coinvariants.lift _ (TensorProduct.lift d.form) (fun g => by
    apply TensorProduct.ext'
    intro v x
    change TensorProduct.lift d.form (TensorProduct.map (left Ω g) (τ g) (v ⊗ₜ[ℂ] x)) = _
    rw [TensorProduct.map_tmul, TensorProduct.lift.tmul, TensorProduct.lift.tmul, d.balanced])

theorem contractPair (v : V) (x : X) :
    d.contract (pair Ω τ v x) = d.form v x := TensorProduct.lift.tmul _ _

def descend : (big Ω τ).IntertwiningMap σ where
  toLinearMap := d.contract
  isIntertwining' h := by
    apply ext
    intro v x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, bigPair, contractPair, contractPair,
      d.equivariant]

theorem descendPair (v : V) (x : X) :
    d.descend (pair Ω τ v x) = d.form v x := d.contractPair v x

theorem unique (f : (big Ω τ).IntertwiningMap σ)
    (h : ∀ v x, f (pair Ω τ v x) = d.form v x) : f = d.descend :=
  IntertwiningMap.ext (ext _ _ (fun v x => (h v x).trans (d.descendPair v x).symm))

theorem nonzero : d.descend ≠ 0 ↔ ∃ v x, d.form v x ≠ 0 := by
  constructor
  · contrapose!
    intro h
    exact (d.unique 0 (fun v x => (h v x).symm)).symm
  · rintro ⟨v, x, h⟩ he
    rw [← descendPair, he] at h
    exact h rfl

end Kernel

section Functor

variable (Ω : Representation ℂ (G × H) V) {τ' : Representation ℂ G Y}

def move (f : τ.IntertwiningMap τ') : Space Ω τ →ₗ[ℂ] Space Ω τ' :=
  Coinvariants.map _ _ (IntertwiningMap.lTensor (left Ω) f)

theorem movePair (f : τ.IntertwiningMap τ') (v : V) (x : X) :
    move Ω f (pair Ω τ v x) = pair Ω τ' v (f x) :=
  congrArg (Coinvariants.mk (diagonal Ω τ')) (TensorProduct.map_tmul LinearMap.id f.toLinearMap v x)

def map (f : τ.IntertwiningMap τ') : (big Ω τ).IntertwiningMap (big Ω τ') where
  toLinearMap := move Ω f
  isIntertwining' h := by
    apply ext
    intro v x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, bigPair, movePair, movePair, bigPair]

theorem mapPair (f : τ.IntertwiningMap τ') (v : V) (x : X) :
    map Ω f (pair Ω τ v x) = pair Ω τ' v (f x) := movePair Ω f v x

def functor : Rep.{w} ℂ G ⥤ Rep.{w} ℂ H where
  obj A := Rep.of (big Ω A.ρ)
  map f := Rep.ofHom (map Ω f.hom)
  map_id A := by
    apply Rep.hom_ext
    apply IntertwiningMap.ext
    apply ext Ω A.ρ
    intro v x
    exact mapPair Ω (IntertwiningMap.id A.ρ) v x
  map_comp {A B C} f g := by
    apply Rep.hom_ext
    apply IntertwiningMap.ext
    apply ext Ω A.ρ
    intro v x
    change map Ω (g.hom.comp f.hom) (pair Ω A.ρ v x) =
      map Ω g.hom (map Ω f.hom (pair Ω A.ρ v x))
    rw [mapPair, mapPair, mapPair]
    rfl

variable [TopologicalSpace G] [TopologicalSpace H]

def smoothFunctor (hs : Smooth (right Ω)) : SmoothRep.{u,w} G ⥤ SmoothRep.{v,w} H :=
  (smoothObjects G).ι ⋙ (smoothObjects H).lift (functor Ω) (fun A => bigSmooth Ω A.ρ hs)

end Functor
end LanglandsBCGlobal.Theta
end

end LanglandsBCKit.GlobalInterfaces
