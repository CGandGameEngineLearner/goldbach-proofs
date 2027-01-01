import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Local.Smooth
import Mathlib.RepresentationTheory.Coinvariants

namespace LanglandsBCKit.GlobalInterfaces

/-! The big theta quotient. The input representation is the test
representation, conventionally the smooth contragredient. No identification
of the smooth dual with the full algebraic dual is made here. -/

noncomputable section
namespace LanglandsBCGlobal.Theta

open Representation
open scoped TensorProduct
universe u v w
variable {G : Type u} {H : Type v} [Group G] [Group H]
  {V X : Type w} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  (Ω : Representation ℂ (G × H) V) (τ : Representation ℂ G X)

abbrev left : Representation ℂ G V := Ω.comp (MonoidHom.inl _ _)
abbrev right : Representation ℂ H V := Ω.comp (MonoidHom.inr _ _)

theorem commute (g : G) (h : H) : Commute (left Ω g) (right Ω h) := by
  change Ω (g, 1) * Ω (1, h) = Ω (1, h) * Ω (g, 1)
  rw [← map_mul, ← map_mul]
  simp

def motion (h : H) : (left Ω).IntertwiningMap (left Ω) :=
  ⟨right Ω h, fun g => (commute Ω g h).symm⟩

abbrev diagonal := (left Ω).tprod τ
abbrev Space := (diagonal Ω τ).Coinvariants

def pair (v : V) (x : X) : Space Ω τ := Coinvariants.mk _ (v ⊗ₜ[ℂ] x)

theorem induction {P : Space Ω τ → Prop} (z : Space Ω τ)
    (pure : ∀ v x, P (pair Ω τ v x))
    (add : ∀ x y, P x → P y → P (x + y)) : P z := by
  induction z using Coinvariants.induction_on with
  | _ t =>
    induction t using TensorProduct.inductionOn with
    | tmul v x => exact pure v x
    | add s t hs ht => rw [map_add]; exact add _ _ hs ht

theorem ext {Y : Type*} [AddCommGroup Y] [Module ℂ Y]
    {f g : Space Ω τ →ₗ[ℂ] Y} (h : ∀ v x, f (pair Ω τ v x) = g (pair Ω τ v x)) : f = g :=
  Coinvariants.hom_ext (TensorProduct.ext' h)

theorem balance (g : G) (v : V) (x : X) :
    pair Ω τ (left Ω g v) (τ g x) = pair Ω τ v x :=
  (congrArg (Coinvariants.mk (diagonal Ω τ))
    (TensorProduct.map_tmul (left Ω g) (τ g) v x).symm).trans
      (Coinvariants.mk_self_apply (diagonal Ω τ) g (v ⊗ₜ[ℂ] x))

def shift (h : H) : Module.End ℂ (Space Ω τ) :=
  Coinvariants.map _ _ (IntertwiningMap.rTensor τ (motion Ω h))

theorem shiftPair (h : H) (v : V) (x : X) :
    shift Ω τ h (pair Ω τ v x) = pair Ω τ (right Ω h v) x :=
  congrArg (Coinvariants.mk (diagonal Ω τ)) (TensorProduct.map_tmul (right Ω h) LinearMap.id v x)

def big : Representation ℂ H (Space Ω τ) where
  toFun := shift Ω τ
  map_one' := by
    apply ext
    intro v x
    rw [shiftPair, map_one]
    rfl
  map_mul' h k := by
    apply ext
    intro v x
    rw [mul_apply_eq_comp, shiftPair, shiftPair, shiftPair, map_mul, mul_apply_eq_comp]

theorem bigPair (h : H) (v : V) (x : X) :
    big Ω τ h (pair Ω τ v x) = pair Ω τ (right Ω h v) x := shiftPair Ω τ h v x

theorem bigSmooth [TopologicalSpace H] (hs : Smooth (right Ω)) : Smooth (big Ω τ) := by
  intro z
  induction z using induction Ω τ with
  | pure v x =>
    obtain ⟨K, hk⟩ := hs v
    exact ⟨K, fun h hh => by rw [bigPair, hk h hh]⟩
  | add u v hu hv =>
    obtain ⟨K, hk⟩ := hu
    obtain ⟨J, hj⟩ := hv
    exact ⟨K ⊓ J, fun h hh => by rw [map_add, hk h hh.1, hj h hh.2]⟩

end LanglandsBCGlobal.Theta
end

end LanglandsBCKit.GlobalInterfaces
