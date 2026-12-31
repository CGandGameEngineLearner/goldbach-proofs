import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Classical.Monodromy

namespace LanglandsBCKit.LocalInterfaces

/-! Split linear targets. A vertical isomorphism intertwines the full
source. Its additive subgroup recovers monodromy. -/

noncomputable section
namespace LanglandsBCLocal.Parameters

variable {Γ W V : Type*} [Group Γ] [Group W] [AddCommGroup V] [Module ℂ V]

abbrev splitProjection (V W : Type*) [AddCommGroup V] [Module ℂ V] [Group W] :=
  MonoidHom.snd (Module.End ℂ V)ˣ W

def split (b : Γ →* W) (ρ : Representation ℂ Γ V) : Lifts (splitProjection V W) b :=
  ofHom (ρ.asGroupHom.prod b) rfl

theorem splitEq (b : Γ →* W) (ρ σ : Representation ℂ Γ V) :
    label (split b ρ) = label (split b σ) ↔ Nonempty (ρ.Equiv σ) := by
  rw [labelEq]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨Representation.Equiv.mk (LinearMap.GeneralLinearGroup.toLinearEquiv x.val.1) ?_⟩
    intro g
    exact congrArg Units.val (congrArg Prod.fst (hx g))
  · rintro ⟨e⟩
    refine ⟨⟨(LinearMap.GeneralLinearGroup.ofLinearEquiv e.toLinearEquiv, 1), rfl⟩, ?_⟩
    intro g
    apply Prod.ext
    · exact Units.ext (e.toIntertwiningMap.isIntertwining' g)
    · exact (one_mul (b g)).trans (mul_one (b g)).symm

end LanglandsBCLocal.Parameters

namespace LanglandsBCLocal.Weil

open SemidirectProduct Parameters

variable {W V : Type*} [Group W] [TopologicalSpace W] [AddCommGroup V] [Module ℂ V]
  {d : W →* Multiplicative ℤ} {φ : W} {q : ℕ}

abbrev liftProjection (d : W →* Multiplicative ℤ) (hq : 1 < q) :=
  (rightHom : Deligne d hq →* W)

namespace Parameter

variable (D E : Parameter d φ q V)

theorem integrateEquiv (hq : 1 < q) (hD : D.monodromy ^ 2 = 0)
    (hE : E.monodromy ^ 2 = 0) :
    Nonempty ((D.integrate hq hD).Equiv (E.integrate hq hE)) ↔ D.Same E := by
  constructor
  · rintro ⟨e⟩
    have hw (w : W) (v : V) : e (D.rep w v) = E.rep w (e v) := by
      have h : e (D.integrate hq hD (inr w) v) = E.integrate hq hE (inr w) (e v) :=
        LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' (inr w)) v
      simpa [integrate_apply] using h
    refine ⟨Representation.Equiv.mk e.toLinearEquiv (fun w => LinearMap.ext (hw w)), ?_⟩
    intro v
    let a := (inl (Multiplicative.ofAdd (1 : ℂ)) : Deligne d hq)
    have h : e (D.integrate hq hD a v) = E.integrate hq hE a (e v) :=
      LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' a) v
    change e (D.monodromy v) = E.monodromy (e v)
    simpa [a, integrate_apply] using h
  · rintro ⟨e, he⟩
    refine ⟨Representation.Equiv.mk e.toLinearEquiv ?_⟩
    intro a
    apply LinearMap.ext
    intro v
    have h : e (D.rep a.right v) = E.rep a.right (e v) :=
      LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' a.right) v
    change e (D.integrate hq hD a v) = E.integrate hq hE a (e v)
    rw [integrate_apply, integrate_apply, map_add, map_smul, he, h]

variable [Module.Finite ℂ V]

def asLift (hq : 1 < q) (hV : Module.finrank ℂ V = 2) :=
  Parameters.split (liftProjection d hq) (D.integrate hq (D.square hV))

theorem liftEq (hq : 1 < q) (hV : Module.finrank ℂ V = 2) :
    label (D.asLift hq hV) = label (E.asLift hq hV) ↔ D.Same E := by
  rw [asLift, asLift, splitEq, integrateEquiv]

end Parameter

def embed [Module.Finite ℂ V] (hq : 1 < q) (hV : Module.finrank ℂ V = 2) :
    Weil.Classes d φ q V ↪
      Parameters.Classes (splitProjection V W) (liftProjection d hq) where
  toFun := Quotient.lift (fun D : Parameter d φ q V => label (D.asLift hq hV))
    (fun D E => (D.liftEq E hq hV).mpr)
  inj' := by
    intro x y h
    induction x using Quotient.inductionOn with
    | _ D =>
      induction y using Quotient.inductionOn with
      | _ E => exact Quotient.sound ((D.liftEq E hq hV).mp h)

end LanglandsBCLocal.Weil
end

end LanglandsBCKit.LocalInterfaces
