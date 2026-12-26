import Conjectures.Bsd.ClosureShaOpsSweetspotV2.Cut1.Cut1Plot
import Conjectures.Bsd.ClosureShaOpsSweetspotV2.Cut1.Cut1Dependent

/- The dependent conclusion of openai/math, RankCircuits.NSA.InternalLaw
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
   Testable objects in W2 already have the universe of a probe. -/
noncomputable section
namespace Conjectures.Bsd.ShaInitialV2.W2
open Conjectures.Bsd.ShaAvArenaV2.NSA
universe v

theorem Legal.dinternal {A : Obj.{0}} [Testable A] {B : ArrU A (fixed (Type v))}
    {x : ∀ a : A, Obj.El (evalU B a)} (h : Legal x) :
    ∃ g : DArr B, x = deval g := by
  have hx : Legal (fun a => ibox (x a)) :=
    legal_fun fun _ _ hr => plot_ibox (h.map hr)
  exact exists_darr_of_box hx.internalU

theorem legal_iff_internal {A B : Obj.{0}} [Testable A] {f : A → B} :
    Legal f ↔ IsInternal f := ⟨Legal.internal, IsInternal.legal⟩

theorem legal_iff_predicate {A : Obj.{0}} [Testable A] {p : A → Prop} :
    Legal p ↔ IsPredicate p := ⟨Legal.predicate, IsPredicate.legal⟩

/-- A W2 family is legal precisely when all of its probe reindexings are plots. -/
theorem legal_iff_legalFam {A : Obj.{0}} {α : A → Type v} {S : Space}
    [∀ a, Law (α a) S] {x : ∀ a, α a} :
    Legal x ↔ LegalFam x := by
  constructor
  · intro h I r
    exact h.map (plot_arr (I := I) r)
  · intro h
    apply legal_fun
    intro I r hr
    obtain ⟨g, rfl⟩ := hr.internal
    exact h I g

end Conjectures.Bsd.ShaInitialV2.W2
