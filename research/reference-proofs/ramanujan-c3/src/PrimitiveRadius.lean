import PrimitiveValue
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Field Integration
noncomputable section
variable {F : Type} [Field F] {m n r : ℕ} {B : MatrixFrame F m}
    {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
    (s : GlobalLabel F ℓ ι B) {v u : Ramanujan.Place F} (p : PlaceLift v)
    (t : TameSystem p ℓ) (P : LocalWD p.frame (localDual B p))
    {U : Submodule ℂ (Fin m → ℂ)} (hl : StableAt (labelAction s) U)


def PrimitiveRadius : Prop :=
  ∀ a b : ℂ, PrimitiveValue P U a → PrimitiveValue P U b → ‖a‖ = ‖b‖

include hl in
theorem primitive_radius_suffices (h : WDRestriction s p t P) (hp : ∃ ψ, Completes P ψ)
    (j : ℕ) (hj : P.N ^ j = 0) (hr : PrimitiveRadius (U := U) p P) :
    ∃ f : BlockLift P j U, SameRadius (f.linear (p.frame.frob,1)) := by
  obtain ⟨f,hf⟩ := graded_block_lift s p t P hl h hp j hj
  have ha (a : ℂ) (he : (f.linear (p.frame.frob,1)).HasEigenvalue a) : PrimitiveValue P U a := by
    obtain ⟨x,hx,hne⟩ := he.exists_hasEigenvector
    exact detects_grade P U _ (stable_restriction s p t P h U hl).1 hf a x.val x.property
      (fun e => hne (Subtype.ext e)) (congrArg Subtype.val (End.mem_eigenspace_iff.mp hx))
  exact ⟨f,fun a b h k => hr a b (ha a h) (ha b k)⟩
