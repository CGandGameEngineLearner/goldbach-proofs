import OpenPure125
namespace ResearchSupport.Defs.Ramanujan.C3
open Field Module
noncomputable section
variable {F : Type} [Field F] {m : ℕ} {B : MatrixFrame F m}
    {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
    (s : GlobalLabel F ℓ ι B) {L : Submodule ℂ (Fin m → ℂ)} (hl : SimpleBlock (labelAction s) L)
    (χ : absoluteGaloisGroup F →* ℂ)

variable (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
    (Y : ∀ w : Ramanujan.Place F, PlaceLift w)

def MiddleWeight (ι : PadicAlgCl ℓ ≃+* ℂ) : Prop :=
  ringChar F ≠ ℓ →
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (ρ : Representation ℂ (absoluteGaloisGroup F) V),
    (∀ x : V, ∀ l : V →ₗ[ℂ] ℂ, Continuous (fun g => ι.symm (l (ρ g x)))) →
    Set.Finite {v : Place F | ¬ UnramifiedAt ρ.toHomUnits v} → OpenPure Y ρ →
    ∀ (v : Ramanujan.Place F) (E : IntermediateField F (AlgebraicClosure F)),
    FiniteDimensional F E → IsGalois F E → ∀ d : ℕ, 0 < d →
    ((Y v).toGlobal (Y v).geometricFrob)^d ∈ E.fixingSubgroup →
    ∀ y : V, y ≠ 0 →
      (∀ a : (Y v).frame.degree.ker, (Y v).toGlobal a.val ∈ E.fixingSubgroup →
        ρ ((Y v).toGlobal a.val) y = y) →
      ∀ z : ℂ, ρ (((Y v).toGlobal (Y v).geometricFrob)^d) y = z • y → ‖z‖ ≤ 1

include k in
theorem label_open (law : FiniteDetPurity Y ι)
    (a : Ramanujan.Place F) (ha : UnitRoots (labelAction s ((Y a).toGlobal (Y a).frame.frob))) :
    OpenPure Y (labelAction s) := by
  apply finite_exceptions _ _ s.semisimple
  intro N hn
  obtain ⟨_,_,_,_,h⟩ := block_open_pure s hn k Y law a ha
  exact h

#print axioms label_open
