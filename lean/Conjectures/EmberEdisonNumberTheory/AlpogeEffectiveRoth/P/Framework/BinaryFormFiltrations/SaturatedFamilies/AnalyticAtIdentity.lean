module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.DerivationIntermediateFieldCondition

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace SubmoduleSystem
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {ι : Type} [Fintype ι]

namespace Sub

def analyticAtIdentity (U : M.Sub Unit) : Submodule R M.W := U.1.comap (LinearMap.pi fun _ => LinearMap.id)

variable {U V : M.Sub Unit} {w : M.W}
theorem iffIffSub_3 {x : Unit → M.W} : x ∈ U.1 ↔ x () ∈ U.analyticAtIdentity := Iff.rfl
theorem hALe (h : U ≤ V) : U.analyticAtIdentity ≤ V.analyticAtIdentity := fun _ hw => h hw
theorem uLeV (h : ∀ w ∈ U.analyticAtIdentity, w ∈ V.analyticAtIdentity) : U ≤ V := fun x hx => h (x ()) hx
theorem iffIffAddIff : w ∈ (U ⊓ V).analyticAtIdentity ↔ w ∈ U.analyticAtIdentity ∧ w ∈ V.analyticAtIdentity := Iff.rfl
theorem addIff_6 : w ∈ (U ⊔ V).analyticAtIdentity ↔ ∃ a ∈ U.analyticAtIdentity, ∃ b ∈ V.analyticAtIdentity, a + b = w :=
  addIff_3.trans ⟨fun ⟨a, ha, b, hb, e⟩ => ⟨a (), ha, b (), hb, congrFun e ()⟩,
    fun ⟨a, ha, b, hb, e⟩ => ⟨fun _ => a, ha, fun _ => b, hb, funext fun _ => e⟩⟩
theorem subIff_16 : w ∈ (U ⊔ V).analyticAtIdentity ↔ ∃ a ∈ U.analyticAtIdentity, w - a ∈ V.analyticAtIdentity :=
  addIff_6.trans ⟨fun ⟨a, ha, b, hb, e⟩ => ⟨a, ha, by rwa [← e, add_sub_cancel_left]⟩,
    fun ⟨a, ha, hb⟩ => ⟨a, ha, _, hb, add_sub_cancel a w⟩⟩
theorem wMemSub (w : M.W) : w ∈ (⊤ : M.Sub Unit).analyticAtIdentity := trivial
theorem subIff_11 : w ∈ (⊥ : M.Sub Unit).analyticAtIdentity ↔ w = 0 :=
  subIff_3.trans ⟨fun h => congrFun h (), fun h => funext fun _ => h⟩
theorem arithmeticActionIff_3 {t : Matrix Unit ι R} {A : M.Sub ι} :
    w ∈ (A.map t).analyticAtIdentity ↔ ∃ x ∈ A.1, arithmeticAction M.W t x () = w :=
  ⟨fun ⟨x, hx, e⟩ => ⟨x, hx, congrFun e ()⟩, fun ⟨x, hx, e⟩ => ⟨x, hx, funext fun _ => e⟩⟩
theorem iffSubalgebraEndIff {f : M.subalgebraEnd} : w ∈ (U.subInProof_3 f).analyticAtIdentity ↔ ∃ v ∈ U.analyticAtIdentity, f.1 v = w :=
  ⟨fun ⟨x, hx, e⟩ => ⟨x (), hx, congrFun e ()⟩, fun ⟨v, hvImpl, e⟩ => ⟨fun _ => v, hvImpl, funext fun _ => e⟩⟩
theorem iffIffSub_5 {f : M.subalgebraEnd} : w ∈ (U.subInProof_18 f).analyticAtIdentity ↔ f.1 w ∈ U.analyticAtIdentity := Iff.rfl
end Sub
end SubmoduleSystem

end ArithmeticProofFramework
