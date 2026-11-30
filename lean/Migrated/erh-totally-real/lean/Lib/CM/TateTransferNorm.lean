import Lib.CM.TateEmbeddingCosets
import Lib.ClassField.Global.CMSplittingCharacters

/-! # The conjugate half-transfer and the Artin symbol of the polarized norm

The two halves give Verlagerung for every absolute automorphism. Conjugating
the source embedding switches the representatives at each conjugate pair. -/

noncomputable section
open NumberField Finset QuotientGroup
open scoped Classical
namespace New.CMType
variable (E : Type) [Field E] [CMType E] [Algebra E Ω]
local notation "M" => E →ₐ[ℚ] Ω
local notation "G" => Gal(Ω/ℚ)

/-- Conjugation on the topological abelianization of the absolute Galois group of E. -/
def tateConjClass : TopologicalAbelianization Gal(Ω/E) →* TopologicalAbelianization Gal(Ω/E) :=
  QuotientGroup.map _ _ conjGal
    (Set.MapsTo.closure (fun g hg ↦ Subgroup.map_derivedSeries_le_derivedSeries
      (conjGal (E := E)) 1 ⟨g, hg, rfl⟩) continuous_conjGal)

namespace TateLiftSystem
variable {E} (w : TateLiftSystem E)

/-- Conjugate the base embedding and interchange the two lifts in each pair. -/
def conjugated : TateLiftSystem E where
  lift ρ := w.lift (tateAction E cmConj ρ) * cmConj
  on_base ρ x := by
    rw [AlgEquiv.mul_apply, cmConj_algebraMap, w.on_base]
    change cmConj (ρ (star x)) = ρ x
    rw [tateEmbedding_star, star_star]
  conjugate ρ := by rw [w.conjugate (tateAction E cmConj ρ), mul_assoc]

private theorem conjugated_correction (g : G) (ρ : M) :
    conjGal (w.conjugated.correction w.conjugated g ρ) =
      w.correction w g (tateAction E cmConj ρ) := by
  ext x
  change cmConj (cmConj.symm ((w.lift (tateAction E cmConj (tateAction E g ρ))).symm
    (g (w.lift (tateAction E cmConj ρ) (cmConj (cmConj x)))))) =
    (w.lift (tateAction E g (tateAction E cmConj ρ))).symm (g (w.lift (tateAction E cmConj ρ) x))
  rw [cmConj_cmConj, AlgEquiv.apply_symm_apply, tateAction_conjugate]

/-- Complex conjugation on the value of the half-transfer gives the complementary product. -/
theorem conjugate_product (g : G) :
    tateConjClass E (w.product (tateMarks E) g) = w.product (tateMarks E)ᶜ g := by
  rw [← w.conjugated.product_marks_eq E w g]
  simp only [product, map_prod]
  apply prod_equiv (tatePerm E cmConj)
  · intro ρ
    change ρ ∈ tateMarks E ↔ tateAction E cmConj ρ ∈ (tateMarks E)ᶜ
    simpa only [mem_compl, not_not] using (mem_tateMarks_conjugate E ρ).not.symm
  · intro ρ _
    exact congrArg QuotientGroup.mk (w.conjugated_correction g ρ)

end TateLiftSystem

/-- Polarized norm of Tate's half-transfer, as an identity in the absolute abelian Galois group. -/
theorem tateHalfTransfer_mul_conjClass (g : G) :
    tateHalfTransfer E g * tateConjClass E (tateHalfTransfer E g) = tateTransfer E g := by
  rw [tateHalfTransfer, TateLiftSystem.conjugate_product, tateTransfer_eq_product E (tateSystem E)]
  exact prod_mul_prod_compl _ _

/-- Every idelic representative of the half-transfer has polarized norm equal to the
ordinary transfer under Artin. -/
theorem artin_mul_star_of_tateHalfTransfer (g : G) (f : (𝔸f E)ˣ)
    (hf : artinMap Gal(Ω/E) f = tateHalfTransfer E g) :
    artinMap Gal(Ω/E) (f * star f) = tateTransfer E g := by
  obtain ⟨s, hs⟩ := QuotientGroup.mk_surjective (tateHalfTransfer E g)
  rw [map_mul, hf, ← tateHalfTransfer_mul_conjClass, ← hs]
  exact congrArg (QuotientGroup.mk s * ·) (artinMap_star s (hf.trans hs.symm))

end New.CMType
