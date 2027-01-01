import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.AutomorphicQuotient
import Mathlib.MeasureTheory.Measure.Haar.Quotient

namespace LanglandsBCKit.GlobalInterfaces

/-! Restrict the ambient measure to a fundamental domain before
projecting. Right invariance follows by translating the domain. The
ambient measure may be infinite, as for adelic Haar measure. -/

noncomputable section
namespace LanglandsBCGlobal.Automorphic

open MeasureTheory MulOpposite
open scoped Pointwise
variable {G : Type*} [Group G] [MeasurableSpace G] (Γ : Subgroup G)
  (μ : Measure G) (s : Set G)

def quotientMeasure : Measure (Base Γ) := Measure.map (project Γ) (μ.restrict s)

theorem measurableProject : Measurable (project Γ) := fun _ h => h

theorem projection : MeasurePreserving (project Γ) (μ.restrict s) (quotientMeasure Γ μ s) :=
  ⟨measurableProject Γ, rfl⟩

theorem quotientApply {E : Set (Base Γ)} (hE : MeasurableSet E) :
    quotientMeasure Γ μ s E = μ (project Γ ⁻¹' E ∩ s) := by
  rw [quotientMeasure, Measure.map_apply (measurableProject Γ) hE,
    Measure.restrict_apply (measurableProject Γ hE)]

theorem mass : quotientMeasure Γ μ s Set.univ = μ s := by
  rw [quotientApply Γ μ s MeasurableSet.univ, Set.preimage_univ, Set.univ_inter]

theorem finite (h : μ s < ⊤) : IsFiniteMeasure (quotientMeasure Γ μ s) :=
  ⟨by rwa [mass]⟩

theorem integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Base Γ → E} (hf : AEStronglyMeasurable f (quotientMeasure Γ μ s)) :
    ∫ x, f x ∂quotientMeasure Γ μ s = ∫ g in s, f (project Γ g) ∂μ :=
  integral_map (measurableProject Γ).aemeasurable hf

variable [MeasurableMul G]

theorem measurableRight (b : G) : Measurable (fun x : Base Γ => op b • x) := by
  intro E h
  change MeasurableSet ((fun g : G => g * b) ⁻¹' (project Γ ⁻¹' E))
  exact measurable_mul_const b (measurableProject Γ h)

variable {Γ μ s} [Countable Γ] [μ.IsMulLeftInvariant]
  (hs : IsFundamentalDomain Γ s μ)

include hs

theorem independent {t : Set G} (ht : IsFundamentalDomain Γ t μ) :
    quotientMeasure Γ μ s = quotientMeasure Γ μ t := by
  apply Measure.ext
  intro E hE
  rw [quotientApply _ _ _ hE, quotientApply _ _ _ hE]
  apply hs.measure_set_eq ht (measurableProject Γ hE)
  intro γ
  ext g
  change project Γ (γ.val * g) ∈ E ↔ _
  rw [projectLeft _ γ.property]
  rfl

theorem nonzero (hμ : μ ≠ 0) : quotientMeasure Γ μ s ≠ 0 := by
  intro e
  exact hs.measure_ne_zero hμ (by rw [← mass Γ μ, e]; rfl)

theorem rightInvariant [μ.IsMulRightInvariant] (b : G) :
    MeasurePreserving (fun x : Base Γ => op b • x) (quotientMeasure Γ μ s)
      (quotientMeasure Γ μ s) := by
  refine ⟨measurableRight Γ b, Measure.ext fun E hE => ?_⟩
  rw [Measure.map_apply (measurableRight Γ b) hE,
    quotientApply _ _ _ (measurableRight Γ b hE), independent hs (hs.smul_of_comm (op b)),
    quotientApply _ _ _ hE, ← measure_preimage_mul_right μ b (project Γ ⁻¹' E ∩ op b • s),
    Set.preimage_inter]
  have eq : (fun g : G => g * b) ⁻¹' (op b • s) = s := by
    change (fun g : G => op b • g) ⁻¹' (op b • s) = s
    rw [Set.preimage_smul, inv_smul_smul]
  rw [eq]
  rfl

theorem invariant [μ.IsMulRightInvariant] :
    SMulInvariantMeasure Gᵐᵒᵖ (Base Γ) (quotientMeasure Γ μ s) where
  measure_preimage_smul a _ h := (rightInvariant hs a.unop).measure_preimage h.nullMeasurableSet

end LanglandsBCGlobal.Automorphic
end

end LanglandsBCKit.GlobalInterfaces
