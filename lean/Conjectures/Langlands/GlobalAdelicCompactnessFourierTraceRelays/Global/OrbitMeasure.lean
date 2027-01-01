import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.Translations

namespace LanglandsBCKit.GlobalInterfaces

/-! The left arithmetic quotient in Mathlib's orbit model. The
measurable section identifies the quotient measure with the ambient
measure restricted to the fundamental domain. -/

noncomputable section
namespace LanglandsBCGlobal.Automorphic

open MeasureTheory

variable {G : Type*} [Group G] [MeasurableSpace G] (Γ : Subgroup G)

abbrev Orbit := Quotient (MulAction.orbitRel Γ G)

def asOrbit : Base Γ ≃ᵐ Orbit Γ where
  toFun := descend Γ (Quotient.mk (MulAction.orbitRel Γ G)) (fun γ h g =>
    Quotient.sound (MulAction.orbitRel_apply.mpr ⟨⟨γ,h⟩,rfl⟩))
  invFun := Quotient.lift (project Γ) (by
    intro a b h
    obtain ⟨γ,rfl⟩ := MulAction.orbitRel_apply.mp h
    exact projectLeft Γ γ.property b)
  left_inv x := by obtain ⟨g, rfl⟩ := onto Γ x; rfl
  right_inv x := by induction x using Quotient.inductionOn; rfl
  measurable_toFun := fun _ h => h
  measurable_invFun := fun _ h => h

variable {Γ} (s : Section Γ) (ν : Measure G)

theorem Section.preserves :
    MeasurePreserving s.rep (s.volume ν) (ν.restrict (Set.range s.rep)) := by
  refine ⟨s.measurable, ?_⟩
  rw [Section.volumeFormula, quotientMeasure, Measure.map_map s.measurable (measurableProject _)]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [ae_restrict_mem s.domain] with g hg
  exact s.representative hg

theorem Section.sigma [SigmaFinite ν] : SigmaFinite (s.volume ν) :=
  (s.preserves ν).sigmaFinite

theorem Section.orbitMeasure [Countable Γ] [MeasurableMul G] [ν.IsMulLeftInvariant] :
    QuotientMeasureEqMeasurePreimage (G := Γ) ν ((s.volume ν).map (asOrbit Γ)) := by
  constructor
  intro t ht
  rw [Section.volumeFormula, independent (s.fundamental ν) ht, quotientMeasure,
    Measure.map_map (asOrbit Γ).measurable (measurableProject Γ)]
  rfl

end LanglandsBCGlobal.Automorphic
end

end LanglandsBCKit.GlobalInterfaces
