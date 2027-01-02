import Conjectures.LanglandsBridges.BridgeV2DiscreteQuotientVolume

namespace LiuGlobalTransfer

open MeasureTheory

def LegacyHaar (A : Type) [Group A] [TopologicalSpace A] : Prop :=
  letI : MeasurableSpace A := borel A
  ∃ m : Measure A, m.IsHaarMeasure ∧ m.IsMulRightInvariant

theorem legacyVolume {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [LocallyCompactSpace A] [T2Space A] [SecondCountableTopology A]
    (Δ : Subgroup A) [DiscreteTopology Δ] (haar : LegacyHaar A) :
    ∃ (Y : Type) (ty : TopologicalSpace Y) (meas : MeasurableSpace Y),
      letI := ty
      letI := meas
      ∃ (_ : T2Space Y) (_ : BorelSpace Y) (π : A → Y)
        (act : A → Y → Y) (μ : MeasureTheory.Measure Y),
        MeasureTheory.IsFiniteMeasureOnCompacts μ ∧ MeasureTheory.Measure.IsOpenPosMeasure μ ∧
        Topology.IsQuotientMap π ∧ (∀ x y, π x = π y ↔ x*y⁻¹∈Δ) ∧
        (∀ a, MeasureTheory.MeasurePreserving (act a) μ μ) ∧
        ∀ a x, act a (π x) = π (x*a) := by
  classical
  letI : MeasurableSpace A := borel A
  letI : BorelSpace A := ⟨rfl⟩
  letI : MeasurableSpace (A ⧸ Δ) := borel _
  letI : BorelSpace (A ⧸ Δ) := ⟨rfl⟩
  obtain ⟨m,hm,hr⟩ := haar
  obtain ⟨quo,fib,mul,μ,finμ,posμ,mp,_⟩ :=
    Conjectures.LanglandsBridges.BridgeV2DiscreteQuotientVolume A Δ m
  exact ⟨A ⧸ Δ,inferInstance,inferInstance,inferInstance,inferInstance,
    (fun x : A => (↑(x⁻¹) : A ⧸ Δ)),(fun a y => a⁻¹ • y),μ,
    finμ,posμ,quo,fib,mp,mul⟩

#print axioms legacyVolume
end LiuGlobalTransfer
