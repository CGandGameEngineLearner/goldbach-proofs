import Conjectures.LanglandsBridges.Assembly.ProjectedPeriod
import Conjectures.LanglandsBridges.BridgeV1LatticeHaarCoordinates
namespace V1Assembly.TraceRoute
open MeasureTheory Conjectures.LanglandsBridges

theorem canonicalPeriod {H V M : Type} [Group H] [Group M] [TopologicalSpace H]
    [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
    [LocallyCompactSpace M] [SecondCountableTopology M]
    (L : Subgroup H) (φ : H →* M) (W : V → M → ℂ) (Γ : Subgroup M)
    (cont : Continuous φ) (closed : IsClosed (φ.range : Set M))
    (rat : ∀ l ∈ L, φ l ∈ Γ)
    (inv : ∀ g ∈ Γ, ∀ w a, W w (g * a) = W w a) :
    let T := φ.range
    let Λ := Γ.comap T.subtype
    letI : MeasurableSpace (↥T) := borel (↥T)
    ∀ (J : Subgroup (↥T)) (C : Set (↥T))
      (m : Measure (↥T)) [m.IsHaarMeasure] [m.IsMulRightInvariant],
      IsClosed (Λ : Set (↥T)) → IsOpen (J : Set (↥T)) → IsCompact (J : Set (↥T)) →
      Λ ⊓ J = ⊥ → IsCompact C → (∀ x : ↥T, ∃ g ∈ Λ, ∃ c ∈ C, x = g*c) →
      (∀ (D : Set (↥T)) (μ : Measure D) (v : Measure (↥T)) (E : (↥Λ) × D ≃ᵐ (↥T)),
        IsOpen D → IsCompact D → IsProbabilityMeasure μ →
        v.IsHaarMeasure → v.IsMulRightInvariant → v D = 1 → v = (m D)⁻¹ • m →
        (∀ g x, E (g,x) = g.val * x.val) → Continuous E → Continuous E.symm →
        MeasurePreserving E (Measure.count.prod μ) v →
        (∀ a : ↥T, MeasurePreserving (fun x : D => (E.symm (x.val*a)).2) μ μ) →
        ∀ w, ZeroPeriod (W w) D μ (fun x => x.val.val)) →
      ProjectedPeriod L φ W := by
  intro T Λ J C m _ _ cl op cp dis cb cover per
  let ms : MeasurableSpace (↥T) := borel (↥T)
  let : BorelSpace (↥T) := ⟨rfl⟩
  let : LocallyCompactSpace (↥T) := closed.locallyCompactSpace
  let : SecondCountableTopology (↥T) := by apply Topology.IsInducing.subtypeVal.secondCountableTopology
  obtain ⟨cnt,disc,D,μ,v,E,hD,cD,pr,haar,ri,one,norm,he,ce,cs,me,rt⟩ :=
    BridgeV1LatticeHaarCoordinates (↥T) Λ J C m cl op cp dis cb cover
  refine ⟨↥T,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,ms,inferInstance,Λ,cnt,disc,D,μ,pr,v,haar,ri,E,φ.rangeRestrict,T.subtype,
    cD,hD,he,cs,me,?_,φ.rangeRestrict_surjective,rat,fun _ => rfl,?_,
    per D μ v E hD cD pr haar ri one norm he ce cs me rt⟩
  · exact cont.subtype_mk _
  · exact fun g hg => inv g.val hg

#print axioms canonicalPeriod
end V1Assembly.TraceRoute
