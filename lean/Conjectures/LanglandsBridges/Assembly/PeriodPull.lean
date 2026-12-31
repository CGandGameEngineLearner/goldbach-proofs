import Conjectures.LanglandsBridges.Assembly.StabAssembly

namespace V1Assembly.TraceRoute
open MeasureTheory
set_option maxHeartbeats 3200000

def OnePeriod {H V : Type} [Group H] [TopologicalSpace H]
    (S Δ : Subgroup H) (W : V → H → ℂ) : Prop :=
  let Λ := Δ.comap S.subtype
  letI : MeasurableSpace (↥S) := borel (↥S)
  ∃ (D : Set (↥S)) (μ : Measure D) (v : Measure (↥S)) (E : (↥Λ) × D ≃ᵐ (↥S)),
    IsOpen D ∧ IsCompact D ∧ IsProbabilityMeasure μ ∧
    v.IsHaarMeasure ∧ v.IsMulRightInvariant ∧ v D = 1 ∧
    (∀ g x, E (g,x) = g.val * x.val) ∧ Continuous E ∧ Continuous E.symm ∧
    MeasurePreserving E (Measure.count.prod μ) v ∧
    ∀ w, ZeroPeriod (W w) D μ (fun x => x.val.val)

theorem OnePeriod.pull {H V : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [SecondCountableTopology H] {S Δ : Subgroup H} [DiscreteTopology (↥Δ)]
    {W : V → H → ℂ} (per : OnePeriod S Δ W)
    (inv : ∀ g ∈ Δ, ∀ w a, W w (g*a) = W w a)
    (T : Subgroup H) (p : ↥T →* ↥S) (cp : Continuous p) (sur : Function.Surjective p)
    (rat : ∀ l ∈ Δ.comap T.subtype, p l ∈ Δ.comap S.subtype) :
    let Λ := Δ.comap T.subtype
    letI : MeasurableSpace (↥T) := borel (↥T)
    ∀ (D : Set (↥T)) (μ : Measure D) (v : Measure (↥T)) (E : (↥Λ) × D ≃ᵐ (↥T)),
      IsOpen D → IsCompact D → IsProbabilityMeasure μ →
      v.IsHaarMeasure → v.IsMulRightInvariant → v D = 1 →
      (∀ g x, E (g,x) = g.val * x.val) → Continuous E → Continuous E.symm →
      MeasurePreserving E (Measure.count.prod μ) v →
      ∀ w, ZeroPeriod (W w) D μ (fun x => (p x.val).val) := by
  intro Λ D μ v E _ _ prob _ right _ he _ _ mp
  let : MeasurableSpace (↥T) := borel (↥T)
  let : BorelSpace (↥T) := ⟨rfl⟩
  let ms : MeasurableSpace (↥S) := borel (↥S)
  let : BorelSpace (↥S) := ⟨rfl⟩
  have sc (U : Subgroup H) : SecondCountableTopology (↥U) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  have disc (U : Subgroup H) : DiscreteTopology (↥(Δ.comap U.subtype)) :=
    DiscreteTopology.preimage_of_continuous_injective (Δ : Set H)
      (f := fun x : U => x.val) continuous_subtype_val Subtype.val_injective
  have cnt (U : Subgroup H) : Countable (↥(Δ.comap U.subtype)) := by
    let _ := sc U
    let _ := disc U
    let _ : SecondCountableTopology (↥(Δ.comap U.subtype)) :=
      Topology.IsInducing.subtypeVal.secondCountableTopology
    exact countable_of_Lindelof_of_discrete
  obtain ⟨R,ρ,ν,F,op,compact,pr,haar,ri,_,hf,_,cs,mf,zero⟩ := per
  have lc : LocallyCompactSpace (↥S) :=
    compact.locallyCompactSpace_of_mem_nhds_of_group (op.mem_nhds (F.symm 1).2.property)
  have proj : ProjectedPeriod Λ (S.subtype.comp p) W :=
    ⟨↥S,inferInstance,inferInstance,inferInstance,inferInstance,lc,sc S,ms,inferInstance,
      Δ.comap S.subtype,cnt S,disc S,R,ρ,pr,ν,haar,ri,F,p,S.subtype,
      compact,op,hf,cs,mf,cp,sur,rat,fun _ => rfl,fun g hg => inv g.val hg,zero⟩
  let _ := sc T
  let _ : Countable (↥Λ) := cnt T
  exact proj.pull D μ E v he mp

#print axioms OnePeriod.pull
end V1Assembly.TraceRoute
