import Conjectures.LanglandsBridges.Assembly.TagFiber
import Conjectures.LanglandsBridges.BridgeV1UnipotentLatticeRetiling
open MeasureTheory Conjectures.LanglandsBridges
namespace V1Assembly.TraceRoute

theorem residualChart {N H Γ L D U B Y : Type} [Group N] [Group H] [Group Γ] [Group L]
    [MeasurableSpace N] [MeasurableSpace H]
    [MeasurableSpace Γ] [MeasurableSpace L] [MeasurableSpace D] [MeasurableSpace U]
    [MeasurableSpace B] [MeasurableSpace Y] [Countable Γ] [Countable L] [Countable D]
    [MeasurableSingletonClass Γ] [MeasurableSingletonClass L] [MeasurableSingletonClass D]
    (S : Set D) (vol : Measure N) (ν : Measure H) [SigmaFinite ν]
    (ξ : Measure Y) [SigmaFinite ξ] (μ : Measure U) [IsProbabilityMeasure μ]
    (ρ : Measure B) [IsProbabilityMeasure ρ]
    (a : Γ →* N) (b : L →* H) (ι : H →* N) (p : L →* Γ)
    (u : U → N) (v : B → H) (s : Y → N) (t : S → Γ)
    (E : Γ × U ≃ᵐ N) (F : L × B ≃ᵐ H) (C : H × Y ≃ᵐ N)
    (square : ∀ x, a (p x) = ι (b x))
    (bij : Function.Bijective (fun x : L × S => p x.1 * t x.2))
    (he : ∀ g x, E (g,x) = a g * u x)
    (hf : ∀ h x, F (h,x) = b h * v x)
    (eq : ∀ h y, C (h,y) = ι h * s y)
    (me : MeasurePreserving E (Measure.count.prod μ) vol)
    (mf : MeasurePreserving F (Measure.count.prod ρ) ν)
    (hc : MeasurePreserving C (ν.prod ξ) vol) :
    ∃ (π : B × Y → D × U) (k : B × Y → L),
      MeasurePreserving π (ρ.prod ξ) ((Measure.count.prod μ).restrict {p | p.1 ∈ S}) ∧
      ∀ x, ∃ i : S, (π x).1 = i.val ∧
        a (t i) * u (π x).2 = ι ((b (k x))⁻¹ * v x.1) * s x.2 := by
  obtain ⟨J,k,_,mp,law,_⟩ := BridgeV1UnipotentLatticeRetiling N H Γ L S U B Y
    vol ν μ ρ ξ a b ι p u v s t E F C square bij he hf eq me mf hc
  obtain ⟨⟨_,i⟩,_⟩ := bij.2 1
  obtain ⟨mj,_⟩ := tagFiber μ S i
  refine ⟨_,k,mj.comp mp,fun x => ⟨(J x).1,rfl,?_⟩⟩
  change a (t (J x).1) * u (J x).2 = _
  rw [map_mul,map_inv,mul_assoc,law x,inv_mul_cancel_left]

#print axioms residualChart
end V1Assembly.TraceRoute
