import Conjectures.LanglandsBridges.Assembly.DomainRight
import Conjectures.LanglandsBridges.BridgeV1StabilizerToLeviPeriod
namespace V1Assembly.TraceRoute
open MeasureTheory Conjectures.LanglandsBridges
variable {H V M : Type} [Group H] [Group M]

def ProjectedPeriod [TopologicalSpace H] (L : Subgroup H) (φ : H →* M) (W : V → M → ℂ) : Prop :=
  ∃ (T : Type) (_ : Group T) (_ : TopologicalSpace T) (_ : IsTopologicalGroup T)
    (_ : T2Space T) (_ : LocallyCompactSpace T) (_ : SecondCountableTopology T)
    (_ : MeasurableSpace T) (_ : BorelSpace T) (Γ : Subgroup T) (_ : Countable (↥Γ))
    (_ : DiscreteTopology (↥Γ)) (D : Set T) (μ : Measure D) (_ : IsProbabilityMeasure μ)
    (v : Measure T) (_ : v.IsHaarMeasure) (_ : v.IsMulRightInvariant)
    (E : (↥Γ) × D ≃ᵐ T) (p : H →* T) (ι : T →* M),
    IsCompact D ∧ IsOpen D ∧ (∀ g y, E (g,y) = g.val * y.val) ∧ Continuous E.symm ∧
    MeasurePreserving E (Measure.count.prod μ) v ∧ Continuous p ∧ Function.Surjective p ∧
    (∀ l ∈ L, p l ∈ Γ) ∧ (∀ h, φ h = ι (p h)) ∧
    (∀ g ∈ Γ, ∀ w a, W w (ι g * a) = W w a) ∧
    ∀ w, ZeroPeriod (W w) D μ (fun x => ι x.val)

theorem ProjectedPeriod.pull [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {L : Subgroup H} [Countable (↥L)] {φ : H →* M} {W : V → M → ℂ}
    (pr : ProjectedPeriod L φ W)
    (R : Set H) (ρ : Measure R) [IsProbabilityMeasure ρ]
    (F : (↥L) × R ≃ᵐ H) (ν : Measure H) [ν.IsMulRightInvariant]
    (hf : ∀ l x, F (l,x) = l.val * x.val)
    (mp : MeasurePreserving F (Measure.count.prod ρ) ν) :
    ∀ w, ZeroPeriod (W w) R ρ (fun x => φ x.val) := by
  obtain ⟨T,_,_,_,_,_,_,_,_,Γ,_,_,D,μ,_,v,_,_,E,p,ι,cp,op,he,ce,me,cont,onto,rat,fac,inv,per⟩ := pr
  have hh := (BridgeV1StabilizerToLeviPeriod H T L Γ R D F E ρ μ v p cp op hf he ce
    (domainRight L R ρ ν F hf mp) me cont onto rat).2
  intro w a
  have hc := per w a
  have h := hh (fun x => W w (ι x * a)) (fun g hg x => by rw [map_mul,mul_assoc,inv g hg]) hc.1
  simp only [fac]
  exact ⟨h.1,h.2.trans hc.2⟩
#print axioms ProjectedPeriod.pull
end V1Assembly.TraceRoute
