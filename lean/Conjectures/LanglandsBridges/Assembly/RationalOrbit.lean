import Conjectures.LanglandsBridges.BridgeV1StabilizerQuotientHaar
import Conjectures.LanglandsBridges.Assembly.LatticeCell
import Conjectures.LanglandsBridges.Assembly.TagFiber
namespace V1Assembly.TraceRoute
open MeasureTheory Conjectures.LanglandsBridges
set_option maxHeartbeats 3000000
variable {N G D : Type} [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
    [LocallyCompactSpace N] [SecondCountableTopology N] [T2Space N] [MeasurableSpace N] [BorelSpace N]
    [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
    [Countable D] [MeasurableSpace D] [MeasurableSingletonClass D] {P : Subgroup G}

def CoordinateLaw : Prop := (by
  classical
  exact
    ∀ (N : Type) [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
      [T2Space N] [LocallyCompactSpace N] [SecondCountableTopology N]
      [MeasurableSpace N] [BorelSpace N]
      (Γ U : Subgroup N) (C : Set N)
      (m : MeasureTheory.Measure N) [MeasureTheory.Measure.IsHaarMeasure m]
      [MeasureTheory.Measure.IsMulRightInvariant m],
      IsClosed (Γ : Set N) → IsOpen (U : Set N) → IsCompact (U : Set N) →
      Γ ⊓ U = ⊥ → IsCompact C → (∀ x : N, ∃ g ∈ Γ, ∃ c ∈ C, x = g*c) →
      Countable (↥Γ) ∧ DiscreteTopology (↥Γ) ∧
      ∃ (D : Set N) (μ : MeasureTheory.Measure D)
        (v : MeasureTheory.Measure N) (e : (↥Γ) × D ≃ᵐ N),
        IsOpen D ∧ IsCompact D ∧ MeasureTheory.IsProbabilityMeasure μ ∧
        MeasureTheory.Measure.IsHaarMeasure v ∧ MeasureTheory.Measure.IsMulRightInvariant v ∧
        v D = 1 ∧ v = (m D)⁻¹ • m ∧
        (∀ g x, e (g,x) = g.val * x.val) ∧ Continuous e ∧ Continuous e.symm ∧
        MeasureTheory.MeasurePreserving e (MeasureTheory.Measure.count.prod μ) v ∧
        (∀ a : N, MeasureTheory.MeasurePreserving (fun x : D => (e.symm (x.val*a)).2) μ μ))

def RationalOrbit (Γ : Subgroup N) (incl : N →* G) (δ : D → G) (S : Set D)
    (K : Subgroup (↥P)) (w z : G) : Prop :=
  let Q := K.map P.subtype
  ∃ (H Y : Type) (_ : Group H) (_ : TopologicalSpace H) (_ : IsTopologicalGroup H)
    (_ : LocallyCompactSpace H) (_ : SecondCountableTopology H) (_ : T2Space H)
    (_ : MeasurableSpace H) (_ : BorelSpace H)
    (_ : TopologicalSpace Y) (_ : LocallyCompactSpace Y) (_ : SecondCountableTopology Y)
    (_ : T2Space Y) (_ : MeasurableSpace Y) (_ : BorelSpace Y)
    (L J : Subgroup H) (B : Set H) (ν : Measure H) (_ : ν.IsHaarMeasure) (_ : ν.IsMulRightInvariant)
    (ι : H →* N) (p : ↥L →* ↥Γ) (t : S → ↥Γ)
    (s : Y → N) (C : H × Y ≃ₜ N) (α : H ≃ₜ* H) (A : N ≃ₜ* N),
    IsClosed (L : Set H) ∧ IsOpen (J : Set H) ∧ IsCompact (J : Set H) ∧
    L ⊓ J = ⊥ ∧ IsCompact B ∧ (∀ x : H, ∃ g ∈ L, ∃ b ∈ B, x = g*b) ∧
    (∀ x : ↥L, (p x).val = ι x.val) ∧
    Function.Bijective (fun x : ↥L × S => p x.1 * t x.2) ∧
    (∀ h y, C (h,y) = ι h * s y) ∧
    (∀ h, A (ι h) = ι (α h)) ∧ (∀ x, incl x * z = z * incl (A x)) ∧
    MeasurableSet {x | ∃ q ∈ Q, ∃ q' ∈ Q, x = q * (w*z*w⁻¹) * q'} ∧
    (∀ h, w * incl (ι h) * w⁻¹ ∈ Q) ∧
    (∀ x : S, ∃ q ∈ Q, δ x.val = q * w * incl (t x).val)

theorem RationalOrbit.transport {Γ : Subgroup N} [Countable (↥Γ)]
    {incl : N →* G} {δ : D → G} {S : Set D} {K : Subgroup (↥P)} {w z : G}
    (coord : CoordinateLaw) (chart : RationalOrbit Γ incl δ S K w z) (mi : Measurable incl)
    (U : Set N) (μ : Measure U) [IsProbabilityMeasure μ] (vol : Measure N) [vol.IsHaarMeasure]
    (E : (↥Γ) × U ≃ᵐ N) (he : ∀ g x, E (g,x) = g.val * x.val)
    (me : MeasurePreserving E (Measure.count.prod μ) vol) :
    CellTransport ((Measure.count.prod μ).restrict {p : D × U | p.1 ∈ S})
      (fun x : D × U => δ x.1 * incl x.2.val) K w z := by
  classical
  obtain ⟨H,Y,_,_,_,_,_,_,_,_,_,_,_,_,_,_,L,J,B,ν,_,_,ι,p,t,s,C,α,A,
    cl,op,cp,dis,cb,cover,square,bij,eq,compat,conj,ms,sub,reps⟩ := chart
  obtain ⟨cnt,disc,R,ρ,hn,F,_,_,pr,haar,ri,_,_,hf,_,_,mf,_⟩ :=
    coord H L J B ν cl op cp dis cb cover
  obtain ⟨ξ,⟨sf,_,_,hc,_⟩,_⟩ := BridgeV1StabilizerQuotientHaar N H Y vol hn ι s C eq
  obtain ⟨⟨_,i⟩,_⟩ := bij.2 1
  obtain ⟨mj,l,ml,inv⟩ := tagFiber μ S i
  refine latticeCell _ _ K w z vol hn ξ μ ρ Γ.subtype L.subtype ι p Subtype.val Subtype.val s t
    E F C.toMeasurableEquiv incl α A _ l square bij he hf eq me mf hc compat conj mj ml inv ?_ ms sub ?_
  · exact ((measurable_of_countable δ).comp measurable_fst).mul
      (mi.comp (measurable_subtype_coe.comp measurable_snd))
  intro x
  obtain ⟨q,hq,hx⟩ := reps x.1
  refine ⟨q,hq,?_⟩
  change δ x.1.val * incl x.2.val = q*w*incl ((t x.1).val * x.2.val)
  rw [hx,map_mul,mul_assoc (q*w)]
#print axioms RationalOrbit.transport
end V1Assembly.TraceRoute
