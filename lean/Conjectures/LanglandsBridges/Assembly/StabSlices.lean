import Conjectures.LanglandsBridges.Assembly.StabCore
import Conjectures.LanglandsBridges.Assembly.CanonicalPeriod
import Conjectures.LanglandsBridges.BridgeV1ClosedStabilizerCrossSection
import Conjectures.LanglandsBridges.BridgeV1RationalOrbitCompactReduction
namespace V1Assembly.TraceRoute
open MeasureTheory Conjectures.LanglandsBridges
set_option maxHeartbeats 3200000

variable {N G M V : Type} [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
    [LocallyCompactSpace N] [SecondCountableTopology N] [T2Space N]
    [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
    [LocallyCompactSpace M] [SecondCountableTopology M]

def PeriodOnImage (T Δ : Subgroup M) (W : V → M → ℂ) : Prop :=
  let Λ := Δ.comap T.subtype
  letI : MeasurableSpace (↥T) := borel (↥T)
  ∀ (D : Set (↥T)) (μ : Measure D) (v : Measure (↥T)) (E : (↥Λ) × D ≃ᵐ (↥T)),
    IsOpen D → IsCompact D → IsProbabilityMeasure μ →
    v.IsHaarMeasure → v.IsMulRightInvariant → v D = 1 →
    (∀ g x, E (g,x) = g.val * x.val) → Continuous E → Continuous E.symm →
    MeasurePreserving E (Measure.count.prod μ) v →
    ∀ w, ZeroPeriod (W w) D μ (fun x => x.val.val)

def SmallBasis (N : Type) [Group N] [TopologicalSpace N] : Prop :=
  ∃ K : ℕ → Subgroup N, (∀ i, IsCompact (K i : Set N) ∧ IsOpen (K i : Set N)) ∧
    (∀ i, K (i+1) ≤ K i) ∧ (∀ V : Set N, IsOpen V → 1 ∈ V → ∃ i, (K i : Set N) ⊆ V)

def Slices (Λ H : Subgroup N) : Prop :=
  ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : LocallyCompactSpace Y)
    (_ : SecondCountableTopology Y) (J : Subgroup (↥H)) (B : Set (↥H))
    (s : Y → N) (C : (↥H) × Y ≃ₜ N),
    IsClosed (H : Set N) ∧ IsClosed (stabLattice Λ H : Set H) ∧
    IsOpen (J : Set H) ∧ IsCompact (J : Set H) ∧ stabLattice Λ H ⊓ J = ⊥ ∧
    IsCompact B ∧ (∀ x : ↥H, ∃ g ∈ stabLattice Λ H, ∃ b ∈ B, x = g*b) ∧
    ∀ h y, C (h,y) = h.val * s y

theorem slicesOfOrbit (H Λ J : Subgroup N) (Δ U : Subgroup M) [DiscreteTopology (↥Δ)]
    (φ : ↥H →* M) (W : V → M → ℂ) (tor : ∀ x : N, IsOfFinOrder x)
    (base : SmallBasis N) (closed : IsClosed (H : Set N))
    (cl : IsClosed (Λ : Set N)) (op : IsOpen (J : Set N)) (cp : IsCompact (J : Set N))
    (dis : Λ ⊓ J = ⊥) (C : Set N) (cc : IsCompact C)
    (cover : ∀ x : N, ∃ l ∈ Λ, ∃ c ∈ C, x = l*c)
    (ou : IsOpen (U : Set M)) (cu : IsCompact (U : Set M)) (du : Δ ⊓ U = ⊥)
    (cont : Continuous φ) (rat : ∀ l ∈ stabLattice Λ H, φ l ∈ Δ)
    (inv : ∀ g ∈ Δ, ∀ v a, W v (g*a) = W v a)
    (X : Type) [TopologicalSpace X] [T2Space X] (f : N → X) (A : Set X)
    (cf : Continuous f) (fib : ∀ x y, f x = f y ↔ x⁻¹*y ∈ H)
    (ac : IsClosed A) (ad : IsDiscrete A) (af : ∀ g ∈ Λ, f g ∈ A) :
    Slices Λ H ∧ IsClosed (φ.range : Set M) ∧
      (PeriodOnImage φ.range Δ W → ProjectedPeriod (stabLattice Λ H) φ W) := by
  obtain ⟨_,⟨B,cb,red⟩,image,ci,_,D,cd,cov⟩ :=
    BridgeV1RationalOrbitCompactReduction N M X H Λ Δ C f A φ closed cc cover cf fib ac ad af cont rat
  obtain ⟨K,hK,dec,nh⟩ := base
  obtain ⟨s,S,E,_,_,hs,_,_,_,eq,_⟩ :=
    BridgeV1ClosedStabilizerCrossSection N H K closed hK dec nh
  obtain ⟨oj,cj,dj⟩ := compactSlice H Λ J closed op cp dis
  obtain ⟨ot,ct,dt⟩ := compactSlice φ.range Δ U image ou cu du
  refine ⟨⟨S,inferInstance,inferInstance,hs.locallyCompactSpace,
    Topology.IsInducing.subtypeVal.secondCountableTopology,_,B,Subtype.val,E,closed,
    cl.preimage continuous_subtype_val,oj,cj,dj,cb,red,eq⟩,image,?_⟩
  intro per
  let : MeasurableSpace (↥φ.range) := borel (↥φ.range)
  let : BorelSpace (↥φ.range) := ⟨rfl⟩
  let : LocallyCompactSpace (↥φ.range) := image.locallyCompactSpace
  let : SecondCountableTopology (↥φ.range) := by apply Topology.IsInducing.subtypeVal.secondCountableTopology
  let m : Measure (↥φ.range) := MeasureTheory.Measure.haar
  have right := torsionRight (rangeOrder (subgroupOrder tor H) φ) m
  refine canonicalPeriod (stabLattice Λ H) φ W Δ cont image rat inv _ D m ci ot ct dt cd cov ?_
  exact fun R μ v F ho hc pr ha ri hv _ he ce cs me _ => per R μ v F ho hc pr ha ri hv he ce cs me
#print axioms slicesOfOrbit
end V1Assembly.TraceRoute
