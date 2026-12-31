import Conjectures.LanglandsBridges.Assembly.CellTransport
import Conjectures.LanglandsBridges.Assembly.HaarScale
import Conjectures.LanglandsBridges.Assembly.SkewChart
open MeasureTheory
namespace V1Assembly.TraceRoute
variable {G M : Type} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
    [MeasurableSpace M] {P : Subgroup G}
set_option maxHeartbeats 2200000
theorem haarCell {N H Y B : Type} [Group N] [Group H]
    [TopologicalSpace N] [IsTopologicalGroup N] [LocallyCompactSpace N] [SecondCountableTopology N]
    [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [SecondCountableTopology H]
    [MeasurableSpace N] [BorelSpace N] [MeasurableSpace H] [BorelSpace H]
    [MeasurableSpace Y] [MeasurableSpace B]
    (m : Measure M) (r : M → G) (K : Subgroup (↥P)) (w z : G)
    (vol : Measure N) [vol.IsHaarMeasure] (ν : Measure H) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    (ξ : Measure Y) [SigmaFinite ξ] (μ : Measure B) [IsProbabilityMeasure μ]
    (C : H × Y ≃ᵐ N) (ι : H →* N) (s : Y → N)
    (incl : N →* G) (α : H ≃ₜ* H) (a : N ≃ₜ* N)
    (j : B × Y → M) (l : M → B × Y)
    (eq : ∀ h y, C (h,y) = ι h * s y)
    (hc : MeasurePreserving C (ν.prod ξ) vol)
    (compat : ∀ h, a (ι h) = ι (α h))
    (conj : ∀ x, incl x * z = z * incl (a x))
    (mj : MeasurePreserving j (μ.prod ξ) m) (ml : Measurable l)
    (inv : ∀ x, l (j x) = x) (mr : Measurable r)
    (ms : MeasurableSet {x | ∃ q ∈ K.map P.subtype, ∃ q' ∈ K.map P.subtype, x = q * (w*z*w⁻¹) * q'})
    (sub : ∀ h, w * incl (ι h) * w⁻¹ ∈ K.map P.subtype)
    (factor : ∀ p : B × Y, ∃ q ∈ K.map P.subtype, r (j p) = q * w * incl (s p.2)) :
    CellTransport m r K w z := by
  obtain ⟨d,pd,hd⟩ := haarScale vol a
  obtain ⟨e,pe,he⟩ := haarScale ν α
  obtain ⟨A,ma,nz,fin⟩ := haarFinitePositive ν
  obtain ⟨k,β,_,mb,dec,mt,push⟩ := skewChart C ι s eq α.toMulEquiv a.toMulEquiv
    a.continuous.measurable compat
  refine ⟨H,Y,B,‹_›,‹_›,‹_›,‹_›,ν,ξ,μ,inferInstance,‹_›,‹_›,A,α,β,k,d,e,j,l,
    incl.comp ι,fun y => incl (s y),mj.map_eq.symm,ma,nz.ne',fin.ne,α.continuous.measurable,
    mb,mt,mj.measurable,ml,Filter.Eventually.of_forall inv,pd,pe,?_,he,
    push ν ξ vol _ hc.map_eq hd,mr,ms,sub,?_,Filter.Eventually.of_forall factor⟩
  · exact fun h => measurePreserving_mul_right ν h
  intro y
  rw [conj,show a (s y) = _ from dec y,map_mul,← mul_assoc]
  rfl
#print axioms haarCell
end V1Assembly.TraceRoute
