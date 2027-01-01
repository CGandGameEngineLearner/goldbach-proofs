import Conjectures.LanglandsBridges.Assembly.CellGeometry
import Conjectures.LanglandsBridges.BridgeV1WeylCellQuotientTransport
open MeasureTheory Conjectures.LanglandsBridges
namespace V1Assembly.TraceRoute
variable {G M : Type} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
    [MeasurableSpace M] {P : Subgroup G}
def CellTransport (m : Measure M) (r : M → G) (K : Subgroup (↥P))
    (w z : G) : Prop :=
    let Q := K.map P.subtype
    ∃ (H Y B : Type) (_ : Group H)
      (_ : MeasurableSpace H) (_ : MeasurableSpace Y) (_ : MeasurableSpace B)
      (ν : Measure H) (ξ : Measure Y) (μ : Measure B) (_ : SigmaFinite ν)
      (_ : SigmaFinite ξ) (_ : IsProbabilityMeasure μ)
      (A : Set H) (α : H → H) (β : Y → Y) (k : Y → H)
      (d e : ℝ) (j : B × Y → M) (l : M → B × Y)
      (ι : H →* G) (s : Y → G),
      let T := fun p : H × Y => (α p.1 * k p.2, β p.2)
      let a := w*z*w⁻¹
      m = Measure.map j (μ.prod ξ) ∧
      MeasurableSet A ∧ ν A ≠ 0 ∧ ν A ≠ ⊤ ∧
      Measurable α ∧ Measurable β ∧ Measurable T ∧ Measurable j ∧ Measurable l ∧
      (∀ᵐ p ∂(μ.prod ξ), l (j p) = p) ∧
      0 < d ∧ 0 < e ∧
      (∀ h, MeasureTheory.MeasurePreserving (fun x => x*h) ν ν) ∧
      MeasureTheory.Measure.map α ν = ENNReal.ofReal e • ν ∧
      MeasureTheory.Measure.map T (ν.prod ξ) = ENNReal.ofReal d • (ν.prod ξ) ∧
      Measurable r ∧ MeasurableSet {x | ∃ q ∈ Q, ∃ q' ∈ Q, x = q * a * q'} ∧
      (∀ h, w * ι h * w⁻¹ ∈ Q) ∧
      (∀ y, s y * z = z * ι (k y) * s (β y)) ∧
      (∀ᵐ p ∂(μ.prod ξ), ∃ q ∈ Q, r (j p) = q * w * s p.2)

theorem CellTransport.move {m : Measure M} {r : M → G} {K : Subgroup (↥P)}
    {w z : G} (chart : CellTransport m r K w z)
    {R : Type} [Group R] (h : ↥P →* R) (Δ : Subgroup (↥P)) (small : K ≤ Δ)
    (kill : K ≤ h.ker) (a : ↥P) (ha : a.val = w*z*w⁻¹) (mem : a ∈ Δ) :
    ∃ (c : ℝ) (θ : M → M), 0 < c ∧ Measurable θ ∧
      Measure.map θ m = ENNReal.ofReal c • m ∧
      ∀ᵐ t ∂m, ∃ p : ↥P, r t * z = p.val * r (θ t) ∧ h p = h a ∧ p ∈ Δ := by
  obtain ⟨H,Y,B,_,_,_,_,ν,ξ,μ,_,_,_,A,α,β,k,d,e,j,l,ι,s,
    hm,ma,nz,fin,x,y,t,mj,ml,inv,pd,pe,pr,me,md,mr,ms,sub,law,factor⟩ := chart
  subst m
  obtain ⟨_,mt,scale,moves⟩ := BridgeV1WeylCellQuotientTransport G H Y B M ν ξ μ A α β k d e
    j l r (K.map P.subtype) ι s w z ma nz fin x y t mj ml inv pd pe pr me md mr ms sub law factor
  refine ⟨d/e,_,div_pos pd pe,mt,scale,?_⟩
  filter_upwards [moves] with b hb
  obtain ⟨_,⟨p,hp,rfl⟩,_,⟨q,hq,rfl⟩,eq⟩ := hb
  refine ⟨p*a*q,?_,?_,Δ.mul_mem (Δ.mul_mem (small hp) mem) (small hq)⟩
  · simpa only [Subgroup.coe_mul,Subgroup.coe_subtype,ha] using eq
  · rw [map_mul,map_mul,show h p = 1 from kill hp,show h q = 1 from kill hq,one_mul,mul_one]
#print axioms CellTransport.move
end V1Assembly.TraceRoute
