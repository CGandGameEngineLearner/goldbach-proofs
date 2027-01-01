import Conjectures.LanglandsBridges.Assembly.OrbitBase
import Conjectures.LanglandsBridges.Assembly.ResidualChart
import Conjectures.LanglandsBridges.Assembly.FiberVanishing
import Conjectures.LanglandsBridges.Assembly.OrbitPartition
import Conjectures.LanglandsBridges.BridgeV1LatticeHaarCoordinates
namespace V1Assembly.TraceRoute
open MeasureTheory Conjectures.LanglandsBridges
set_option maxHeartbeats 3600000
variable {N G D M V : Type} [Group N] [Group G] [Group M] {P Γ : Subgroup G}
    [TopologicalSpace N] [IsTopologicalGroup N] [T2Space N] [LocallyCompactSpace N]
    [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
    [Countable D] [MeasurableSpace D] [MeasurableSingletonClass D]
    {Λ : Subgroup N} [Countable (↥Λ)] {e : N →* G} {δ : D → ↥Γ}
    {q : ↥P →* M} {n : ℕ} {h : ↥P →* Multiplicative (Fin n → ℤ)}
    {W : V → M → ℂ}

theorem Discarded.integral {w : ↥Γ}
    (chart : Discarded Λ e q h W w) (en : Enumerated P Λ e δ)
    (rat : ∀ x : ↥Λ, e x.val ∈ Γ)
    (left : ∀ d : ↥P, d.val ∈ Γ → ∀ v a, W v (q d * a) = W v a)
    (hr : ∀ d : ↥P, d.val ∈ Γ → h d = 1)
    (U : Set N) (μ : Measure U) [IsProbabilityMeasure μ] (vol : Measure N) [vol.IsHaarMeasure]
    (E : (↥Λ) × U ≃ᵐ N) (he : ∀ g x, E (g,x) = g.val * x.val)
    (me : MeasurePreserving E (Measure.count.prod μ) vol)
    (f : G → V) (b : ↥P →* ℂˣ) (unit : ∀ p, h p = 1 → b p = 1)
    (law : ∀ p : ↥P, ∀ g a, W (f (p.val*g)) a = (b p : ℂ) * W (f g) (a * q p))
    (g : G) :
    let r := fun x : D × U => (δ x.1).val * e x.2.val
    let m := (Measure.count.prod μ).restrict {x : D × U | x.1 ∈ rationalCell P Λ e δ w}
    Integrable (fun t => W (f (r t * g)) 1) m →
    (∫ t, W (f (r t * g)) 1 ∂m) = 0 := by
  classical
  intro r m hi
  obtain ⟨H,Y,_,_,_,_,_,_,_,_,_,_,_,_,_,_,L,J,B,ν,_,_,ι,p,s,C,j,
    cl,op,cp,dis,cb,cover,square,inj,stab,eq,conj,per⟩ := chart
  obtain ⟨t,bij,reps⟩ := en w _ p inj stab
  obtain ⟨cnt,disc,R,ρ,hn,F,ho,hc,pr,haar,ri,_,norm,hf,_,_,mf,_⟩ :=
    BridgeV1LatticeHaarCoordinates H L J B ν cl op cp dis cb cover
  obtain ⟨ξ,⟨sf,_,_,mc,_⟩,_⟩ := BridgeV1StabilizerQuotientHaar N H Y vol hn ι s C eq
  obtain ⟨π,k,mp,hπ⟩ := residualChart (rationalCell P Λ e δ w) vol hn ξ μ ρ Λ.subtype L.subtype
    ι p Subtype.val Subtype.val s t E F C.toMeasurableEquiv square bij he hf eq me mf mc
  refine fiberVanishing m ρ ξ π mp r P q W f b law (fun x => q (j x.val))
    (per R ρ F ho hc pr hf (norm ▸ mf)) (fun y => w.val * e (s y)) ?_ g hi
  intro x
  obtain ⟨i,ei,hi'⟩ := hπ x
  obtain ⟨d,hd,ed⟩ := reps i
  have hj : (j (k x).val).val ∈ Γ := by
    rw [(conj _).1,← square]
    exact Γ.mul_mem (Γ.mul_mem w.property (rat _)) (Γ.inv_mem w.property)
  let a := d * (j (k x).val)⁻¹
  have ha : a.val ∈ Γ := Γ.mul_mem hd (Γ.inv_mem hj)
  refine ⟨a * j x.1.val,?_,unit _ (by rw [map_mul,hr a ha,(conj _).2,one_mul]),?_⟩
  · change (δ (π x).1).val * e (π x).2.val = _
    change (t i).val * (π x).2.val = ι ((k x).val⁻¹ * x.1.val) * s x.2 at hi'
    rw [ei,ed,mul_assoc (d.val * w.val),← map_mul,hi']
    simp only [a,Subgroup.coe_mul,Subgroup.coe_inv,(conj _).1,map_mul,map_inv]
    group
  intro v
  rw [map_mul,left a ha]
#print axioms Discarded.integral
end V1Assembly.TraceRoute
