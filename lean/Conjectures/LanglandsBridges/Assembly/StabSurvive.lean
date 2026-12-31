import Conjectures.LanglandsBridges.Assembly.StabAssembly
import Conjectures.LanglandsBridges.Assembly.StabAction
import Conjectures.LanglandsBridges.Assembly.ClosedDouble
namespace V1Assembly.TraceRoute
open MeasureTheory
set_option maxHeartbeats 2500000
variable {N G : Type} [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
    [LocallyCompactSpace N] [SecondCountableTopology N] [T2Space N]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [OpensMeasurableSpace G] {P Γ : Subgroup G}
theorem Slices.survive {Λ : Subgroup N} {e : N →* G} {w : ↥Γ}
    {n : ℕ} (sl : Slices Λ (orbitStab P e w.val)) (tor : ∀ x : N, IsOfFinOrder x)
    (hp : IsClosed (P : Set G)) (Δ : Subgroup (↥P)) (hd : IsClosed (Δ : Set (↥P)))
    (h : ↥P →* Multiplicative (Fin n → ℤ)) (lc : ∀ j, IsLocallyConstant (fun p => (h p).toAdd j))
    (z : G) (A : N ≃ₜ* N) (conj : ∀ x, e x * z = z * e (A x))
    (a : ↥P) (ha : a.val = w.val*z*w.val⁻¹) (mem : a ∈ Δ)
    (triv : ∀ x, stabInto P e w.val x ∈ Δ) :
    Surviving Λ e (Δ ⊓ h.ker) w z := by
  let H := orbitStab P e w.val
  obtain ⟨Y,ty,hy,ly,sy,J,B,s,C,closed,cl,op,cp,dis,cb,cover,eq⟩ := sl
  let : LocallyCompactSpace (↥H) := closed.locallyCompactSpace
  let : SecondCountableTopology (↥H) := by apply Topology.IsInducing.subtypeVal.secondCountableTopology
  let : MeasurableSpace (↥H) := borel (↥H)
  let : BorelSpace (↥H) := ⟨rfl⟩
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let ν : Measure (↥H) := Measure.haar
  have right := torsionRight (subgroupOrder tor H) ν
  obtain ⟨α,compat⟩ := stabAction P e w.val z A conj (by rw [← ha];exact a.property)
  refine ⟨↥H,Y,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,ty,ly,sy,hy,inferInstance,inferInstance,stabLattice Λ H,J,B,ν,inferInstance,right,
    H.subtype,stabEmbed Λ H,s,C,α,A,cl,op,cp,dis,cb,cover,
    fun _ => rfl,stabEmbed_injective Λ H,mem_iff_stabEmbed P e w.val Λ,eq,compat,conj,?_,?_⟩
  · simpa only [ha] using (closedDouble P hp Δ hd h lc a mem).measurableSet
  intro x
  exact ⟨stabInto P e w.val x, ⟨triv x,torsionDegree (subgroupOrder tor H) (h.comp (stabInto P e w.val)) x⟩,rfl⟩
#print axioms Slices.survive
end V1Assembly.TraceRoute
