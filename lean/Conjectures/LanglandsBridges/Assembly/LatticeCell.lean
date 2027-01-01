import Conjectures.LanglandsBridges.Assembly.HaarCell
import Conjectures.LanglandsBridges.BridgeV1UnipotentLatticeRetiling
open MeasureTheory Conjectures.LanglandsBridges
namespace V1Assembly.TraceRoute
variable {G M : Type} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
    [MeasurableSpace M] {P : Subgroup G}
set_option maxHeartbeats 3400000
theorem latticeCell {N H Γ L I U B Y : Type} [Group N] [Group H] [Group Γ] [Group L]
    [TopologicalSpace N] [IsTopologicalGroup N] [LocallyCompactSpace N] [SecondCountableTopology N]
    [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [SecondCountableTopology H]
    [MeasurableSpace N] [BorelSpace N] [MeasurableSpace H] [BorelSpace H]
    [MeasurableSpace Γ] [MeasurableSpace L] [MeasurableSpace I] [MeasurableSpace U]
    [MeasurableSpace B] [MeasurableSpace Y] [Countable Γ] [Countable L] [Countable I]
    [MeasurableSingletonClass Γ] [MeasurableSingletonClass L] [MeasurableSingletonClass I]
    (m : Measure M) (r : M → G) (K : Subgroup (↥P)) (w z : G)
    (vol : Measure N) [vol.IsHaarMeasure] (ν : Measure H) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    (ξ : Measure Y) [SigmaFinite ξ] (μ : Measure U) [IsProbabilityMeasure μ]
    (ρ : Measure B) [IsProbabilityMeasure ρ]
    (a : Γ →* N) (b : L →* H) (ι : H →* N) (p : L →* Γ)
    (u : U → N) (v : B → H) (s : Y → N) (t : I → Γ)
    (E : Γ × U ≃ᵐ N) (F : L × B ≃ᵐ H) (C : H × Y ≃ᵐ N)
    (incl : N →* G) (α : H ≃ₜ* H) (A : N ≃ₜ* N)
    (j : I × U → M) (l : M → I × U)
    (square : ∀ x, a (p x) = ι (b x))
    (bij : Function.Bijective (fun x : L × I => p x.1 * t x.2))
    (he : ∀ g x, E (g,x) = a g * u x)
    (hf : ∀ h x, F (h,x) = b h * v x)
    (eq : ∀ h y, C (h,y) = ι h * s y)
    (me : MeasurePreserving E (Measure.count.prod μ) vol)
    (mf : MeasurePreserving F (Measure.count.prod ρ) ν)
    (hc : MeasurePreserving C (ν.prod ξ) vol)
    (compat : ∀ h, A (ι h) = ι (α h))
    (conj : ∀ x, incl x * z = z * incl (A x))
    (mj : MeasurePreserving j (Measure.count.prod μ) m) (ml : Measurable l)
    (inv : ∀ x, l (j x) = x) (mr : Measurable r)
    (ms : MeasurableSet {x | ∃ q ∈ K.map P.subtype, ∃ q' ∈ K.map P.subtype, x = q * (w*z*w⁻¹) * q'})
    (sub : ∀ h, w * incl (ι h) * w⁻¹ ∈ K.map P.subtype)
    (reps : ∀ x : I × U, ∃ q ∈ K.map P.subtype, r (j x) = q * w * incl (a (t x.1) * u x.2)) :
    CellTransport m r K w z := by
  obtain ⟨J,k,_,mp,law,_⟩ := BridgeV1UnipotentLatticeRetiling N H Γ L I U B Y
    vol ν μ ρ ξ a b ι p u v s t E F C square bij he hf eq me mf hc
  refine haarCell m r K w z vol ν ξ ρ C ι s incl α A (j ∘ J) (J.symm ∘ l) eq hc compat conj
    (mj.comp mp) (J.symm.measurable.comp ml) (by intro x; simp [inv]) mr ms sub ?_
  intro x
  obtain ⟨q,hq,hx⟩ := reps (J x)
  let y := (b (k x))⁻¹ * v x.1
  have hy : a (t (J x).1) * u (J x).2 = ι y * s x.2 := by
    unfold y
    rw [map_mul,map_inv,mul_assoc,law x,inv_mul_cancel_left]
  refine ⟨q * (w * incl (ι y) * w⁻¹), (K.map P.subtype).mul_mem hq (sub y),?_⟩
  rw [Function.comp_apply,hx,hy,map_mul]
  group
#print axioms latticeCell
end V1Assembly.TraceRoute
