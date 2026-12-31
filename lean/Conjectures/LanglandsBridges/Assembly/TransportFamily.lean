import Conjectures.LanglandsBridges.Assembly.CellTransport
namespace V1Assembly.TraceRoute
open MeasureTheory
variable {G V D : Type} [Group G] [AddCommGroup V] [Module ℂ V] {N : ℕ}

def TransportGeometry [TopologicalSpace G] (P Γ : Subgroup G) (τ : Representation ℂ (↥P) V)
    (ℓ : V →ₗ[ℂ] ℂ) (h : ↥P →* Multiplicative (Fin N → ℤ)) (δ : D → ↥Γ) : Prop :=
  ∃ (H : Type) (_ : Group H) (q : ↥P →* H) (W : V → H → ℂ) (η : Fin N → ℂˣ),
    (∀ v, ℓ v = W v 1) ∧
    (∀ p v a, W (τ p v) a = (degreeChar h η p : ℂ) * W v (a * q p)) ∧
    (∀ (a : ℂ) v t, W (a • v) t = a * W v t) ∧
    ∃ (Z U : Type) (_ : MeasurableSpace U) (_ : TopologicalSpace U) (_ : OpensMeasurableSpace U)
      (_ : CompactSpace U) (_ : Countable D) (_ : MeasurableSpace D) (_ : MeasurableSingletonClass D)
      (μ : Measure U) (_ : IsProbabilityMeasure μ)
      (u : U → G) (o : D) (b : ℕ) (tag : D → Option (Fin b)) (z : Z → ↥P)
      (_ : MeasurableSpace G) (_ : MeasurableMul₂ G) (_ : MeasurableInv G)
      (Δ : Subgroup (↥P)) (K : Fin b → Subgroup (↥P))
      (w : Fin b → G) (l : Fin b → Z → ↥P),
      let m := (Measure.count : Measure D).prod μ
      let mass := fun i => m.restrict {p | tag p.1 = some i}
      let r := fun p : D × U => (δ p.1).val * u p.2
      let B := {p : D × U | tag p.1 = none ∧ p.1 ≠ o}
      tag o = none ∧ Continuous u ∧
      (∀ t, ∃ p : ↥P, (δ o).val * u t = p.val ∧ h p = 1 ∧ ∀ w, ℓ (τ p w) = ℓ w) ∧
      PeriodAtlas P q h W B m r ∧
      (∀ a w, W w (q (z a)) = W w 1) ∧
      (∀ p ∈ Δ, ∀ v, W v (q p) = W v 1) ∧
      (∀ i, K i ≤ Δ ∧ K i ≤ h.ker) ∧
      (∀ i a, (l i a).val = w i * (z a).val * (w i)⁻¹ ∧ l i a ∈ Δ ∧
        CellTransport (mass i) r (K i) (w i) (z a).val) ∧
      (∀ i, ∃ a, (h (z a)).toAdd ≠ (h (l i a)).toAdd)

set_option maxHeartbeats 1200000
theorem transportFamily {M I Z R : Type} [MeasurableSpace M] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableInv G] [Group R] {P : Subgroup G}
    (mass : I → Measure M) (r : M → G) (K : I → Subgroup (↥P))
    (w : I → G) (z : Z → ↥P) (l : I → Z → ↥P) (h : ↥P →* R) (Δ : Subgroup (↥P))
    (sub : ∀ i, K i ≤ Δ ∧ K i ≤ h.ker)
    (charts : ∀ i a, (l i a).val = w i * (z a).val * (w i)⁻¹ ∧ l i a ∈ Δ ∧
        CellTransport (mass i) r (K i) (w i) (z a).val) :
    ∃ (c : I → Z → ℝ) (θ : I → Z → M → M), (∀ i a, 0 < c i a) ∧
      (∀ i a, Measurable (θ i a) ∧ Measure.map (θ i a) (mass i) = ENNReal.ofReal (c i a) • mass i) ∧
      ∀ i a, ∀ᵐ t ∂(mass i), ∃ p : ↥P, r t * (z a).val = p.val * r (θ i a t) ∧
        h p = h (l i a) ∧ p ∈ Δ := by
  choose c θ props using fun i a =>
    (charts i a).2.2.move h Δ (sub i).1 (sub i).2 (l i a) (charts i a).1 (charts i a).2.1
  exact ⟨c,θ,fun i a => (props i a).1, fun i a => ⟨(props i a).2.1,(props i a).2.2.1⟩,
    fun i a => (props i a).2.2.2⟩

theorem TransportGeometry.cells [TopologicalSpace G] {P Γ : Subgroup G} {τ : Representation ℂ (↥P) V}
    {ℓ : V →ₗ[ℂ] ℂ} {h : ↥P →* Multiplicative (Fin N → ℤ)} {δ : D → ↥Γ}
    (geo : TransportGeometry P Γ τ ℓ h δ) : CellGeometry P Γ τ ℓ h δ := by
  classical
  obtain ⟨H,hH,q,W,η,eval,act,lin,Z,U,muU,topU,om,cp,cd,md,sd,μ,pr,u,o,b,tag,z,_,_,_,Δ,K,w,l,
    ht,cu,unit,atlas,fix,inv,sub,charts,sep⟩ := geo
  obtain ⟨c,θ,pos,scale,move⟩ := transportFamily _ _ K w z l h Δ sub charts
  refine ⟨H,hH,q,W,η,eval,act,lin,Z,U,muU,topU,om,cp,cd,md,sd,μ,pr,u,o,b,tag,z,
    fun i a => (h (l i a)).toAdd,c,θ,ht,cu,unit,atlas,fix,pos,scale,?_,sep⟩
  intro i a
  filter_upwards [move i a] with t ht'
  obtain ⟨p,eq,hp,mem⟩ := ht'
  exact ⟨p,eq,congrArg Multiplicative.toAdd hp,inv p mem⟩
#print axioms TransportGeometry.cells
end V1Assembly.TraceRoute
