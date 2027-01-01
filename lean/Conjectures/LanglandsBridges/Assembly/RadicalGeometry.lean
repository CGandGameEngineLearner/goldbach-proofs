import Conjectures.LanglandsBridges.Assembly.TransportFamily
import Conjectures.LanglandsBridges.Assembly.RationalOrbit
namespace V1Assembly.TraceRoute
open MeasureTheory
variable {G V D : Type} [Group G] [AddCommGroup V] [Module ℂ V] {N : ℕ}

def RadicalGeometry [TopologicalSpace G] (P Γ : Subgroup G) (τ : Representation ℂ (↥P) V)
    (ℓ : V →ₗ[ℂ] ℂ) (h : ↥P →* Multiplicative (Fin N → ℤ)) (δ : D → ↥Γ) : Prop :=
  ∃ (H : Type) (_ : Group H) (q : ↥P →* H) (W : V → H → ℂ) (η : Fin N → ℂˣ),
    (∀ v, ℓ v = W v 1) ∧
    (∀ p v a, W (τ p v) a = (degreeChar h η p : ℂ) * W v (a * q p)) ∧
    (∀ (a : ℂ) v t, W (a • v) t = a * W v t) ∧
    ∃ (Z R : Type) (_ : Group R) (_ : TopologicalSpace R) (_ : IsTopologicalGroup R)
      (_ : T2Space R) (_ : LocallyCompactSpace R) (_ : SecondCountableTopology R)
      (_ : MeasurableSpace R) (_ : BorelSpace R) (_ : Countable D) (_ : MeasurableSpace D)
      (_ : MeasurableSingletonClass D) (Λ J : Subgroup R) (C : Set R)
      (m : Measure R) (_ : m.IsHaarMeasure) (_ : m.IsMulRightInvariant)
      (ι : R →* ↥P) (o : D) (b : ℕ) (tag : D → Option (Fin b)) (z : Z → ↥P)
      (_ : MeasurableSpace G) (_ : MeasurableMul₂ G) (_ : MeasurableInv G)
      (Δ : Subgroup (↥P)) (K : Fin b → Subgroup (↥P))
      (w : Fin b → G) (l : Fin b → Z → ↥P),
      let incl := P.subtype.comp ι
      IsClosed (Λ : Set R) ∧ IsOpen (J : Set R) ∧ IsCompact (J : Set R) ∧ Λ ⊓ J = ⊥ ∧
      IsCompact C ∧ (∀ x : R, ∃ g ∈ Λ, ∃ c ∈ C, x = g*c) ∧
      Continuous incl ∧ Measurable incl ∧ tag o = none ∧
      (∃ d : ↥P, d.val = (δ o).val ∧ d ∈ Δ ∧ h d = 1) ∧
      (∀ x, ι x ∈ Δ ∧ h (ι x) = 1) ∧ (∀ a, z a ∈ Δ) ∧
      (∀ p ∈ Δ, ∀ v, W v (q p) = W v 1) ∧
      (∀ i, K i ≤ Δ ∧ K i ≤ h.ker) ∧
      (∀ i a, (l i a).val = w i * (z a).val * (w i)⁻¹ ∧ l i a ∈ Δ ∧
        RationalOrbit Λ incl (fun d => (δ d).val) {d | tag d = some i} (K i) (w i) (z a).val) ∧
      (∀ i, ∃ a, (h (z a)).toAdd ≠ (h (l i a)).toAdd) ∧
      (∀ (U : Set R) (μ : Measure U) (E : (↥Λ) × U ≃ᵐ R), IsOpen U → IsCompact U →
        IsProbabilityMeasure μ → (∀ g x, E (g,x) = g.val * x.val) →
        MeasurePreserving E (Measure.count.prod μ) ((m U)⁻¹ • m) →
        PeriodAtlas P q h W {p : D × U | tag p.1 = none ∧ p.1 ≠ o}
          (Measure.count.prod μ) (fun p => (δ p.1).val * incl p.2.val))

set_option maxHeartbeats 4500000
set_option maxRecDepth 6000
theorem RadicalGeometry.transport [TopologicalSpace G] {P Γ : Subgroup G} {τ : Representation ℂ (↥P) V}
    {ℓ : V →ₗ[ℂ] ℂ} {h : ↥P →* Multiplicative (Fin N → ℤ)} {δ : D → ↥Γ}
    (coord : CoordinateLaw) (geo : RadicalGeometry P Γ τ ℓ h δ) : TransportGeometry P Γ τ ℓ h δ := by
  classical
  obtain ⟨H,hH,q,W,η,eval,act,lin,Z,R,_,_,_,_,_,_,_,_,cd,md,sd,Λ,J,C,m,_,_,ι,o,b,tag,z,mg,mul,inv,
    Δ,K,w,l,cl,op,cp,dis,cc,cover,cont,meas,ht,⟨d,ed,md',hd⟩,rad,central,fix,sub,charts,sep,atlas⟩ := geo
  obtain ⟨cnt,disc,U,μ,vol,E,uo,uc,pr,haar,ri,_,norm,he,_,_,mp,_⟩ := coord R Λ J C m cl op cp dis cc cover
  let incl := P.subtype.comp ι
  let u : U → G := fun x => incl x.val
  letI : CompactSpace U := isCompact_iff_compactSpace.mp uc
  refine ⟨H,hH,q,W,η,eval,act,lin,Z,U,inferInstance,inferInstance,inferInstance,inferInstance,
    cd,md,sd,μ,pr,u,o,b,tag,z,mg,mul,inv,Δ,K,w,l,ht,cont.comp continuous_subtype_val,
    ?_,atlas U μ E uo uc pr he (norm ▸ mp),fun a => fix _ (central a),fix,sub,?_,sep⟩
  · intro t
    have hp := Δ.mul_mem md' (rad t.val).1
    have hh : h (d * ι t.val) = 1 := by rw [map_mul,hd,(rad t.val).2,mul_one]
    refine ⟨d * ι t.val,?_,hh,?_⟩
    · rw [Subgroup.coe_mul,ed]
      rfl
    intro v
    rw [eval,act,one_mul,fix _ hp,eval]
    simp [degreeChar,hh]
  intro i a
  exact ⟨(charts i a).1,(charts i a).2.1,(charts i a).2.2.transport coord meas U μ vol E he mp⟩
#print axioms RadicalGeometry.transport
end V1Assembly.TraceRoute
