import Conjectures.LanglandsBridges.Assembly.BruhatGeometry
import Conjectures.LanglandsBridges.Assembly.ProjectedDiscard
import Conjectures.LanglandsBridges.Assembly.OrbitAnalytic
import Conjectures.LanglandsBridges.BridgeV1RationalBruhatOrbitPartition
namespace V1Assembly.TraceRoute
open MeasureTheory Conjectures.LanglandsBridges
variable {G V D : Type} [Group G] [AddCommGroup V] [Module ℂ V] {N : ℕ}

def ProjectedGeometry [TopologicalSpace G] (P Γ : Subgroup G) (τ : Representation ℂ (↥P) V)
    (ℓ : V →ₗ[ℂ] ℂ) (h : ↥P →* Multiplicative (Fin N → ℤ)) : Prop :=
  ∃ (H : Type) (_ : Group H) (q : ↥P →* H) (W : V → H → ℂ) (η : Fin N → ℂˣ),
    (∀ v, ℓ v = W v 1) ∧
    (∀ p v a, W (τ p v) a = (degreeChar h η p : ℂ) * W v (a * q p)) ∧
    (∀ (a : ℂ) v t, W (a • v) t = a * W v t) ∧
    ∃ (Z R : Type) (_ : Group R) (_ : TopologicalSpace R) (_ : IsTopologicalGroup R)
      (_ : T2Space R) (_ : LocallyCompactSpace R) (_ : SecondCountableTopology R)
      (_ : MeasurableSpace R) (_ : BorelSpace R) (_ : Countable (↥Γ)) (Λ J : Subgroup R) (C : Set R)
      (m : Measure R) (_ : m.IsHaarMeasure) (_ : m.IsMulRightInvariant)
      (ι : R →* ↥P) (b : ℕ) (z : Z → ↥P)
      (_ : MeasurableSpace G) (_ : MeasurableMul₂ G) (_ : MeasurableInv G)
      (Δ : Subgroup (↥P)) (K : Fin b → Subgroup (↥P))
      (w : Fin b → ↥Γ) (l : Fin b → Z → ↥P),
      let incl := P.subtype.comp ι
      IsClosed (Λ : Set R) ∧ IsOpen (J : Set R) ∧ IsCompact (J : Set R) ∧ Λ ⊓ J = ⊥ ∧
      IsCompact C ∧ (∀ x : R, ∃ g ∈ Λ, ∃ c ∈ C, x = g*c) ∧
      Continuous incl ∧ Measurable incl ∧
      (∀ x : ↥Λ, incl x.val ∈ Γ) ∧
      (∀ d : ↥P, d.val ∈ Γ → d ∈ Δ ∧ h d = 1 ∧ ∀ v a, W v (q d * a) = W v a) ∧
      (∀ x, ι x ∈ Δ ∧ h (ι x) = 1) ∧ (∀ a, z a ∈ Δ) ∧
      (∀ p ∈ Δ, ∀ v, W v (q p) = W v 1) ∧
      (∀ i, K i ≤ Δ ∧ K i ≤ h.ker ∧ ∀ d : ↥P, d.val ∈ Γ → d ∈ K i) ∧
      (∀ i, (w i).val ∉ P) ∧
      (∀ i j (n : ↥Λ), (w i).val * ((w j).val * incl n.val)⁻¹ ∈ P → i = j) ∧
      (∀ i a, (l i a).val = (w i).val * (z a).val * (w i).val⁻¹ ∧ l i a ∈ Δ ∧
        Surviving Λ incl (K i) (w i) (z a).val) ∧
      (∀ i, ∃ a, (h (z a)).toAdd ≠ (h (l i a)).toAdd) ∧
      ∀ x : ↥Γ, x.val ∉ P → (∀ i (n : ↥Λ), x.val * ((w i).val * incl n.val)⁻¹ ∉ P) →
        ProjectedDiscard Λ incl q h W x

set_option maxHeartbeats 5200000
set_option maxRecDepth 6500
theorem ProjectedGeometry.bruhat [TopologicalSpace G] {P Γ : Subgroup G} {τ : Representation ℂ (↥P) V}
    {ℓ : V →ₗ[ℂ] ℂ} {h : ↥P →* Multiplicative (Fin N → ℤ)}
    (geo : ProjectedGeometry P Γ τ ℓ h) : BruhatGeometry P Γ τ ℓ h := by
  obtain ⟨H,hH,q,W,η,eval,act,lin,Z,R,r1,r2,r3,r4,r5,r6,r7,r8,cg,Λ,J,C,m,r9,r10,ι,b,z,mg,mul,inv,
    Δ,K,w,l,cl,op,cp,dis,cc,cover,cont,meas,rat,hr,rad,central,fix,sub,nonid,diff,charts,sep,bad⟩ := geo
  exact ⟨H,hH,q,W,η,eval,act,lin,Z,R,r1,r2,r3,r4,r5,r6,r7,r8,cg,Λ,J,C,m,r9,r10,ι,b,z,mg,mul,inv,
    Δ,K,w,l,cl,op,cp,dis,cc,cover,cont,meas,rat,hr,rad,central,fix,sub,nonid,diff,charts,sep,
    fun x hx h => (bad x hx h).discard⟩
#print axioms ProjectedGeometry.bruhat
end V1Assembly.TraceRoute
