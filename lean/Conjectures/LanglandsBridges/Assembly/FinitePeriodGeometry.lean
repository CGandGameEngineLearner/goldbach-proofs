import Conjectures.LanglandsBridges.Assembly.OnePeriodTransport
namespace V1Assembly.TraceRoute
open MeasureTheory Conjectures.LanglandsBridges
variable {G V D : Type} [Group G] [AddCommGroup V] [Module ℂ V] {N : ℕ}

def FinitePeriodGeometry [TopologicalSpace G] (P Γ : Subgroup G) (τ : Representation ℂ (↥P) V)
    (v₀ : V) (ℓ : V →ₗ[ℂ] ℂ) (h : ↥P →* Multiplicative (Fin N → ℤ)) : Prop :=
  SecondCountableTopology G ∧
  ∃ (H : Type) (_ : Group H) (_ : TopologicalSpace H) (_ : IsTopologicalGroup H)
    (_ : T2Space H) (_ : LocallyCompactSpace H) (_ : SecondCountableTopology H)
    (Δ U : Subgroup H) (_ : DiscreteTopology (↥Δ)) (q : ↥P →* H) (W : V → H → ℂ) (η : Fin N → ℂˣ),
    (∀ v, ℓ v = W v 1) ∧
    (∀ p v a, W (τ p v) a = (degreeChar h η p : ℂ) * W v (a * q p)) ∧
    Function.Surjective q ∧
    ∃ (Z R : Type) (_ : Group R) (_ : TopologicalSpace R) (_ : IsTopologicalGroup R)
      (_ : T2Space R) (_ : LocallyCompactSpace R) (_ : SecondCountableTopology R)
      (_ : Countable (↥Γ)) (Λ J : Subgroup R) (C : Set R)
      (ι : R →* ↥P) (b : ℕ) (z : Z → ↥P)
      (w : Fin b → ↥Γ) (l : Fin b → Z → ↥P),
      let incl := P.subtype.comp ι
      IsClosed (Λ : Set R) ∧ IsOpen (J : Set R) ∧ IsCompact (J : Set R) ∧ Λ ⊓ J = ⊥ ∧
      IsCompact C ∧ (∀ x : R, ∃ g ∈ Λ, ∃ c ∈ C, x = g*c) ∧
      SmallBasis R ∧ Topology.IsEmbedding ι ∧ ι.range = q.ker ∧ Continuous q ∧
      IsOpen (U : Set H) ∧ IsCompact (U : Set H) ∧ Δ ⊓ U = ⊥ ∧
      (∀ x ∈ Λ, incl x ∈ Γ) ∧ (∀ d : ↥P, d.val ∈ Γ → q d ∈ Δ) ∧
      (∀ g ∈ Δ, ∀ a, W v₀ (g*a) = W v₀ a) ∧ (∀ a, q (z a) ∈ Δ) ∧ AffineFlag P Γ incl ∧
      (∀ i, (w i).val ∉ P) ∧
      (∀ i j (n : ↥Λ), (w i).val * ((w j).val * incl n.val)⁻¹ ∈ P → i = j) ∧
      (∀ i, ∀ x, q (stabInto P incl (w i).val x) = 1) ∧
      (∀ i a, (l i a).val = (w i).val * (z a).val * (w i).val⁻¹ ∧ q (l i a) ∈ Δ) ∧
      (∀ i, ∃ a, (h (z a)).toAdd ≠ (h (l i a)).toAdd) ∧
      ∃ (r : ℕ) (y : Fin r → ↥Γ),
        (∀ j, OnePeriod (q.comp (stabInto P incl (y j).val)).range Δ (fun _ : Unit => W v₀)) ∧
        ∀ x : ↥Γ, x.val ∉ P → (∀ i (n : ↥Λ), x.val * ((w i).val * incl n.val)⁻¹ ∉ P) →
          ∃ (j : Fin r) (a b : ↥P), a.val ∈ Γ ∧ x.val = a.val * (y j).val * b.val

set_option maxHeartbeats 5200000
set_option maxRecDepth 6500
theorem FinitePeriodGeometry.flag [TopologicalSpace G] {P Γ : Subgroup G}
    {τ : Representation ℂ (↥P) V} {ℓ : V →ₗ[ℂ] ℂ} {h : ↥P →* Multiplicative (Fin N → ℤ)} {v₀ : V}
    (geo : FinitePeriodGeometry P Γ τ v₀ ℓ h)
    (span : Submodule.span ℂ (Set.range (fun p => τ p v₀)) = ⊤) : FlagGeometry P Γ τ ℓ h := by
  obtain ⟨sc,H,hH,tH,iH,dH,lH,sH,Δ,U,dΔ,q,W,η,eval,act,sur,Z,R,r1,r2,r3,r4,r5,r6,cg,Λ,J,C,ι,b,z,w,l,
    cl,op,cp,dis,cc,cover,base,emb,ker,cont,ou,cu,du,rat,qr,inv,central,flag,nonid,diff,triv,charts,sep,r,y,per,bad⟩ := geo
  have lin (c : ℂ) (v : V) (t : H) : W (c • v) t = c * W v t := by
    obtain ⟨p,rfl⟩ := sur t
    have formula (u : V) : ℓ (τ p u) = (degreeChar h η p : ℂ) * W u (q p) := by
      rw [eval,act,one_mul]
    apply mul_left_cancel₀ (degreeChar h η p).ne_zero
    rw [← formula,mul_left_comm,← formula,map_smul,map_smul,smul_eq_mul]
  have cyc := cyclicValues τ ℓ q (degreeChar h η) W v₀ span sur eval act lin
  refine ⟨sc,H,hH,tH,iH,dH,lH,sH,Δ,U,dΔ,q,W,η,eval,act,lin,Z,R,r1,r2,r3,r4,r5,r6,cg,Λ,J,C,ι,b,z,w,l,
    cl,op,cp,dis,cc,cover,base,emb,ker,cont,ou,cu,du,rat,qr,
    fun g hg v => cyclicLeft (cyc v) (inv g hg),central,flag,nonid,diff,triv,charts,sep,?_⟩
  intro x hx hn
  obtain ⟨j,a,b',ha,eq⟩ := bad x hx hn
  exact (per j).transport inv cyc _ (q a) (qr a ha) (weylRange P q ι ker x.val (y j).val a b' eq)
#print axioms FinitePeriodGeometry.flag
end V1Assembly.TraceRoute
