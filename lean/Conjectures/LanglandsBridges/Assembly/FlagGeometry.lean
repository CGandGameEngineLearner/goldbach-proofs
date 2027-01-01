import Conjectures.LanglandsBridges.Assembly.ProjectedGeometry
import Conjectures.LanglandsBridges.Assembly.StabSurvive
import Conjectures.LanglandsBridges.Assembly.RadicalAction
namespace V1Assembly.TraceRoute
open MeasureTheory Conjectures.LanglandsBridges
variable {G V D : Type} [Group G] [AddCommGroup V] [Module ℂ V] {N : ℕ}

def FlagGeometry [TopologicalSpace G] (P Γ : Subgroup G) (τ : Representation ℂ (↥P) V)
    (ℓ : V →ₗ[ℂ] ℂ) (h : ↥P →* Multiplicative (Fin N → ℤ)) : Prop :=
  SecondCountableTopology G ∧
  ∃ (H : Type) (_ : Group H) (_ : TopologicalSpace H) (_ : IsTopologicalGroup H)
    (_ : T2Space H) (_ : LocallyCompactSpace H) (_ : SecondCountableTopology H)
    (Δ U : Subgroup H) (_ : DiscreteTopology (↥Δ)) (q : ↥P →* H) (W : V → H → ℂ) (η : Fin N → ℂˣ),
    (∀ v, ℓ v = W v 1) ∧
    (∀ p v a, W (τ p v) a = (degreeChar h η p : ℂ) * W v (a * q p)) ∧
    (∀ (a : ℂ) v t, W (a • v) t = a * W v t) ∧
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
      (∀ g ∈ Δ, ∀ v a, W v (g*a) = W v a) ∧ (∀ a, q (z a) ∈ Δ) ∧ AffineFlag P Γ incl ∧
      (∀ i, (w i).val ∉ P) ∧
      (∀ i j (n : ↥Λ), (w i).val * ((w j).val * incl n.val)⁻¹ ∈ P → i = j) ∧
      (∀ i, ∀ x, q (stabInto P incl (w i).val x) = 1) ∧
      (∀ i a, (l i a).val = (w i).val * (z a).val * (w i).val⁻¹ ∧ q (l i a) ∈ Δ) ∧
      (∀ i, ∃ a, (h (z a)).toAdd ≠ (h (l i a)).toAdd) ∧
      ∀ x : ↥Γ, x.val ∉ P → (∀ i (n : ↥Λ), x.val * ((w i).val * incl n.val)⁻¹ ∉ P) →
        PeriodOnImage (q.comp (stabInto P incl x.val)).range Δ W

set_option maxHeartbeats 5200000
set_option maxRecDepth 6500
theorem FlagGeometry.projected [TopologicalSpace G] [IsTopologicalGroup G] {P Γ : Subgroup G}
    {τ : Representation ℂ (↥P) V} {ℓ : V →ₗ[ℂ] ℂ} {h : ↥P →* Multiplicative (Fin N → ℤ)}
    (geo : FlagGeometry P Γ τ ℓ h) (hp : IsClosed (P : Set G))
    (hr : ∀ p : ↥P, p.val ∈ Γ → h p = 1 ∧ ∀ v, ℓ (τ p v) = ℓ v)
    (lc : ∀ j, IsLocallyConstant (fun p => (h p).toAdd j)) : ProjectedGeometry P Γ τ ℓ h := by
  obtain ⟨sc,H,hH,tH,iH,dH,lH,sH,Δ,U,dΔ,q,W,η,eval,act,lin,Z,R,r1,r2,r3,r4,r5,r6,cg,Λ,J,C,ι,b,z,w,l,
    cl,op,cp,dis,cc,cover,base,emb,ker,cont,ou,cu,du,rat,qr,inv,central,flag,nonid,diff,triv,charts,sep,bad⟩ := geo
  let incl := P.subtype.comp ι
  have inj : Function.Injective incl := fun _ _ hh => emb.injective (Subtype.ext hh)
  have ce : Continuous incl := continuous_subtype_val.comp emb.continuous
  have tor := flag.torsion inj
  let ms : MeasurableSpace R := borel R
  let bs : BorelSpace R := ⟨rfl⟩
  let mg : MeasurableSpace G := borel G
  let bg : BorelSpace G := ⟨rfl⟩
  let m : Measure R := Measure.haar
  have ri := torsionRight tor m
  let D := Δ.comap q
  have hd : IsClosed (D : Set (↥P)) :=
    (show IsClosed (Δ : Set H) from Subgroup.isClosed_of_discreteTopology).preimage cont
  have data := flag.slices Λ J Δ U q W inj ce hp base cl op cp dis C cc cover ou cu du cont rat qr inv
  refine ⟨H,hH,q,W,η,eval,act,lin,Z,R,r1,r2,r3,r4,r5,r6,ms,bs,cg,Λ,J,C,m,inferInstance,ri,ι,b,z,mg,
    inferInstance,inferInstance,D,fun _ => D ⊓ h.ker,w,l,cl,op,cp,dis,cc,cover,ce,ce.measurable,
    fun x=>rat x.val x.property, fun d hd=>⟨qr d hd,(hr d hd).1,inv _ (qr d hd)⟩,?_,central,?_,
    fun _=>⟨inf_le_left,inf_le_right,fun d hd=>⟨qr d hd,(hr d hd).1⟩⟩,nonid,diff,?_,sep,?_⟩
  · intro x
    have mem : ι x ∈ q.ker := by rw [← ker];exact ⟨x,rfl⟩
    refine ⟨?_, torsionDegree tor (h.comp ι) x⟩
    change q (ι x) ∈ Δ
    rw [show q (ι x) = 1 from mem]
    exact Δ.one_mem
  · intro p hh v
    simpa using inv (q p) hh v 1
  · intro i a
    obtain ⟨A,conj⟩ := radicalAction P q ι emb ker (z a)
    refine ⟨(charts i a).1,(charts i a).2,(data (w i)).1.survive tor hp D hd h lc (z a).val A conj
      (l i a) (charts i a).1 (charts i a).2 ?_⟩
    intro x
    change q (stabInto P incl (w i).val x) ∈ Δ
    rw [triv]
    exact Δ.one_mem
  · intro x hx hn
    exact (data x).1.discard tor ((data x).2.2 (bad x hx hn))
#print axioms FlagGeometry.projected
end V1Assembly.TraceRoute
