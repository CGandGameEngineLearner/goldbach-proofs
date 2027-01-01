import Conjectures.LanglandsBridges.Assembly.TransportFamily
import Conjectures.LanglandsBridges.Assembly.OrbitAnalytic
import Conjectures.LanglandsBridges.BridgeV1RationalBruhatOrbitPartition
namespace V1Assembly.TraceRoute
open MeasureTheory Conjectures.LanglandsBridges
variable {G V D : Type} [Group G] [AddCommGroup V] [Module ℂ V] {N : ℕ}

def BruhatGeometry [TopologicalSpace G] (P Γ : Subgroup G) (τ : Representation ℂ (↥P) V)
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
        Discarded Λ incl q h W x

set_option maxHeartbeats 5200000
set_option maxRecDepth 6500
theorem BruhatGeometry.analytic [TopologicalSpace G] {P Γ : Subgroup G} {τ : Representation ℂ (↥P) V}
    {ℓ : V →ₗ[ℂ] ℂ} {h : ↥P →* Multiplicative (Fin N → ℤ)} {δ : D → ↥Γ}
    (geo : BruhatGeometry P Γ τ ℓ h)
    (reps : ∀ g : ↥Γ, ∃! i, g.val * (δ i).val⁻¹ ∈ P) : OrbitAnalytic P Γ τ ℓ h δ := by
  classical
  obtain ⟨H,hH,q,W,η,eval,act,lin,Z,R,_,_,_,_,_,_,_,_,cg,Λ,J,C,m,_,_,ι,b,z,mg,mul,inv,
    Δ,K,w,l,cl,op,cp,dis,cc,cover,cont,meas,rat,hr,rad,central,fix,sub,nonid,diff,charts,sep,bad⟩ := geo
  have unique (i j : D) (hj : (δ i).val * (δ j).val⁻¹ ∈ P) : i = j :=
    (reps (δ i)).unique (by simp) hj
  let cd : Countable D := Function.Injective.countable (f := δ) (fun i j eq => unique i j (by simp [eq]))
  let md : MeasurableSpace D := ⊤
  let sd : MeasurableSingletonClass D := ⟨fun _ => trivial⟩
  let incl := P.subtype.comp ι
  obtain ⟨⟨o,tag,I,ho,to',good,part,pair⟩,en⟩ := BridgeV1RationalBruhatOrbitPartition G (↥Λ) D
    P Γ δ (incl.comp Λ.subtype) b w reps (fun n => ⟨rat n,(ι n.val).property⟩) nonid diff
  have enum : Enumerated P Λ incl δ := en
  obtain ⟨cnt,disc,U,μ,vol,E,uo,uc,pr,haar,ri,_,norm,he,_,_,mp,_⟩ :=
    BridgeV1LatticeHaarCoordinates R Λ J C m cl op cp dis cc cover
  let u : U → G := fun x => incl x.val
  let compact : CompactSpace U := isCompact_iff_compactSpace.mp uc
  let mass := fun i => (Measure.count.prod μ).restrict {p : D × U | tag p.1 = some i}
  let r := fun p : D × U => (δ p.1).val * u p.2
  have cells (i : Fin b) (a : Z) : CellTransport (mass i) r (K i) (w i).val (z a).val := by
    have orbit := (charts i a).2.2.chart enum (sub i).2.2
    have heq : rationalCell P Λ incl δ (w i) = {d | tag d = some i} := (good i).symm
    rw [heq] at orbit
    exact orbit.transport BridgeV1LatticeHaarCoordinates meas U μ vol E he mp
  obtain ⟨c,θ,pos,scale,move⟩ := transportFamily mass r K (fun i => (w i).val) z l h Δ
    (fun i => ⟨(sub i).1,(sub i).2.1⟩) (fun i a => ⟨(charts i a).1,(charts i a).2.1,cells i a⟩)
  refine ⟨H,hH,q,W,η,eval,act,lin,Z,U,inferInstance,inferInstance,inferInstance,compact,
    cd,md,sd,μ,pr,u,o,b,tag,z,fun i a => (h (l i a)).toAdd,c,θ,to',cont.comp continuous_subtype_val,
    ?_,?_,fun a => fix _ (central a),pos,scale,?_,sep⟩
  · intro t
    let d : ↥P := ⟨(δ o).val,ho⟩
    have md' := hr d (δ o).property
    have hp := Δ.mul_mem md'.1 (rad t.val).1
    have hh : h (d * ι t.val) = 1 := by rw [map_mul,md'.2.1,(rad t.val).2,mul_one]
    refine ⟨d * ι t.val,rfl,hh,?_⟩
    intro v
    rw [eval,act,one_mul,fix _ hp,eval]
    simp [degreeChar,hh]
  · refine sumDiscarded (P := P) (Λ := Λ) (e := incl) (δ := δ) (W := W) (q := q) (h := h) {d | tag d = none ∧ d ≠ o} I part pair ?_ enum rat
      (fun d hd => (hr d hd).2.2) (fun d hd => (hr d hd).2.1) U μ vol E he mp
    intro i
    have mem := (part i.val).mpr ⟨i,1,by simp⟩
    apply bad
    · intro hi
      exact mem.2 (unique _ _ (P.mul_mem hi (P.inv_mem ho)))
    intro j n hj
    have heq : i.val ∈ {d | tag d = some j} := by rw [good]; exact ⟨n,hj⟩
    exact (Option.some_ne_none j) (Eq.trans (show tag i.val = some j from heq).symm mem.1)
  intro i a
  filter_upwards [move i a] with t ht'
  obtain ⟨p,eq,hp,mem⟩ := ht'
  exact ⟨p,eq,congrArg Multiplicative.toAdd hp,fix p mem⟩
#print axioms BruhatGeometry.analytic
end V1Assembly.TraceRoute
