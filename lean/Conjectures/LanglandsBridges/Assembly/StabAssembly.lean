import Conjectures.LanglandsBridges.Assembly.StabSlices
import Conjectures.LanglandsBridges.Assembly.ProjectedDiscard
import Conjectures.LanglandsBridges.BridgeV1UnipotentAffineFlagSeparation
namespace V1Assembly.TraceRoute
open MeasureTheory Conjectures.LanglandsBridges
set_option maxHeartbeats 3200000
variable {N G M V : Type} [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
    [LocallyCompactSpace N] [SecondCountableTopology N] [T2Space N]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {P Γ : Subgroup G}
    [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
    [LocallyCompactSpace M] [SecondCountableTopology M]

def AffineFlag (P Γ : Subgroup G) (e : N →* G) : Prop :=
  ∃ (A X : Type) (_ : CommRing A) (_ : IsReduced A) (_ : AddCommGroup X) (_ : Module A X)
    (_ : TopologicalSpace X) (_ : T2Space X) (p : ℕ) (_ : Fact p.Prime) (_ : CharP A p)
    (ρ : Representation A G X) (v : X) (S : Set X),
    Function.Injective (fun c : A => c • v) ∧
    (∀ g : G, g ∈ P ↔ ∃ c : A, ρ g v = c • v) ∧
    Continuous (fun g => ρ g v) ∧ (∀ n : N, ∃ k : ℕ, e n ^ (p^k) = 1) ∧
    IsClosed S ∧ IsDiscrete S ∧ (∀ g ∈ Γ, ρ g v ∈ S)

omit [TopologicalSpace N] [IsTopologicalGroup G] in
theorem AffineFlag.torsion {e : N →* G} (flag : AffineFlag P Γ e) (inj : Function.Injective e) :
    ∀ x : N, IsOfFinOrder x := by
  obtain ⟨A,X,_,_,_,_,_,_,p,hp,_,ρ,v,S,_,_,_,pow,_⟩ := flag
  exact orderLift e inj p hp.out.pos pow

theorem AffineFlag.slices {e : N →* G} (flag : AffineFlag P Γ e)
    (Λ J : Subgroup N) (Δ U : Subgroup M) [DiscreteTopology (↥Δ)]
    (q : ↥P →* M) (W : V → M → ℂ)
    (inj : Function.Injective e) (ce : Continuous e) (hp : IsClosed (P : Set G))
    (base : SmallBasis N) (cl : IsClosed (Λ : Set N)) (op : IsOpen (J : Set N))
    (cp : IsCompact (J : Set N)) (dis : Λ ⊓ J = ⊥) (C : Set N) (cc : IsCompact C)
    (cover : ∀ x : N, ∃ l ∈ Λ, ∃ c ∈ C, x = l*c)
    (ou : IsOpen (U : Set M)) (cu : IsCompact (U : Set M)) (du : Δ ⊓ U = ⊥)
    (cont : Continuous q) (rat : ∀ n ∈ Λ, e n ∈ Γ) (qr : ∀ l : ↥P, l.val ∈ Γ → q l ∈ Δ)
    (inv : ∀ g ∈ Δ, ∀ v a, W v (g*a) = W v a) (w : ↥Γ) :
    let H := orbitStab P e w.val
    let φ := q.comp (stabInto P e w.val)
    Slices Λ H ∧ IsClosed (φ.range : Set M) ∧
      (PeriodOnImage φ.range Δ W → ProjectedPeriod (stabLattice Λ H) φ W) := by
  intro H φ
  have tor := flag.torsion inj
  obtain ⟨A,X,_,_,_,_,_,_,p,prime,_,ρ,v,S,faith,st,cv,pow,ac,ad,ar⟩ := flag
  obtain ⟨cf,fib,af,_⟩ := (BridgeV1UnipotentAffineFlagSeparation G N A X p P Γ Λ e ρ v S
    faith st cv ce pow rat ac ad ar).2 w
  refine slicesOfOrbit H Λ J Δ U φ W tor base (isClosed_orbitStab P e w.val ce hp)
    cl op cp dis C cc cover ou cu du (cont.comp (continuous_stabInto P e w.val ce)) ?_
    inv X (fun x => ρ (e x * w.val⁻¹) v) S cf fib ac ad af
  intro l hl
  exact qr _ (Γ.mul_mem (Γ.mul_mem w.property (rat l.val hl)) (Γ.inv_mem w.property))

theorem Slices.discard {Λ : Subgroup N} {e : N →* G} {q : ↥P →* M} {w : ↥Γ}
    {n : ℕ} {h : ↥P →* Multiplicative (Fin n → ℤ)} {W : V → M → ℂ}
    (sl : Slices Λ (orbitStab P e w.val)) (tor : ∀ x : N, IsOfFinOrder x)
    (per : ProjectedPeriod (stabLattice Λ (orbitStab P e w.val)) (q.comp (stabInto P e w.val)) W) :
    ProjectedDiscard Λ e q h W w := by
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
  refine ⟨↥H,Y,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,ty,ly,sy,hy,inferInstance,inferInstance,stabLattice Λ H,J,B,ν,inferInstance,right,
    H.subtype,stabEmbed Λ H,s,C,stabInto P e w.val,cl,op,cp,dis,cb,cover,
    fun _ => rfl,stabEmbed_injective Λ H,mem_iff_stabEmbed P e w.val Λ,eq,?_,per⟩
  intro x
  exact ⟨rfl,torsionDegree (subgroupOrder tor H) (h.comp (stabInto P e w.val)) x⟩
#print axioms AffineFlag.slices
#print axioms Slices.discard
end V1Assembly.TraceRoute
