import Conjectures.LanglandsBridges.Assembly.ProjectedPeriod
namespace V1Assembly.TraceRoute
open MeasureTheory Conjectures.LanglandsBridges
variable {N G M V : Type} [Group N] [TopologicalSpace N] [Group G] [Group M] {P Γ : Subgroup G}
set_option maxHeartbeats 2400000
def ProjectedDiscard (Λ : Subgroup N) (incl : N →* G) (q : ↥P →* M)
    {n : ℕ} (h : ↥P →* Multiplicative (Fin n → ℤ)) (W : V → M → ℂ) (w : ↥Γ) : Prop :=
  ∃ (H Y : Type) (_ : Group H) (_ : TopologicalSpace H) (_ : IsTopologicalGroup H)
    (_ : LocallyCompactSpace H) (_ : SecondCountableTopology H) (_ : T2Space H)
    (_ : MeasurableSpace H) (_ : BorelSpace H)
    (_ : TopologicalSpace Y) (_ : LocallyCompactSpace Y) (_ : SecondCountableTopology Y)
    (_ : T2Space Y) (_ : MeasurableSpace Y) (_ : BorelSpace Y)
    (L J : Subgroup H) (B : Set H) (ν : Measure H) (_ : ν.IsHaarMeasure) (_ : ν.IsMulRightInvariant)
    (ι : H →* N) (p : ↥L →* ↥Λ)
    (s : Y → N) (C : H × Y ≃ₜ N) (j : H →* ↥P),
    IsClosed (L : Set H) ∧ IsOpen (J : Set H) ∧ IsCompact (J : Set H) ∧
    L ⊓ J = ⊥ ∧ IsCompact B ∧ (∀ x : H, ∃ g ∈ L, ∃ b ∈ B, x = g*b) ∧
    (∀ x : ↥L, (p x).val = ι x.val) ∧
    Function.Injective p ∧
    (∀ n : ↥Λ, w.val * incl n.val * w.val⁻¹ ∈ P ↔ ∃ l, p l = n) ∧
    (∀ h y, C (h,y) = ι h * s y) ∧
    (∀ x, (j x).val = w.val * incl (ι x) * w.val⁻¹ ∧ h (j x) = 1) ∧
    ProjectedPeriod L (q.comp j) W

theorem ProjectedDiscard.discard {Λ : Subgroup N} {e : N →* G} {q : ↥P →* M}
    {n : ℕ} {h : ↥P →* Multiplicative (Fin n → ℤ)} {W : V → M → ℂ} {w : ↥Γ}
    (s : ProjectedDiscard Λ e q h W w) : Discarded Λ e q h W w := by
  obtain ⟨H,Y,g,th,ih,lh,sh,hh,mh,bh,ty,ly,sy,hy,my,by',L,J,B,ν,ha,ri,ι,p,f,C,j,
    cl,op,cp,dis,cb,cover,square,inj,stab,eq,conj,per⟩ := s
  refine ⟨H,Y,g,th,ih,lh,sh,hh,mh,bh,ty,ly,sy,hy,my,by',L,J,B,ν,ha,ri,ι,p,f,C,j,
    cl,op,cp,dis,cb,cover,square,inj,stab,eq,conj,?_⟩
  intro R ρ F _ _ prob hf mp
  have cnt := (BridgeV1LatticeHaarCoordinates H L J B ν cl op cp dis cb cover).1
  exact per.pull R ρ F _ hf mp
#print axioms ProjectedDiscard.discard
end V1Assembly.TraceRoute
