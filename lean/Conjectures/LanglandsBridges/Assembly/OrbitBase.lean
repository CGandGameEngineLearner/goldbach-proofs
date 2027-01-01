import Conjectures.LanglandsBridges.Assembly.RationalOrbit
import Conjectures.LanglandsBridges.Assembly.CuspDomain
namespace V1Assembly.TraceRoute
open MeasureTheory
set_option maxHeartbeats 2600000
variable {N G D M V : Type} [Group N] [Group G] [Group M] {P Γ : Subgroup G}
    {Λ : Subgroup N} {e : N →* G}

def rationalCell (P : Subgroup G) (Λ : Subgroup N) (e : N →* G) (δ : D → ↥Γ) (x : ↥Γ) :=
  {d : D | ∃ n : ↥Λ, (δ d).val * (x.val * e n.val)⁻¹ ∈ P}

def Enumerated (P : Subgroup G) (Λ : Subgroup N) (e : N →* G) (δ : D → ↥Γ) : Prop :=
  ∀ (x : ↥Γ) (L : Type) [Group L] (p : L →* ↥Λ),
    Function.Injective p →
    (∀ n : ↥Λ, x.val * e n.val * x.val⁻¹ ∈ P ↔ ∃ l, p l = n) →
    ∃ t : ↥(rationalCell P Λ e δ x) → ↥Λ,
      Function.Bijective (fun y : L × ↥(rationalCell P Λ e δ x) => p y.1 * t y.2) ∧
      ∀ i, ∃ a : ↥P, a.val ∈ Γ ∧ (δ i.val).val = a.val * x.val * e (t i).val

variable [TopologicalSpace N]
def Surviving [MeasurableSpace G] (Λ : Subgroup N) (incl : N →* G)
    (K : Subgroup (↥P)) (w : ↥Γ) (z : G) : Prop :=
  let Q := K.map P.subtype
  ∃ (H Y : Type) (_ : Group H) (_ : TopologicalSpace H) (_ : IsTopologicalGroup H)
    (_ : LocallyCompactSpace H) (_ : SecondCountableTopology H) (_ : T2Space H)
    (_ : MeasurableSpace H) (_ : BorelSpace H)
    (_ : TopologicalSpace Y) (_ : LocallyCompactSpace Y) (_ : SecondCountableTopology Y)
    (_ : T2Space Y) (_ : MeasurableSpace Y) (_ : BorelSpace Y)
    (L J : Subgroup H) (B : Set H) (ν : Measure H) (_ : ν.IsHaarMeasure) (_ : ν.IsMulRightInvariant)
    (ι : H →* N) (p : ↥L →* ↥Λ)
    (s : Y → N) (C : H × Y ≃ₜ N) (α : H ≃ₜ* H) (A : N ≃ₜ* N),
    IsClosed (L : Set H) ∧ IsOpen (J : Set H) ∧ IsCompact (J : Set H) ∧
    L ⊓ J = ⊥ ∧ IsCompact B ∧ (∀ x : H, ∃ g ∈ L, ∃ b ∈ B, x = g*b) ∧
    (∀ x : ↥L, (p x).val = ι x.val) ∧
    Function.Injective p ∧
    (∀ n : ↥Λ, w.val * incl n.val * w.val⁻¹ ∈ P ↔ ∃ l, p l = n) ∧
    (∀ h y, C (h,y) = ι h * s y) ∧
    (∀ h, A (ι h) = ι (α h)) ∧ (∀ x, incl x * z = z * incl (A x)) ∧
    MeasurableSet {x | ∃ q ∈ Q, ∃ q' ∈ Q, x = q * (w*z*w.val⁻¹) * q'} ∧
    (∀ h, w.val * incl (ι h) * w.val⁻¹ ∈ Q)
theorem Surviving.chart [MeasurableSpace G] {K : Subgroup (↥P)} {w : ↥Γ} {z : G}
    {δ : D → ↥Γ} (s : Surviving Λ e K w z) (en : Enumerated P Λ e δ)
    (rat : ∀ p : ↥P, p.val ∈ Γ → p ∈ K) :
    RationalOrbit Λ e (fun d => (δ d).val) (rationalCell P Λ e δ w) K w.val z := by
  obtain ⟨H,Y,g,th,ih,lh,sh,hh,mh,bh,ty,ly,sy,hy,my,by',L,J,B,ν,ha,ri,ι,p,f,C,α,A,
    cl,op,cp,dis,cb,cover,square,inj,stab,eq,compat,conj,ms,sub⟩ := s
  obtain ⟨t,bij,reps⟩ := en w _ p inj stab
  refine ⟨H,Y,g,th,ih,lh,sh,hh,mh,bh,ty,ly,sy,hy,my,by',L,J,B,ν,ha,ri,ι,p,t,f,C,α,A,
    cl,op,cp,dis,cb,cover,square,bij,eq,compat,conj,ms,sub,?_⟩
  intro i
  obtain ⟨a,ha,eq⟩ := reps i
  exact ⟨a.val,⟨a,rat a ha,rfl⟩,eq⟩

def Discarded (Λ : Subgroup N) (incl : N →* G) (q : ↥P →* M)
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
    ∀ (R : Set H) (ρ : Measure R) (F : (↥L) × R ≃ᵐ H),
      IsOpen R → IsCompact R → IsProbabilityMeasure ρ →
      (∀ g x, F (g,x) = g.val * x.val) →
      MeasurePreserving F (Measure.count.prod ρ) ((ν R)⁻¹ • ν) →
      ∀ v, ZeroPeriod (W v) R ρ (fun x => q (j x.val))
#print axioms Surviving.chart
end V1Assembly.TraceRoute
