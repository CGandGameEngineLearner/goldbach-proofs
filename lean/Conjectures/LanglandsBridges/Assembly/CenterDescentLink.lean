import Conjectures.LanglandsBridges.V3LeviInducedCenterIdeleDensity
import Conjectures.LanglandsBridges.V3LeviSingleLevelCentralCoefficientDescent

/-!
# Central descent through induced torus factors

Jihao Liu, liuxiv:2612.0205v3, Proposition 3.3, Step 5.
The abstract closed-generation premise is replaced by an algebraic generating family
of central factors, each parametrized by actual ideles. Only principal elements,
local open subgroups and one local generator at each good place are tested.
No global character eigenvector on the kernel is required.
-/

open Conjectures.LanglandsBridges
open scoped Classical

namespace LiuCentralDescent

variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

/-- Data at one induced torus factor. Neither density nor invariance under all
ideles is included in the input. The local fields and good loci may differ
from factor to factor. -/
def IdeleFactor (Γ K B : Subgroup E) (f : E → ℂ) : Prop :=
  ∃ (F I : Type) (_ : Field F) (v : I → AbsoluteValue F ℝ) (U : Set I),
    let D := fun i => UniformSpace.Completion (WithAbs (v i))
    let H := fun i => (D i)ˣ
    let emb := fun i => Units.map ((algebraMap (WithAbs (v i)) (D i)).comp
      (WithAbs.equiv (v i)).symm.toRingHom).toMonoidHom
    ∃ (L : ∀ i, Subgroup (H i)) (π : ∀ i, H i),
      let A := RestrictedProduct H (fun i => (L i : Set (H i))) Filter.cofinite
      ∃ (j : Fˣ →* A) (μ : A →* E),
        (∀ i, (v i).IsNontrivial) ∧ (Pairwise fun i l => ¬(v i).IsEquiv (v l)) ∧
        (Uᶜ).Finite ∧ (∀ i, IsOpen (L i : Set (H i))) ∧
        (∀ x i, j x i = emb i x) ∧
        (∀ i ∈ U, ∀ x : H i, ∃ m : ℤ, x * (π i ^ m)⁻¹ ∈ L i) ∧
        Continuous μ ∧ μ.range = B ∧
        (∀ a, μ (j a) ∈ Γ) ∧
        (∀ i ∈ U, ∀ u ∈ L i, μ (RestrictedProduct.mulSingle L i u) ∈ K) ∧
        (∀ i ∈ U, ∀ x, f (x * μ (RestrictedProduct.mulSingle L i (π i))) = f x)

/-- Right periods are a closed subgroup even for a noncommutative ambient group. -/
def rightPeriods (f : E → ℂ) : Subgroup E where
  carrier := {z | ∀ x, f (x*z) = f x}
  one_mem' := by simp
  mul_mem' := by
    intro z y hz hy x
    rw [← mul_assoc, hy, hz]
  inv_mem' := by
    intro z hz x
    simpa using (hz (x*z⁻¹)).symm

theorem rightPeriods_closed {f : E → ℂ} (hf : Continuous f) :
    IsClosed (rightPeriods f : Set E) := by
  have eq : (rightPeriods f : Set E) = ⋂ x : E, {z : E | f (x*z) = f x} := by
    ext z
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    rfl
  rw [eq]
  exact isClosed_iInter fun x => isClosed_eq (hf.comp (continuous_const.mul continuous_id)) continuous_const

/-- Weak approximation promotes the local and rational tests to all of one factor. -/
theorem IdeleFactor.periods {Γ K B : Subgroup E} {f : E → ℂ}
    (data : IdeleFactor Γ K B f) (cen : B ≤ Subgroup.center E) (hf : Continuous f)
    (ga : ∀ γ ∈ Γ, ∀ x, f (γ*x) = f x) (kk : ∀ k ∈ K, ∀ x, f (x*k) = f x) :
    B ≤ rightPeriods f := by
  classical
  obtain ⟨F,I,field,v,U,L,π,j,μ,nt,inequivalent,cofin,op,diag,gen,cont,ran,rat,units,uniform⟩ := data
  have dense := (V3LeviInducedCenterIdeleDensity F I v U L π j nt inequivalent cofin op diag gen).1
  rw [← ran] at cen ⊢
  have closed := (rightPeriods_closed hf).preimage cont
  have all : (Subgroup.closure (Set.range j ∪ {a | ∃ i ∈ U, ∃ x,
      (x ∈ L i ∨ x = π i) ∧ a = RestrictedProduct.mulSingle L i x})) ≤ (rightPeriods f).comap μ := by
    rw [Subgroup.closure_le]
    rintro _ (⟨a,rfl⟩ | ⟨i,hi,x,hu,rfl⟩)
    · intro x
      have hcen := cen (show μ (j a) ∈ μ.range from ⟨j a,rfl⟩)
      rw [Subgroup.mem_center_iff.mp hcen x, ga _ (rat a)]
    · rcases hu with hu | rfl
      · exact kk _ (units i hi x hu)
      · exact uniform i hi
  rintro _ ⟨z,rfl⟩
  exact closure_minimal (fun _ h => all h) closed (dense z)

/-- An arbitrary family is allowed; an empty family forces the trivial kernel. -/
theorem kernel_periods {Γ K N : Subgroup E} {f : E → ℂ}
    {ι : Type} (B : ι → Subgroup E) (cover : N = ⨆ i, B i)
    (data : ∀ i, IdeleFactor Γ K (B i) f) (cen : N ≤ Subgroup.center E)
    (hf : Continuous f) (ga : ∀ γ ∈ Γ, ∀ x, f (γ*x) = f x)
    (kk : ∀ k ∈ K, ∀ x, f (x*k) = f x) : N ≤ rightPeriods f := by
  rw [cover] at cen ⊢
  exact iSup_le fun i => (data i).periods ((le_iSup B i).trans cen) hf ga kk

/-- The same irreducible constituent carries every prescribed finite relation and vanishing period. -/
theorem inducedCenterDescent :
  (by
  classical
  exact
    ∀ (E G V : Type) [Group E] [Group G]
      [TopologicalSpace E] [IsTopologicalGroup E] [TopologicalSpace G] [IsTopologicalGroup G]
      [NormedAddCommGroup V] [InnerProductSpace ℂ V]
      (p : E →* G) (Γ K T : Subgroup E) (ι : Type) (B : ι → Subgroup E)
      (ρ : Representation ℂ E V) (v : V) (ℓ : Module.Dual ℂ V)
      (ξ : T →* ℂˣ) (a b : ℕ),
    let coeff := fun (u : V) (x : E) => ℓ (ρ x u)
    let F := coeff v
    let tr := fun (g : G) (f : G → ℂ) x => f (x*g)
    let orbit := fun u : V => Submodule.span ℂ (Set.range fun x : E => ρ x u)
    let spanG := fun f : G → ℂ => Submodule.span ℂ (Set.range fun g => tr g f)
    let fixed := fun u : V => ∀ k ∈ K, ρ k u = u
    Function.Surjective p → Topology.IsQuotientMap p →
    IsCompact (K : Set E) → IsOpen (K : Set E) →
    p.ker ≤ Subgroup.center E →
    p.ker = (⨆ i, B i) → (∀ i, IdeleFactor Γ K (B i) F) →
    (∀ x u w, inner ℂ (ρ x u) (ρ x w) = inner ℂ u w) →
    (∀ u : V, IsLocallyConstant (fun x => ρ x u)) →
    (∃ L : Submodule ℂ V, FiniteDimensional ℂ L ∧ ∀ u, (u ∈ L ↔ fixed u)) →
    F ≠ 0 → (∀ γ ∈ Γ, ∀ x, F (γ*x) = F x) →
    (∀ k ∈ K, ∀ x, F (x*k) = F x) →
    0 < a → 0 < b → T.map p ≤ Subgroup.center G →
    (∀ z : Subgroup.center G, z.val ^ a ∈ T.map p) →
    (∀ t : T, ξ t ^ b = 1 ∧ ∀ x, F (x*t.val) = (ξ t : ℂ) * F x) →
    ∃ (w : V) (h : G → ℂ) (ω : Subgroup.center G →* ℂˣ),
      let W := orbit w
      let A := spanG h
      w ∈ orbit v ∧ w ≠ 0 ∧ fixed w ∧ h ≠ 0 ∧ h ∘ p = coeff w ∧
      (∀ y ∈ W, ∀ u ∈ orbit v, coeff u = 0 → inner ℂ u y = 0) ∧
      (∀ y ∈ W, ∀ z ∈ p.ker, ρ z y = y) ∧
      (∀ y ∈ W, y ≠ 0 → orbit y = W) ∧
      (∀ j ∈ K.map p, tr j h = h) ∧
      (∀ f ∈ A, IsLocallyConstant (fun g : G => tr g f) ∧
        (∀ γ ∈ Γ.map p, ∀ x, f (γ*x) = f x) ∧ (f ≠ 0 → spanG f = A)) ∧
      (∀ z : Subgroup.center G, ω z ^ (a*b) = 1 ∧ ∀ f ∈ A, tr z.val f = (ω z : ℂ) • f) ∧
      (∀ (t : T) (z : Subgroup.center G), p t.val = z.val → ω z = ξ t) ∧
      (∀ (n : ℕ) (r : Fin n → E) (c : Fin n → ℂ) (eigen : ℂ),
        (∀ x, ∑ i, c i * F (x*r i) = eigen * F x) →
        (∑ i, c i • ρ (r i) w) = eigen • w ∧
        ∀ x, ∑ i, c i * h (x*p (r i)) = eigen * h x) ∧
      ∀ (Y : Type) [MeasurableSpace Y] (μ : MeasureTheory.Measure Y) (u : Y → E),
        (∀ x, MeasureTheory.Integrable (fun y => F (u y*x)) μ ∧
          (∫ y, F (u y*x) ∂μ) = 0) →
        ∀ f ∈ A, ∀ x, MeasureTheory.Integrable (fun y => f (p (u y)*x)) μ ∧
          (∫ y, f (p (u y)*x) ∂μ) = 0) := by
  classical
  intro E G V _ _ _ _ _ _ _ _ p Γ K T ι B ρ v ℓ ξ a b coeff F tr orbit spanG fixed
    sur quot hc ho cen cover data unit sm fin ne ga kk posA posB cent powT et
  have cf : Continuous F := ((sm v).comp ℓ).continuous
  have hp := kernel_periods B cover data cen cf ga kk
  have sub : p.ker ≤ (Subgroup.closure (((Γ ⊓ p.ker : Subgroup E) : Set E) ∪ (K : Set E) ∪
      (p.ker : Set E))).topologicalClosure := by
    intro z hz
    exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (Or.inr hz))
  exact V3LeviSingleLevelCentralCoefficientDescent E G V p Γ K T (p.ker : Set E)
    ρ v ℓ ξ a b sur quot hc ho cen sub unit sm fin ne ga kk (fun _ hz => hp hz)
    posA posB cent powT et

#print axioms IdeleFactor.periods
#print axioms kernel_periods
#print axioms inducedCenterDescent

end LiuCentralDescent
