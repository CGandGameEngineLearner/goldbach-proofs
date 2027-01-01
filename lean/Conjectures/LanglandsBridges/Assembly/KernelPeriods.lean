import Conjectures.LanglandsBridges.Assembly.KernelData
import Conjectures.LanglandsBridges.Assembly.GraphPeriods
import Conjectures.LanglandsBridges.BridgeV1SatakeOrbitKernelDescent
namespace V1Assembly
open LiuAssembly LiuSynthesis Conjectures.LanglandsBridges
set_option maxHeartbeats 5200000
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
def KernelPeriods (Γ J : Subgroup G) (S : Type) (ns : S → ℕ) (gs : ∀ j, Fin (ns j) → G)
    {X : Type} [CommGroup X] (P : S → MonoidAlgebra ℂ X) (f : G → ℂ) (c : S → ℂ) : Prop := by
  classical
  exact ∀ (d : RadicalData Γ) (ho : IsOpen (J : Set G)),
    let C := d.period.term f
    ∀ M : Subgroup G, M ≤ Γ → M ≤ Subgroup.normalizer (d.N : Set G) →
    let H := d.N ⊔ M
    let Y := DoubleCoset.Quotient (H : Set G) (J : Set G)
    let cl := DoubleCoset.mk H J
    (∀ a ∈ H, ∀ x, C (a*x) = C x) ∧
    (∀ a ∈ H, ∀ y ∈ Submodule.span ℂ (Set.range fun x => rightTranslate G x f),
      ∀ x, d.period.term y (a*x) = d.period.term y x) ∧
    d.average J ho f = C ∧
    (∀ x, C (cl x).out = C x) ∧
    (∀ j x, (∑ l, C (x * gs j l)) = c j * C x) ∧
    ∀ (r : ℕ) (L : Multiplicative (Fin r → ℤ) →* MonoidAlgebra ℂ X)
      (δ : Multiplicative (Fin r → ℤ) →* ℝ) (_ : ∀ a, 0 < δ a)
      (z : Multiplicative (Fin r → ℤ) →* G),
    (∀ a, z a ∈ Subgroup.normalizer (H : Set G)) →
    KernelData d.N H J P L ns gs z →
    (∃ D : Submodule ℂ (G → ℂ), FiniteDimensional ℂ D ∧
      ∀ a, (fun x => C (z a * x)) ∈ D) ∧
    ∃ (b : ℕ) (χ : Fin b → (Multiplicative (Fin r → ℤ) →* ℂˣ)),
      ∀ y ∈ Submodule.span ℂ (Set.range fun x => rightTranslate G x f),
      ∀ a : Fin b → Multiplicative (Fin r → ℤ),
        (List.ofFn (fun i => normalizedLeft δ z (a i) -
          (χ i (a i) : ℂ) • (1 : Module.End ℂ (G → ℂ)))).prod (d.period.term y) = 0


theorem kernelPeriods (Γ J : Subgroup G)
    {S X : Type} [CommGroup X] (ns : S → ℕ) (gs : ∀ j, Fin (ns j) → G)
    (P : S → MonoidAlgebra ℂ X) (f : G → ℂ) (c : S → ℂ)
    (h : GraphPeriods Γ J S ns gs P f c)
    (hp : ∀ j, ∀ k ∈ J, ∃ e : Equiv.Perm (Fin (ns j)), ∀ i, (gs j (e i))⁻¹*k*gs j i ∈ J) :
    KernelPeriods Γ J S ns gs P f c := by
  classical
  unfold KernelPeriods
  intro d ho C M hm hn H Y cl
  obtain ⟨a,b,u,v,e,rest⟩ := h d ho M hm hn
  refine ⟨a,b,u,v,e,?_⟩
  intro r L δ pos z hz data
  exact rest r L δ pos z hz (kernelRelation BridgeV1SatakeOrbitKernelDescent d.N H J
    le_sup_left P L ns gs z hp hz data)
#print axioms BridgeV1SatakeOrbitKernelDescent
#print axioms kernelPeriods
end V1Assembly
