import Conjectures.LanglandsBridges.Assembly.GraphAction
import Conjectures.LanglandsBridges.BridgeV1WeylSatakeInvariantAlgebra
namespace V1Assembly
open LiuAssembly LiuSynthesis Conjectures.LanglandsBridges
set_option maxHeartbeats 5200000
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
def GraphPeriods (Γ J : Subgroup G) (S : Type) (ns : S → ℕ) (gs : ∀ j, Fin (ns j) → G)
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
    (∀ U : Ops H J, ((0 : MonoidAlgebra ℂ X),U) ∈ graph H J P L gs z → U = 0) →
    (∃ D : Submodule ℂ (G → ℂ), FiniteDimensional ℂ D ∧
      ∀ a, (fun x => C (z a * x)) ∈ D) ∧
    ∃ (b : ℕ) (χ : Fin b → (Multiplicative (Fin r → ℤ) →* ℂˣ)),
      ∀ y ∈ Submodule.span ℂ (Set.range fun x => rightTranslate G x f),
      ∀ a : Fin b → Multiplicative (Fin r → ℤ),
        (List.ofFn (fun i => normalizedLeft δ z (a i) -
          (χ i (a i) : ℂ) • (1 : Module.End ℂ (G → ℂ)))).prod (d.period.term y) = 0


theorem graphPeriods (Γ J : Subgroup G)
    {S X W : Type} [CommGroup X] [Group W] [Fintype W]
    (ns : S → ℕ) (gs : ∀ j, Fin (ns j) → G) (σ : W →* MulAut X)
    (P : S → MonoidAlgebra ℂ X) (ht : X → ℕ)
    (stable : ∀ w m, ht (σ w m) = ht m)
    (inv : ∀ j w, MonoidAlgebra.mapDomainAlgHom ℂ ℂ (σ w).toMonoidHom (P j) = P j)
    (tri : ∀ m, ∃ j, (P j).coeff m ≠ 0 ∧ ∀ x, (P j).coeff x ≠ 0 →
      ht x < ht m ∨ ∃ w, x = σ w m)
    (f : G → ℂ) (c : S → ℂ) (h : LeviPeriodLaw Γ J S ns gs f c) :
    (∀ j, ∀ k ∈ J, ∃ e : Equiv.Perm (Fin (ns j)), ∀ i, (gs j (e i))⁻¹*k*gs j i ∈ J) →
    GraphPeriods Γ J S ns gs P f c := by
  classical
  intro hp
  have hsp := sphericalPeriods BridgeV1WeylSatakeInvariantAlgebra Γ J ns gs σ P ht stable inv tri f c h
  unfold GraphPeriods
  intro d ho C M hm hn H Y cl
  obtain ⟨a,b,u,v,e,rest⟩ := hsp d ho M hm hn
  refine ⟨a,b,u,v,e,?_⟩
  intro r L δ pos z hz rel
  obtain ⟨B,hB,ρ,l,_,left,right⟩ := graphAction H J P L gs z hz hp rel
  exact rest B hB ρ r l δ pos z left right
#print axioms BridgeV1WeylSatakeInvariantAlgebra
#print axioms graphPeriods
end V1Assembly
