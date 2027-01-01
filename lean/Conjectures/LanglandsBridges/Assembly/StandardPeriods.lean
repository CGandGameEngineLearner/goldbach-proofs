import Conjectures.LanglandsBridges.Assembly.StandardParabolic
import Conjectures.LanglandsBridges.Assembly.PlacePeriods
namespace V1Assembly
open LiuAssembly LiuSynthesis Conjectures.LanglandsBridges
set_option maxHeartbeats 5200000
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
def StandardPeriods (Γ J : Subgroup G) (S : Type) {T : Type} [Group T] (K : Subgroup T) (loc : T →* G)
    (ns : S → ℕ) (p : ∀ j, Fin (ns j) → T)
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
    (∀ j x, (∑ l, C (x * loc (p j l))) = c j * C x) ∧
    ∀ (B : Subgroup T) (c₀ : MinimalChart K B P ns p) (r : ℕ)
      (δ : Multiplicative (Fin r → ℤ) →* ℝ) (_ : ∀ a, 0 < δ a)
      (z : Multiplicative (Fin r → ℤ) →* T) (U : Subgroup T),
    U.map loc ≤ d.N →
    (∀ a, loc (z a) ∈ Subgroup.normalizer (H : Set G)) →
    StandardParabolic U K B P ns p c₀ z →
    (∃ D : Submodule ℂ (G → ℂ), FiniteDimensional ℂ D ∧
      ∀ a, (fun x => C (loc (z a) * x)) ∈ D) ∧
    ∃ (b : ℕ) (χ : Fin b → (Multiplicative (Fin r → ℤ) →* ℂˣ)),
      ∀ y ∈ Submodule.span ℂ (Set.range fun x => rightTranslate G x f),
      ∀ a : Fin b → Multiplicative (Fin r → ℤ),
        (List.ofFn (fun i => normalizedLeft δ (loc.comp z) (a i) -
          (χ i (a i) : ℂ) • (1 : Module.End ℂ (G → ℂ)))).prod (d.period.term y) = 0


theorem standardPeriods (Γ J : Subgroup G)
    {S X T : Type} [CommGroup X] [Group T] (K : Subgroup T) (loc : T →* G)
    (ns : S → ℕ) (p : ∀ j, Fin (ns j) → T)
    (P : S → MonoidAlgebra ℂ X) (f : G → ℂ) (c : S → ℂ)
    (h : PlacePeriods Γ J S K loc ns p P f c) :
    StandardPeriods Γ J S K loc ns p P f c := by
  classical
  unfold StandardPeriods
  intro d ho C M hm hn H Y cl
  obtain ⟨a,b,u,v,e,rest⟩ := h d ho M hm hn
  refine ⟨a,b,u,v,e,?_⟩
  intro B c₀ r δ pos z U hs hz data
  exact rest r δ pos z U hs hz (standardParabolic U K B P ns p c₀ z data)
#print axioms standardPeriods
end V1Assembly
