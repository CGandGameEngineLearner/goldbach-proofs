import Conjectures.LanglandsBridges.Assembly.IwasawaData
namespace V1Assembly
open LiuAssembly LiuSynthesis Conjectures.LanglandsBridges
set_option maxHeartbeats 5200000
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
def IwasawaPeriods (Γ J : Subgroup G) (S : Type) (ns : S → ℕ) (gs : ∀ j, Fin (ns j) → G)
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
    ∀ (r : ℕ)
      (δ : Multiplicative (Fin r → ℤ) →* ℝ) (_ : ∀ a, 0 < δ a)
      (z : Multiplicative (Fin r → ℤ) →* G),
    (∀ a, z a ∈ Subgroup.normalizer (H : Set G)) →
    IwasawaData d.N H J P ns gs z →
    (∃ D : Submodule ℂ (G → ℂ), FiniteDimensional ℂ D ∧
      ∀ a, (fun x => C (z a * x)) ∈ D) ∧
    ∃ (b : ℕ) (χ : Fin b → (Multiplicative (Fin r → ℤ) →* ℂˣ)),
      ∀ y ∈ Submodule.span ℂ (Set.range fun x => rightTranslate G x f),
      ∀ a : Fin b → Multiplicative (Fin r → ℤ),
        (List.ofFn (fun i => normalizedLeft δ z (a i) -
          (χ i (a i) : ℂ) • (1 : Module.End ℂ (G → ℂ)))).prod (d.period.term y) = 0


theorem iwasawaPeriods (Γ J : Subgroup G)
    {S X : Type} [CommGroup X] (ns : S → ℕ) (gs : ∀ j, Fin (ns j) → G)
    (P : S → MonoidAlgebra ℂ X) (f : G → ℂ) (c : S → ℂ)
    (h : KernelPeriods Γ J S ns gs P f c)
    (hp : ∀ j, ∀ k ∈ J, ∃ e : Equiv.Perm (Fin (ns j)), ∀ i, (gs j (e i))⁻¹*k*gs j i ∈ J) :
    IwasawaPeriods Γ J S ns gs P f c := by
  classical
  unfold IwasawaPeriods
  intro d ho C M hm hn H Y cl
  obtain ⟨a,b,u,v,e,rest⟩ := h d ho M hm hn
  refine ⟨a,b,u,v,e,?_⟩
  intro r δ pos z hz data
  obtain ⟨L,hL⟩ := iwasawaData d.N H J P ns gs z hp data
  exact rest r L δ pos z hz hL
#print axioms iwasawaPeriods
end V1Assembly
