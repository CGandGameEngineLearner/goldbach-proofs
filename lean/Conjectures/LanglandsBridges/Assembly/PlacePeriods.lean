import Conjectures.LanglandsBridges.Assembly.ParabolicData
namespace V1Assembly
open LiuAssembly LiuSynthesis Conjectures.LanglandsBridges
set_option maxHeartbeats 5200000
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
def PlacePeriods (Γ J : Subgroup G) (S : Type) {T : Type} [Group T] (K : Subgroup T) (loc : T →* G)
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
    ∀ (r : ℕ)
      (δ : Multiplicative (Fin r → ℤ) →* ℝ) (_ : ∀ a, 0 < δ a)
      (z : Multiplicative (Fin r → ℤ) →* T) (U : Subgroup T),
    U.map loc ≤ d.N →
    (∀ a, loc (z a) ∈ Subgroup.normalizer (H : Set G)) →
    ParabolicData U K P ns p z →
    (∃ D : Submodule ℂ (G → ℂ), FiniteDimensional ℂ D ∧
      ∀ a, (fun x => C (loc (z a) * x)) ∈ D) ∧
    ∃ (b : ℕ) (χ : Fin b → (Multiplicative (Fin r → ℤ) →* ℂˣ)),
      ∀ y ∈ Submodule.span ℂ (Set.range fun x => rightTranslate G x f),
      ∀ a : Fin b → Multiplicative (Fin r → ℤ),
        (List.ofFn (fun i => normalizedLeft δ (loc.comp z) (a i) -
          (χ i (a i) : ℂ) • (1 : Module.End ℂ (G → ℂ)))).prod (d.period.term y) = 0


theorem placePeriods (Γ J : Subgroup G)
    {S X T : Type} [CommGroup X] [Group T] (K : Subgroup T) (loc : T →* G)
    (ev : G →* T) (split : ∀ x, ev (loc x) = x)
    (comm : ∀ b, ev b = 1 → ∀ x, Commute b (loc x))
    (hKJ : ∀ x ∈ K, loc x ∈ J) (hJK : ∀ x ∈ J, ev x ∈ K)
    (ns : S → ℕ) (p : ∀ j, Fin (ns j) → T)
    (P : S → MonoidAlgebra ℂ X) (f : G → ℂ) (c : S → ℂ)
    (h : GraphPeriods Γ J S ns (fun j k => loc (p j k)) P f c)
    (hp : ∀ j, ∀ k ∈ J, ∃ e : Equiv.Perm (Fin (ns j)), ∀ i, (loc (p j (e i)))⁻¹*k*loc (p j i) ∈ J) :
    PlacePeriods Γ J S K loc ns p P f c := by
  classical
  unfold PlacePeriods
  intro d ho C M hm hn H Y cl
  obtain ⟨a,b,u,v,e,rest⟩ := h d ho M hm hn
  refine ⟨a,b,u,v,e,?_⟩
  intro r δ pos z U hs hz data
  have le : U.map loc ≤ H := hs.trans le_sup_left
  have iw := localIwasawa U K H J loc ev split comm hKJ hJK le P ns p z
    (parabolicData U K P ns p z data)
  obtain ⟨L,kd⟩ := iwasawaData (U.map loc) H J P ns _ (loc.comp z) hp iw
  exact rest r L δ pos (loc.comp z) hz (kernelRelation BridgeV1SatakeOrbitKernelDescent
    (U.map loc) H J le P L ns _ (loc.comp z) hp hz kd)
#print axioms placePeriods
end V1Assembly
