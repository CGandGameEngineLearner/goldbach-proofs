import Conjectures.LanglandsBridges.Assembly.EllipticHaar
import Conjectures.LanglandsBridges.Assembly.StandardPeriods
import Conjectures.LanglandsBridges.Assembly.SmoothQuotient
namespace V1Assembly
open LiuAssembly LiuSynthesis
set_option maxHeartbeats 4900000
variable {G I : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] {Γ : Subgroup G} [DiscreteTopology Γ]

def BoundaryTest (Γ J : Subgroup G) (n : I → ℕ) (p : ∀ j, Fin (n j) → G)
    (f : G → ℂ) (c : I → ℂ) : Prop :=
  let orbit := Submodule.span ℂ (Set.range fun a => rightTranslate G a f)
  ∀ (D : Type) (d : D → RadicalData Γ) (ho : IsOpen (J : Set G)),
    (∀ i, NonarchimedeanGroup (d i).N → (d i).HasCompactPeriod) ∧
    (orbit ≤ periodKernel (fun i => (d i).period) ↔ ∀ i, (d i).average J ho f = 0) ∧
    (orbit ≤ periodKernel (fun i => (d i).period) ∨
      ∃ i, let C := (d i).average J ho f
      C ≠ 0 ∧ C = (d i).period.term f ∧
      (∀ k ∈ J, ∀ x, C (x*k) = C x) ∧
      (∀ M : Subgroup G, M ≤ Γ → M ≤ Subgroup.normalizer ((d i).N : Set G) →
        ∀ a ∈ (d i).N ⊔ M, ∀ x, C (a*x) = C x) ∧
      ∀ j x, (∑ l, C (x * p j l)) = c j * C x)

theorem boundaryTest (J : Subgroup G) (n : I → ℕ) (p : ∀ j, Fin (n j) → G)
    (f : G → ℂ) (c : I → ℂ) (hf : f ∈ smoothQuotient Γ)
    (fixed : ∀ k ∈ J, rightTranslate G k f = f)
    (laws : ∀ (d : RadicalData Γ) (_ : IsOpen (J : Set G)),
      let C := d.period.term f
      (∀ M : Subgroup G, M ≤ Γ → M ≤ Subgroup.normalizer (d.N : Set G) →
        ∀ a ∈ d.N ⊔ M, ∀ x, C (a*x) = C x) ∧
      ∀ j x, (∑ l, C (x * p j l)) = c j * C x) :
    BoundaryTest Γ J n p f c := by
  classical
  unfold BoundaryTest
  intro orbit D d ho
  have lc : f ∈ locallyConstantQuotient Γ := by
    refine ⟨hf.1,?_⟩
    have hh := hf.2.comp (fun z => z 1)
    exact (show (fun a => rightTranslate G a f 1) = f from
      funext fun a => congrArg f (one_mul a)) ▸ hh
  have fix (k) (hk : k ∈ J) (x) : f (x*k) = f x := congrFun (fixed k hk) x
  have avg (i) := (d i).average_eq J ho f lc fix
  have eq : orbit ≤ periodKernel (fun i => (d i).period) ↔ ∀ i, (d i).average J ho f = 0 := by
    constructor
    · intro h i
      have mem : f ∈ orbit := Submodule.subset_span ⟨1,funext fun x => congrArg f (mul_one x)⟩
      rw [avg]
      exact funext ((mem_periodKernel _ _ |>.mp (h mem)).2 i)
    · intro h
      have h₀ : f ∈ periodKernel (fun i => (d i).period) := by
        apply (mem_periodKernel _ _).mpr
        refine ⟨lc,fun i g => ?_⟩
        exact congrFun ((avg i).symm.trans (h i)) g
      apply Submodule.span_le.mpr
      rintro _ ⟨z,rfl⟩
      exact periodKernel_right _ f h₀ z
  refine ⟨fun i _ => (d i).compactPeriod,eq,?_⟩
  by_cases h : ∀ i, (d i).average J ho f = 0
  · exact Or.inl (eq.mpr h)
  obtain ⟨i,hi⟩ := not_forall.mp h
  refine Or.inr ⟨i,hi,avg i,?_⟩
  rw [avg]
  refine ⟨?_,laws (d i) ho⟩
  intro k hk x
  rw [← Period.term_right,show (fun y => f (y*k)) = f from funext (fix k hk)]
#print axioms boundaryTest
end V1Assembly
