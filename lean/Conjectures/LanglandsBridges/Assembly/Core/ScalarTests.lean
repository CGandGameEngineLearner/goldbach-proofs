import Conjectures.LanglandsBridges.Assembly.Core.BoundedTests
open LiuSynthesis Module
namespace LiuAssembly
variable {G I P : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {Γ : Subgroup G} (D : P → Period Γ) (M : Subgroup G)

def fixedKernel : Submodule ℂ (G → ℂ) where
  carrier := {f | f ∈ periodKernel D ∧ ∀ k ∈ M, ∀ g, f (g*k) = f g}
  zero_mem' := ⟨Submodule.zero_mem _,fun _ _ _ => rfl⟩
  add_mem' := fun {f g} hf hg => ⟨Submodule.add_mem _ hf.1 hg.1,fun k hk x => by
    simp only [Pi.add_apply,hf.2 k hk,hg.2 k hk]⟩
  smul_mem' := fun a f hf => ⟨Submodule.smul_mem _ _ hf.1,fun k hk x => by
    simp only [Pi.smul_apply,hf.2 k hk]⟩

/-- A test is just one scalar equality at one point. -/
theorem finiteScalarTests (S : Finset G)
    (hS : ∀ g : G, (∃ s ∈ S, g ∈ DoubleCoset.doubleCoset s Γ M) ∨
      (∃ p, ∀ u : (D p).N, u.val * g ∈ DoubleCoset.doubleCoset g Γ M))
    (c : I → ℂ) (n : I → ℕ) (b : ∀ i, Fin (n i) → G) :
    ∃ T : Finset (I × G), T.card ≤ S.card ∧
      ∀ f ∈ fixedKernel D M,
      (∀ z ∈ T, ∑ j, f (z.2 * b z.1 j) = c z.1 * f z.2) →
      ∀ i g, ∑ j, f (g * b i j) = c i * f g := by
  let R : fixedKernel D M →ₗ[ℂ] (S → ℂ) :=
    { toFun := fun f s => f.val s.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective R := by
    apply (injective_iff_map_eq_zero R).mpr
    intro f hf
    apply Subtype.ext
    funext g
    change f.val g = 0
    obtain ⟨hk,hm⟩ := f.property
    rcases hS g with ⟨s,hs,hg⟩ | ⟨p,hp⟩
    · obtain ⟨γ,hγ,k,hk',rfl⟩ := DoubleCoset.mem_doubleCoset.mp hg
      rw [hm k hk',((mem_periodKernel D _).mp hk).1.1 γ hγ]
      exact congrFun hf ⟨s,hs⟩
    · exact zero_of_collapsed_orbit D M _ hk hm g p hp
  let fd := FiniteDimensional.of_injective R inj
  have bound : finrank ℂ (fixedKernel D M) ≤ S.card := by
    simpa using LinearMap.finrank_le_finrank_of_injective inj
  let E (z : I × G) := LinearMap.ker
    ((LinearMap.proj z.2).comp (rightSumOp (b z.1) - c z.1 • LinearMap.id))
  obtain ⟨T,hT,h⟩ := boundedIntersection E (fixedKernel D M)
  refine ⟨T,hT.trans bound,?_⟩
  intro f hf he i g
  have e := h f hf (fun z hz => LinearMap.mem_ker.mpr (sub_eq_zero.mpr (he z hz))) (i,g)
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp e)
end LiuAssembly
#print axioms LiuAssembly.finiteScalarTests
