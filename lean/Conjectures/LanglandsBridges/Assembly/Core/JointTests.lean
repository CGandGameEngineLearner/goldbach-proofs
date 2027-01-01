import Conjectures.LanglandsBridges.Assembly.Core.ScalarTests
import Conjectures.LanglandsBridges.Assembly.Core.Mass
open LiuPairCount LiuMass LiuSynthesis Module

noncomputable section
namespace LiuAssembly
variable {G : Type} [Group G] (Γ M : Subgroup G) [TopologicalSpace G] [IsTopologicalGroup G]

def liftLevel (ho : IsOpen (M : Set G)) : (Q Γ M → ℂ) →ₗ[ℂ] locallyConstantQuotient Γ where
  toFun f := ⟨fun g => f (cls Γ M g),fun γ h g => congrArg f (cl Γ M γ h g),by
    apply (IsLocallyConstant.iff_exists_open _).mpr
    intro g
    refine ⟨(fun y => g⁻¹*y) ⁻¹' (M : Set G), ho.preimage (continuous_const.mul continuous_id),
      show g⁻¹*g ∈ M by simp,?_⟩
    intro y hy
    exact congrArg f (by simpa only [mul_inv_cancel_left] using cr Γ M (g⁻¹*y) hy g)⟩
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

def supportedLevel (S : Finset (Q Γ M)) : Submodule ℂ (Q Γ M → ℂ) where
  carrier := {f | ∀ x, x ∉ S → f x = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {f g} hf hg x hx => by simp [hf x hx,hg x hx]
  smul_mem' := fun c f hf x hx => by simp [hf x hx]

variable {I P : Type} (D : P → Period Γ) (ho : IsOpen (M : Set G))
  (c : I → ℂ) (n : I → ℕ) (b : ∀ i, Fin (n i) → G)

def jointRow : ((P ⊕ I) × G) → Module.Dual ℂ (Q Γ M → ℂ)
  | (.inl p,g) => ((D p).termMap g).comp (liftLevel Γ M ho)
  | (.inr i,g) => (LinearMap.proj g).comp
      ((rightSumOp (b i) - c i • LinearMap.id).comp
        ((locallyConstantQuotient Γ).subtype.comp (liftLevel Γ M ho)))

theorem jointTests (S : Finset (Q Γ M)) :
    ∃ T : Finset ((P ⊕ I) × G), T.card ≤ S.card ∧
      ∀ f ∈ supportedLevel Γ M S,
      (∀ z ∈ T, jointRow Γ M D ho c n b z f = 0) ↔
      (fun g => f (cls Γ M g)) ∈ fixedKernel D M ∧
      ∀ i g, ∑ j, f (cls Γ M (g * b i j)) = c i * f (cls Γ M g) := by
  let R : supportedLevel Γ M S →ₗ[ℂ] (S → ℂ) :=
    { toFun := fun f s => f.val s.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective R := by
    intro f g he
    apply Subtype.ext
    funext x
    by_cases h : x ∈ S
    · exact congrFun he ⟨x,h⟩
    · rw [f.property x h,g.property x h]
  let fd := FiniteDimensional.of_injective R inj
  have bound : finrank ℂ (supportedLevel Γ M S) ≤ S.card := by
    simpa using LinearMap.finrank_le_finrank_of_injective inj
  obtain ⟨T,hT,h⟩ := boundedIntersection
    (fun z => LinearMap.ker (jointRow Γ M D ho c n b z)) (supportedLevel Γ M S)
  refine ⟨T,hT.trans bound,?_⟩
  intro f hf
  constructor
  · intro ht
    have all := h f hf (fun z hz => ht z hz)
    refine ⟨⟨(mem_periodKernel D _).mpr ⟨(liftLevel Γ M ho f).property,fun p g =>
      all (.inl p,g)⟩,fun k hk g => congrArg f (cr Γ M k hk g)⟩,?_⟩
    intro i g
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp (all (.inr i,g)))
  · rintro ⟨hf',he⟩ ⟨p|i,g⟩ _
    · exact ((mem_periodKernel D _).mp hf'.1).2 p g
    · exact sub_eq_zero.mpr (he i g)
end LiuAssembly
#print axioms LiuAssembly.jointTests
