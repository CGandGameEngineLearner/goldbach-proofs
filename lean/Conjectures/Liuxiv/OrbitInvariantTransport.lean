import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.Order.SupIndep
import Mathlib.Tactic.Choose

/-!
# Transporting invariant vectors between components

Jihao Liu, *Global Langlands functoriality over function fields*,
liuxiv:2612.0205v1, §2, pp. 5–6, “Factor fields and the test to be met”.

A group acts on the index set of components and on an ambient vector space.
Each component is a subspace and the action carries it to the indicated
component. A fixed vector for the stabilizer of one index then determines
a unique equivariant tuple supported on that orbit. In a finite internal
direct sum, every fixed vector has a unique equivariant decomposition.
In the application the components are the simple Lie ideals in the derived
summand.
-/

noncomputable section
namespace Liuxiv.OrbitInvariantTransport

variable {k G I M : Type*} [Field k] [Group G] [MulAction G I]
  [AddCommGroup M] [Module k M]
  (ρ : G →* (M ≃ₗ[k] M)) (A : I → Submodule k M)

/-- Global fixed tuples, written as equivariant sections of the family. -/
def fixedSections : Submodule k (I → M) where
  carrier := {f | (∀ i, f i ∈ A i) ∧ ∀ (g : G) (i : I), f (g • i) = ρ g (f i)}
  zero_mem' := by simp
  add_mem' := by
    rintro f f' ⟨hf, hg⟩ ⟨hf', hg'⟩
    exact ⟨fun i => (A i).add_mem (hf i) (hf' i), fun g i => by simp [hg, hg']⟩
  smul_mem' := by
    rintro c f ⟨hf, hg⟩
    exact ⟨fun i => (A i).smul_mem c (hf i), fun g i => by simp [hg]⟩

/-- An equivariant section extended by zero off the orbit of i. -/
def orbitSections (i : I) : Submodule k (I → M) where
  carrier := {f | f ∈ fixedSections ρ A ∧ ∀ j, j ∉ MulAction.orbit G i → f j = 0}
  zero_mem' := ⟨(fixedSections ρ A).zero_mem, fun _ _ => rfl⟩
  add_mem' := by
    rintro f f' ⟨hf, hg⟩ ⟨hf', hg'⟩
    exact ⟨(fixedSections ρ A).add_mem hf hf', fun j hj => by simp [hg j hj, hg' j hj]⟩
  smul_mem' := by
    rintro c f ⟨hf, hg⟩
    exact ⟨(fixedSections ρ A).smul_mem c hf, fun j hj => by simp [hg j hj]⟩

/-- The fixed vectors in the component at i for the subgroup fixing i. -/
def stabilizerFixed (i : I) : Submodule k M where
  carrier := {x | x ∈ A i ∧ ∀ g : G, g • i = i → ρ g x = x}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx, hg⟩ ⟨hy, hg'⟩
    exact ⟨(A i).add_mem hx hy, fun g h => by rw [map_add, hg g h, hg' g h]⟩
  smul_mem' := by
    rintro c x ⟨hx, hg⟩
    exact ⟨(A i).smul_mem c hx, fun g h => by rw [map_smul, hg g h]⟩

theorem eval_mem {f : I → M} (hf : f ∈ fixedSections ρ A) (i : I) :
    f i ∈ stabilizerFixed ρ A i :=
  ⟨hf.1 i, fun g h => (hf.2 g i).symm.trans (congrArg f h)⟩

/-- Transport is independent of the choice of group element taking i to j. -/
theorem transport_eq {i : I} {x : M} (hx : x ∈ stabilizerFixed ρ A i)
    {g h : G} (he : g • i = h • i) : ρ g x = ρ h x := by
  have hs : (h⁻¹ * g) • i = i := by rw [mul_smul, he, inv_smul_smul]
  calc
    ρ g x = ρ (h * (h⁻¹ * g)) x := by rw [mul_inv_cancel_left]
    _ = ρ h x := by
      rw [map_mul]
      exact congrArg (ρ h) (hx.2 _ hs)

variable (hA : ∀ (g : G) (i : I) (x : M), x ∈ A i → ρ g x ∈ A (g • i))

include hA in
theorem exists_section (i : I) (x : M) (hx : x ∈ stabilizerFixed ρ A i) :
    ∃ f ∈ orbitSections ρ A i, f i = x := by
  classical
  have point (j : I) : ∃ y : M,
      (∀ g : G, g • i = j → y = ρ g x) ∧ (j ∉ MulAction.orbit G i → y = 0) := by
    by_cases h : j ∈ MulAction.orbit G i
    · obtain ⟨g, rfl⟩ := h
      exact ⟨ρ g x, fun _ he => transport_eq ρ A hx he.symm,
        fun hn => (hn ⟨g, rfl⟩).elim⟩
    · exact ⟨0, fun g hg => (h ⟨g, hg⟩).elim, fun _ => rfl⟩
  choose f hf hz using point
  refine ⟨f, ⟨⟨?_, ?_⟩, hz⟩, ?_⟩
  · intro j
    by_cases h : j ∈ MulAction.orbit G i
    · obtain ⟨g, rfl⟩ := h
      rw [hf _ g rfl]
      exact hA g i x hx.1
    · rw [hz _ h]
      exact (A j).zero_mem
  · intro g j
    by_cases h : j ∈ MulAction.orbit G i
    · obtain ⟨t, rfl⟩ := h
      rw [hf _ (g * t) (mul_smul g t i), hf _ t rfl, map_mul]
      rfl
    · have hn : g • j ∉ MulAction.orbit G i := by
        rintro ⟨t, ht⟩
        change t • i = g • j at ht
        refine h ⟨g⁻¹ * t, ?_⟩
        change (g⁻¹ * t) • i = j
        rw [mul_smul, ht, inv_smul_smul]
      rw [hz _ hn, hz _ h, map_zero]
  · simpa using hf i 1 (one_smul G i)

/-- Evaluation at the selected component, before imposing stability of the family. -/
def eval (i : I) : orbitSections ρ A i →ₗ[k] stabilizerFixed ρ A i where
  toFun f := ⟨f.val i, eval_mem ρ A f.property.1 i⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem eval_injective (i : I) : Function.Injective (eval ρ A i) := by
  intro f f' he
  have hi : f.val i = f'.val i := congrArg Subtype.val he
  apply Subtype.ext
  funext j
  by_cases h : j ∈ MulAction.orbit G i
  · obtain ⟨g, rfl⟩ := h
    rw [f.property.1.2, f'.property.1.2, hi]
  · rw [f.property.2 j h, f'.property.2 j h]

/-- Restriction to one component identifies the two invariant spaces. -/
def evalEquiv (hA : ∀ (g : G) (i : I) (x : M), x ∈ A i → ρ g x ∈ A (g • i))
    (i : I) : orbitSections ρ A i ≃ₗ[k] stabilizerFixed ρ A i :=
  LinearEquiv.ofBijective (eval ρ A i) ⟨eval_injective ρ A i, by
    rintro ⟨x, hx⟩
    obtain ⟨f, hf, he⟩ := exists_section ρ A hA i x hx
    exact ⟨⟨f, hf⟩, Subtype.ext he⟩⟩

theorem evalEquiv_apply (i : I) (f : orbitSections ρ A i) :
    (evalEquiv ρ A hA i f).val = f.val i := rfl

theorem evalEquiv_symm_transport (i : I) (x : stabilizerFixed ρ A i) (g : G) :
    ((evalEquiv ρ A hA i).symm x).val (g • i) = ρ g x.val := by
  have hi := congrArg Subtype.val ((evalEquiv ρ A hA i).apply_symm_apply x)
  rw [evalEquiv_apply] at hi
  rw [((evalEquiv ρ A hA i).symm x).property.1.2, hi]

theorem evalEquiv_symm_off_orbit (i : I) (x : stabilizerFixed ρ A i)
    (j : I) (hj : j ∉ MulAction.orbit G i) :
    ((evalEquiv ρ A hA i).symm x).val j = 0 :=
  ((evalEquiv ρ A hA i).symm x).property.2 j hj

include hA in
/-- The local vanishing statement used in the centralizer argument. -/
theorem stabilizerFixed_eq_bot (h : fixedSections ρ A = ⊥) (i : I) :
    stabilizerFixed ρ A i = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  obtain ⟨f, hf, he⟩ := exists_section ρ A hA i x hx
  have hzero : f = 0 := by
    have hm := hf.1
    rwa [h, Submodule.mem_bot] at hm
  rw [Submodule.mem_bot, ← he, hzero]
  rfl

include hA in
theorem fixedSections_eq_bot_iff (S : Set I)
    (hS : ∀ i : I, ∃ j ∈ S, ∃ g : G, g • j = i) :
    fixedSections ρ A = ⊥ ↔ ∀ j ∈ S, stabilizerFixed ρ A j = ⊥ := by
  constructor
  · exact fun h j _ => stabilizerFixed_eq_bot ρ A hA h j
  · intro h
    apply eq_bot_iff.mpr
    intro f hf
    rw [Submodule.mem_bot]
    funext i
    obtain ⟨j, hj, g, rfl⟩ := hS i
    have hz := eval_mem ρ A hf j
    rw [h j hj, Submodule.mem_bot] at hz
    rw [hf.2, hz, map_zero]
    rfl

variable [Fintype I]

/-- Uniqueness of finite component decompositions under independence. -/
theorem sum_injective (hind : iSupIndep A)
    {f t : I → M} (hf : ∀ i, f i ∈ A i) (ht : ∀ i, t i ∈ A i)
    (h : ∑ i, f i = ∑ i, t i) : f = t := by
  classical
  funext i
  apply sub_eq_zero.mp
  apply (Submodule.disjoint_def.mp (hind i)) _ ((A i).sub_mem (hf i) (ht i))
  have he : ∑ j, (f j - t j) = 0 := by rw [Finset.sum_sub_distrib, h, sub_self]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at he
  rw [eq_neg_of_add_eq_zero_left he]
  apply Submodule.neg_mem
  apply Submodule.sum_mem
  intro j hj
  exact Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem
    (Finset.mem_erase.mp hj).1 ((A j).sub_mem (hf j) (ht j)))

/-- Summing an equivariant tuple gives an invariant vector. -/
theorem sum_fixed {f : I → M} (hf : f ∈ fixedSections ρ A) (g : G) :
    ρ g (∑ i, f i) = ∑ i, f i := by
  rw [map_sum]
  exact Fintype.sum_equiv (MulAction.toPerm g) _ _ (fun i => (hf.2 g i).symm)

include hA in
/-- The component decomposition of a fixed vector is equivariant, and unique
even among all decompositions with components in the prescribed summands. -/
theorem fixed_decomposition (hind : iSupIndep A) (hfull : iSup A = ⊤)
    (x : M) (hx : ∀ g : G, ρ g x = x) :
    ∃! f : I → M, f ∈ fixedSections ρ A ∧ ∑ i, f i = x := by
  classical
  have hm : x ∈ iSup A := by rw [hfull]; trivial
  obtain ⟨f, hf, hs⟩ := (Submodule.mem_iSup_iff_exists_finsupp A x).mp hm
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hs
  have he : (⇑f : I → M) ∈ fixedSections ρ A := by
    refine ⟨hf, ?_⟩
    intro g
    have hu : (fun i => f (g • i)) = fun i => ρ g (f i) := by
      refine sum_injective (fun i => A (g • i)) ?_ (fun i => hf _) (fun i => hA g i _ (hf i)) ?_
      · exact hind.comp (MulAction.toPerm g).injective
      · change ∑ i, f (MulAction.toPerm g i) = ∑ i, ρ g (f i)
        rw [Equiv.sum_comp, ← map_sum (ρ g), hs, hx]
    exact congrFun hu
  refine ⟨f, ⟨he, hs⟩, ?_⟩
  rintro t ⟨ht, hsum⟩
  exact sum_injective A hind ht.1 hf (hsum.trans hs.symm)

include hA in
/-- In a finite internal direct sum the ambient fixed vectors vanish exactly
when the fixed vectors of the stabilizers vanish on orbit representatives. -/
theorem invariant_vanishing_iff
    (hind : iSupIndep A) (hfull : iSup A = ⊤)
    (S : Set I) (hS : ∀ i : I, ∃ j ∈ S, ∃ g : G, g • j = i) :
    (∀ x : M, (∀ g : G, ρ g x = x) → x = 0) ↔
      ∀ j ∈ S, stabilizerFixed ρ A j = ⊥ := by
  classical
  rw [← fixedSections_eq_bot_iff ρ A hA S hS]
  constructor
  · intro h
    apply eq_bot_iff.mpr
    intro f hf
    rw [Submodule.mem_bot]
    apply sum_injective A hind hf.1 (fun i => (A i).zero_mem)
    simp only [Finset.sum_const_zero]
    exact h _ (sum_fixed ρ A hf)
  · intro h x hx
    obtain ⟨f, ⟨hf, hsum⟩, _⟩ := fixed_decomposition ρ A hA hind hfull x hx
    rw [h, Submodule.mem_bot] at hf
    rw [← hsum, hf]
    simp

end Liuxiv.OrbitInvariantTransport
end
