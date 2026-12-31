import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.BigOperators.Group.Finset.Basic


noncomputable section
namespace LFInfra.StratifiedSixFunctors
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem gradedSesTraceTruncationAdditivity : (∀ (K : Type) [Field K] (A B C : ℤ → Type)
  [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)] [∀ i, AddCommGroup (C i)]
  [∀ i, Module K (A i)] [∀ i, Module K (B i)] [∀ i, Module K (C i)]
  [∀ i, FiniteDimensional K (A i)] [∀ i, FiniteDimensional K (B i)]
  [∀ i, FiniteDimensional K (C i)]
  (u : ∀ i, A i →ₗ[K] B i) (p : ∀ i, B i →ₗ[K] C i)
  (a : ∀ i, Module.End K (A i)) (b : ∀ i, Module.End K (B i))
  (c : ∀ i, Module.End K (C i)) (D S T U : Finset ℤ) (r : ℕ),
  (∀ i, Function.Injective (u i) ∧ LinearMap.range (u i) = LinearMap.ker (p i) ∧
    Function.Surjective (p i)) →
  (∀ i, (b i).comp (u i) = (u i).comp (a i) ∧ (p i).comp (b i) = (c i).comp (p i)) →
  (∀ i ∉ D, Subsingleton (B i)) → D ⊆ S → D ⊆ T → D ⊆ U →
  (∑ i ∈ T, (-1 : K) ^ i.natAbs * LinearMap.trace K (B i) (b i ^ r)) =
  (∑ i ∈ S, (-1 : K) ^ i.natAbs * LinearMap.trace K (A i) (a i ^ r)) +
  (∑ i ∈ U, (-1 : K) ^ i.natAbs * LinearMap.trace K (C i) (c i ^ r))) := by
  classical
  intro K _ A B C _ _ _ _ _ _ _ _ _ u p a b c D S T U r h e hD hS hT hU
  have za (i) (hi : i ∉ D) : Subsingleton (A i) := by
    let := hD i hi
    exact ⟨fun x y => (h i).1 (Subsingleton.elim _ _)⟩
  have zc (i) (hi : i ∉ D) : Subsingleton (C i) := by
    let := hD i hi
    constructor
    intro x y
    obtain ⟨v,rfl⟩ := (h i).2.2 x
    obtain ⟨w,rfl⟩ := (h i).2.2 y
    rw [Subsingleton.elim v w]
  have sub (M : ℤ → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
      [∀ i, FiniteDimensional K (M i)] (f : ∀ i, Module.End K (M i)) (V : Finset ℤ)
      (hv : D ⊆ V) (hz : ∀ i ∉ D, Subsingleton (M i)) :
      (∑ i ∈ D, (-1 : K) ^ i.natAbs * LinearMap.trace K (M i) (f i ^ r)) =
      (∑ i ∈ V, (-1 : K) ^ i.natAbs * LinearMap.trace K (M i) (f i ^ r)) := by
    apply Finset.sum_subset hv
    intro i _ hi
    let := hz i hi
    rw [show f i ^ r = 0 from Subsingleton.elim _ _, map_zero, mul_zero]
  rw [← sub B b T hT hD, ← sub A a S hS za, ← sub C c U hU zc, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_add]
  congr 1
  obtain ⟨hu, hk, hp⟩ := h i
  obtain ⟨t,ht⟩ := (p i).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  obtain ⟨v,hv⟩ := (u i).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hu)
  have ht' (x) : p i (t x) = x := LinearMap.congr_fun ht x
  have hv' (x) : v (u i x) = x := LinearMap.congr_fun hv x
  let w := v.comp (LinearMap.id - t.comp (p i))
  have split (x) : u i (w x) = x - t (p i x) := by
    change u i (v (x - t (p i x))) = _
    have hx : x - t (p i x) ∈ LinearMap.range (u i) := by
      rw [hk,LinearMap.mem_ker,map_sub,ht',sub_self]
    obtain ⟨z,hz⟩ := hx
    rw [← hz,hv']
  have wu (x) : w (u i x) = x := by
    apply hu
    have hx : u i x ∈ LinearMap.range (u i) := ⟨_,rfl⟩
    rw [hk,LinearMap.mem_ker] at hx
    rw [split,hx,map_zero,sub_zero]
  have bp : ∀ n : ℕ, (∀ x, (b i ^ n) (u i x) = u i ((a i ^ n) x)) ∧
      (∀ x, p i ((b i ^ n) x) = (c i ^ n) (p i x)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      constructor
      · intro x
        rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,ih.1]
        exact LinearMap.congr_fun (e i).1 _
      · intro x
        rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,← ih.2]
        exact LinearMap.congr_fun (e i).2 _
  have dec : b i ^ r = ((b i ^ r).comp (u i)).comp w +
      ((b i ^ r).comp t).comp (p i) := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.add_apply,LinearMap.comp_apply,split,map_sub,sub_add_cancel]
  rw [dec,map_add,LinearMap.trace_comp_comm',LinearMap.trace_comp_comm' (p i)]
  congr 1
  · apply congrArg (LinearMap.trace K (A i))
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply,(bp r).1,wu]
  · apply congrArg (LinearMap.trace K (C i))
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply,(bp r).2,ht']

end LFInfra.StratifiedSixFunctors
