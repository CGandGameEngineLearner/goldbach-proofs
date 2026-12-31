import Mathlib
open Polynomial
open scoped IntermediateField.algebraAdjoinAdjoin
namespace GD
variable {K M : Type} [Field K] [Field M] [Algebra K M]

lemma int_mem (A : Subalgebra K M) {x : M} (hx : x ∈ A) : IsIntegral A x :=
  isIntegral_algebraMap (x := (⟨x,hx⟩ : A)) (A := M)

set_option maxHeartbeats 400000 in
theorem grade_indep (s a : M) (hs : s ≠ 0)
    (V : Submodule K M) (hV : ∀ x ∈ V, IsIntegral (Algebra.adjoin K {s}) (a*x))
    (hz : ∀ x ∈ V, IsIntegral (Algebra.adjoin K {s}) ((s⁻¹*a)*x) → x = 0)
    {ι : Type} (b : ι → M) (hb : ∀ i, b i ∈ V) (hi : LinearIndependent K b) :
    LinearIndependent (Algebra.adjoin K {s}) b := by
  classical
  let B := Algebra.adjoin K ({s} : Set M)
  rw [linearIndependent_iff']
  intro S c h
  have hz' (p : ι → K[X]) (hp : ∑ i ∈ S, aeval s (p i) * b i = 0) :
      ∀ i ∈ S, (p i).coeff 0 = 0 := by
    let x := ∑ i ∈ S, (p i).coeff 0 • b i
    let w := ∑ i ∈ S, aeval s (p i).divX * b i
    have hw : IsIntegral B (a*w) := by
      unfold w
      rw [Finset.mul_sum]
      apply IsIntegral.sum
      intro i _
      rw [mul_left_comm]
      exact (int_mem B (aeval_mem_adjoin_singleton K s)).mul (hV _ (hb i))
    have he : s*w+x=0 := by
      unfold w x
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← hp]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← mul_assoc, Algebra.smul_def, ← add_mul]
      have e := congrArg (aeval s) (X_mul_divX_add (p i))
      rw [map_add,map_mul,aeval_X,aeval_C] at e
      rw [e]
    have hx : x = 0 := by
      apply hz
      · exact V.sum_mem fun i _ => V.smul_mem _ (hb i)
      · have hxx : x = -(s*w) := eq_neg_of_add_eq_zero_right he
        have hax : s⁻¹*a*x = -(a*w) := by
          rw [hxx,mul_neg,← mul_assoc,mul_comm _ s,← mul_assoc,mul_inv_cancel₀ hs,one_mul]
        rw [hax]
        exact hw.neg
    exact linearIndependent_iff'.mp hi S (fun i => (p i).coeff 0) hx
  have hall (n : ℕ) (p : ι → K[X]) (hp : ∑ i ∈ S, aeval s (p i) * b i = 0) :
      ∀ i ∈ S, (p i).coeff n = 0 := by
    induction n generalizing p with
    | zero => exact hz' p hp
    | succ n ih =>
      have hp' : ∑ i ∈ S, aeval s (p i).divX * b i = 0 := by
        apply (mul_left_cancel₀ hs)
        rw [mul_zero,Finset.mul_sum,← hp]
        refine Finset.sum_congr rfl fun i hi' => ?_
        have e := congrArg (aeval s) (X_mul_divX_add (p i))
        rw [hz' p hp i hi',map_zero,add_zero,map_mul,aeval_X] at e
        rw [← mul_assoc,e]
      intro i hi'
      simpa only [coeff_divX] using ih (fun j => (p j).divX) hp' i hi'
  have hex (i : ι) : ∃ p : K[X], aeval s p = (c i).val :=
    (le_of_eq (Algebra.adjoin_singleton_eq_range_aeval K s)) (c i).property
  choose p hp using hex
  have he : ∑ i ∈ S, aeval s (p i) * b i = 0 := by
    simp only [hp]
    exact h
  intro i hi'
  have hp0 : p i = 0 := Polynomial.ext (fun n => by rw [hall n p he i hi',coeff_zero])
  apply Subtype.ext
  rw [← hp,hp0,map_zero]
  rfl

theorem grade_finite (s a : M) (hs : s ≠ 0)
    [FiniteDimensional (IntermediateField.adjoin K {s}) M]
    (V : Submodule K M) (hV : ∀ x ∈ V, IsIntegral (Algebra.adjoin K {s}) (a*x))
    (hz : ∀ x ∈ V, IsIntegral (Algebra.adjoin K {s}) ((s⁻¹*a)*x) → x = 0) :
    FiniteDimensional K V := by
  let b := Module.Free.chooseBasis K V
  have hi := b.linearIndependent.map' V.subtype (Submodule.ker_subtype V)
  have h := grade_indep s a hs V hV hz _ (fun i => (b i).property) hi
  have h' := (LinearIndependent.iff_fractionRing (Algebra.adjoin K {s})
    (IntermediateField.adjoin K {s})).mp h
  haveI := h'.finite
  exact Module.Finite.of_basis b

end GD
