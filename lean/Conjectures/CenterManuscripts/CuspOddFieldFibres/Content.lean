import Mathlib
import Conjectures.CenterManuscripts.CuspOddFieldFibres.Irred

/-! Content lemma: if c times a primitive integer polynomial has coefficients in a subring,
then c lies in the subring.  Primitivity of F and its powers. -/

open Polynomial

namespace COF
noncomputable section

theorem content_mem {K : Type*} [Field K] (S : Subring K) (c : K) (h : ℤ[X])
    (hp : h.IsPrimitive) (hc : ∀ j, c * (h.coeff j : K) ∈ S) : c ∈ S := by
  let J : Ideal ℤ :=
    { carrier := {z | c * (z : K) ∈ S}, add_mem' := by
        intro a b ha hb
        simp only [Set.mem_setOf_eq, Int.cast_add, mul_add] at *
        exact S.add_mem ha hb
      zero_mem' := by simp
      smul_mem' := by
        intro a b hb
        simp only [Set.mem_setOf_eq, smul_eq_mul, Int.cast_mul] at *
        rw [mul_left_comm]
        exact S.mul_mem (intCast_mem S a) hb }
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal J).principal
  have hgJ : g ∈ J := by rw [hg]; exact Submodule.mem_span_singleton_self g
  have hdiv : ∀ j, g ∣ h.coeff j := by
    intro j
    have : h.coeff j ∈ J := hc j
    rw [hg, Submodule.mem_span_singleton] at this
    obtain ⟨a, ha⟩ := this
    exact ⟨a, by rw [← ha, smul_eq_mul, mul_comm]⟩
  have hu : IsUnit g := hp g (C_dvd_iff_dvd_coeff _ _ |>.mpr hdiv)
  have hg' : c * (g : K) ∈ S := hgJ
  rcases Int.isUnit_iff.mp hu with h1 | h1
  · rw [h1] at hg'; simpa using hg'
  · rw [h1] at hg'
    have := S.neg_mem hg'
    simpa using this

theorem prod_primitive {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) (hf : ∀ i ∈ s, (f i).IsPrimitive) :
    (∏ i ∈ s, f i).IsPrimitive := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isPrimitive_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem FF_primitive (m : ℕ) : (FF m).IsPrimitive := by
  unfold FF
  exact (gg_primitive m).mul (prod_primitive _ _ fun i _ => ff_primitive m i.val (by omega))

theorem pow_primitive (p : ℤ[X]) (hp : p.IsPrimitive) (n : ℕ) : (p ^ n).IsPrimitive := by
  induction n with
  | zero => simp [isPrimitive_one]
  | succ k ih => rw [pow_succ]; exact ih.mul hp

end
end COF
