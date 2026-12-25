import Mathlib.Algebra.Module.NatInt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs

namespace OEIS.A060748

/-- Independent images under a map into an `𝔽₂`-vector space certify integral
independence in an abelian group whose doubling map has trivial kernel. -/
theorem linearIndependent_int_of_independent_mod_two
    {I A V : Type*} [Fintype I] [AddCommGroup A] [AddCommGroup V] [Module (ZMod 2) V]
    (P : I → A) (f : A →+ V) (h2 : ∀ a : A, (2 : ℤ) • a = 0 → a = 0)
    (hf : LinearIndependent (ZMod 2) (fun i => f (P i))) : LinearIndependent ℤ P := by
  have bounded (N : ℕ) : ∀ a : I → ℤ, (∀ i, (a i).natAbs ≤ N) →
      (∑ i, a i • P i) = 0 → ∀ i, a i = 0 := by
    refine Nat.strong_induction_on N ?_
    intro n ih a ha hsum
    by_cases hn : n = 0
    · intro i
      have hi := ha i
      rw [hn, Nat.le_zero, Int.natAbs_eq_zero] at hi
      exact hi
    have hsumMod : (∑ i, (a i : ZMod 2) • f (P i)) = 0 := by
      simpa only [map_sum, map_zsmul, map_zero, Int.cast_smul_eq_zsmul]
        using congrArg f hsum
    have hdiv (i : I) : (2 : ℤ) ∣ a i :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (a i) 2).mp
        (Fintype.linearIndependent_iff.mp hf _ hsumMod i)
    choose b hb using hdiv
    have hsumHalf : (∑ i, b i • P i) = 0 := by
      apply h2
      simpa only [Finset.smul_sum, ← mul_smul, ← hb] using hsum
    have hsmaller (i : I) : (b i).natAbs ≤ n / 2 := by
      have hi := ha i
      rw [hb i, Int.natAbs_mul] at hi
      change 2 * (b i).natAbs ≤ n at hi
      omega
    intro i
    rw [hb i, ih (n / 2) (by omega) b hsmaller hsumHalf i, mul_zero]
  refine Fintype.linearIndependent_iff.mpr fun a ha =>
    bounded (∑ i, (a i).natAbs) a (fun i => ?_) ha
  exact Finset.single_le_sum (f := fun j : I => (a j).natAbs) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)

end OEIS.A060748

#print axioms OEIS.A060748.linearIndependent_int_of_independent_mod_two
