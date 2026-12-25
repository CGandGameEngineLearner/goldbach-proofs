import Mathlib
import Conjectures.Bsd.ClosureUpperAirSqvfV1

namespace Conjectures.Bsd.UpperSvVfForgeBoughsAux

open Conjectures.Bsd.UpperAirSqVfV1.VfForge

theorem range_sum {K S : Type*} [Field K] [Fintype S] [DecidableEq S]
    (M : RowHtModel K S) (h : ℝ) (hh : 0 ≤ h) :
    ∀ (n a : ℕ) (F : ℕ → Matrix S S K),
      (∀ i, i < 2 ^ n → M.Integral (F (a + i)) ∧ M.rowHt (F (a + i)) ≤ h) →
      M.Integral (∑ i ∈ Finset.range (2 ^ n), F (a + i)) ∧
        M.rowHt (∑ i ∈ Finset.range (2 ^ n), F (a + i)) ≤ h + (n : ℝ) := by
  intro n
  induction n with
  | zero =>
    intro a F hF
    have := hF 0 (by simp)
    simpa using this
  | succ n ih =>
    intro a F hF
    have e : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    rw [e, Finset.sum_range_add]
    have h1 := ih a F (fun i hi => hF i (by omega))
    have h2 := ih (a + 2 ^ n) F (fun i hi => by
      have := hF (2 ^ n + i) (by omega)
      simpa [Nat.add_assoc] using this)
    have h2' : M.Integral (∑ i ∈ Finset.range (2 ^ n), F (a + (2 ^ n + i))) ∧
        M.rowHt (∑ i ∈ Finset.range (2 ^ n), F (a + (2 ^ n + i))) ≤ h + (n : ℝ) := by
      simpa [Nat.add_assoc] using h2
    refine ⟨M.integral_add _ _ h1.1 h2'.1, ?_⟩
    refine le_trans (M.rowHt_add _ _) ?_
    have := max_le h1.2 h2'.2
    push_cast
    linarith

theorem prod_int {K S : Type*} [Field K] [Fintype S] [DecidableEq S]
    (M : RowHtModel K S) :
    ∀ (m : ℕ) (g : Fin m → Matrix S S K),
      (∀ i, M.Integral (g i)) → M.Integral ((List.ofFn g).prod) := by
  intro m
  induction m with
  | zero => intro g _; simpa using M.integral_one
  | succ m ih =>
    intro g hg
    rw [List.ofFn_succ, List.prod_cons]
    exact M.integral_mul _ _ (hg 0) (ih _ (fun i => hg _))

end Conjectures.Bsd.UpperSvVfForgeBoughsAux

open Conjectures.Bsd.UpperAirSqVfV1.VfForge in
theorem Conjectures.Bsd.UpperSvVfForgeBoughs : (Conjectures.Bsd.UpperAirSqVfV1.VfForge.SvVfForgeBoughs) := by
  refine ⟨?_, ?_⟩
  · intro K S _ _ _ M n f h hh hf
    let F : ℕ → Matrix S S K := fun i => if hi : i < 2 ^ n then f ⟨i, hi⟩ else 0
    have eq : (∑ i : Fin (2 ^ n), f i) = ∑ i ∈ Finset.range (2 ^ n), F (0 + i) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => F (0 + i))]
      refine Finset.sum_congr rfl ?_
      intro i _
      simp [F, i.isLt]
    rw [eq]
    refine Conjectures.Bsd.UpperSvVfForgeBoughsAux.range_sum M h hh n 0 F ?_
    intro i hi
    have := hf ⟨i, hi⟩
    simpa [F, hi] using this
  · intro K S _ _ _ M m g hg
    exact Conjectures.Bsd.UpperSvVfForgeBoughsAux.prod_int M m g hg
