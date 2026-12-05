import Mathlib

/-!
# Erdős Problem 261 (first question)

*References:*
- [erdosproblems.com/261](https://www.erdosproblems.com/261)
- [BoLo90] Borwein, P. and Loring, T. A., *Some questions of Erdős and Graham on numbers of the
  form `∑ g_n / 2^{g_n}`*, Math. Comp. (1990), 377–394.
- [Er88c] Erdős, P., *On the irrationality of certain series: problems and results*,
  New advances in transcendence theory (Durham, 1986) (1988), 102–109.

The first question asks whether infinitely many positive integers `n` admit distinct positive
integers `a_1, …, a_t` (`t ≥ 2`) with
`n / 2^n = ∑_{k=1}^t a_k / 2^{a_k}`.
The answer is yes, via the Borwein–Loring construction.  The second and third questions of
Erdős #261 are not part of this target.
-/

open scoped BigOperators

namespace Erdos261

/-- A natural number `n` has property `Erdos261Prop` if there exist `t ≥ 2` and pairwise
distinct positive integers `a_1, …, a_t` such that
`n / 2^n = ∑_{k=1}^t a_k / 2^{a_k}`. -/
def Erdos261Prop (n : ℕ) : Prop :=
  ∃ t : ℕ, 2 ≤ t ∧ ∃ a : Fin t → ℕ, Function.Injective a ∧
    (∀ k, 1 ≤ a k) ∧
    (n : ℝ) / (2 : ℝ) ^ n = ∑ k, (a k : ℝ) / (2 : ℝ) ^ (a k)

/-- The finite geometric identity behind the Borwein–Loring construction. -/
lemma e261_geo (n m : ℕ) :
    ∑ k ∈ Finset.range m, ((n + 1 + k : ℕ) : ℝ) / 2 ^ (n + 1 + k) =
      (n + 2) / 2 ^ n - (n + m + 2) / 2 ^ (n + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    rw [show n + 1 + m = n + m + 1 by ring, pow_succ]
    field_simp
    ring

/-- `m + 2 ≤ 2^(m+1)`, used to keep the constructed index positive. -/
lemma e261_pow (m : ℕ) : m + 2 ≤ 2 ^ (m + 1) := by
  induction m with
  | zero => norm_num
  | succ m ih => rw [pow_succ]; omega

/-- The Borwein–Loring construction gives the required property for every `m ≥ 2`. -/
lemma e261_prop (m : ℕ) (hm : 2 ≤ m) : Erdos261Prop (2 ^ (m + 1) - m - 2) := by
  set n := 2 ^ (m + 1) - m - 2 with hn
  have hn' : n + m + 2 = 2 ^ (m + 1) := by have := e261_pow m; omega
  refine ⟨m, hm, fun i => n + 1 + i, ?_, ?_, ?_⟩
  · intro i j h
    exact Fin.ext (by simpa using h)
  · intro i
    show 1 ≤ n + 1 + (i : ℕ)
    omega
  · rw [Fin.sum_univ_eq_sum_range (fun i => ((n + 1 + i : ℕ) : ℝ) / 2 ^ (n + 1 + i)) m,
      e261_geo]
    have hq : ((n : ℝ) + m + 2) = 2 ^ (m + 1) := by exact_mod_cast hn'
    rw [hq, pow_add]
    field_simp
    ring

end Erdos261

/-- The first question of Erdős #261 has a positive answer: infinitely many positive integers
`n` admit the required representation. -/
theorem Conjectures.Erdos.P261 :
    {n : ℕ | 0 < n ∧ Erdos261.Erdos261Prop n}.Infinite := by
  have hmono : StrictMono (fun m : ℕ => 2 ^ (m + 3) - (m + 2) - 2) := by
    apply strictMono_nat_of_lt_succ
    intro m
    have h1 := Erdos261.e261_pow (m + 2)
    rw [show m + 2 + 1 = m + 3 by ring] at h1
    have h2 : 2 ^ (m + 1 + 3) = 2 * 2 ^ (m + 3) := by ring
    show 2 ^ (m + 3) - (m + 2) - 2 < 2 ^ (m + 1 + 3) - (m + 1 + 2) - 2
    omega
  refine Set.infinite_of_injective_forall_mem hmono.injective (fun m => ⟨?_, ?_⟩)
  · have h1 := Erdos261.e261_pow (m + 2)
    rw [show m + 2 + 1 = m + 3 by ring] at h1
    have h2 : 2 ^ (m + 3) = 2 * 2 ^ (m + 2) := by ring
    have h3 := Erdos261.e261_pow (m + 1)
    rw [show m + 1 + 1 = m + 2 by ring] at h3
    show 0 < 2 ^ (m + 3) - (m + 2) - 2
    omega
  · have := Erdos261.e261_prop (m + 2) (by omega)
    simpa [show m + 2 + 1 = m + 3 by ring] using this
