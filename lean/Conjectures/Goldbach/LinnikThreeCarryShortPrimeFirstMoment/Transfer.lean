import Mathlib

/-!
# Transfer for the short prime first moment

The frozen target `Target` asks for a first moment lower bound for the
prime pair weight `R` over the three-carry shifts `d e = 2^(e 0 + 1) + 2^e 1 + 2^e 2`.

This module shows that `Target` implies `ShortPrimeFirstMoment`: for every
sufficiently large even `N` there is a single three-power shift, bounded by the
same exponent range, with `R (N - h) >= c * N`.  That statement is the
quantitative form of the Linnik three-power existence theorem proved in
`Conjectures.Goldbach.LinnikThreeUnconditional`, which only supplies a nonzero
weight.  Hence `Target` is at least as strong as that open quantitative
strengthening, and no unconditional proof of `Target` follows from the existing
verified three-power chain.

The argument is a pure averaging step.  If every shift carried a weight below
`c * N`, then the filtered sum would be below `card * c * N`, and the cardinality
of the filtered index set is at most `L ^ 3`.  This contradicts the lower bound
`c * N * L ^ 3` of the frozen target.  No lower estimate on the size of the
filtered set, and no information about the individual weights, is required.
-/

namespace Conjectures.Goldbach.LinnikThreeCarryShortPrimeFirstMoment

open Finset

/-- The prime weight used by the frozen statement. -/
noncomputable def w : ℕ → ℝ := fun p => if p.Prime then Real.log (p : ℝ) else 0

/-- The weighted number of prime representations of `m`. -/
noncomputable def R : ℕ → ℝ := fun m => ∑ p ∈ Finset.range (m + 1), w p * w (m - p)

/-- The three-carry shift. -/
noncomputable def d : (Fin 3 → ℕ) → ℕ := fun e => 2 * 2 ^ (e 0) + 2 ^ (e 1) + 2 ^ (e 2)

/-- The frozen target of L-goldbach-linnik-three-carry-short-prime-first-moment. -/
def Target : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 65536 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
    let L := Nat.log 2 N / 4
    let A := Fintype.piFinset (fun _ : Fin 3 => Finset.Icc 1 L)
    c * (N : ℝ) * (L : ℝ) ^ 3 ≤ ∑ e ∈ A.filter (fun e => d e + 4 ≤ N), R (N - d e)

/-- The quantitative three-power first moment: a single shift carries the
weight `c * N`, not merely a nonzero weight. -/
def ShortPrimeFirstMoment : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    ∃ a : Fin 3 → ℕ, (∀ i, a i ≤ Nat.log 2 N / 4) ∧
      c * (N : ℝ) ≤ R (N - ∑ i : Fin 3, 2 ^ (a i + 1))

theorem one_le_log_div_four {N : ℕ} (hN : 65536 ≤ N) : 1 ≤ Nat.log 2 N / 4 := by
  have h4 : 2 ^ 4 ≤ N := by
    calc 2 ^ 4 = 16 := by norm_num
      _ ≤ 65536 := by norm_num
      _ ≤ N := hN
  have hlog : 4 ≤ Nat.log 2 N := by
    have hm := Nat.log_mono (b := 2) (c := 2) (m := 2 ^ 4) (n := N) (by omega) (by omega) h4
    rwa [Nat.log_pow (by omega)] at hm
  omega

theorem d_eq_sum (e : Fin 3 → ℕ) (h1 : 1 ≤ e 1) (h2 : 1 ≤ e 2) :
    d e = ∑ i : Fin 3, 2 ^ ((![e 0, e 1 - 1, e 2 - 1]) i + 1) := by
  rw [Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  unfold d
  have g1 : e 1 - 1 + 1 = e 1 := Nat.sub_add_cancel h1
  have g2 : e 2 - 1 + 1 = e 2 := Nat.sub_add_cancel h2
  rw [g1, g2, pow_succ]
  ring

/-- Main transfer: the frozen target implies the quantitative three-power
first moment. -/
theorem shortPrimeFirstMoment_of_target (h : Target) : ShortPrimeFirstMoment := by
  obtain ⟨c, hc, N₀, _, hT⟩ := h
  refine ⟨c, hc, max N₀ 65536, fun N hN he => ?_⟩
  have hN' : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hbig : 65536 ≤ N := le_trans (le_max_right _ _) hN
  have hL : 1 ≤ Nat.log 2 N / 4 := one_le_log_div_four hbig
  have hsum := hT N hN' he
  dsimp only at hsum
  let L := Nat.log 2 N / 4
  let A := Fintype.piFinset (fun _ : Fin 3 => Finset.Icc 1 L)
  let A' := A.filter (fun e => d e + 4 ≤ N)
  have hcard : (A'.card : ℝ) ≤ (L : ℝ) ^ 3 := by
    have h1 : A'.card ≤ A.card := card_filter_le _ _
    have h2 : A.card = L ^ 3 := by
      rw [Fintype.card_piFinset_const]
      simp [Nat.card_Icc]
    have h3 : (A'.card : ℝ) ≤ ((L ^ 3 : ℕ) : ℝ) := by exact_mod_cast (h1.trans_eq h2)
    simpa using h3
  have hne : A'.Nonempty := by
    refine ⟨fun _ => 1, mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Fintype.mem_piFinset.mpr (fun _ => mem_Icc.mpr ⟨le_rfl, hL⟩)
    · show d (fun _ => 1) + 4 ≤ N
      have hd : d (fun _ => 1) = 8 := by dsimp [d]
      omega
  have key : ∃ e ∈ A', c * (N : ℝ) ≤ R (N - d e) := by
    by_contra hno
    simp only [not_exists, not_and, not_le] at hno
    have hlt : ∑ e ∈ A', R (N - d e) < ∑ _e ∈ A', c * (N : ℝ) :=
      Finset.sum_lt_sum_of_nonempty hne (fun e he => hno e he)
    rw [sum_const, nsmul_eq_mul] at hlt
    have hle : (A'.card : ℝ) * (c * (N : ℝ)) ≤ (L : ℝ) ^ 3 * (c * (N : ℝ)) := by
      have hN0 : (0 : ℝ) ≤ c * (N : ℝ) := by positivity
      nlinarith
    have heq : c * (N : ℝ) * (L : ℝ) ^ 3 = (L : ℝ) ^ 3 * (c * (N : ℝ)) := by ring
    linarith
  obtain ⟨e, he, hkey⟩ := key
  have heA : e ∈ A := (mem_filter.mp he).1
  have hmem := Fintype.mem_piFinset.mp heA
  have hbox : ∀ i : Fin 3, 1 ≤ e i ∧ e i ≤ L := fun i => mem_Icc.mp (hmem i)
  refine ⟨![e 0, e 1 - 1, e 2 - 1], ?_, ?_⟩
  · intro i
    fin_cases i
    · simp
      exact (hbox 0).2
    · simp
      have hb := hbox 1
      omega
    · simp
      have hb := hbox 2
      omega
  · rw [← d_eq_sum e (hbox 1).1 (hbox 2).1]
    exact hkey

end Conjectures.Goldbach.LinnikThreeCarryShortPrimeFirstMoment
