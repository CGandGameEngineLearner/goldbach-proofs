import Mathlib

/-!
# Cut `L-goldbach-cut-dd1f82384598b22fe4c76116`

Uniform upper bound for the four-class truncated singular series product.

The product runs over the primes `p` with `5 ≤ p < x1` and has the factor

  `(1 - ν_p / p) / (1 - 1 / p) ^ 4`,   `ν_p = #[0, p - 2, x2 % p, (x2 + 2) % p]`.

Key observation (pure cardinality, no sieve or Goldbach input): the residue list always contains
the two *distinct* residues `0` and `p - 2` (they differ because `p ≥ 5`), so `ν_p ≥ 2` for every
factor.  Hence

  `1 - ν_p / p ≤ 1 - 2 / p ≤ (1 - 1 / p) ^ 2`,

and since the denominator `(1 - 1 / p) ^ 4` is positive,

  `(1 - ν_p / p) / (1 - 1 / p) ^ 4 ≤ 1 / (1 - 1 / p) ^ 2 = (p / (p - 1)) ^ 2`.

Dropping the primality condition only enlarges the product (every factor `(n / (n - 1)) ^ 2` is
`≥ 1` for `n ≥ 5`), and the full product telescopes:

  `∏ n ∈ Finset.Ico 5 P, n / (n - 1) = (P - 1) / 4`   for `P ≥ 5`,

so the singular product is at most `((x1 - 1) / 4) ^ 2 ≤ (x1 + 1) ^ 2`, and for `x1 ≤ 5` the
product is empty, hence `1 ≤ (x1 + 1) ^ 2`.  Multiplying by `27 / 2 ≥ 0` gives the statement.

Self-contained (Mathlib only); the estimate holds for every `x1` and `x2`, with no restriction.
Method adapted from the sibling cut proofs of the fleet (`L-goldbach-cut-caa79036b3edb1fa0b12563e`
style cardinality arguments), with the telescoping step proved here.
-/

namespace Conjectures.Cuts.Taskdd1f82384598b22fe4c76116_aux

private lemma tel : ∀ P : ℕ, 5 ≤ P →
    ∏ n ∈ Finset.Ico (5 : ℕ) P, ((n : ℝ) / ((n : ℝ) - 1)) = ((P : ℝ) - 1) / 4 := by
  intro P
  induction P with
  | zero => intro h; omega
  | succ P ih =>
    intro h
    by_cases hP : 5 ≤ P
    · have ih' := ih hP
      rw [Finset.prod_Ico_succ_top hP, ih']
      have hP1 : ((P : ℝ) - 1) ≠ 0 := by
        have : (5 : ℝ) ≤ P := by exact_mod_cast hP
        linarith
      have hP0 : (P : ℝ) ≠ 0 := by
        have : (5 : ℝ) ≤ P := by exact_mod_cast hP
        linarith
      push_cast
      field_simp
      ring
    · have h5 : P + 1 = 5 := by omega
      rw [h5]
      simp
      norm_num


private lemma prod_le_prod_of_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (h : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : 0 ≤ g a := le_trans hfa (h a (Finset.mem_insert_self a s))
    have h1 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have ih' := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have h2 : f a * ∏ i ∈ s, f i ≤ g a * ∏ i ∈ s, f i :=
      mul_le_mul_of_nonneg_right (h a (Finset.mem_insert_self a s)) h1
    have h3 : g a * ∏ i ∈ s, f i ≤ g a * ∏ i ∈ s, g i := mul_le_mul_of_nonneg_left ih' hga
    exact h2.trans h3

end Conjectures.Cuts.Taskdd1f82384598b22fe4c76116_aux

theorem Conjectures.Cuts.Taskdd1f82384598b22fe4c76116 :
    ∀ (x1 x2 : ℕ), (27 / 2 : ℝ) * ∏ x3 ∈ Finset.Ico (5 : ℕ) x1 with Nat.Prime x3, ((1 : ℝ) - ↑[(0 : ℕ), x3 - (2 : ℕ), x2 % x3, (x2 + (2 : ℕ)) % x3].toFinset.card / ↑x3) / ((1 : ℝ) - (1 : ℝ) / ↑x3) ^ (4 : ℕ) ≤ (27 / 2 : ℝ) * (↑x1 + (1 : ℝ)) ^ (2 : ℕ) := by
  intro x1 x2
  let F : ℕ → ℝ := fun p =>
    ((1 : ℝ) - ((↑([(0 : ℕ), p - (2 : ℕ), x2 % p, (x2 + (2 : ℕ)) % p].toFinset.card) : ℝ)) / (p : ℝ)) /
      ((1 : ℝ) - (1 : ℝ) / (p : ℝ)) ^ (4 : ℕ)
  let G : ℕ → ℝ := fun n => ((n : ℝ) / ((n : ℝ) - 1)) ^ (2 : ℕ)
  have hfac : ∀ p ∈ Finset.Ico (5 : ℕ) x1, Nat.Prime p → F p ≤ G p := by
    intro p hp hprime
    have hp5 : 5 ≤ p := by
      have := Finset.mem_Ico.mp hp
      omega
    have hpn : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
    have hppos : (0 : ℝ) < (p : ℝ) := by linarith
    have hne : (0 : ℕ) ≠ p - (2 : ℕ) := by omega
    have hcard2 : 2 ≤ [(0 : ℕ), p - (2 : ℕ), x2 % p, (x2 + (2 : ℕ)) % p].toFinset.card := by
      have hsub : ({0, p - (2 : ℕ)} : Finset ℕ) ⊆
          [(0 : ℕ), p - (2 : ℕ), x2 % p, (x2 + (2 : ℕ)) % p].toFinset := by
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl <;> simp
      calc 2 = ({0, p - (2 : ℕ)} : Finset ℕ).card := by rw [Finset.card_pair hne]
        _ ≤ _ := Finset.card_le_card hsub
    have hcard2r : (2 : ℝ) ≤ ((↑([(0 : ℕ), p - (2 : ℕ), x2 % p, (x2 + (2 : ℕ)) % p].toFinset.card) : ℕ) : ℝ) := by
      exact_mod_cast hcard2
    have hdiv : (2 : ℝ) / (p : ℝ) ≤
        ((↑([(0 : ℕ), p - (2 : ℕ), x2 % p, (x2 + (2 : ℕ)) % p].toFinset.card) : ℕ) : ℝ) / (p : ℝ) :=
      div_le_div_of_nonneg_right hcard2r (le_of_lt hppos)
    have hinv : (1 : ℝ) / (p : ℝ) ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) hpn
    have hu : (0 : ℝ) < 1 - (1 : ℝ) / (p : ℝ) := by linarith
    have hnum : (1 : ℝ) - ((↑([(0 : ℕ), p - (2 : ℕ), x2 % p, (x2 + (2 : ℕ)) % p].toFinset.card) : ℕ) : ℝ) / (p : ℝ) ≤
        ((1 : ℝ) - (1 : ℝ) / (p : ℝ)) ^ (2 : ℕ) := by
      have hsq : ((1 : ℝ) - (1 : ℝ) / (p : ℝ)) ^ (2 : ℕ) =
          1 - (2 : ℝ) / (p : ℝ) + ((1 : ℝ) / (p : ℝ)) ^ (2 : ℕ) := by ring
      rw [hsq]
      have hnn : (0 : ℝ) ≤ ((1 : ℝ) / (p : ℝ)) ^ (2 : ℕ) := by positivity
      linarith
    have hden : (0 : ℝ) < ((1 : ℝ) - (1 : ℝ) / (p : ℝ)) ^ (4 : ℕ) := by positivity
    have hstep : ((1 : ℝ) - ((↑([(0 : ℕ), p - (2 : ℕ), x2 % p, (x2 + (2 : ℕ)) % p].toFinset.card) : ℕ) : ℝ) / (p : ℝ)) /
        ((1 : ℝ) - (1 : ℝ) / (p : ℝ)) ^ (4 : ℕ) ≤
        ((1 : ℝ) - (1 : ℝ) / (p : ℝ)) ^ (2 : ℕ) / ((1 : ℝ) - (1 : ℝ) / (p : ℝ)) ^ (4 : ℕ) :=
      div_le_div_of_nonneg_right hnum (le_of_lt hden)
    have heq : ((1 : ℝ) - (1 : ℝ) / (p : ℝ)) ^ (2 : ℕ) / ((1 : ℝ) - (1 : ℝ) / (p : ℝ)) ^ (4 : ℕ) =
        ((p : ℝ) / ((p : ℝ) - 1)) ^ (2 : ℕ) := by
      have hP1 : ((p : ℝ) - 1) ≠ 0 := by linarith
      have hP0 : (p : ℝ) ≠ 0 := by linarith
      have hbase : (1 : ℝ) - (1 : ℝ) / (p : ℝ) = ((p : ℝ) - 1) / (p : ℝ) := by
        field_simp [hP0]
      rw [hbase]
      field_simp [hP0, hP1]
    dsimp only [F, G]
    exact hstep.trans (le_of_eq heq)
  have hG1 : ∀ n ∈ Finset.Ico (5 : ℕ) x1, 1 ≤ G n := by
    intro n hn
    have hn5 : 5 ≤ n := by
      have := Finset.mem_Ico.mp hn
      omega
    have hnr : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn5
    have h1 : (1 : ℝ) ≤ (n : ℝ) / ((n : ℝ) - 1) := by
      rw [one_le_div (by linarith)]
      linarith
    have hnn : (0 : ℝ) ≤ (n : ℝ) / ((n : ℝ) - 1) := by
      have : (0 : ℝ) < (n : ℝ) / ((n : ℝ) - 1) := div_pos (by linarith) (by linarith)
      linarith
    dsimp only [G]
    nlinarith
  have hF0 : ∀ p ∈ Finset.Ico (5 : ℕ) x1, Nat.Prime p → 0 ≤ F p := by
    intro p hp hprime
    have hp5 : 5 ≤ p := by
      have := Finset.mem_Ico.mp hp
      omega
    have hpn : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
    have hcard4 : [(0 : ℕ), p - (2 : ℕ), x2 % p, (x2 + (2 : ℕ)) % p].toFinset.card ≤ 4 := by
      have := List.toFinset_card_le [(0 : ℕ), p - (2 : ℕ), x2 % p, (x2 + (2 : ℕ)) % p]
      simpa using this
    have hcard4r : ((↑([(0 : ℕ), p - (2 : ℕ), x2 % p, (x2 + (2 : ℕ)) % p].toFinset.card) : ℕ) : ℝ) ≤ 4 := by
      exact_mod_cast hcard4
    have hnum0 : 0 ≤ (1 : ℝ) - ((↑([(0 : ℕ), p - (2 : ℕ), x2 % p, (x2 + (2 : ℕ)) % p].toFinset.card) : ℕ) : ℝ) / (p : ℝ) := by
      have hdiv4 : ((↑([(0 : ℕ), p - (2 : ℕ), x2 % p, (x2 + (2 : ℕ)) % p].toFinset.card) : ℕ) : ℝ) / (p : ℝ) ≤
          (4 : ℝ) / (p : ℝ) := div_le_div_of_nonneg_right hcard4r (by linarith)
      have h4 : (4 : ℝ) / (p : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
    dsimp only [F]
    exact div_nonneg hnum0 (by positivity)
  have hprod : ∏ p ∈ (Finset.Ico (5 : ℕ) x1).filter Nat.Prime, F p ≤
      ∏ n ∈ Finset.Ico (5 : ℕ) x1, G n := by
    rw [Finset.prod_filter]
    refine Conjectures.Cuts.Taskdd1f82384598b22fe4c76116_aux.prod_le_prod_of_nonneg ?_ ?_
    · intro n hn
      split_ifs with h
      · exact hF0 n hn h
      · norm_num
    · intro n hn
      split_ifs with h
      · exact hfac n hn h
      · exact hG1 n hn
  have hGP : ∏ n ∈ Finset.Ico (5 : ℕ) x1, G n ≤ ((x1 : ℝ) + 1) ^ (2 : ℕ) := by
    have hsq : ∏ n ∈ Finset.Ico (5 : ℕ) x1, G n =
        (∏ n ∈ Finset.Ico (5 : ℕ) x1, ((n : ℝ) / ((n : ℝ) - 1))) ^ (2 : ℕ) := by
      dsimp only [G]
      rw [← Finset.prod_pow]
    by_cases h5 : 5 ≤ x1
    · rw [hsq, Conjectures.Cuts.Taskdd1f82384598b22fe4c76116_aux.tel x1 h5]
      have hx : (5 : ℝ) ≤ (x1 : ℝ) := by exact_mod_cast h5
      have hnn : (0 : ℝ) ≤ ((x1 : ℝ) - 1) / 4 := by linarith
      nlinarith
    · have hempty : Finset.Ico (5 : ℕ) x1 = ∅ := Finset.Ico_eq_empty_iff.mpr (by omega)
      rw [hsq, hempty]
      simp only [Finset.prod_empty, one_pow]
      have hx : (0 : ℝ) ≤ (x1 : ℝ) := Nat.cast_nonneg x1
      nlinarith
  have hmain : ∏ p ∈ (Finset.Ico (5 : ℕ) x1).filter Nat.Prime, F p ≤ ((x1 : ℝ) + 1) ^ (2 : ℕ) :=
    hprod.trans hGP
  have h27 : (0 : ℝ) ≤ (27 / 2 : ℝ) := by norm_num
  exact mul_le_mul_of_nonneg_left hmain h27
