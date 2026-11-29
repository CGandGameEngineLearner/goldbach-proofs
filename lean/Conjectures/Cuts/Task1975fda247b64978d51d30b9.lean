import Mathlib

/-!
Cut `L-goldbach-cut-1975fda247b64978d51d30b9` (route `exceptions`).

Part 1: a prime `p` has `p.primeFactorsList = [p]` (Mathlib's `Nat.primeFactorsList_prime`),
so its prime-factor list has length `1 ≤ 2`.

Part 2: the hypotheses `x1 < 30` and `x1 % 6 = 4` pin `x1` down to the five residues
`4, 10, 16, 22, 28`; `omega` performs that finite split.  For each of them we exhibit an explicit
shifted pair `(x4, x5)` taken from the admissible residue set `{11, 17, 29}` (the residues `r`
modulo `30` with `r` odd, `r ≡ 2 (mod 3)` and `r ≢ 0, 3 (mod 5)`, which is exactly the condition
that `r * (r + 2)` be coprime to `30`):

* `4  = 17 + 17`, `10 ≡ 11 + 29`, `16 ≡ 17 + 29`, `22 = 11 + 11`, `28 = 11 + 17` (mod 30).

Coprimality of the two products is closed by kernel reduction (`decide`), and the congruence
`(x4 + x5) % 30 = x1` by `norm_num`.  No analytic input and no table unfolding.
-/

theorem Conjectures.Cuts.Task1975fda247b64978d51d30b9 :
    (∀ (x1 : ℕ), Nat.Prime x1 → x1.primeFactorsList.length ≤ (2 : ℕ)) ∧
      ∀ x1 < (30 : ℕ), x1 % (6 : ℕ) = (4 : ℕ) →
        ∃ (x4 : ℕ) (x5 : ℕ), x4 < (30 : ℕ) ∧ x5 < (30 : ℕ) ∧
          (x4 * (x4 + (2 : ℕ)) * x5 * (x5 + (2 : ℕ))).Coprime (30 : ℕ) ∧
          (x4 + x5) % (30 : ℕ) = x1 := by
  refine ⟨?_, ?_⟩
  · intro x1 hx1
    rw [Nat.primeFactorsList_prime hx1]
    simp
  · intro x1 hx1 hmod
    have hcases : x1 = 4 ∨ x1 = 10 ∨ x1 = 16 ∨ x1 = 22 ∨ x1 = 28 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact ⟨17, 17, by norm_num, by norm_num, by decide, by norm_num⟩
    · exact ⟨11, 29, by norm_num, by norm_num, by decide, by norm_num⟩
    · exact ⟨17, 29, by norm_num, by norm_num, by decide, by norm_num⟩
    · exact ⟨11, 11, by norm_num, by norm_num, by decide, by norm_num⟩
    · exact ⟨11, 17, by norm_num, by norm_num, by decide, by norm_num⟩
