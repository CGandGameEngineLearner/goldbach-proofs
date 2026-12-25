import Mathlib.NumberTheory.Dioph
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Conjectures.CenterManuscripts.SexticCompleteFamily.DprmCore.BfaPoly
import Conjectures.CenterManuscripts.SexticCompleteFamily.DprmCore.BfaProd

/- Adapted from CGandGameEngineLearner/goldbach-proofs at 6ac06bbbd (Apache-2.0). -/
/-!
The arithmetic core of the Davis–Putnam–Robinson bounded universal quantifier
elimination: a bounded family of solutions is coded by Chinese remaindering modulo
`1 + (k + 1) * t` with `t = Q !`, and decoded through a prime factor of each modulus.
-/

namespace DprmCore

open scoped Nat

/-- The `k`-th modulus. -/
def bfaMod (t k : ℕ) : ℕ := 1 + (k + 1) * t

theorem modProd_eq_prod (n t : ℕ) : modProd n t = ∏ k ∈ Finset.range n, bfaMod t k := rfl

theorem bfaMod_coprime_t (t k : ℕ) : Nat.Coprime t (bfaMod t k) :=
  (Nat.coprime_add_mul_right_right t 1 (k + 1)).2 (Nat.coprime_one_right t)

theorem bfaMod_pairwise (Q n : ℕ) (hn : n ≤ Q) {i j : ℕ} (hi : i < n) (hj : j < n)
    (hij : i ≠ j) : Nat.Coprime (bfaMod Q ! i) (bfaMod Q ! j) := by
  wlog h : i < j generalizing i j
  · exact (this hj hi (Ne.symm hij) (by omega)).symm
  have hdi : Nat.gcd (bfaMod Q ! i) (bfaMod Q ! j) ∣ bfaMod Q ! i := Nat.gcd_dvd_left _ _
  have hdj : Nat.gcd (bfaMod Q ! i) (bfaMod Q ! j) ∣ bfaMod Q ! j := Nat.gcd_dvd_right _ _
  have e : (j + 1) * bfaMod Q ! i = (i + 1) * bfaMod Q ! j + (j - i) := by
    unfold bfaMod
    obtain ⟨s, rfl⟩ : ∃ s, j = i + s := ⟨j - i, by omega⟩
    rw [Nat.add_sub_cancel_left]
    ring
  have h1 : Nat.gcd (bfaMod Q ! i) (bfaMod Q ! j) ∣ j - i := by
    refine (Nat.dvd_add_right (Dvd.dvd.mul_left hdj (i + 1))).1 ?_
    rw [← e]
    exact Dvd.dvd.mul_left hdi _
  have h2 : Nat.gcd (bfaMod Q ! i) (bfaMod Q ! j) ∣ Q ! :=
    h1.trans (Nat.dvd_factorial (by omega) (by omega))
  have h3 : Nat.gcd (bfaMod Q ! i) (bfaMod Q ! j) ∣ 1 :=
    (Nat.dvd_add_left (Dvd.dvd.mul_left h2 (i + 1))).1 hdi
  exact Nat.dvd_one.1 h3

theorem prod_dvd_of_coprime_range (m : ℕ → ℕ) (X : ℕ) : ∀ n : ℕ,
    (∀ i < n, ∀ j < n, i ≠ j → Nat.Coprime (m i) (m j)) → (∀ k < n, m k ∣ X) →
    ∏ k ∈ Finset.range n, m k ∣ X := by
  intro n
  induction n with
  | zero => intro _ _; simp
  | succ n ih =>
    intro hco hd
    rw [Finset.prod_range_succ]
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
    · apply Nat.Coprime.prod_left
      intro i hi
      have hi' := Finset.mem_range.1 hi
      exact hco i (by omega) n (by omega) (by omega)
    · exact ih (fun i hi j hj h => hco i (by omega) j (by omega) h) (fun k hk => hd k (by omega))
    · exact hd n (by omega)

theorem sub_dvd_descFactorial (a j : ℕ) : ∀ s, j < s → (a - j) ∣ a.descFactorial s := by
  intro s
  induction s with
  | zero => intro h; omega
  | succ s ih =>
    intro h
    rw [Nat.descFactorial_succ]
    rcases (by omega : j < s ∨ j = s) with h | h
    · exact Dvd.dvd.mul_left (ih h) _
    · subst h
      exact Dvd.intro _ rfl

theorem mod_lt_of_prime_dvd_descFactorial {p : ℕ} (hp : p.Prime) (x : ℕ) :
    ∀ s, s ≤ p → p ∣ x.descFactorial s → x % p < s := by
  intro s
  induction s with
  | zero =>
    intro _ h
    rw [Nat.descFactorial_zero, Nat.dvd_one] at h
    exact absurd h hp.one_lt.ne'
  | succ s ih =>
    intro hs h
    rw [Nat.descFactorial_succ] at h
    rcases (Nat.Prime.dvd_mul hp).1 h with h1 | h1
    · by_cases hxs : x ≤ s
      · exact lt_of_le_of_lt (Nat.mod_le x p) (by omega)
      · have hm : s ≡ x [MOD p] := (Nat.modEq_iff_dvd' (by omega)).2 h1
        unfold Nat.ModEq at hm
        rw [← hm, Nat.mod_eq_of_lt (by omega)]
        omega
    · exact lt_trans (ih (by omega) h1) (Nat.lt_succ_self s)

/-- The point `(k, v, w)`. -/
def bfaX {α γ : Type} (v : α → ℕ) (k : ℕ) (w : γ → ℕ) : Option α ⊕ γ → ℕ :=
  Sum.elim (Option.elim' k v) w

/-- The parameter `t = Q !` of the construction. -/
def bfaT {α γ : Type} (B : (Option α ⊕ γ → ℕ) → ℕ) (v : α → ℕ) (n u : ℕ) : ℕ :=
  (B (bfaX v n (fun _ => u)) + u + n + 1)!

theorem bfa_core {α γ : Type} [Fintype γ] (p : Poly (Option α ⊕ γ))
    (B : (Option α ⊕ γ → ℕ) → ℕ) (mB : ∀ x y, (∀ i, x i ≤ y i) → B x ≤ B y)
    (hB : ∀ x, (p x).natAbs ≤ B x) (v : α → ℕ) (n : ℕ) :
    (∀ k < n, ∃ w : γ → ℕ, p (bfaX v k w) = 0) ↔
    ∃ (u K : ℕ) (a : γ → ℕ), modProd n (bfaT B v n u) ∣ 1 + bfaT B v n u * (K + 1) ∧
      (∀ b, modProd n (bfaT B v n u) ∣ (a b).descFactorial (u + 1)) ∧
      ((modProd n (bfaT B v n u) : ℕ) : ℤ) ∣ p (bfaX v K a) := by
  constructor
  · intro h
    choose! w hw using h
    let u := ∑ k ∈ Finset.range n, ∑ b, w k b
    have hwu : ∀ k < n, ∀ b, w k b ≤ u := fun k hk b =>
      le_trans (Finset.single_le_sum (fun b _ => Nat.zero_le (w k b)) (Finset.mem_univ b))
        (Finset.single_le_sum (f := fun k => ∑ b, w k b) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.2 hk))
    set Q := B (bfaX v n fun _ => u) + u + n + 1 with hQ
    have htdef : bfaT B v n u = Q ! := rfl
    have hnQ : n ≤ Q := by omega
    have huQ : u < Q := by omega
    have hQt : Q ≤ Q ! := Nat.self_le_factorial Q
    have hco : ∀ i < n, ∀ j < n, i ≠ j → Nat.Coprime (bfaMod Q ! i) (bfaMod Q ! j) :=
      fun i hi j hj hij => bfaMod_pairwise Q n hnQ hi hj hij
    have htM : Nat.Coprime Q ! (modProd n Q !) :=
      Nat.Coprime.prod_right (fun k _ => bfaMod_coprime_t Q ! k)
    have hmu : ∀ k, u < bfaMod Q ! k := by
      intro k
      unfold bfaMod
      have : Q ! ≤ (k + 1) * Q ! := Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
      omega
    have hmpos : ∀ k, bfaMod Q ! k ≠ 0 := fun k => by unfold bfaMod; omega
    obtain ⟨K, hK⟩ : ∃ K, modProd n Q ! ∣ 1 + Q ! * (K + 1) := by
      by_cases hM1 : modProd n Q ! = 1
      · exact ⟨0, by rw [hM1]; exact one_dvd _⟩
      · have hMpos : 0 < modProd n Q ! := by
          rw [modProd_eq_prod]
          exact Finset.prod_pos (fun k _ => Nat.pos_of_ne_zero (hmpos k))
        obtain ⟨m, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime htM (by omega)
        obtain ⟨M', hM'⟩ : ∃ M', modProd n Q ! = M' + 1 := ⟨modProd n Q ! - 1, by omega⟩
        have hdm := Nat.div_add_mod (Q ! * m) (modProd n Q !)
        rw [hm.2] at hdm
        obtain ⟨c, e1⟩ : ∃ c, Q ! * m = modProd n Q ! * c + 1 := ⟨_, hdm.symm⟩
        refine ⟨m * M' + M', c * M' + 1 + Q !, ?_⟩
        rw [show Q ! * (m * M' + M' + 1) = Q ! * m * M' + Q ! * (M' + 1) by ring, e1, hM']
        ring
    have hKk : ∀ k < n, Int.ModEq (bfaMod Q ! k) K k := by
      intro k hk
      have h1 : (bfaMod Q ! k : ℤ) ∣ 1 + (Q ! : ℤ) * ((K : ℤ) + 1) := by
        have := (Finset.dvd_prod_of_mem (bfaMod Q !) (Finset.mem_range.2 hk)).trans hK
        exact_mod_cast this
      have h2 : (bfaMod Q ! k : ℤ) ∣ 1 + (Q ! : ℤ) * ((k : ℤ) + 1) :=
        ⟨1, by unfold bfaMod; push_cast; ring⟩
      have h3 : (bfaMod Q ! k : ℤ) ∣ ((K : ℤ) - k) * (Q ! : ℤ) := by
        have := dvd_sub h1 h2
        convert this using 1
        ring
      have hcopZ : IsCoprime (bfaMod Q ! k : ℤ) (Q ! : ℤ) :=
        Nat.isCoprime_iff_coprime.2 (bfaMod_coprime_t Q ! k).symm
      exact (Int.modEq_iff_dvd.2 (hcopZ.dvd_of_dvd_mul_right h3)).symm
    let cr : (b : γ) → {x // ∀ i ∈ Finset.range n, x ≡ w i b [MOD bfaMod Q ! i]} := fun b =>
      Nat.chineseRemainderOfFinset (fun k => w k b) (bfaMod Q !) (Finset.range n)
        (fun k _ => hmpos k)
        (fun i hi j hj hij => hco i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj) hij)
    let a : γ → ℕ := fun b => (cr b).1
    have ha : ∀ b, ∀ k < n, a b ≡ w k b [MOD bfaMod Q ! k] :=
      fun b k hk => (cr b).2 k (Finset.mem_range.2 hk)
    have ha2 : ∀ b, ∀ k < n, a b % bfaMod Q ! k = w k b := by
      intro b k hk
      have := ha b k hk
      unfold Nat.ModEq at this
      rw [this, Nat.mod_eq_of_lt (lt_of_le_of_lt (hwu k hk b) (hmu k))]
    refine ⟨u, K, a, ?_, ?_, ?_⟩
    · rw [htdef]; exact hK
    · intro b
      rw [htdef, modProd_eq_prod]
      apply prod_dvd_of_coprime_range (bfaMod Q !) _ n hco
      intro k hk
      have hle : w k b ≤ a b := by
        have := Nat.mod_le (a b) (bfaMod Q ! k)
        rw [ha2 b k hk] at this
        exact this
      have hdv : bfaMod Q ! k ∣ a b - w k b := (Nat.modEq_iff_dvd' hle).1 (ha b k hk).symm
      exact hdv.trans (sub_dvd_descFactorial (a b) (w k b) (u + 1) (by have := hwu k hk b; omega))
    · rw [htdef, Int.natCast_dvd, modProd_eq_prod]
      apply prod_dvd_of_coprime_range (bfaMod Q !) _ n hco
      intro k hk
      rw [← Int.natCast_dvd]
      have hc : Int.ModEq (bfaMod Q ! k) (p (bfaX v K a)) (p (bfaX v k (w k))) := by
        apply poly_modEq
        intro i
        rcases i with (_ | i) | b
        · exact hKk k hk
        · exact Int.ModEq.refl _
        · exact Int.natCast_modEq_iff.2 (ha b k hk)
      rw [hw k hk] at hc
      exact Int.modEq_zero_iff_dvd.1 hc
  · rintro ⟨u, K, a, hK, ha, hp⟩ k hk
    set Q := B (bfaX v n fun _ => u) + u + n + 1 with hQ
    have htdef : bfaT B v n u = Q ! := rfl
    rw [htdef] at hK ha hp
    have hmM : bfaMod Q ! k ∣ modProd n Q ! := by
      rw [modProd_eq_prod]
      exact Finset.dvd_prod_of_mem (bfaMod Q !) (Finset.mem_range.2 hk)
    have ht1 : 0 < Q ! := Nat.factorial_pos Q
    have hm1 : bfaMod Q ! k ≠ 1 := by
      unfold bfaMod
      have : 0 < (k + 1) * Q ! := Nat.mul_pos (Nat.succ_pos k) ht1
      omega
    obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd hm1
    have hqM : q ∣ modProd n Q ! := hqm.trans hmM
    have hqt : ¬ q ∣ Q ! := fun h => by
      have h1 : q ∣ 1 := (Nat.dvd_add_left (Dvd.dvd.mul_left h (k + 1))).1 hqm
      exact hq.one_lt.ne' (Nat.dvd_one.1 h1)
    have hQq : Q < q := by
      by_contra hc
      exact hqt (Nat.dvd_factorial hq.pos (not_lt.mp hc))
    have hKk : Int.ModEq q K k := by
      have h1 : (q : ℤ) ∣ 1 + (Q ! : ℤ) * ((K : ℤ) + 1) := by
        have := hqM.trans hK
        exact_mod_cast this
      have h2 : (q : ℤ) ∣ 1 + ((k : ℤ) + 1) * (Q ! : ℤ) := by
        have : q ∣ bfaMod Q ! k := hqm
        unfold bfaMod at this
        exact_mod_cast this
      have h3 : (q : ℤ) ∣ (Q ! : ℤ) * ((K : ℤ) - k) := by
        have := dvd_sub h1 h2
        convert this using 1
        ring
      rcases (Nat.prime_iff_prime_int.1 hq).dvd_or_dvd h3 with h | h
      · exact absurd (Int.natCast_dvd_natCast.1 h) hqt
      · exact (Int.modEq_iff_dvd.2 h).symm
    have huq : u + 1 ≤ q := by omega
    let y : γ → ℕ := fun b => a b % q
    have hy : ∀ b, y b ≤ u := fun b =>
      Nat.lt_succ_iff.1 (mod_lt_of_prime_dvd_descFactorial hq (a b) (u + 1) huq (hqM.trans (ha b)))
    have hcong : Int.ModEq q (p (bfaX v k y)) (p (bfaX v K a)) := by
      apply poly_modEq
      intro i
      rcases i with (_ | i) | b
      · exact hKk.symm
      · exact Int.ModEq.refl _
      · show Int.ModEq q ((a b % q : ℕ) : ℤ) (a b : ℤ)
        rw [Int.natCast_emod]
        exact Int.mod_modEq _ _
    have hdiv : (q : ℤ) ∣ p (bfaX v k y) := by
      have h1 : (q : ℤ) ∣ p (bfaX v K a) := (Int.natCast_dvd_natCast.2 hqM).trans hp
      have := dvd_sub h1 hcong.dvd
      simpa using this
    have hle : B (bfaX v k y) ≤ B (bfaX v n fun _ => u) := by
      apply mB
      intro i
      rcases i with (_ | i) | b
      · exact le_of_lt hk
      · exact le_rfl
      · exact hy b
    have hbound : (p (bfaX v k y)).natAbs < q := by
      have := hB (bfaX v k y)
      omega
    exact ⟨y, Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv (by simpa using hbound)⟩

end DprmCore
