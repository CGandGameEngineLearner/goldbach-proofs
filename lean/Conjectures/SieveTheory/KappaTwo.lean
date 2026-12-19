import Mathlib
import Mathlib.NumberTheory.SelbergSieve

open Finset ArithmeticFunction

/-!
# The dimension-2 Selberg/Brun upper-bound sieve

The repository's switching principle only instantiates sieve dimension one
(`SwitchingPrinciple.SuzukiLemma144KappaOne`); `HasDimensionTwo` occurs in none
of the verified modules. Mathlib's `BoundingSieve.nu` is an arbitrary
multiplicative arithmetic function, so dimension kappa is encoded by
`nu p = kappa / p`. This file supplies the missing `kappa = 2` instance.
-/

namespace KappaTwoSieve

/-! ## Local density of sieve dimension two -/

noncomputable def nu2 : ArithmeticFunction ℝ :=
  ⟨fun n => (2 : ℝ) ^ n.primeFactorsList.length / (n : ℝ), by simp⟩

@[simp] theorem nu2_apply (n : ℕ) :
    nu2 n = (2 : ℝ) ^ n.primeFactorsList.length / (n : ℝ) := rfl

theorem nu2_prime {p : ℕ} (hp : p.Prime) : nu2 p = 2 / (p : ℝ) := by
  have h1 : p.primeFactorsList.length = 1 := by
    rw [Nat.primeFactorsList_prime hp]; rfl
  rw [nu2_apply, h1]; norm_num

lemma nu2_mul_of_coprime {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    nu2 (m * n) = nu2 m * nu2 n := by
  have hlen : (m * n).primeFactorsList.length =
      m.primeFactorsList.length + n.primeFactorsList.length := by
    rw [← ArithmeticFunction.cardFactors_apply, ← ArithmeticFunction.cardFactors_apply,
        ← ArithmeticFunction.cardFactors_apply,
        ArithmeticFunction.cardFactors_mul hm hn]
  rw [nu2_apply, nu2_apply, nu2_apply, hlen, Nat.cast_mul, pow_add]
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  field_simp

theorem nu2_mult : nu2.IsMultiplicative := by
  refine ⟨by simp [nu2_apply], ?_⟩
  intro m n _
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  exact nu2_mul_of_coprime hm.ne' hn.ne'

theorem nu2_pos {p : ℕ} (hp : p.Prime) : 0 < nu2 p := by
  rw [nu2_prime hp]
  have : (0:ℝ) < (p:ℝ) := by exact_mod_cast hp.pos
  positivity

theorem nu2_lt_one {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) : nu2 p < 1 := by
  rw [nu2_prime hp]
  have hp' : (0:ℝ) < (p:ℝ) := by positivity
  rw [div_lt_one hp']
  exact_mod_cast h3

/-! ## Products of distinct primes are squarefree -/

theorem coprime_list_prod {a : ℕ} :
    ∀ (l : List ℕ), (∀ b ∈ l, a.Coprime b) → a.Coprime l.prod := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons b t ih =>
    intro h
    rw [List.prod_cons]
    exact (h b List.mem_cons_self).mul_right (ih (fun c hc => h c (List.mem_cons_of_mem b hc)))

theorem prime_dvd_finset_prod {x : ℕ} (hx : Nat.Prime x) :
    ∀ (s : Finset ℕ) (f : ℕ → ℕ), x ∣ s.prod f → ∃ a ∈ s, x ∣ f a := by
  intro s
  induction s using Finset.induction with
  | empty => intro f h; simp at h; exact absurd h hx.ne_one
  | insert a t ha ih =>
    intro f h
    rw [Finset.prod_insert ha] at h
    rcases hx.dvd_mul.mp h with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a t, h1⟩
    · obtain ⟨b, hb, hb'⟩ := ih f h2
      exact ⟨b, Finset.mem_insert_of_mem hb, hb'⟩

theorem prod_squarefree_of_nodup_primes :
    ∀ (l : List ℕ), l.Nodup → (∀ p, p ∈ l → Nat.Prime p) → Squarefree l.prod := by
  intro l
  induction l with
  | nil => intro _ _; simp
  | cons a t ih =>
    intro hnd hprime
    rw [List.nodup_cons] at hnd
    obtain ⟨hat, hndt⟩ := hnd
    have hpa : Nat.Prime a := hprime a List.mem_cons_self
    have hpt : ∀ p, p ∈ t → Nat.Prime p := fun p hp => hprime p (List.mem_cons_of_mem a hp)
    have hsq_t : Squarefree t.prod := ih hndt hpt
    rw [List.prod_cons, Nat.squarefree_mul_iff]
    refine ⟨?_, hpa.squarefree, hsq_t⟩
    exact coprime_list_prod t (fun b hb => by
      have hpb : Nat.Prime b := hpt b hb
      have hne : a ≠ b := by intro h; subst h; exact hat hb
      exact (Nat.coprime_primes hpa hpb).mpr hne)

theorem prod_squarefree_of_nodup_primes_finset {s : Finset ℕ} (hnd : s.val.Nodup)
    (hprime : ∀ p ∈ s, Nat.Prime p) : Squarefree (s.prod id) := by
  have hmem : ∀ p, p ∈ s.val.toList → Nat.Prime p := by
    intro p hp
    exact hprime p (Finset.mem_val.mp (Multiset.mem_toList.mp hp))
  have hnd' : s.val.toList.Nodup := by
    have hcoe : (s.val.toList : Multiset ℕ) = s.val := Multiset.coe_toList _
    rw [← hcoe] at hnd
    exact hnd
  have h := prod_squarefree_of_nodup_primes s.val.toList hnd' hmem
  simpa [Finset.prod_val, Multiset.prod_toList] using h

/-! ## The odd primorial and the kappa = 2 sieve -/

noncomputable def oddPrimes (N : ℕ) : Finset ℕ :=
  (Finset.range (N+1)).filter (fun p => Nat.Prime p ∧ 3 ≤ p)

theorem mem_oddPrimes {N p : ℕ} :
    p ∈ oddPrimes N ↔ p ≤ N ∧ Nat.Prime p ∧ 3 ≤ p := by
  unfold oddPrimes
  simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

noncomputable def oddPrimorial (N : ℕ) : ℕ := (oddPrimes N).prod id

theorem oddPrimorial_squarefree (N : ℕ) : Squarefree (oddPrimorial N) :=
  prod_squarefree_of_nodup_primes_finset (oddPrimes N).nodup
    (fun p hp => (mem_oddPrimes.mp hp).2.1)

/-- **The dimension-2 upper-bound sieve.** -/
noncomputable def kappaTwoSieve (N : ℕ) (support : Finset ℕ) (weights : ℕ → ℝ)
    (hpos : ∀ n : ℕ, 0 ≤ weights n) (totalMass : ℝ) : BoundingSieve where
  support := support
  prodPrimes := oddPrimorial N
  prodPrimes_squarefree := oddPrimorial_squarefree N
  weights := weights
  weights_nonneg := hpos
  totalMass := totalMass
  nu := nu2
  nu_mult := nu2_mult
  nu_pos_of_prime := fun p hp _ => nu2_pos hp
  nu_lt_one_of_prime := by
    intro p hp hpdiv
    have hp3 : 3 ≤ p := by
      unfold oddPrimorial at hpdiv
      obtain ⟨a, ha, hpa⟩ := prime_dvd_finset_prod hp (oddPrimes N) id hpdiv
      have ha3 : 3 ≤ a := (mem_oddPrimes.mp ha).2.2
      have hain : p = a := by
        rcases (Nat.dvd_prime (mem_oddPrimes.mp ha).2.1).mp (by simpa using hpa) with h1 | h1
        · exact absurd h1 hp.ne_one
        · exact h1
      omega
    exact nu2_lt_one hp hp3

end KappaTwoSieve