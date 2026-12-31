import Mathlib

theorem Conjectures.Goldbach.GaussianNormPairSquarefreeCoprime : (∀ N p x y : ℕ,
  100 ≤ N → Even N → Nat.Prime p → N < 4 * p → 4 * p < 3 * N →
  1 < N - p → Odd (N - p) → Squarefree (N - p) →
  N ^ 2 < (N - p).minFac ^ 9 → 0 < x → x < y → x ^ 2 + y ^ 2 = N - p →
  N - p < (N - p).minFac ^ 5 ∧ ArithmeticFunction.cardFactors (N - p) ≤ 4 ∧
  Nat.Coprime x y ∧ Nat.gcd x y = 1 ∧
  ((Odd x ∧ Even y) ∨ (Even x ∧ Odd y)) ∧ Odd (x + y) ∧ Odd (y - x) ∧
  x ^ 2 < N - p ∧ y ^ 2 < N - p ∧ 2 * x ^ 2 < N - p ∧ N - p < 2 * y ^ 2) := by
  intro N p x y hN hEven hp h1 h2 hc1 hcodd hcsq hmin9 hxpos hxy hsum
  set c := N - p with hc
  set s := c.minFac with hs
  have hp2 : 2 ≤ p := hp.two_le
  have hcN : c < N := by omega
  have hsprime : Nat.Prime s := Nat.minFac_prime (by omega)
  have hs2 : 2 ≤ s := hsprime.two_le
  have hc5 : c < s ^ 5 := by
    by_contra h
    push_neg at h
    have h10le : s ^ 10 ≤ c ^ 2 := by
      calc s ^ 10 = (s ^ 5) ^ 2 := by ring
        _ ≤ c ^ 2 := Nat.pow_le_pow_left h 2
    have hc2 : c ^ 2 < N ^ 2 := Nat.pow_lt_pow_left hcN (by norm_num)
    have hseq : s ^ 10 = s * s ^ 9 := by ring
    have hs9pos : 0 < s ^ 9 := pow_pos (by omega) 9
    nlinarith
  have hpowlen : ∀ l : List ℕ, (∀ q ∈ l, s ≤ q) → s ^ l.length ≤ l.prod := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a l ih =>
      intro hl
      have ha : s ≤ a := hl a (by simp)
      have hrest : ∀ q ∈ l, s ≤ q := fun q hq => hl q (List.mem_cons_of_mem a hq)
      have := ih hrest
      simp only [List.length_cons, List.prod_cons]
      calc s ^ (l.length + 1) = s * s ^ l.length := by ring
        _ ≤ a * l.prod := Nat.mul_le_mul ha this
  have hcard : ArithmeticFunction.cardFactors c ≤ 4 := by
    rw [ArithmeticFunction.cardFactors_apply]
    by_contra h
    push_neg at h
    have hmem : ∀ q ∈ c.primeFactorsList, s ≤ q := by
      intro q hq
      have hqprime : Nat.Prime q := Nat.prime_of_mem_primeFactorsList hq
      have hqdvd : q ∣ c := Nat.dvd_of_mem_primeFactorsList hq
      exact Nat.minFac_le_of_dvd hqprime.two_le hqdvd
    have hle1 : s ^ 5 ≤ s ^ c.primeFactorsList.length :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hle2 : s ^ c.primeFactorsList.length ≤ c.primeFactorsList.prod :=
      hpowlen _ hmem
    have hprod : c.primeFactorsList.prod = c :=
      Nat.prod_primeFactorsList (by omega)
    omega
  set d := Nat.gcd x y with hd
  have hgcd : Nat.gcd x y = 1 := by
    have hdvd : d ^ 2 ∣ c := by
      obtain ⟨a, ha⟩ := Nat.gcd_dvd_left x y
      obtain ⟨b, hb⟩ := Nat.gcd_dvd_right x y
      rw [← hd] at ha hb
      use a ^ 2 + b ^ 2
      rw [← hsum, ha, hb]
      ring
    have hunit : IsUnit d := by
      apply hcsq
      rwa [pow_two] at hdvd
    exact Nat.isUnit_iff.mp hunit
  have hcop : Nat.Coprime x y := hgcd
  have hoddne : ∀ n : ℕ, Odd n → ¬ Even n := by
    intro n hn he
    obtain ⟨k, hk⟩ := hn
    obtain ⟨m, hm⟩ := he
    omega
  have hnotEvenC : ¬ Even c := hoddne c hcodd
  have hpar : ¬ (Even x ↔ Even y) := by
    intro hiff
    apply hnotEvenC
    rw [← hsum, Nat.even_add]
    simp [Nat.even_pow, hiff]
  have hxypar : (Odd x ∧ Even y) ∨ (Even x ∧ Odd y) := by
    rcases Nat.even_or_odd x with hx | hx <;> rcases Nat.even_or_odd y with hy | hy
    · exact absurd ⟨fun _ => hy, fun _ => hx⟩ hpar
    · exact Or.inr ⟨hx, hy⟩
    · exact Or.inl ⟨hx, hy⟩
    · exact absurd ⟨fun h => absurd h (hoddne x hx),
        fun h => absurd h (hoddne y hy)⟩ hpar
  have hoddsum : Odd (x + y) := by
    rcases hxypar with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact hx.add_even hy
    · exact hx.add_odd hy
  have hodddiff : Odd (y - x) := by
    rcases hxypar with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      use b - a - 1
      omega
    · obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      use b - a
      omega
  have hypos : 0 < y := by omega
  have hx2y2 : x ^ 2 < y ^ 2 := Nat.pow_lt_pow_left hxy (by norm_num)
  have hx2pos : 0 < x ^ 2 := pow_pos hxpos 2
  have hy2pos : 0 < y ^ 2 := pow_pos hypos 2
  refine ⟨hc5, hcard, hcop, hgcd, hxypar, hoddsum, hodddiff, ?_, ?_, ?_, ?_⟩ <;> omega
