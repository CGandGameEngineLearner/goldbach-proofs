import Conjectures.Goldbach.BlueFareyFirstHitLowerLateBand.Defs
import Conjectures.Goldbach.FareyFullSieveRemainder
import Conjectures.Goldbach.FareySieveRootTotal

open Finset

namespace Conjectures.Goldbach
noncomputable section

/-- The verified Farey interval sieve remainder specialized to the central
interval `blueI n`. -/
theorem blueI_sieve_card_approx (n d : ℕ) (hn : 64 ≤ n) (hd : 0 < d)
    (hsq : Squarefree d) (hcop : d.Coprime n) :
    |(((blueI n).filter
        (fun u => u.Coprime n ∧ d ∣ u * (n - u))).card : ℝ) -
      ((blueI n).card : ℝ) * (n.totient : ℝ) *
        (2 : ℝ) ^ d.primeFactors.card / ((d : ℝ) * (n : ℝ))| ≤
      (2 : ℝ) ^ d.primeFactors.card * (n.divisors.card : ℝ) := by
  have hle : (n + 2) / 3 ≤ (2 * n) / 3 := by omega
  have hlt : (2 * n) / 3 < n := by omega
  have h := Conjectures.Goldbach.FareyFullSieveRemainder n d
    ((n + 2) / 3) ((2 * n) / 3) (by omega) hd hsq hcop hle hlt
  have hcard : ((blueI n).card : ℝ) =
      (((2 * n) / 3 - (n + 2) / 3 + 1 : ℕ) : ℝ) := by
    have hnat : (blueI n).card =
        ((2 * n) / 3 - (n + 2) / 3 + 1 : ℕ) := by
      rw [blueI, Nat.card_Icc]
      omega
    exact_mod_cast hnat
  rw [hcard]
  simpa [blueI] using h

/-- Linear combination form of the Farey interval sieve: every squarefree
divisor term has error `2^{omega(d)} * tau(n)`, so a linear combination with
coefficients bounded by `1` has error `tau(n) * sum 2^{omega(d)}`. -/
theorem blueI_sieve_linear_approx (n : ℕ) (S : Finset ℕ) (c : ℕ → ℝ)
    (hn : 64 ≤ n)
    (hS : ∀ d ∈ S, 0 < d ∧ Squarefree d ∧ d.Coprime n)
    (hc : ∀ d ∈ S, |c d| ≤ 1) :
    |(∑ d ∈ S, c d *
          (((blueI n).filter
            (fun u => u.Coprime n ∧ d ∣ u * (n - u))).card : ℝ)) -
      ((blueI n).card : ℝ) * (n.totient : ℝ) / (n : ℝ) *
        (∑ d ∈ S, c d * (2 : ℝ) ^ d.primeFactors.card / (d : ℝ))| ≤
      (n.divisors.card : ℝ) *
        (∑ d ∈ S, (2 : ℝ) ^ d.primeFactors.card) := by
  let m : ℝ := ((blueI n).card : ℝ) * (n.totient : ℝ) / (n : ℝ)
  have hterm : ∀ d ∈ S,
      |c d *
            (((blueI n).filter
              (fun u => u.Coprime n ∧ d ∣ u * (n - u))).card : ℝ) -
          c d * (m * ((2 : ℝ) ^ d.primeFactors.card / (d : ℝ)))| ≤
        (n.divisors.card : ℝ) * (2 : ℝ) ^ d.primeFactors.card := by
    intro d hd
    rcases hS d hd with ⟨hpos, hsq, hcop⟩
    have happrox := blueI_sieve_card_approx n d hn hpos hsq hcop
    have hcd : |c d| ≤ 1 := hc d hd
    have hmain :
        m * ((2 : ℝ) ^ d.primeFactors.card / (d : ℝ)) =
          ((blueI n).card : ℝ) * (n.totient : ℝ) *
            (2 : ℝ) ^ d.primeFactors.card / ((d : ℝ) * (n : ℝ)) := by
      dsimp [m]
      ring
    rw [hmain]
    calc
      |c d * (((blueI n).filter
              (fun u => u.Coprime n ∧ d ∣ u * (n - u))).card : ℝ) -
          c d * (((blueI n).card : ℝ) * (n.totient : ℝ) *
            (2 : ℝ) ^ d.primeFactors.card / ((d : ℝ) * (n : ℝ)))| =
          |c d| * |(((blueI n).filter
              (fun u => u.Coprime n ∧ d ∣ u * (n - u))).card : ℝ) -
            ((blueI n).card : ℝ) * (n.totient : ℝ) *
              (2 : ℝ) ^ d.primeFactors.card / ((d : ℝ) * (n : ℝ))| := by
            rw [← mul_sub, abs_mul]
      _ ≤ 1 * ((2 : ℝ) ^ d.primeFactors.card * (n.divisors.card : ℝ)) :=
          mul_le_mul hcd happrox (abs_nonneg _) (by norm_num)
      _ = (n.divisors.card : ℝ) * (2 : ℝ) ^ d.primeFactors.card := by ring
  have hsum_eq :
      (∑ d ∈ S, c d *
          (((blueI n).filter
            (fun u => u.Coprime n ∧ d ∣ u * (n - u))).card : ℝ)) -
        m * (∑ d ∈ S, c d * (2 : ℝ) ^ d.primeFactors.card / (d : ℝ)) =
      ∑ d ∈ S,
        (c d *
            (((blueI n).filter
              (fun u => u.Coprime n ∧ d ∣ u * (n - u))).card : ℝ) -
          c d * (m * ((2 : ℝ) ^ d.primeFactors.card / (d : ℝ)))) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    ring
  have htri := Finset.abs_sum_le_sum_abs (s := S)
    (f := fun d => c d *
      (((blueI n).filter
        (fun u => u.Coprime n ∧ d ∣ u * (n - u))).card : ℝ) -
      c d * (m * ((2 : ℝ) ^ d.primeFactors.card / (d : ℝ))))
  have hsum_le : ∑ d ∈ S, |c d *
        (((blueI n).filter
          (fun u => u.Coprime n ∧ d ∣ u * (n - u))).card : ℝ) -
        c d * (m * ((2 : ℝ) ^ d.primeFactors.card / (d : ℝ)))| ≤
      ∑ d ∈ S, (n.divisors.card : ℝ) * (2 : ℝ) ^ d.primeFactors.card :=
    Finset.sum_le_sum hterm
  have hfactor :
      ∑ d ∈ S, (n.divisors.card : ℝ) * (2 : ℝ) ^ d.primeFactors.card =
        (n.divisors.card : ℝ) *
          (∑ d ∈ S, (2 : ℝ) ^ d.primeFactors.card) := by
    rw [Finset.mul_sum]
  calc
    |(∑ d ∈ S, c d *
          (((blueI n).filter
            (fun u => u.Coprime n ∧ d ∣ u * (n - u))).card : ℝ)) -
        m * (∑ d ∈ S, c d * (2 : ℝ) ^ d.primeFactors.card / (d : ℝ))| =
        |∑ d ∈ S,
          (c d *
              (((blueI n).filter
                (fun u => u.Coprime n ∧ d ∣ u * (n - u))).card : ℝ) -
            c d * (m * ((2 : ℝ) ^ d.primeFactors.card / (d : ℝ))))| := by
          rw [hsum_eq]
    _ ≤ ∑ d ∈ S, |c d *
          (((blueI n).filter
            (fun u => u.Coprime n ∧ d ∣ u * (n - u))).card : ℝ) -
          c d * (m * ((2 : ℝ) ^ d.primeFactors.card / (d : ℝ)))| := htri
    _ ≤ ∑ d ∈ S, (n.divisors.card : ℝ) * (2 : ℝ) ^ d.primeFactors.card := hsum_le
    _ = (n.divisors.card : ℝ) *
          (∑ d ∈ S, (2 : ℝ) ^ d.primeFactors.card) := hfactor

/-- The divisor-root total from the verified Farey sieve bounds the error sum
over all squarefree divisors up to `D`. -/
theorem blueI_sieve_linear_approx_Icc (n D : ℕ) (c : ℕ → ℝ) (hn : 64 ≤ n)
    (hD : 1 ≤ D) (hc : ∀ d, |c d| ≤ 1) :
    let S := (Finset.Icc 1 D).filter (fun d => Squarefree d ∧ d.Coprime n)
    |(∑ d ∈ S, c d *
          (((blueI n).filter
            (fun u => u.Coprime n ∧ d ∣ u * (n - u))).card : ℝ)) -
      ((blueI n).card : ℝ) * (n.totient : ℝ) / (n : ℝ) *
        (∑ d ∈ S, c d * (2 : ℝ) ^ d.primeFactors.card / (d : ℝ))| ≤
      (n.divisors.card : ℝ) * ((D : ℝ) * (1 + Real.log (D : ℝ))) := by
  intro S
  have hS : ∀ d ∈ S, 0 < d ∧ Squarefree d ∧ d.Coprime n := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hdI, hsq, hcop⟩
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hdI).1
    exact ⟨by omega, hsq, hcop⟩
  have hlin := blueI_sieve_linear_approx n S c hn hS (fun d _ => hc d)
  have hsub : S ⊆ Finset.Icc 1 D := Finset.filter_subset _ _
  have hnonneg : ∀ d ∈ Finset.Icc 1 D, 0 ≤ (2 : ℝ) ^ d.primeFactors.card := by
    intro d _
    positivity
  have hsum_le : ∑ d ∈ S, (2 : ℝ) ^ d.primeFactors.card ≤
      ∑ d ∈ Finset.Icc 1 D, (2 : ℝ) ^ d.primeFactors.card :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d hd _ => hnonneg d hd)
  have hroot := Conjectures.Goldbach.FareySieveRootTotal D hD
  have hτ : 0 ≤ (n.divisors.card : ℝ) := by positivity
  exact hlin.trans (mul_le_mul_of_nonneg_left (hsum_le.trans hroot) hτ)

/-- Product of the primes up to `z` that do not divide `n`, i.e. the modulus
encoding avoidance of all small primes in the central interval sieve. -/
def blueSmallRadical (n z : ℕ) : ℕ :=
  ∏ q ∈ (blueP z).filter (fun q => ¬ q ∣ n), q

private lemma blueSmallRadical_pos (n z : ℕ) : 0 < blueSmallRadical n z := by
  unfold blueSmallRadical
  apply Finset.prod_pos
  intro q hq
  rcases Finset.mem_filter.mp hq with ⟨hqP, _⟩
  have hqprime : q.Prime := (Finset.mem_filter.mp hqP).2
  exact hqprime.pos

private lemma blueSmallRadical_coprime (n z : ℕ) :
    Nat.Coprime (blueSmallRadical n z) n := by
  unfold blueSmallRadical
  rw [Nat.coprime_prod_left_iff]
  intro q hq
  rcases Finset.mem_filter.mp hq with ⟨hqP, hqnd⟩
  have hqprime : q.Prime := (Finset.mem_filter.mp hqP).2
  exact hqprime.coprime_iff_not_dvd.mpr hqnd

private lemma blueSurvivors_coprime_iff (n z : ℕ) (hn : 64 ≤ n) {u : ℕ}
    (hu : u ∈ blueI n) (hcop : u.Coprime n) :
    Nat.Coprime (blueSmallRadical n z) (u * (n - u)) ↔
      z < (u * (n - u)).minFac := by
  have huI := Finset.mem_Icc.mp hu
  have hupos : 0 < u := by omega
  have hun : u ≤ n := by omega
  have hnsub : 0 < n - u := by omega
  have hmpos : 0 < u * (n - u) := Nat.mul_pos hupos hnsub
  have hmul2 : 2 * 2 ≤ u * (n - u) :=
    Nat.mul_le_mul (by omega : 2 ≤ u) (by omega : 2 ≤ n - u)
  have hmne1 : u * (n - u) ≠ 1 := by
    intro h1
    rw [h1] at hmul2
    norm_num at hmul2
  constructor
  · intro hM
    by_contra hle
    have hle' : (u * (n - u)).minFac ≤ z := le_of_not_gt hle
    have hp : (u * (n - u)).minFac.Prime := Nat.minFac_prime hmne1
    have hpP : (u * (n - u)).minFac ∈ blueP z := by
      rw [blueP]
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hle'⟩, hp⟩
    have hpndvdn : ¬ (u * (n - u)).minFac ∣ n := by
      intro hpn
      have hpm : (u * (n - u)).minFac ∣ u * (n - u) := Nat.minFac_dvd _
      rcases hp.dvd_mul.mp hpm with hpu | hnu
      · have hg : (u * (n - u)).minFac ∣ Nat.gcd u n := Nat.dvd_gcd hpu hpn
        have hg1 : Nat.gcd u n = 1 := hcop
        rw [hg1] at hg
        exact hp.not_dvd_one hg
      · have hpu : (u * (n - u)).minFac ∣ u := by
          have hsub : (u * (n - u)).minFac ∣ n - (n - u) :=
            Nat.dvd_sub hpn hnu
          rwa [Nat.sub_sub_self hun] at hsub
        have hg : (u * (n - u)).minFac ∣ Nat.gcd u n := Nat.dvd_gcd hpu hpn
        have hg1 : Nat.gcd u n = 1 := hcop
        rw [hg1] at hg
        exact hp.not_dvd_one hg
    have hpQ : (u * (n - u)).minFac ∈
        (blueP z).filter (fun q => ¬ q ∣ n) :=
      Finset.mem_filter.mpr ⟨hpP, hpndvdn⟩
    have hpdvdM : (u * (n - u)).minFac ∣ blueSmallRadical n z := by
      unfold blueSmallRadical
      exact Finset.dvd_prod_of_mem (fun q : ℕ => q) hpQ
    have hgcd : (u * (n - u)).minFac ∣
        Nat.gcd (blueSmallRadical n z) (u * (n - u)) :=
      Nat.dvd_gcd hpdvdM (Nat.minFac_dvd _)
    have hg1 : Nat.gcd (blueSmallRadical n z) (u * (n - u)) = 1 := hM
    rw [hg1] at hgcd
    exact hp.not_dvd_one hgcd
  · intro hmin
    unfold blueSmallRadical
    rw [Nat.coprime_prod_left_iff]
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqP, _⟩
    have hqprime : q.Prime := (Finset.mem_filter.mp hqP).2
    have hqz : q ≤ z := (Finset.mem_Icc.mp (Finset.mem_filter.mp hqP).1).2
    refine hqprime.coprime_iff_not_dvd.mpr ?_
    intro hqdiv
    have hle := Nat.minFac_le_of_dvd hqprime.two_le hqdiv
    omega

private lemma blue_moebius_pointwise (n z u : ℕ) (hn : 64 ≤ n)
    (hu : u ∈ blueI n) (hcop : u.Coprime n) :
    (if z < (u * (n - u)).minFac then (1 : ℝ) else 0) =
      ∑ k ∈ (blueSmallRadical n z).divisors,
        (ArithmeticFunction.moebius k : ℝ) *
          (if k ∣ u * (n - u) then (1 : ℝ) else 0) := by
  have hMpos := blueSmallRadical_pos n z
  have hiff := blueSurvivors_coprime_iff n z hn hu hcop
  have hcast :
      (∑ k ∈ (blueSmallRadical n z).divisors,
          (ArithmeticFunction.moebius k : ℝ) *
            (if k ∣ u * (n - u) then (1 : ℝ) else 0)) =
        (if Nat.Coprime (blueSmallRadical n z) (u * (n - u)) then
          (1 : ℝ) else 0) := by
    have h := congrArg (fun x : ℤ => (x : ℝ))
      (Conjectures.Goldbach.FareyFullSieveRemainder_aux.ind_coprime
        (blueSmallRadical n z) (u * (n - u)) hMpos)
    push_cast at h
    calc
      (∑ k ∈ (blueSmallRadical n z).divisors,
          (ArithmeticFunction.moebius k : ℝ) *
            (if k ∣ u * (n - u) then (1 : ℝ) else 0))
          = ∑ k ∈ (blueSmallRadical n z).divisors,
              (if k ∣ u * (n - u) then
                (ArithmeticFunction.moebius k : ℝ) else 0) := by
            apply Finset.sum_congr rfl
            intro k _
            by_cases hk : k ∣ u * (n - u) <;> simp [hk]
      _ = (if Nat.Coprime (blueSmallRadical n z) (u * (n - u)) then
            (1 : ℝ) else 0) := h
  rw [hcast]
  simp [hiff]

/-- Möbius inversion for the central interval survivor count: the indicator of
`minFac (u*(n-u)) > z` is the full squarefree divisor sum over primes up to `z`
not dividing `n`. -/
theorem blueSurvivors_eq_moebius_sum (n z : ℕ) (hn : 64 ≤ n) :
    (blueSurvivors n z : ℝ) =
      ∑ k ∈ (blueSmallRadical n z).divisors,
        (ArithmeticFunction.moebius k : ℝ) *
          (((blueI n).filter
            (fun u => u.Coprime n ∧ k ∣ u * (n - u))).card : ℝ) := by
  classical
  let A : Finset ℕ := (blueI n).filter (fun u => u.Coprime n)
  have hA : ∀ u ∈ A, u ∈ blueI n ∧ u.Coprime n := by
    intro u hu
    simpa [A] using hu
  have hL : (blueSurvivors n z : ℝ) =
      ∑ u ∈ A, (if z < (u * (n - u)).minFac then (1 : ℝ) else 0) := by
    unfold blueSurvivors
    have hfilter : (blueI n).filter
        (fun u => u.Coprime n ∧ z < (u * (n - u)).minFac) =
        A.filter (fun u => z < (u * (n - u)).minFac) := by
      ext u
      simp [A, and_assoc]
    rw [hfilter, Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro u _
    split_ifs <;> simp
  rw [hL]
  calc
    ∑ u ∈ A, (if z < (u * (n - u)).minFac then (1 : ℝ) else 0)
        = ∑ u ∈ A, ∑ k ∈ (blueSmallRadical n z).divisors,
            (ArithmeticFunction.moebius k : ℝ) *
              (if k ∣ u * (n - u) then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro u hu
          exact blue_moebius_pointwise n z u hn (hA u hu).1 (hA u hu).2
    _ = ∑ k ∈ (blueSmallRadical n z).divisors,
          ∑ u ∈ A, (ArithmeticFunction.moebius k : ℝ) *
            (if k ∣ u * (n - u) then (1 : ℝ) else 0) := by
          rw [Finset.sum_comm]
    _ = ∑ k ∈ (blueSmallRadical n z).divisors,
          (ArithmeticFunction.moebius k : ℝ) *
            (∑ u ∈ A, if k ∣ u * (n - u) then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro k _
          rw [Finset.mul_sum]
    _ = ∑ k ∈ (blueSmallRadical n z).divisors,
          (ArithmeticFunction.moebius k : ℝ) *
            ((A.filter (fun u => k ∣ u * (n - u))).card : ℝ) := by
          apply Finset.sum_congr rfl
          intro k _
          congr 1
          rw [Finset.card_filter]
          push_cast
          apply Finset.sum_congr rfl
          intro u _
          split_ifs <;> simp
    _ = ∑ k ∈ (blueSmallRadical n z).divisors,
          (ArithmeticFunction.moebius k : ℝ) *
            (((blueI n).filter
              (fun u => u.Coprime n ∧ k ∣ u * (n - u))).card : ℝ) := by
          apply Finset.sum_congr rfl
          intro k _
          congr 1
          have hcard : A.filter (fun u => k ∣ u * (n - u)) =
              (blueI n).filter
                (fun u => u.Coprime n ∧ k ∣ u * (n - u)) := by
            ext u
            simp [A, and_assoc]
          rw [hcard]

/-- Truncated Möbius approximation for the survivor count, with the Farey
sieve remainder summed over all squarefree divisors up to `D`. -/
theorem blueSurvivors_truncated_moebius_approx (n z D : ℕ) (hn : 64 ≤ n)
    (hD : 1 ≤ D) :
    let S := (blueSmallRadical n z).divisors.filter
      (fun k => Squarefree k ∧ k ≤ D)
    |(∑ k ∈ S, (ArithmeticFunction.moebius k : ℝ) *
          (((blueI n).filter
            (fun u => u.Coprime n ∧ k ∣ u * (n - u))).card : ℝ)) -
        ((blueI n).card : ℝ) * (n.totient : ℝ) / (n : ℝ) *
          (∑ k ∈ S, (ArithmeticFunction.moebius k : ℝ) *
            (2 : ℝ) ^ k.primeFactors.card / (k : ℝ))| ≤
      (n.divisors.card : ℝ) * ((D : ℝ) * (1 + Real.log (D : ℝ))) := by
  intro S
  have hMpos := blueSmallRadical_pos n z
  have hMcop := blueSmallRadical_coprime n z
  have hS : ∀ k ∈ S, 0 < k ∧ Squarefree k ∧ k.Coprime n := by
    intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hkdiv, hksq, _⟩
    have hkdvd : k ∣ blueSmallRadical n z := (Nat.mem_divisors.mp hkdiv).1
    exact ⟨Nat.pos_of_dvd_of_pos hkdvd hMpos, hksq,
      Nat.Coprime.of_dvd_left hkdvd hMcop⟩
  have hc : ∀ k ∈ S, |(ArithmeticFunction.moebius k : ℝ)| ≤ 1 := by
    intro k _
    rw [← Int.cast_abs, ← Int.cast_one]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := k)
  have hlin := blueI_sieve_linear_approx n S
    (fun k => (ArithmeticFunction.moebius k : ℝ)) hn hS hc
  have hsub : S ⊆ Finset.Icc 1 D := by
    intro k hk
    rcases Finset.mem_filter.mp hk with ⟨_, _, hkle⟩
    have hkpos : 0 < k := (hS k hk).1
    exact Finset.mem_Icc.mpr ⟨by omega, hkle⟩
  have hsum_le : ∑ k ∈ S, (2 : ℝ) ^ k.primeFactors.card ≤
      ∑ k ∈ Finset.Icc 1 D, (2 : ℝ) ^ k.primeFactors.card :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun d _ _ => by positivity)
  have hroot := Conjectures.Goldbach.FareySieveRootTotal D hD
  have hτ : 0 ≤ (n.divisors.card : ℝ) := by positivity
  exact hlin.trans (mul_le_mul_of_nonneg_left (hsum_le.trans hroot) hτ)

private lemma blueMobiusWeight_mul_prime (q m : ℕ) (hq : q.Prime)
    (hm : m ≠ 0) (hqm : ¬ q ∣ m) :
    (ArithmeticFunction.moebius (q * m) : ℝ) *
        (2 : ℝ) ^ (q * m).primeFactors.card / ((q * m : ℕ) : ℝ) =
      (-2 / (q : ℝ)) *
        ((ArithmeticFunction.moebius m : ℝ) *
          (2 : ℝ) ^ m.primeFactors.card / (m : ℝ)) := by
  have hcop : Nat.Coprime q m := hq.coprime_iff_not_dvd.mpr hqm
  have hqnotmem : q ∉ m.primeFactors := by
    rw [Nat.mem_primeFactors]
    rintro ⟨_, hdiv, _⟩
    exact hqm hdiv
  have hcard : (q * m).primeFactors.card = m.primeFactors.card + 1 := by
    rw [Nat.primeFactors_mul hq.ne_zero hm]
    have hdisj : Disjoint q.primeFactors m.primeFactors := by
      rw [hq.primeFactors, Finset.disjoint_singleton_left]
      exact hqnotmem
    rw [Finset.card_union_of_disjoint hdisj, hq.primeFactors]
    simp only [Finset.card_singleton]
    omega
  rw [hcard, pow_succ]
  have hmu := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
  rw [hmu, ArithmeticFunction.moebius_apply_prime hq]
  push_cast
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  field_simp [hqR, hmR]

private lemma blueMobiusWeight_powerset (R : Finset ℕ)
    (hR : ∀ q ∈ R, q.Prime) :
    (∑ S ∈ R.powerset,
        (ArithmeticFunction.moebius (∏ q ∈ S, q) : ℝ) *
          (2 : ℝ) ^ (∏ q ∈ S, q).primeFactors.card /
            ((∏ q ∈ S, q : ℕ) : ℝ)) =
      ∏ q ∈ R, (1 - 2 / (q : ℝ)) := by
  classical
  induction R using Finset.induction_on with
  | empty =>
      simp [ArithmeticFunction.moebius]
  | @insert q R hqR ih =>
      have hq : q.Prime := hR q (Finset.mem_insert_self q R)
      have hR' : ∀ r ∈ R, r.Prime := by
        intro r hr
        exact hR r (Finset.mem_insert_of_mem hr)
      have hIH := ih hR'
      let f : ℕ → ℝ := fun k =>
        (ArithmeticFunction.moebius k : ℝ) *
          (2 : ℝ) ^ k.primeFactors.card / (k : ℝ)
      have hdisj : Disjoint R.powerset (R.powerset.image (insert q)) := by
        rw [Finset.disjoint_left]
        intro S hSleft hSright
        rcases Finset.mem_image.mp hSright with ⟨T, _, rfl⟩
        have hqnotS : q ∉ insert q T :=
          Finset.notMem_of_mem_powerset_of_notMem hSleft hqR
        exact hqnotS (Finset.mem_insert_self q T)
      have himg :
          (∑ S ∈ R.powerset.image (insert q),
              f (∏ r ∈ S, r)) =
            ∑ S ∈ R.powerset, f (∏ r ∈ insert q S, r) := by
        refine Finset.sum_image ?_
        intro S hS T hT hST
        have hqS : q ∉ S :=
          Finset.notMem_of_mem_powerset_of_notMem hS hqR
        have hqT : q ∉ T :=
          Finset.notMem_of_mem_powerset_of_notMem hT hqR
        have h := congrArg (fun U : Finset ℕ => U.erase q) hST
        simpa [Finset.erase_insert hqS, Finset.erase_insert hqT] using h
      have hfactor : ∀ S ∈ R.powerset,
          f (∏ r ∈ insert q S, r) =
            (-2 / (q : ℝ)) * f (∏ r ∈ S, r) := by
        intro S hS
        have hqnotS : q ∉ S :=
          Finset.notMem_of_mem_powerset_of_notMem hS hqR
        have hSsub : S ⊆ R := Finset.mem_powerset.mp hS
        have hprod0 : (∏ r ∈ S, r) ≠ 0 := by
          exact Finset.prod_ne_zero_iff.mpr fun r hr =>
            (hR' r (hSsub hr)).ne_zero
        have hqndiv : ¬ q ∣ ∏ r ∈ S, r := by
          intro hdiv
          rcases (hq.prime.dvd_finsetProd_iff id).mp hdiv with ⟨r, hrS, hqr⟩
          have hrR : r ∈ R := hSsub hrS
          have hreq : r = q :=
            ((hR' r hrR).dvd_iff_eq hq.ne_one).mp hqr
          exact hqR (by simpa [hreq] using hrR)
        rw [Finset.prod_insert hqnotS]
        exact blueMobiusWeight_mul_prime q (∏ r ∈ S, r) hq hprod0 hqndiv
      have hsecond :
          (∑ S ∈ R.powerset, f (∏ r ∈ insert q S, r)) =
            (-2 / (q : ℝ)) *
              (∑ S ∈ R.powerset, f (∏ r ∈ S, r)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl hfactor
      rw [Finset.powerset_insert, Finset.sum_union hdisj, himg, hsecond]
      rw [Finset.prod_insert hqR]
      change (∑ S ∈ R.powerset, f (∏ r ∈ S, r)) +
          (-2 / (q : ℝ)) *
            (∑ S ∈ R.powerset, f (∏ r ∈ S, r)) =
        (1 - 2 / (q : ℝ)) * ∏ r ∈ R, (1 - 2 / (r : ℝ))
      rw [show (∑ S ∈ R.powerset, f (∏ r ∈ S, r)) =
          ∏ r ∈ R, (1 - 2 / (r : ℝ)) by simpa [f] using hIH]
      ring

private lemma blueMobiusDensity_eq_prod (R : Finset ℕ)
    (hR : ∀ q ∈ R, q.Prime) :
    (∑ k ∈ (∏ q ∈ R, q).divisors,
        (ArithmeticFunction.moebius k : ℝ) *
          (2 : ℝ) ^ k.primeFactors.card / (k : ℝ)) =
      ∏ q ∈ R, (1 - 2 / (q : ℝ)) := by
  classical
  let M : ℕ := ∏ q ∈ R, q
  have h0 : M ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq => (hR q hq).ne_zero
  have hpf : M.primeFactors = R := by
    simpa [M] using Nat.primeFactors_prod hR
  have hsq : Squarefree M := by
    have h := Nat.squarefree_prod_primeFactors M
    rw [hpf] at h
    simpa [M] using h
  have hnorm : UniqueFactorizationMonoid.normalizedFactors M = R.val := by
    dsimp [M]
    have hnat : (∏ q ∈ R, q) = R.val.prod := by
      simpa only [Multiset.map_id', id_eq] using
        Finset.prod_eq_multiset_prod R id
    have hnf : UniqueFactorizationMonoid.normalizedFactors R.val.prod = R.val :=
      UniqueFactorizationMonoid.normalizedFactors_prod_of_prime
        (fun q hq => (hR q (by
          rw [Finset.mem_val] at hq
          exact hq)).prime)
    rw [hnat]
    exact hnf
  let f : ℕ → ℝ := fun k =>
    (ArithmeticFunction.moebius k : ℝ) *
      (2 : ℝ) ^ k.primeFactors.card / (k : ℝ)
  calc
    (∑ k ∈ M.divisors, f k)
        = ∑ k ∈ M.divisors.filter (fun k => Squarefree k), f k := by
          rw [Nat.divisors_filter_squarefree_of_squarefree hsq]
    _ = ∑ S ∈ (UniqueFactorizationMonoid.normalizedFactors M).toFinset.powerset,
          f S.val.prod := by
          exact Nat.sum_divisors_filter_squarefree (n := M) h0 (f := f)
    _ = ∑ S ∈ R.powerset, f (∏ q ∈ S, q) := by
          have hset : (UniqueFactorizationMonoid.normalizedFactors M).toFinset = R := by
            rw [hnorm]
            ext q
            simp
          rw [hset]
          refine Finset.sum_congr rfl ?_
          intro S _
          have hprod : (∏ q ∈ S, q) = S.val.prod := by
            simpa only [Multiset.map_id', id_eq] using
              Finset.prod_eq_multiset_prod S id
          exact congrArg f hprod.symm
    _ = ∏ q ∈ R, (1 - 2 / (q : ℝ)) := by
          simpa [f] using blueMobiusWeight_powerset R hR

/-- The full Möbius main term for the survivor sieve is exactly the Euler product
appearing in `blueV`. -/
theorem blueMobiusDensity_eq_eulerProduct (n z : ℕ) :
    (∑ k ∈ (blueSmallRadical n z).divisors,
        (ArithmeticFunction.moebius k : ℝ) *
          (2 : ℝ) ^ k.primeFactors.card / (k : ℝ)) =
      ∏ q ∈ (blueP z).filter (fun q => ¬ q ∣ n), (1 - 2 / (q : ℝ)) := by
  simpa [blueSmallRadical] using
    blueMobiusDensity_eq_prod ((blueP z).filter (fun q => ¬ q ∣ n))
      (fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2)

/-- Normalizing the full Möbius sum recovers the exact main density `blueV n z`. -/
theorem blueMobiusMainTerm_eq_blueV (n z : ℕ) :
    ((blueI n).card : ℝ) * (n.totient : ℝ) / (n : ℝ) *
        (∑ k ∈ (blueSmallRadical n z).divisors,
          (ArithmeticFunction.moebius k : ℝ) *
            (2 : ℝ) ^ k.primeFactors.card / (k : ℝ)) =
      blueV n z := by
  rw [blueMobiusDensity_eq_eulerProduct]
  rfl

end
end Conjectures.Goldbach
