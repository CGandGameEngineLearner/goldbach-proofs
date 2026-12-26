import Mathlib

theorem Conjectures.Goldbach.SurplusAffineSignedSplit : (by
  classical
  exact
    ∀ δ : ℝ, 0 < δ → δ < 1/20 → ∀ ε : ℝ, 0 < ε → ε < 1/1000 → ∀ N : ℕ, 4 ≤ N →
    let L := Real.log (N : ℝ)
    let c : ℝ := 1/2 - δ
    let Z := (N : ℝ) ^ ((1:ℝ)/2 + ε)
    let σ := 2 * (∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1) * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ)-1)/((p : ℝ)-2)
    let M := σ * (N : ℝ) / L^2
    let lo := (N : ℝ)/L^300
    let X := (Finset.Icc (2:ℕ) (N-2)).filter fun (x : ℕ) => x.Coprime N ∧ lo ≤ (x:ℝ) ∧ lo ≤ ((N-x:ℕ):ℝ)
    let br : (ℕ → ℝ) → (ℕ → ℝ) → ℝ := fun f g => (∑ x ∈ X, f x * g (N-x)) / M
    let μ : ℕ → ℝ := fun d => (ArithmeticFunction.moebius d : ℝ)
    let A : ℕ → Finset ℕ := fun n => n.primeFactors.filter fun r => N < r^3 ∧ (r:ℝ) ≤ (N:ℝ)^c
    let h : ℕ → ℝ := fun r => 1/(1-Real.log r/L)
    let C : ℕ → ℝ := fun n => 1 + ∑ r ∈ A n, h r
    let U : ℕ → ℝ := fun _ => 1
    let t : ℝ → ℕ → ℝ := fun V d => Real.log (V/(d:ℝ))/L
    let w : ℕ → ℝ := fun d => max (-t Z d) 0
    let H : (ℕ → ℝ) → ℕ → ℝ := fun f n => ∑ d ∈ n.divisors, μ d * f d * w d
    let R := br (H U) (H C)
    let z : ℕ → ℂ := fun r => 1 - (h r:ℂ)/2 + Complex.I * (h r:ℂ)/2
    let K : ℕ → ℝ := fun n => (∏ r ∈ A n, z r).re
    R = 3 * br (H U) (H U) - 2 * br (H U) (H K)) := by
  classical
  intro δ _ _ ε _ _ N hN L c Z σ M lo X br μ A h C U t w H R z K
  have hcard : ∀ d : ℕ, 1 ≤ d → d ≤ N → (A d).card ≤ 2 := by
    intro d hd1 hdN
    by_contra hgt
    have h3 : 3 ≤ (A d).card := by omega
    obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq h3
    have hs_prime : ∀ r ∈ s, r.Prime := fun r hr =>
      (Nat.mem_primeFactors.mp (Finset.mem_filter.mp (hs_sub hr)).1).1
    have hs_dvd : ∀ r ∈ s, r ∣ d := fun r hr =>
      (Nat.mem_primeFactors.mp (Finset.mem_filter.mp (hs_sub hr)).1).2.1
    have hs_gt : ∀ r ∈ s, N < r ^ 3 := fun r hr =>
      (Finset.mem_filter.mp (hs_sub hr)).2.1
    have hprod_dvd : (∏ r ∈ s, r) ∣ d :=
      Finset.prod_primes_dvd d (fun r hr => (hs_prime r hr).prime) hs_dvd
    have hprod_le : ∏ r ∈ s, r ≤ N :=
      le_trans (Nat.le_of_dvd hd1 hprod_dvd) hdN
    have hpow_gt : N ^ 3 < (∏ r ∈ s, r) ^ 3 := by
      obtain ⟨a, b, e, hab, hae, hbe, rfl⟩ := Finset.card_eq_three.mp hs_card
      have ha : N < a ^ 3 := hs_gt a (by simp)
      have hb : N < b ^ 3 := hs_gt b (by simp)
      have he : N < e ^ 3 := hs_gt e (by simp)
      rw [Finset.prod_insert (by simp [hab, hae]), Finset.prod_insert (by simp [hbe]),
        Finset.prod_singleton]
      have hcalc : (a * (b * e)) ^ 3 = a ^ 3 * b ^ 3 * e ^ 3 := by ring
      rw [hcalc]
      calc N ^ 3 = N * N * N := by ring
        _ < a ^ 3 * b ^ 3 * e ^ 3 := by
            gcongr
    have : (∏ r ∈ s, r) ^ 3 ≤ N ^ 3 := Nat.pow_le_pow_left hprod_le 3
    omega
  have hfin : ∀ s : Finset ℕ, s.card ≤ 2 → 1 + ∑ r ∈ s, h r = 3 - 2 * (∏ r ∈ s, z r).re := by
    intro s hs
    have hcases : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · rw [Finset.card_eq_zero.mp h0]; norm_num
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
      simp only [Finset.sum_singleton, Finset.prod_singleton, z]
      norm_num
      ring
    · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
      simp only [Finset.sum_pair hab, Finset.prod_pair hab, z, Complex.mul_re,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im]
      ring
  have hCK : ∀ d : ℕ, 1 ≤ d → d ≤ N → C d = 3 * U d - 2 * K d := by
    intro d hd1 hdN
    dsimp only [C, U, K]
    rw [hfin (A d) (hcard d hd1 hdN)]
    ring
  have hH : ∀ x ∈ X, H C (N - x) = 3 * H U (N - x) - 2 * H K (N - x) := by
    intro x hx
    have hx_le : x ≤ N - 2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).2
    have hpos : 0 < N - x := by omega
    dsimp only [H]
    calc ∑ d ∈ (N - x).divisors, μ d * C d * w d
        = ∑ d ∈ (N - x).divisors, (3 * (μ d * U d * w d) - 2 * (μ d * K d * w d)) := by
          refine Finset.sum_congr rfl fun d hd => ?_
          have hd_dvd : d ∣ N - x := Nat.dvd_of_mem_divisors hd
          have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd hpos
          have hd_le : d ≤ N := le_trans (Nat.le_of_dvd hpos hd_dvd) (Nat.sub_le N x)
          rw [hCK d hd_pos hd_le]; ring
      _ = 3 * ∑ d ∈ (N - x).divisors, μ d * U d * w d -
          2 * ∑ d ∈ (N - x).divisors, μ d * K d * w d := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  dsimp only [R, br]
  have hsum : ∑ x ∈ X, H U x * H C (N - x) =
      3 * ∑ x ∈ X, H U x * H U (N - x) - 2 * ∑ x ∈ X, H U x * H K (N - x) := by
    calc ∑ x ∈ X, H U x * H C (N - x)
        = ∑ x ∈ X, (3 * (H U x * H U (N - x)) - 2 * (H U x * H K (N - x))) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [hH x hx]; ring
      _ = 3 * ∑ x ∈ X, H U x * H U (N - x) - 2 * ∑ x ∈ X, H U x * H K (N - x) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hsum]; ring
