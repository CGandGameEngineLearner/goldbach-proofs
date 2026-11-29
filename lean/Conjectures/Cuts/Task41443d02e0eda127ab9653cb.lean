import Mathlib

namespace Conjectures.Cuts.Task41443d02e0eda127ab9653cb_aux

/-- The prime factors of `x2` that also divide `x1` are exactly the prime factors of `gcd x1 x2`. -/
lemma filter_eq {x1 x2 : ℕ} (hx2 : 0 < x2) :
    x2.primeFactors.filter (fun p => p ∣ x1) = (x1.gcd x2).primeFactors := by
  ext p
  simp only [Finset.mem_filter, Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨hp, hdvd, _⟩, hx1⟩
    exact ⟨hp, Nat.dvd_gcd hx1 hdvd,
      Nat.ne_of_gt (Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right x1 x2) hx2)⟩
  · rintro ⟨hp, hdvd, _⟩
    have h := Nat.dvd_gcd_iff.mp hdvd
    exact ⟨⟨hp, h.2, by omega⟩, h.1⟩

/-- Euler's product formula in the form `n / φ n = ∏ p ∣ n, p / (p - 1)`, over `ℝ`. -/
lemma main {x1 x2 : ℕ} (hx2 : 0 < x2) :
    (∏ p ∈ x2.primeFactors, if p ∣ x1 then (p : ℝ) / ((p : ℝ) - (1 : ℝ)) else (1 : ℝ)) =
      ((x1.gcd x2 : ℕ) : ℝ) / (((x1.gcd x2).totient : ℕ) : ℝ) := by
  classical
  set g := x1.gcd x2
  have hg0 : g ≠ 0 := by
    have hd : g ∣ x2 := Nat.gcd_dvd_right x1 x2
    exact Nat.ne_of_gt (Nat.pos_of_dvd_of_pos hd hx2)
  have hset : x2.primeFactors.filter (fun p => p ∣ x1) = g.primeFactors :=
    filter_eq hx2
  have hL : (∏ p ∈ x2.primeFactors, if p ∣ x1 then (p : ℝ) / ((p : ℝ) - (1 : ℝ)) else (1 : ℝ)) =
      ∏ p ∈ g.primeFactors, (p : ℝ) / ((p : ℝ) - (1 : ℝ)) := by
    rw [← Finset.prod_filter, hset]
  rw [hL]
  have hq := Nat.totient_eq_mul_prod_factors g
  have hR : ((g.totient : ℕ) : ℝ) = (g : ℝ) * ∏ p ∈ g.primeFactors, (1 - ((p : ℝ))⁻¹) := by
    have h := congrArg (fun q : ℚ => (q : ℝ)) hq
    push_cast at h
    exact h
  have hterm : ∀ p ∈ g.primeFactors, (1 - ((p : ℝ))⁻¹) = ((p : ℝ) - 1) / (p : ℝ) := by
    intro p hp
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
    field_simp
  rw [hR, Finset.prod_congr rfl hterm]
  have hpR : ∀ p ∈ g.primeFactors, (p : ℝ) ≠ 0 := by
    intro p hp
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    exact_mod_cast (by omega : p ≠ 0)
  have hqR : ∀ p ∈ g.primeFactors, ((p : ℝ) - 1) ≠ 0 := by
    intro p hp
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
    linarith
  have hA : (∏ p ∈ g.primeFactors, (p : ℝ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hpR
  have hB : (∏ p ∈ g.primeFactors, ((p : ℝ) - 1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hqR
  have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hg0
  rw [Finset.prod_div_distrib, Finset.prod_div_distrib]
  field_simp

end Conjectures.Cuts.Task41443d02e0eda127ab9653cb_aux

theorem Conjectures.Cuts.Task41443d02e0eda127ab9653cb :
    ∀ (x1 x2 : ℕ), (0 : ℕ) < x2 → (∏ x4 ∈ x2.primeFactors, if x4 ∣ x1 then ↑x4 / (↑x4 - (1 : ℝ)) else (1 : ℝ)) = ↑(x1.gcd x2) / ↑(x1.gcd x2).totient := by
  intro x1 x2 hx2
  exact Conjectures.Cuts.Task41443d02e0eda127ab9653cb_aux.main hx2
