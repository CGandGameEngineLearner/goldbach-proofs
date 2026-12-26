import Mathlib
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.Upper05

/- Adapted for mod-4 ternary Goldbach from
   Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.Upper05,
   Apache License 2.0 (Elliot Glazer, Charlie Reams, Harald Helfgott). -/

noncomputable section
open Finset Real TernaryGoldbach GoldbachSingular ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius

namespace A002145Analytic

def shiftDen (q b : ℕ) : ℕ :=
  (4 * q) / Nat.gcd (4 * b + q) (4 * q)

def shiftNum (q b : ℕ) : ℕ :=
  (4 * b + q) / Nat.gcd (4 * b + q) (4 * q)

theorem shift_rat_eq {q b : ℕ} (hq : 0 < q) :
    (b : ℝ) / q + 1 / 4 = (shiftNum q b : ℝ) / (shiftDen q b : ℝ) := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  set g := Nat.gcd (4 * b + q) (4 * q)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  have hgn : g ∣ 4 * b + q := Nat.gcd_dvd_left _ _
  have hgd : g ∣ 4 * q := Nat.gcd_dvd_right _ _
  have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
  have h1 : (shiftNum q b : ℝ) * g = (4 * b + q : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel hgn
  have h2 : (shiftDen q b : ℝ) * g = (4 * q : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel hgd
  have hden0 : (shiftDen q b : ℝ) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h2
    have : (0 : ℝ) < 4 * q := by positivity
    linarith
  field_simp [hq0, hden0]
  have h3 : (4 * b + q : ℝ) * (shiftDen q b : ℝ) = (shiftNum q b : ℝ) * (4 * q : ℝ) := by
    have : ((4 * b + q : ℝ) * (shiftDen q b : ℝ)) * g =
        ((shiftNum q b : ℝ) * (4 * q : ℝ)) * g := by
      calc _ = (4 * b + q : ℝ) * ((shiftDen q b : ℝ) * g) := by ring
           _ = (4 * b + q : ℝ) * (4 * q : ℝ) := by rw [h2]
           _ = ((shiftNum q b : ℝ) * g) * (4 * q : ℝ) := by rw [h1]
           _ = _ := by ring
    exact mul_right_cancel₀ hgR this
  linarith

theorem shift_coprime {q b : ℕ} (hq : 0 < q) :
    Nat.Coprime (shiftNum q b) (shiftDen q b) :=
  Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ (by omega))

theorem shiftDen_pos {q b : ℕ} (hq : 0 < q) : 0 < shiftDen q b :=
  Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _))
    (Nat.gcd_pos_of_pos_right _ (by omega))

private theorem coprime_add_mul_four {q b : ℕ} (hcop : Nat.Coprime b q) :
    Nat.Coprime (4 * b + q) q ∨ ¬ Nat.Coprime 4 q := by
  by_cases h4 : Nat.Coprime 4 q
  · left
    have h4b : Nat.Coprime (4 * b) q := h4.mul_left hcop
    simpa [Nat.add_comm] using (Nat.coprime_add_self_right.mpr h4b)
  · exact Or.inr h4

private theorem coprime_add_right_self {a b : ℕ} (h : Nat.Coprime a b) : Nat.Coprime (a + b) b := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_add_self_right, Nat.gcd_comm]; exact h.gcd_eq_one

private theorem coprime_mod_left' {a m : ℕ} (h : Nat.Coprime a m) : Nat.Coprime (a % m) m := by
  rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec, Nat.gcd_comm]; exact h.gcd_eq_one

private theorem coprime_two_of_odd {n : ℕ} (h : n % 2 = 1) : Nat.Coprime n 2 :=
  Nat.coprime_two_right.mpr (Nat.odd_iff.mpr h)

theorem shiftDen_odd {q b : ℕ} (hcop : Nat.Coprime b q) (hodd : Odd q) :
    shiftDen q b = 4 * q := by
  have h4q : Nat.Coprime 4 q := (Nat.coprime_two_left.mpr hodd).pow_left 2
  have hcq : Nat.Coprime (4 * b + q) q :=
    coprime_add_right_self (h4q.mul_left hcop)
  have hodd_sum : (4 * b + q) % 2 = 1 := by
    have := Nat.odd_iff.mp hodd; omega
  have hc4 : Nat.Coprime (4 * b + q) 4 := (coprime_two_of_odd hodd_sum).pow_right 2
  have hgcd : Nat.gcd (4 * b + q) (4 * q) = 1 := (hc4.mul_right hcq).gcd_eq_one
  unfold shiftDen; rw [hgcd, Nat.div_one]

theorem shiftDen_two_mod_four {q b : ℕ} (hcop : Nat.Coprime b q) (hq2 : q % 4 = 2) :
    shiftDen q b = 2 * q := by
  have hu_def : q = 2 * (q / 2) := by omega
  set u := q / 2
  have hu_odd : u % 2 = 1 := by omega
  have hb_odd : b % 2 = 1 := by
    by_contra h
    have : 2 ∣ Nat.gcd b q := Nat.dvd_gcd (by omega) (by omega)
    rw [hcop.gcd_eq_one] at this; omega
  have hcu : Nat.Coprime b u := hcop.coprime_dvd_right ⟨2, by omega⟩
  have hc2 : Nat.Coprime 2 u := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hu_odd)
  have hcu_sum : Nat.Coprime (2 * b + u) u :=
    coprime_add_right_self (hc2.mul_left hcu)
  have hodd_sum : (2 * b + u) % 2 = 1 := by omega
  have hc4 : Nat.Coprime (2 * b + u) 4 := (coprime_two_of_odd hodd_sum).pow_right 2
  have hgcd : Nat.gcd (4 * b + q) (4 * q) = 2 := by
    rw [show 4 * b + q = 2 * (2 * b + u) by omega, show 4 * q = 2 * (4 * u) by omega,
      Nat.gcd_mul_left, (hc4.mul_right hcu_sum).gcd_eq_one, mul_one]
  unfold shiftDen; rw [hgcd]; omega

theorem shiftDen_zero_mod_eight {q b : ℕ} (hcop : Nat.Coprime b q) (hq8 : q % 8 = 0) :
    shiftDen q b = q := by
  set u := q / 4
  have hqu : q = 4 * u := by omega
  have hu_even : u % 2 = 0 := by omega
  have hb_odd : b % 2 = 1 := by
    by_contra h
    have : 2 ∣ Nat.gcd b q := Nat.dvd_gcd (by omega) (by omega)
    rw [hcop.gcd_eq_one] at this; omega
  have hcu : Nat.Coprime b u := hcop.coprime_dvd_right ⟨4, by omega⟩
  have hcu_sum : Nat.Coprime (b + u) u := coprime_add_right_self hcu
  have hodd_sum : (b + u) % 2 = 1 := by omega
  have hc4 : Nat.Coprime (b + u) 4 := (coprime_two_of_odd hodd_sum).pow_right 2
  have hgcd : Nat.gcd (4 * b + q) (4 * q) = 4 := by
    rw [show 4 * b + q = 4 * (b + u) by omega, show 4 * q = 4 * (4 * u) by omega,
      Nat.gcd_mul_left, (hc4.mul_right hcu_sum).gcd_eq_one, mul_one]
  unfold shiftDen; rw [hgcd]; omega

theorem shiftDen_four_mul_odd_eq2 {q b : ℕ} (hcop : Nat.Coprime b q)
    (hq4 : q % 8 = 4) (hsum : (b + q / 4) % 4 = 2) :
    shiftDen q b = q / 2 := by
  set u := q / 4
  have hqu : q = 4 * u := by omega
  have hu_odd : u % 2 = 1 := by omega
  have hcu : Nat.Coprime b u := hcop.coprime_dvd_right ⟨4, by omega⟩
  have hcu_sum : Nat.Coprime ((b + u) / 2) u := by
    have hs : Nat.Coprime (b + u) u := coprime_add_right_self hcu
    exact hs.coprime_dvd_left ⟨2, by omega⟩
  have hodd_half : ((b + u) / 2) % 2 = 1 := by omega
  have hc2 : Nat.Coprime ((b + u) / 2) 2 := coprime_two_of_odd hodd_half
  have hgcd : Nat.gcd (4 * b + q) (4 * q) = 8 := by
    rw [show 4 * b + q = 8 * ((b + u) / 2) by omega, show 4 * q = 8 * (2 * u) by omega,
      Nat.gcd_mul_left, (hc2.mul_right hcu_sum).gcd_eq_one, mul_one]
  unfold shiftDen; rw [hgcd]; omega

theorem shiftDen_four_mul_odd_eq0 {q b : ℕ} (hcop : Nat.Coprime b q)
    (hq4 : q % 8 = 4) (hsum : (b + q / 4) % 4 = 0) :
    shiftDen q b = q / 4 := by
  set u := q / 4
  have hqu : q = 4 * u := by omega
  have hcu : Nat.Coprime b u := hcop.coprime_dvd_right ⟨4, by omega⟩
  have hcu_sum : Nat.Coprime ((b + u) / 4) u := by
    have hs : Nat.Coprime (b + u) u := coprime_add_right_self hcu
    exact hs.coprime_dvd_left ⟨4, by omega⟩
  have hgcd : Nat.gcd (4 * b + q) (4 * q) = 16 := by
    rw [show 4 * b + q = 16 * ((b + u) / 4) by omega, show 4 * q = 16 * u by omega,
      Nat.gcd_mul_left, hcu_sum.gcd_eq_one, mul_one]
  unfold shiftDen; rw [hgcd]; omega

theorem shiftDen_cases {q b : ℕ} (hq : 0 < q) (hcop : Nat.Coprime b q) :
    (q % 2 = 1 ∧ shiftDen q b = 4 * q ∧ (shiftDen q b).totient = 2 * q.totient) ∨
    (q % 4 = 2 ∧ shiftDen q b = 2 * q ∧ (shiftDen q b).totient = 2 * q.totient) ∨
    (q % 8 = 0 ∧ shiftDen q b = q ∧ (shiftDen q b).totient = q.totient) ∨
    (q % 8 = 4 ∧ (b + q / 4) % 4 = 2 ∧ shiftDen q b = q / 2 ∧ q.totient = 2 * (shiftDen q b).totient) ∨
    (q % 8 = 4 ∧ (b + q / 4) % 4 = 0 ∧ shiftDen q b = q / 4 ∧ q.totient = 2 * (shiftDen q b).totient) := by
  by_cases h1 : q % 2 = 1
  · left
    have hodd : Odd q := Nat.odd_iff.mpr h1
    have hd := shiftDen_odd hcop hodd
    have hφ : (4 * q).totient = 2 * q.totient := by
      have hc : Nat.Coprime 4 q := (Nat.coprime_two_left.mpr hodd).pow_left 2
      rw [Nat.totient_mul hc, show Nat.totient 4 = 2 by decide]
    exact ⟨h1, hd, by rw [hd, hφ]⟩
  by_cases h2 : q % 4 = 2
  · right; left
    have hd := shiftDen_two_mod_four hcop h2
    have hφ : (2 * q).totient = 2 * q.totient := by
      set u := q / 2
      have hqu : q = 2 * u := by omega
      have hu_odd : Odd u := Nat.odd_iff.mpr (by omega)
      have hc2 : Nat.Coprime 2 u := Nat.coprime_two_left.mpr hu_odd
      have hc4 : Nat.Coprime 4 u := hc2.pow_left 2
      rw [hqu, show 2 * (2 * u) = 4 * u by ring, Nat.totient_mul hc4, Nat.totient_mul hc2]
      have ht2 : Nat.totient 2 = 1 := by decide
      have ht4 : Nat.totient 4 = 2 := by decide
      rw [ht2, ht4]; ring
    exact ⟨h2, hd, by rw [hd, hφ]⟩
  by_cases h8 : q % 8 = 0
  · right; right; left
    have hd := shiftDen_zero_mod_eight hcop h8
    exact ⟨h8, hd, by rw [hd]⟩
  · have h4 : q % 8 = 4 := by omega
    set u := q / 4
    have hqu : q = 4 * u := by omega
    have hu_odd : Odd u := Nat.odd_iff.mpr (by omega)
    have hb_odd : b % 2 = 1 := by
      by_contra h
      have : 2 ∣ Nat.gcd b q := Nat.dvd_gcd (by omega) (by omega)
      rw [hcop.gcd_eq_one] at this; omega
    have hc4 : Nat.Coprime 4 u := (Nat.coprime_two_left.mpr hu_odd).pow_left 2
    have hc2 : Nat.Coprime 2 u := Nat.coprime_two_left.mpr hu_odd
    have ht4 : Nat.totient 4 = 2 := by decide
    have ht2 : Nat.totient 2 = 1 := by decide
    have hφq : q.totient = 2 * u.totient := by
      rw [hqu, Nat.totient_mul hc4, ht4]
    have hsum_even : (b + u) % 2 = 0 := by omega
    by_cases hs2 : (b + u) % 4 = 2
    · right; right; right; left
      have hd := shiftDen_four_mul_odd_eq2 hcop h4 hs2
      have hhd : shiftDen q b = 2 * u := by omega
      have hφs : (shiftDen q b).totient = u.totient := by
        rw [hhd, Nat.totient_mul hc2, ht2, one_mul]
      exact ⟨h4, hs2, hd, by omega⟩
    · right; right; right; right
      have hs0 : (b + u) % 4 = 0 := by omega
      have hd := shiftDen_four_mul_odd_eq0 hcop h4 hs0
      have hhd : shiftDen q b = u := by omega
      exact ⟨h4, hs0, hd, by rw [hhd, hφq]⟩

theorem shiftDen_bounds {q b : ℕ} (hq : 0 < q) (hcop : Nat.Coprime b q) :
    q ≤ 4 * shiftDen q b ∧ shiftDen q b ≤ 4 * q := by
  rcases shiftDen_cases hq hcop with ⟨_, hd, _⟩ | ⟨_, hd, _⟩ | ⟨_, hd, _⟩ | ⟨_, _, hd, _⟩ | ⟨_, _, hd, _⟩ <;> omega

theorem totient_shiftDen_lower {q b : ℕ} (hq : 0 < q) (hcop : Nat.Coprime b q) :
    q.totient ≤ 2 * (shiftDen q b).totient := by
  rcases shiftDen_cases hq hcop with ⟨_, _, hφ⟩ | ⟨_, _, hφ⟩ | ⟨_, _, hφ⟩ | ⟨_, _, _, hφ⟩ | ⟨_, _, _, hφ⟩ <;> omega

def ratAmp1 (q b : ℕ) : ℂ :=
  let q' := shiftDen q b
  (((μ q : ℂ) / (q.totient : ℂ)) - Complex.I * ((μ q' : ℂ) / (q'.totient : ℂ))) / 2

def centrePhase1 (N q : ℕ) : ℂ :=
  ∑ b ∈ (range q).filter (fun b => Nat.Coprime b q),
    (ratAmp1 q b) ^ 3 * e (-(N * ((b : ℝ) / q)))

private theorem e_add_int (t : ℝ) (k : ℤ) : e (t + k) = e t := by
  rw [e_add]
  have hk : e (k : ℝ) = 1 := by
    rw [e, show 2 * (π : ℂ) * Complex.I * ((k : ℝ) : ℂ) = k * (2 * π * Complex.I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I k
  rw [hk, mul_one]

private theorem e_neg_three_fourths : e (3 / 4 : ℝ) = -Complex.I := by
  rw [e, show 2 * (π : ℂ) * Complex.I * ((3 / 4 : ℝ) : ℂ) = (3 * (π / 2)) * Complex.I by push_cast; ring]
  rw [Complex.exp_mul_I]
  have hc : Complex.cos (3 * (π / 2) : ℂ) = 0 := by
    rw [show (3 * ((π : ℂ) / 2)) = ((3 * (π / 2) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cos, show 3 * (π / 2 : ℝ) = π / 2 + π by ring,
      Real.cos_add_pi, Real.cos_pi_div_two, neg_zero, Complex.ofReal_zero]
  have hs : Complex.sin (3 * (π / 2) : ℂ) = -1 := by
    rw [show (3 * ((π : ℂ) / 2)) = ((3 * (π / 2) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_sin, show 3 * (π / 2 : ℝ) = π / 2 + π by ring,
      Real.sin_add_pi, Real.sin_pi_div_two, Complex.ofReal_neg, Complex.ofReal_one]
  rw [hc, hs]
  ring

private theorem e_nat_div_four {N : ℕ} (hn3 : N % 4 = 3) : e ((N : ℝ) / 4) = -Complex.I := by
  have heq : (N : ℝ) / 4 = 3 / 4 + ((N / 4 : ℕ) : ℤ) := by
    have hN : N = 3 + 4 * (N / 4) := by omega
    have hNR : (N : ℝ) = 3 + 4 * ((N / 4 : ℕ) : ℝ) := by exact_mod_cast hN
    rw [hNR, Int.cast_natCast]; ring
  rw [heq, e_add_int, e_neg_three_fourths]

private theorem mu_four_mul_eq_zero (k : ℕ) : μ (4 * k) = 0 := by
  apply ArithmeticFunction.moebius_eq_zero_of_not_squarefree
  intro hs
  have := hs 2 ⟨k, by ring⟩
  norm_num at this

theorem centrePhase1_odd {N q : ℕ} (hodd : Odd q) :
    centrePhase1 N q = (1 / 8 : ℂ) * fourierCoefficient N q := by
  unfold centrePhase1 fourierCoefficient
  rw [Finset.mul_sum, Finset.mul_sum]
  apply sum_congr rfl
  intro b hb
  have hcop : Nat.Coprime b q := (mem_filter.mp hb).2
  have hd : shiftDen q b = 4 * q := shiftDen_odd hcop hodd
  simp only [ratAmp1, hd, mu_four_mul_eq_zero, Int.cast_zero, zero_div, mul_zero, sub_zero]
  ring

theorem centrePhase1_two_mod_four {N q : ℕ} (hq2 : q % 4 = 2) :
    centrePhase1 N q = (1 / 8 : ℂ) * fourierCoefficient N q := by
  unfold centrePhase1 fourierCoefficient
  rw [Finset.mul_sum, Finset.mul_sum]
  apply sum_congr rfl
  intro b hb
  have hcop : Nat.Coprime b q := (mem_filter.mp hb).2
  have hd : shiftDen q b = 2 * q := shiftDen_two_mod_four hcop hq2
  have hmu : μ (2 * q) = 0 := by
    rw [show 2 * q = 4 * (q / 2) by omega]
    exact mu_four_mul_eq_zero _
  simp only [ratAmp1, hd, hmu, Int.cast_zero, zero_div, mul_zero, sub_zero]
  ring

theorem centrePhase1_zero_mod_eight {N q : ℕ} (hq8 : q % 8 = 0) :
    centrePhase1 N q = 0 := by
  unfold centrePhase1
  apply sum_eq_zero
  intro b hb
  have hcop : Nat.Coprime b q := (mem_filter.mp hb).2
  have hd : shiftDen q b = q := shiftDen_zero_mod_eight hcop hq8
  have hmu : μ q = 0 := by
    rw [show q = 4 * (q / 4) by omega]
    exact mu_four_mul_eq_zero _
  simp only [ratAmp1, hd, hmu, Int.cast_zero, zero_div, mul_zero, sub_self, zero_div,
    zero_pow (by decide : 3 ≠ 0), zero_mul]

theorem centrePhase1_four_mul_odd {N u : ℕ} (hn3 : N % 4 = 3) (hu : Odd u) :
    centrePhase1 N (4 * u) = (1 / 8 : ℂ) * fourierCoefficient N u +
      (1 / 8 : ℂ) * fourierCoefficient N (2 * u) := by
  have hu_odd : u % 2 = 1 := Nat.odd_iff.mp hu
  have hu_pos : 0 < u := by omega
  have hq4 : (4 * u) % 8 = 4 := by omega
  have hmu4 : μ (4 * u) = 0 := mu_four_mul_eq_zero u
  set S := (range (4 * u)).filter (fun b => Nat.Coprime b (4 * u))
  set S0 := S.filter (fun b => (b + u) % 4 = 0)
  set S2 := S.filter (fun b => (b + u) % 4 = 2)
  have hpart : S = S0 ∪ S2 := by
    ext b; simp only [S0, S2, mem_union, mem_filter]
    constructor
    · intro hb
      have hcop : Nat.Coprime b (4 * u) := by
        have hb' := mem_filter.mp hb; exact hb'.2
      have hb_odd : b % 2 = 1 := by
        by_contra h
        have : 2 ∣ Nat.gcd b (4 * u) := Nat.dvd_gcd (by omega) (by omega)
        rw [hcop.gcd_eq_one] at this; omega
      by_cases h0 : (b + u) % 4 = 0
      · exact Or.inl ⟨hb, h0⟩
      · exact Or.inr ⟨hb, by omega⟩
    · rintro (⟨hb, _⟩ | ⟨hb, _⟩) <;> exact hb
  have hdisj : Disjoint S0 S2 := by
    rw [Finset.disjoint_left]
    intro b h0 h2
    have e0 := (mem_filter.mp h0).2
    have e2 := (mem_filter.mp h2).2
    omega
  have hsum0 : ∑ b ∈ S0, (ratAmp1 (4 * u) b) ^ 3 * e (-(N * ((b : ℝ) / (4 * u)))) =
      (1 / 8 : ℂ) * fourierCoefficient N u := by
    unfold fourierCoefficient
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_bij (fun b _ => ((b + u) / 4) % u) ?_ ?_ ?_ ?_
    · intro b hb
      obtain ⟨hbS, h0⟩ := mem_filter.mp hb
      have hcop := (mem_filter.mp hbS).2
      rw [mem_filter, mem_range]
      refine ⟨Nat.mod_lt _ hu_pos, ?_⟩
      have hcu : Nat.Coprime b u := hcop.coprime_dvd_right ⟨4, mul_comm 4 u⟩
      have hcs : Nat.Coprime (b + u) u := coprime_add_right_self hcu
      have hcd : Nat.Coprime ((b + u) / 4) u := hcs.coprime_dvd_left ⟨4, by omega⟩
      exact coprime_mod_left' hcd
    · intro b₁ hb₁ b₂ hb₂ heq
      obtain ⟨hbS₁, h0₁⟩ := mem_filter.mp hb₁
      obtain ⟨hbS₂, h0₂⟩ := mem_filter.mp hb₂
      have hr₁ : b₁ < 4 * u := mem_range.mp (mem_filter.mp hbS₁).1
      have hr₂ : b₂ < 4 * u := mem_range.mp (mem_filter.mp hbS₂).1
      have hmod_mul : ∀ m : ℕ, m % u * 4 = (4 * m) % (4 * u) := fun m => by
        rw [Nat.mul_mod_mul_left, mul_comm]
      have h1 : (b₁ + u) % (4 * u) = (b₂ + u) % (4 * u) := by
        have e1 : (b₁ + u) / 4 % u * 4 = (b₁ + u) % (4 * u) := by
          rw [hmod_mul, show 4 * ((b₁ + u) / 4) = b₁ + u by omega]
        have e2 : (b₂ + u) / 4 % u * 4 = (b₂ + u) % (4 * u) := by
          rw [hmod_mul, show 4 * ((b₂ + u) / 4) = b₂ + u by omega]
        rw [← e1, ← e2, heq]
      by_cases hle1 : b₁ + u < 4 * u <;> by_cases hle2 : b₂ + u < 4 * u
      · rw [Nat.mod_eq_of_lt hle1, Nat.mod_eq_of_lt hle2] at h1; omega
      · rw [Nat.mod_eq_of_lt hle1, show (b₂ + u) % (4 * u) = b₂ + u - 4 * u by
          have := Nat.mod_eq_sub_mod (by omega : 4 * u ≤ b₂ + u); rw [this, Nat.mod_eq_of_lt (by omega)]] at h1; omega
      · rw [Nat.mod_eq_of_lt hle2, show (b₁ + u) % (4 * u) = b₁ + u - 4 * u by
          have := Nat.mod_eq_sub_mod (by omega : 4 * u ≤ b₁ + u); rw [this, Nat.mod_eq_of_lt (by omega)]] at h1; omega
      · rw [show (b₁ + u) % (4 * u) = b₁ + u - 4 * u by
          have := Nat.mod_eq_sub_mod (by omega : 4 * u ≤ b₁ + u); rw [this, Nat.mod_eq_of_lt (by omega)],
          show (b₂ + u) % (4 * u) = b₂ + u - 4 * u by
          have := Nat.mod_eq_sub_mod (by omega : 4 * u ≤ b₂ + u); rw [this, Nat.mod_eq_of_lt (by omega)]] at h1; omega
    · intro k hk
      rw [mem_filter, mem_range] at hk
      set b := (4 * k + 3 * u) % (4 * u)
      refine ⟨b, ?_, ?_⟩
      · rw [mem_filter, mem_filter, mem_range]
        refine ⟨⟨Nat.mod_lt _ (by omega), ?_⟩, ?_⟩
        · have hb4 : b % 4 = 3 * u % 4 := by
            have := Nat.mod_mod_of_dvd (4 * k + 3 * u) (⟨u, rfl⟩ : 4 ∣ 4 * u); omega
          have hcb4 : Nat.Coprime b 4 := (coprime_two_of_odd (by omega)).pow_right 2
          have hcbu : Nat.Coprime b u := by
            have hs : Nat.Coprime (4 * k + 3 * u) u := by
              rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_add_mul_right_left]
              exact (((Nat.coprime_two_left.mpr hu).pow_left 2).mul_left hk.2).gcd_eq_one
            have hm := Nat.mod_mod_of_dvd (4 * k + 3 * u) (⟨4, mul_comm 4 u⟩ : u ∣ 4 * u)
            rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hm, ← Nat.gcd_rec, Nat.gcd_comm]
            exact hs.gcd_eq_one
          exact hcb4.mul_right hcbu
        · have := Nat.mod_mod_of_dvd (4 * k + 3 * u) (⟨u, rfl⟩ : 4 ∣ 4 * u); omega
      · have hbu : (b + u) % (4 * u) = 4 * k := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show 4 * k + 3 * u + u = 4 * k + 4 * u by ring,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hqdiv : (b + u) / 4 % u = k := by
          have : ((b + u) / 4) % u * 4 = (b + u) % (4 * u) := by
            rw [mul_comm _ 4, ← Nat.mul_mod_mul_left, show 4 * ((b + u) / 4) = b + u by
              have := Nat.mod_mod_of_dvd (4 * k + 3 * u) (⟨u, rfl⟩ : 4 ∣ 4 * u); omega]
          omega
        exact hqdiv
    · intro b hb
      obtain ⟨hbS, h0⟩ := mem_filter.mp hb
      have hcop := (mem_filter.mp hbS).2
      have hd : shiftDen (4 * u) b = u := by
        simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 4)] using
          shiftDen_four_mul_odd_eq0 hcop hq4 (by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 4)] using h0)
      set k := ((b + u) / 4) % u
      set m := ((b + u) / 4) / u
      have he_eq : e (-(N * ((b : ℝ) / (4 * u)))) = -Complex.I * e (-(N * ((k : ℝ) / u))) := by
        have h1 : (b + u : ℝ) / (4 * u) = ((b + u) / 4 : ℕ) / (u : ℝ) := by
          have hm : (b + u : ℕ) = 4 * ((b + u) / 4) := by omega
          have : ((b + u : ℕ) : ℝ) = 4 * (((b + u) / 4 : ℕ) : ℝ) := by exact_mod_cast hm
          push_cast at this; field_simp; linarith
        have hdiff : -(N * ((b : ℝ) / (4 * u))) =
            (N : ℝ) / 4 + -(N * ((k : ℝ) / u)) + ((-(N * m : ℤ) : ℤ) : ℝ) := by
          have hm : ((b + u) / 4 : ℕ) = k + u * m := by
            have := Nat.mod_add_div ((b + u) / 4) u; dsimp [k, m]; omega
          have hmR : (((b + u) / 4 : ℕ) : ℝ) = (k : ℝ) + (u : ℝ) * (m : ℝ) := by
            exact_mod_cast hm
          have hsub : (b : ℝ) / (4 * u) = (b + u : ℝ) / (4 * u) - 1 / 4 := by
            field_simp; ring
          rw [hsub, h1, hmR, Int.cast_neg, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
          field_simp; ring
        rw [hdiff, e_add_int, e_add, e_nat_div_four hn3]
      simp only [ratAmp1, hd, hmu4, Int.cast_zero, zero_div, zero_sub, he_eq]
      push_cast; ring_nf; simp [Complex.I_pow_four]
  have hsum2 : ∑ b ∈ S2, (ratAmp1 (4 * u) b) ^ 3 * e (-(N * ((b : ℝ) / (4 * u)))) =
      (1 / 8 : ℂ) * fourierCoefficient N (2 * u) := by
    unfold fourierCoefficient
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_bij (fun b _ => ((b + u) / 2) % (2 * u)) ?_ ?_ ?_ ?_
    · intro b hb
      obtain ⟨hbS, h2⟩ := mem_filter.mp hb
      have hcop := (mem_filter.mp hbS).2
      rw [mem_filter, mem_range]
      refine ⟨Nat.mod_lt _ (by omega), ?_⟩
      have hcu : Nat.Coprime b u := hcop.coprime_dvd_right ⟨4, mul_comm 4 u⟩
      have hcs : Nat.Coprime (b + u) u := coprime_add_right_self hcu
      have hcd : Nat.Coprime ((b + u) / 2) u := hcs.coprime_dvd_left ⟨2, by omega⟩
      have hc2 : Nat.Coprime ((b + u) / 2) 2 := coprime_two_of_odd (by omega)
      exact coprime_mod_left' (hc2.mul_right hcd)
    · intro b₁ hb₁ b₂ hb₂ heq
      obtain ⟨hbS₁, h2₁⟩ := mem_filter.mp hb₁
      obtain ⟨hbS₂, h2₂⟩ := mem_filter.mp hb₂
      have hr₁ : b₁ < 4 * u := mem_range.mp (mem_filter.mp hbS₁).1
      have hr₂ : b₂ < 4 * u := mem_range.mp (mem_filter.mp hbS₂).1
      have hmod_mul : ∀ m : ℕ, m % (2 * u) * 2 = (2 * m) % (4 * u) := fun m => by
        rw [show 4 * u = 2 * (2 * u) by ring, Nat.mul_mod_mul_left, mul_comm]
      have h1 : (b₁ + u) % (4 * u) = (b₂ + u) % (4 * u) := by
        have e1 : (b₁ + u) / 2 % (2 * u) * 2 = (b₁ + u) % (4 * u) := by
          rw [hmod_mul, show 2 * ((b₁ + u) / 2) = b₁ + u by omega]
        have e2 : (b₂ + u) / 2 % (2 * u) * 2 = (b₂ + u) % (4 * u) := by
          rw [hmod_mul, show 2 * ((b₂ + u) / 2) = b₂ + u by omega]
        rw [← e1, ← e2, heq]
      by_cases hle1 : b₁ + u < 4 * u <;> by_cases hle2 : b₂ + u < 4 * u
      · rw [Nat.mod_eq_of_lt hle1, Nat.mod_eq_of_lt hle2] at h1; omega
      · rw [Nat.mod_eq_of_lt hle1, show (b₂ + u) % (4 * u) = b₂ + u - 4 * u by
          have := Nat.mod_eq_sub_mod (by omega : 4 * u ≤ b₂ + u); rw [this, Nat.mod_eq_of_lt (by omega)]] at h1; omega
      · rw [Nat.mod_eq_of_lt hle2, show (b₁ + u) % (4 * u) = b₁ + u - 4 * u by
          have := Nat.mod_eq_sub_mod (by omega : 4 * u ≤ b₁ + u); rw [this, Nat.mod_eq_of_lt (by omega)]] at h1; omega
      · rw [show (b₁ + u) % (4 * u) = b₁ + u - 4 * u by
          have := Nat.mod_eq_sub_mod (by omega : 4 * u ≤ b₁ + u); rw [this, Nat.mod_eq_of_lt (by omega)],
          show (b₂ + u) % (4 * u) = b₂ + u - 4 * u by
          have := Nat.mod_eq_sub_mod (by omega : 4 * u ≤ b₂ + u); rw [this, Nat.mod_eq_of_lt (by omega)]] at h1; omega
    · intro k hk
      rw [mem_filter, mem_range] at hk
      set b := (2 * k + 3 * u) % (4 * u)
      refine ⟨b, ?_, ?_⟩
      · rw [mem_filter, mem_filter, mem_range]
        refine ⟨⟨Nat.mod_lt _ (by omega), ?_⟩, ?_⟩
        · have hk_odd : k % 2 = 1 := by
            by_contra h
            have : 2 ∣ Nat.gcd k (2 * u) := Nat.dvd_gcd (by omega) (by omega)
            rw [hk.2.gcd_eq_one] at this; omega
          have hb4 : b % 4 = (2 * k + 3 * u) % 4 := Nat.mod_mod_of_dvd _ ⟨u, rfl⟩
          have hcb4 : Nat.Coprime b 4 := (coprime_two_of_odd (by omega)).pow_right 2
          have hcku : Nat.Coprime k u := hk.2.coprime_dvd_right ⟨2, mul_comm 2 u⟩
          have hcbu : Nat.Coprime b u := by
            have hs : Nat.Coprime (2 * k + 3 * u) u := by
              rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_add_mul_right_left]
              exact ((Nat.coprime_two_left.mpr hu).mul_left hcku).gcd_eq_one
            have hm := Nat.mod_mod_of_dvd (2 * k + 3 * u) (⟨4, mul_comm 4 u⟩ : u ∣ 4 * u)
            rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hm, ← Nat.gcd_rec, Nat.gcd_comm]
            exact hs.gcd_eq_one
          exact hcb4.mul_right hcbu
        · have hk_odd : k % 2 = 1 := by
            by_contra h
            have : 2 ∣ Nat.gcd k (2 * u) := Nat.dvd_gcd (by omega) (by omega)
            rw [hk.2.gcd_eq_one] at this; omega
          have hb4 : b % 4 = (2 * k + 3 * u) % 4 := Nat.mod_mod_of_dvd _ ⟨u, rfl⟩
          omega
      · have hbu : (b + u) % (4 * u) = 2 * k := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show 2 * k + 3 * u + u = 2 * k + 4 * u by ring,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hb2 : b % 2 = (2 * k + 3 * u) % 2 := Nat.mod_mod_of_dvd _ ⟨2 * u, by ring⟩
        have hqdiv : (b + u) / 2 % (2 * u) * 2 = (b + u) % (4 * u) := by
          rw [mul_comm _ 2, show 4 * u = 2 * (2 * u) by ring, ← Nat.mul_mod_mul_left, show 2 * ((b + u) / 2) = b + u by omega]
        omega
    · intro b hb
      obtain ⟨hbS, h2⟩ := mem_filter.mp hb
      have hcop := (mem_filter.mp hbS).2
      have hd : shiftDen (4 * u) b = 2 * u := by
        have := shiftDen_four_mul_odd_eq2 hcop hq4 (by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 4)] using h2)
        omega
      set k := ((b + u) / 2) % (2 * u)
      set m := ((b + u) / 2) / (2 * u)
      have he_eq : e (-(N * ((b : ℝ) / (4 * u)))) = -Complex.I * e (-(N * ((k : ℝ) / (2 * u)))) := by
        have h1 : (b + u : ℝ) / (4 * u) = ((b + u) / 2 : ℕ) / (2 * u : ℝ) := by
          have hm : (b + u : ℕ) = 2 * ((b + u) / 2) := by omega
          have : ((b + u : ℕ) : ℝ) = 2 * (((b + u) / 2 : ℕ) : ℝ) := by exact_mod_cast hm
          push_cast at this; field_simp; linarith
        have hdiff : -(N * ((b : ℝ) / (4 * u))) =
            (N : ℝ) / 4 + -(N * ((k : ℝ) / (2 * u))) + ((-(N * m : ℤ) : ℤ) : ℝ) := by
          have hm : ((b + u) / 2 : ℕ) = k + (2 * u) * m := by
            have := Nat.mod_add_div ((b + u) / 2) (2 * u); dsimp [k, m]; omega
          have hmR : (((b + u) / 2 : ℕ) : ℝ) = (k : ℝ) + (2 * u : ℝ) * (m : ℝ) := by
            exact_mod_cast hm
          have hsub : (b : ℝ) / (4 * u) = (b + u : ℝ) / (4 * u) - 1 / 4 := by
            field_simp; ring
          rw [hsub, h1, hmR, Int.cast_neg, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
          field_simp; ring
        rw [hdiff, e_add_int, e_add, e_nat_div_four hn3]
      simp only [ratAmp1, hd, hmu4, Int.cast_zero, zero_div, zero_sub, he_eq]
      push_cast; ring_nf; simp [Complex.I_pow_four]
  unfold centrePhase1
  change ∑ b ∈ S, _ = _
  rw [hpart, sum_union hdisj]
  push_cast at hsum0 hsum2 ⊢
  rw [hsum0, hsum2]

private theorem odd_sum_lower (N R : ℕ) (hR : 200 ≤ R) :
    0.625 ≤ ∑ q ∈ (Icc 1 R).filter Odd, coefN N q := by
  classical
  rw [sum_odd_coefN_eq]
  let core : Finset ℕ := {3, 5, 7}
  let env (p : ℕ) : ℝ := 1 / ((p : ℝ) - 1) ^ 2
  have csub : core ⊆ oddPrimes R := by
    intro p hp
    simp only [core, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> rw [mem_oddPrimes] <;> exact ⟨⟨by norm_num, by omega⟩, by decide⟩
  let P := (oddPrimes R).powerset
  let S := P.filter (fun t => ∏ p ∈ t, p ≤ R)
  let D := core.powerset
  let F (t : Finset ℕ) := ∏ p ∈ t, aP N p
  let G (t : Finset ℕ) := ∏ p ∈ t, env p
  have dsub : D ⊆ S := by
    intro t ht
    have h := mem_powerset.mp ht
    have prod_le : ∏ p ∈ t, p ≤ ∏ p ∈ core, p :=
      prod_le_prod_of_subset_of_one_le h fun p hp _ => by
        have := mem_oddPrimes.mp (csub hp); omega
    have v : ∏ p ∈ core, p = 105 := by decide
    exact mem_filter.mpr ⟨mem_powerset.mpr (h.trans csub), by omega⟩
  have sub : S ⊆ P := filter_subset _ _
  have h3 (p : ℕ) (hp : p ∈ oddPrimes R) : 3 ≤ p := (mem_oddPrimes.mp hp).1.1
  have hfg (t : Finset ℕ) (ht : t ∈ P) : |F t| ≤ G t := by
    rw [show |F t| = ∏ p ∈ t, |aP N p| from Finset.abs_prod _ _]
    exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p hp =>
      abs_aP_le (h3 p (mem_powerset.mp ht hp))
  have hr : -(∑ t ∈ P \ D, G t) ≤ ∑ t ∈ S \ D, F t := by
    have hsum : -(∑ t ∈ S \ D, G t) ≤ ∑ t ∈ S \ D, F t := by
      rw [← sum_neg_distrib]
      exact sum_le_sum fun t ht => neg_le_of_abs_le (hfg t (sub (mem_sdiff.mp ht).1))
    have hrest : S \ D ⊆ P \ D := fun t ht =>
      mem_sdiff.mpr ⟨sub (mem_sdiff.mp ht).1, (mem_sdiff.mp ht).2⟩
    exact (neg_le_neg (sum_le_sum_of_subset_of_nonneg hrest
      (fun t _ _ => prod_nonneg (fun p _ => by dsimp [env]; positivity)))).trans hsum
  have hwhole : ∑ t ∈ P, G t ≤ 1.4122 * 1.006 := by
    change ∑ t ∈ (oddPrimes R).powerset, (∏ p ∈ t, env p) ≤ _
    rw [← prod_one_add]
    have hsub200 : oddPrimes 200 ⊆ oddPrimes R := by
      intro p hp; rw [mem_oddPrimes] at hp ⊢; exact ⟨⟨hp.1.1, hp.1.2.trans hR⟩, hp.2⟩
    rw [← prod_sdiff hsub200, mul_comm]
    have h1 := prod_200_upper
    have h2 : ∏ p ∈ oddPrimes R \ oddPrimes 200, (1 + env p) ≤ Real.exp (1 / 199) := by
      calc _ ≤ ∏ p ∈ oddPrimes R \ oddPrimes 200, Real.exp (env p) :=
             Finset.prod_le_prod₀ (fun p _ => by dsimp [env]; positivity)
               (fun p _ => by linarith [Real.add_one_le_exp (env p)])
           _ = Real.exp (∑ p ∈ oddPrimes R \ oddPrimes 200, env p) := (Real.exp_sum _ _).symm
           _ ≤ Real.exp (1 / 199) := Real.exp_le_exp.mpr (sum_rest_le hR)
    have h3exp : Real.exp (1 / 199 : ℝ) ≤ 1.006 := by
      have h := Real.exp_bound (by norm_num : |(1 / 199 : ℝ)| ≤ 1) (n := 2) (by decide)
      norm_num [Finset.sum_range_succ, Nat.factorial] at h
      linarith [(abs_le.mp h).2]
    exact mul_le_mul h1 (h2.trans h3exp) (prod_nonneg fun _ _ => by dsimp [env]; positivity) (by norm_num)
  have hcoreG : ∑ t ∈ D, G t = (1 + 1 / 4 : ℝ) * (1 + 1 / 16) * (1 + 1 / 36) := by
    dsimp only [D, G]; rw [← prod_one_add]; norm_num [core, env]
  have hcoreF : (1 - 1 / 4 : ℝ) * (1 - 1 / 16) * (1 - 1 / 36) ≤ ∑ t ∈ D, F t := by
    dsimp only [D, F]; rw [← prod_one_add]
    calc _ = ∏ p ∈ core, (1 - env p) := by norm_num [core, env]
         _ ≤ _ := by
           apply prod_le_prod₀
           · intro p hp; simp only [core, mem_insert, mem_singleton] at hp
             rcases hp with rfl | rfl | rfl <;> norm_num [env]
           · intro p hp
             unfold env
             linarith only [aP_ge (N := N) (h3 p (csub hp))]
  have ha := sum_sdiff (dsub.trans sub) (f := G)
  have hb := sum_sdiff dsub (f := F)
  change _ ≤ ∑ t ∈ S, F t
  linarith

private theorem fourierCoefficient_eq {N q : ℕ} (_hq : 1 ≤ q) :
    fourierCoefficient N q = (coefN N q : ℂ) := by
  unfold fourierCoefficient coefN
  split_ifs with hsq
  · have hR := moebius_mul_ramanujan hsq N
    have hsum : ∑ b ∈ (range q).filter (fun b => Nat.Coprime b q), e (-(N * ((b : ℝ) / q))) =
        (starRingEnd ℂ) (∑ a ∈ (range q).filter q.Coprime, e (a * N / q)) := by
      have hB : (range q).filter (fun b => Nat.Coprime b q) = (range q).filter q.Coprime :=
        filter_congr fun b _ => Nat.coprime_comm
      rw [hB, map_sum]; refine sum_congr rfl fun b _ => ?_
      rw [← e_neg_eq_conj]; congr 1; ring
    have hconj : (μ q : ℂ) * ∑ b ∈ (range q).filter (fun b => Nat.Coprime b q),
          e (-(N * ((b : ℝ) / q))) =
        ((∏ p ∈ q.primeFactors, (1 - divW N p) : ℝ) : ℂ) := by
      rw [hsum, show (μ q : ℂ) = (starRingEnd ℂ) (μ q) by simp, ← map_mul, hR, Complex.conj_ofReal]
    rw [div_pow, moebius_cube, div_mul_eq_mul_div, hconj]
    have ht : ((q.totient : ℕ) : ℂ) = ((∏ p ∈ q.primeFactors, ((p : ℝ) - 1) : ℝ) : ℂ) := by
      rw [← totient_of_squarefree hsq]; push_cast; rfl
    rw [ht]
    unfold aP
    rw [prod_div_distrib, prod_pow]
    push_cast; ring
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp

theorem mod4_ramanujan_lower {N Q : ℕ} (hn3 : N % 4 = 3) (hQ : 1600 ≤ Q) :
    0.3125 ≤ (∑ q ∈ Icc 1 Q, centrePhase1 N q).re := by
  have hoddN : Odd N := Nat.odd_iff.mpr (by omega)
  have hf_term (q : ℕ) (hq : 1 ≤ q) :
      (centrePhase1 N q).re =
        (if q % 2 = 1 then (1 / 8 : ℝ) * coefN N q else 0) +
        (if q % 4 = 2 then (1 / 8 : ℝ) * coefN N q else 0) +
        (if q % 8 = 4 then (1 / 4 : ℝ) * coefN N (q / 4) else 0) := by
    by_cases h1 : q % 2 = 1
    · rw [centrePhase1_odd (Nat.odd_iff.mpr h1), fourierCoefficient_eq hq]
      simp [h1, show q % 4 ≠ 2 by omega, show q % 8 ≠ 4 by omega]
    by_cases h2 : q % 4 = 2
    · rw [centrePhase1_two_mod_four h2, fourierCoefficient_eq hq]
      simp [h1, h2, show q % 8 ≠ 4 by omega]
    by_cases h8 : q % 8 = 0
    · rw [centrePhase1_zero_mod_eight h8]
      simp [h1, h2, show q % 8 ≠ 4 by omega]
    · have h4 : q % 8 = 4 := by omega
      set u := q / 4
      have hqu : q = 4 * u := by omega
      have hu : Odd u := Nat.odd_iff.mpr (by omega)
      have hupos : 1 ≤ u := by omega
      rw [hqu, centrePhase1_four_mul_odd hn3 hu, fourierCoefficient_eq hupos,
        fourierCoefficient_eq (by omega : 1 ≤ 2 * u), coefN_two_mul hoddN u,
        ite_eq_left (by simp [hu])]
      simp only [show ¬(4 * u % 2 = 1) by omega, show ¬(4 * u % 4 = 2) by omega,
        show 4 * u % 8 = 4 by omega, ↓reduceIte, zero_add]
      have : ((1 / 8 : ℂ) * (coefN N u : ℂ) + (1 / 8 : ℂ) * (coefN N u : ℂ)).re =
          (1 / 4 : ℝ) * coefN N u := by
        rw [← add_mul, show (1 / 8 : ℂ) + 1 / 8 = ((1 / 4 : ℝ) : ℂ) by norm_num,
          ← Complex.ofReal_mul, Complex.ofReal_re]
      exact this
  have hre : (∑ q ∈ Icc 1 Q, centrePhase1 N q).re =
      (1 / 8 : ℝ) * (∑ q ∈ (Icc 1 Q).filter (fun q => q % 2 = 1), coefN N q) +
      (1 / 8 : ℝ) * (∑ q ∈ (Icc 1 Q).filter (fun q => q % 4 = 2), coefN N q) +
      (1 / 4 : ℝ) * (∑ q ∈ (Icc 1 Q).filter (fun q => q % 8 = 4), coefN N (q / 4)) := by
    rw [Complex.re_sum, sum_congr rfl (fun q hq => hf_term q (mem_Icc.mp hq).1)]
    simp only [sum_add_distrib, ← sum_filter, ← mul_sum]
  have s1 : (Icc 1 Q).filter (fun q => q % 2 = 1) = (Icc 1 Q).filter Odd := by
    ext q; simp [Nat.odd_iff]
  have s2 : ∑ q ∈ (Icc 1 Q).filter (fun q => q % 4 = 2), coefN N q =
      ∑ u ∈ (Icc 1 (Q / 2)).filter Odd, coefN N u := by
    refine sum_bij (fun q _ => q / 2) ?_ ?_ ?_ ?_
    · intro q hq; obtain ⟨hr, h2⟩ := mem_filter.mp hq; rw [mem_Icc] at hr
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, Nat.odd_iff.mpr (by omega)⟩
    · intro q₁ hq₁ q₂ hq₂ heq
      have := (mem_filter.mp hq₁).2; have := (mem_filter.mp hq₂).2; omega
    · intro u hu; obtain ⟨hr, ho⟩ := mem_filter.mp hu; rw [mem_Icc] at hr
      have := Nat.odd_iff.mp ho
      exact ⟨2 * u, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩, by omega⟩
    · intro q hq; have h2 := (mem_filter.mp hq).2
      have hqeq : q = 2 * (q / 2) := by omega
      have huo : Odd (q / 2) := Nat.odd_iff.mpr (by omega)
      conv_lhs => rw [hqeq]
      rw [coefN_two_mul hoddN, ite_eq_left (by simp [huo])]
  have s3 : ∑ q ∈ (Icc 1 Q).filter (fun q => q % 8 = 4), coefN N (q / 4) =
      ∑ u ∈ (Icc 1 (Q / 4)).filter Odd, coefN N u := by
    refine sum_bij (fun q _ => q / 4) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro q hq; obtain ⟨hr, h4⟩ := mem_filter.mp hq; rw [mem_Icc] at hr
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, Nat.odd_iff.mpr (by omega)⟩
    · intro q₁ hq₁ q₂ hq₂ heq
      have := (mem_filter.mp hq₁).2; have := (mem_filter.mp hq₂).2; omega
    · intro u hu; obtain ⟨hr, ho⟩ := mem_filter.mp hu; rw [mem_Icc] at hr
      have := Nat.odd_iff.mp ho
      exact ⟨4 * u, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩, by omega⟩
  rw [hre, s1, s2, s3]
  linarith [odd_sum_lower N Q (by omega), odd_sum_lower N (Q / 2) (by omega),
    odd_sum_lower N (Q / 4) (by omega)]

end A002145Analytic
