import Mathlib

open MeasureTheory Real

namespace Task51c

/-! ### Definitions -/

noncomputable def ph (t : ℝ) : ℂ := Complex.exp (((2:ℝ) * Real.pi * t) * Complex.I)

/-- The true-prime weight. -/
noncomputable def wt (k : ℕ) : ℝ := if Nat.Prime k then Real.log k else 0

/-- The proper prime-power weight. -/
noncomputable def pw (k : ℕ) : ℝ :=
  if IsPrimePow k ∧ ¬ Nat.Prime k then (ArithmeticFunction.vonMangoldt k : ℝ) else 0

noncomputable def psum (n : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ (Finset.Icc (1:ℕ) n).filter Nat.Prime, (wt k : ℂ) * ph ((k:ℝ) * t)

noncomputable def wsum (n : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ (Finset.Icc (1:ℕ) n).filter (fun k => IsPrimePow k ∧ ¬ Nat.Prime k),
    (pw k : ℂ) * ph ((k:ℝ) * t)

/-- Widened arcs with denominator cap 105 and integer shifts (full period). -/
noncomputable def arcsSet (n : ℕ) : Set ℝ :=
  {t : ℝ | ∃ (q a : ℕ) (j : ℤ), 1 ≤ q ∧ q ≤ 105 ∧ a < q ∧ Nat.Coprime a q ∧
    |t - ((a:ℝ)/(q:ℝ) + (j:ℝ))| ≤ (105:ℝ) / ((q:ℝ) * n)}

noncomputable def dom (n : ℕ) : Set ℝ := Set.Icc (0:ℝ) (1:ℝ) \ arcsSet n

/-! ### Basic phase lemmas -/

theorem ph_abs (t : ℝ) : ‖ph t‖ = 1 := by
  unfold ph
  rw [Complex.norm_exp]
  have h : Complex.re (((2:ℝ) * Real.pi * t) * Complex.I) = 0 := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  rw [h, Real.exp_zero]

theorem ph_abs_exp (t : ℝ) : ‖Complex.exp (((2:ℝ) * Real.pi * t) * Complex.I)‖ = 1 :=
  ph_abs t

theorem ph_continuous : Continuous ph :=
  Complex.continuous_exp.comp (by fun_prop)

theorem ph_continuous_exp (j : ℝ) :
    Continuous (fun x : ℝ => Complex.exp (((2:ℝ) * Real.pi * (j * x)) * Complex.I)) :=
  Complex.continuous_exp.comp (by fun_prop)

/-- Scalar-times-identity derivative with a complex factor. -/
theorem hasDerivAt_lin_complex (a : ℝ) (Ic : ℂ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => (a * x) * Ic) (a * Ic) x := by
  have h1 : HasDerivAt (fun x : ℝ => a * x) a x := by
    simpa [mul_one] using HasDerivAt.const_mul a (hasDerivAt_id x)
  have h2 := h1.smul_const (Ic : ℂ)
  simpa [smul_eq_mul] using h2

theorem ph_mul (a b : ℝ) : ph a * ph b = ph (a + b) := by
  unfold ph
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The phase at an integer is 1. -/
theorem ph_int (j : ℤ) : ph (j:ℝ) = 1 := by
  have hcast : ((2:ℝ) * Real.pi * (j:ℝ)) * Complex.I
      = (j:ℂ) * ((2:ℂ) * (Real.pi:ℂ) * Complex.I) := by
    push_cast [Complex.ofReal_mul]
    ring
  unfold ph
  rw [hcast, Complex.exp_int_mul_two_pi_mul_I]

theorem ph_int_exp (j : ℤ) :
    Complex.exp (((2:ℝ) * Real.pi * (j:ℝ)) * Complex.I) = 1 := ph_int j

theorem ph_apply (t : ℝ) : ph t = Complex.exp (((2:ℝ) * Real.pi * t) * Complex.I) := by
  unfold ph
  rfl

theorem ph_zero : ph (0:ℝ) = 1 := by
  simp [ph, Complex.exp_zero]

/-! ### Orthogonality on the unit interval -/

set_option maxHeartbeats 1600000 in
theorem integral_exp_lin_eq_zero (a : ℝ) (ha : a ≠ 0)
    (h1 : Complex.exp (((2:ℝ) * Real.pi * a) * Complex.I) = 1) :
    ∫ x in (0:ℝ)..(1:ℝ), Complex.exp (((2:ℝ) * Real.pi * (a * x)) * Complex.I) = 0 := by
  have hreal : ((2:ℝ) * Real.pi * a) ≠ 0 := by
    intro h0
    rcases mul_eq_zero.mp h0 with h2 | h3
    · rcases mul_eq_zero.mp h2 with h4 | h5
      · exact absurd h4 (by norm_num)
      · exact absurd h5 Real.pi_ne_zero
    · exact absurd h3 ha
  have hc0 : Complex.ofReal ((2:ℝ) * Real.pi * a) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hreal) Complex.I_ne_zero
  have hfe : (fun x : ℝ => ((2:ℝ) * Real.pi * (a * x)) * Complex.I)
      = (fun x : ℝ => (((2:ℝ) * Real.pi * a) * x) * Complex.I) := by
    funext x
    rw [← mul_assoc]
  have hscal : ∀ x : ℝ, HasDerivAt
      (fun x : ℝ => ((2:ℝ) * Real.pi * (a * x)) * Complex.I)
      (Complex.ofReal ((2:ℝ) * Real.pi * a) * Complex.I) x := by
    intro x
    rw [hfe]
    have h := hasDerivAt_lin_complex ((2:ℝ) * Real.pi * a) Complex.I x
    push_cast [Complex.ofReal_mul] at h ⊢
    exact h
  have hcomp : ∀ x : ℝ, HasDerivAt
      (fun x : ℝ => Complex.exp (((2:ℝ) * Real.pi * (a * x)) * Complex.I))
      (Complex.exp (((2:ℝ) * Real.pi * (a * x)) * Complex.I)
        * (Complex.ofReal ((2:ℝ) * Real.pi * a) * Complex.I)) x := by
    intro x
    have hexp : HasDerivAt (fun w : ℂ => Complex.exp w)
        (Complex.exp (((2:ℝ) * Real.pi * (a * x)) * Complex.I))
        (((2:ℝ) * Real.pi * (a * x)) * Complex.I) := Complex.hasDerivAt_exp _
    exact hexp.comp x (hscal x)
  have hprim : ∀ x : ℝ, HasDerivAt
      (fun x : ℝ => (Complex.ofReal ((2:ℝ) * Real.pi * a) * Complex.I)⁻¹
        * Complex.exp (((2:ℝ) * Real.pi * (a * x)) * Complex.I))
      ((Complex.ofReal ((2:ℝ) * Real.pi * a) * Complex.I)⁻¹
        * (Complex.exp (((2:ℝ) * Real.pi * (a * x)) * Complex.I)
          * (Complex.ofReal ((2:ℝ) * Real.pi * a) * Complex.I))) x := by
    intro x
    exact HasDerivAt.const_mul ((Complex.ofReal ((2:ℝ) * Real.pi * a) * Complex.I)⁻¹) (hcomp x)
  have hEq : (fun (x : ℝ) => Complex.exp (((2:ℝ) * Real.pi * (a * x)) * Complex.I))
      = (fun (x : ℝ) => (Complex.ofReal ((2:ℝ) * Real.pi * a) * Complex.I)⁻¹
        * (Complex.exp (((2:ℝ) * Real.pi * (a * x)) * Complex.I)
          * (Complex.ofReal ((2:ℝ) * Real.pi * a) * Complex.I))) := by
    funext (x : ℝ)
    rw [mul_comm (Complex.exp (((2:ℝ) * Real.pi * (a * x)) * Complex.I))
        (Complex.ofReal ((2:ℝ) * Real.pi * a) * Complex.I)]
    rw [← mul_assoc (Complex.ofReal ((2:ℝ) * Real.pi * a) * Complex.I)⁻¹
        (Complex.ofReal ((2:ℝ) * Real.pi * a) * Complex.I)
        (Complex.exp (((2:ℝ) * Real.pi * (a * x)) * Complex.I))]
    rw [inv_mul_cancel₀ hc0, one_mul]
  have hcont : Continuous
      (fun x : ℝ => Complex.exp (((2:ℝ) * Real.pi * (a * x)) * Complex.I)) :=
    Complex.continuous_exp.comp (by fun_prop)
  have hint : IntervalIntegrable
      (fun (x : ℝ) => (Complex.ofReal ((2:ℝ) * Real.pi * a) * Complex.I)⁻¹
        * (Complex.exp (((2:ℝ) * Real.pi * (a * x)) * Complex.I)
          * (Complex.ofReal ((2:ℝ) * Real.pi * a) * Complex.I))) volume (0:ℝ) (1:ℝ) :=
    Continuous.intervalIntegrable (μ := volume)
      ((hcont.mul_const (Complex.ofReal ((2:ℝ) * Real.pi * a) * Complex.I)).const_mul
        ((Complex.ofReal ((2:ℝ) * Real.pi * a) * Complex.I)⁻¹)) (0:ℝ) (1:ℝ)
  have hFcont : ContinuousOn
      (fun (x : ℝ) => (Complex.ofReal ((2:ℝ) * Real.pi * a) * Complex.I)⁻¹
        * Complex.exp (((2:ℝ) * Real.pi * (a * x)) * Complex.I)) (Set.Icc (0:ℝ) (1:ℝ)) :=
    (hcont.const_mul ((Complex.ofReal ((2:ℝ) * Real.pi * a) * Complex.I)⁻¹)).continuousOn
  have hstep := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (a := (0:ℝ)) (b := (1:ℝ)) zero_le_one hFcont
    (fun x (_hx : x ∈ Set.Ioo (0:ℝ) (1:ℝ)) => hprim x) hint
  rw [hEq]
  rw [hstep]
  have he0 : Complex.exp (((2:ℝ) * Real.pi * (a * (0:ℝ))) * Complex.I) = 1 := by
    rw [Complex.ofReal_zero, mul_zero, mul_zero, zero_mul, Complex.exp_zero]
  rw [Complex.ofReal_one, mul_one, h1, he0, sub_self]

set_option maxHeartbeats 4000000 in
-- Bridge from a set integral over a closed interval to the interval integral
theorem setIntegral_Icc_eq_interval {p q : ℝ} (hpq : p ≤ q) (f : ℝ → ℂ) :
    ∫ x in Set.Icc p q, f x ∂volume = ∫ x in p..q, f x ∂volume := by
  rw [intervalIntegral.integral_of_le hpq, integral_Icc_eq_integral_Ioc]

set_option maxHeartbeats 4000000 in
theorem setIntegral_Icc_ph_zero (j : ℤ) (hj : j ≠ 0) :
    ∫ x in Set.Icc (0:ℝ) (1:ℝ), ph ((j:ℝ) * x) ∂volume = 0 := by
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (a := (0:ℝ)) (b := (1:ℝ)) zero_le_one]
  have hEqint : (fun (x : ℝ) => ph ((j:ℝ) * x))
      = (fun (x : ℝ) => Complex.exp (((2:ℝ) * Real.pi * ((j:ℝ) * x)) * Complex.I)) := by
    funext x
    rw [ph_apply]
    push_cast [Complex.ofReal_mul]
    rfl
  rw [hEqint]
  exact integral_exp_lin_eq_zero (j:ℝ) (by simpa using hj) (ph_int_exp j)

/-! ### Part 2: measurability and measure of the arc set -/

theorem measurableSet_arcsSet (n : ℕ) : MeasurableSet (arcsSet n) := by
  unfold arcsSet
  rw [Set.setOf_exists]
  refine MeasurableSet.iUnion fun q => ?_
  rw [Set.setOf_exists]
  refine MeasurableSet.iUnion fun a => ?_
  rw [Set.setOf_exists]
  refine MeasurableSet.iUnion fun j => ?_
  by_cases hcond : 1 ≤ q ∧ q ≤ 105 ∧ a < q ∧ Nat.Coprime a q
  · have heq : {x : ℝ | 1 ≤ q ∧ q ≤ 105 ∧ a < q ∧ Nat.Coprime a q
        ∧ |x - ((a:ℝ)/(q:ℝ) + (j:ℝ))| ≤ (105:ℝ)/((q:ℝ)*n)}
      = Set.Icc (((a:ℝ)/(q:ℝ) + (j:ℝ)) - (105:ℝ)/((q:ℝ)*n))
        (((a:ℝ)/(q:ℝ) + (j:ℝ)) + (105:ℝ)/((q:ℝ)*n)) := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_Icc]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5⟩
        obtain ⟨h6, h7⟩ := abs_le.mp h5
        constructor
        · grind
        · grind
      · rintro ⟨h5, h6⟩
        rw [abs_le]
        constructor
        · grind
        · grind
    rw [heq]
    exact measurableSet_Icc
  · have heq : {x : ℝ | 1 ≤ q ∧ q ≤ 105 ∧ a < q ∧ Nat.Coprime a q
        ∧ |x - ((a:ℝ)/(q:ℝ) + (j:ℝ))| ≤ (105:ℝ)/((q:ℝ)*n)} = (∅ : Set ℝ) := by
      ext (x : ℝ)
      constructor
      · rintro ⟨h1, h2, h3, h4, h5⟩
        exact absurd ⟨h1, h2, h3, h4⟩ hcond
      · rintro ⟨⟩
    rw [heq]
    exact MeasurableSet.empty

/-- The pair index: reduced fractions with denominator at most 105. -/
def pairs105 : Finset (ℕ × ℕ) :=
  ((Finset.Icc (1:ℕ) 105) ×ˢ (Finset.Icc (0:ℕ) 104)).filter
    (fun p => p.2 < p.1 ∧ Nat.Coprime p.2 p.1)

theorem inner_sum_le (q : ℕ) (hq : 0 < q) :
    ∑ a ∈ Finset.Icc (0:ℕ) 104, (if a < q ∧ Nat.Coprime a q then (1:ℝ)/q else 0) ≤ (1:ℝ) := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div,
    div_le_one (Nat.cast_pos.mpr hq)]
  refine Nat.cast_le.mpr ?_
  refine le_trans (Finset.card_le_card (fun a ha => ?_)) (Finset.card_range q).le
  obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_range.mpr h2

/-- The ball around `a/q + j` with radius `105/(qn)`; always a nonempty interval. -/
noncomputable def ballR (n : ℕ) (q a : ℕ) (j : ℤ) : Set ℝ :=
  Set.Icc (((a:ℝ)/(q:ℝ) + (j:ℝ)) - (105:ℝ)/((q:ℝ)*n))
    (((a:ℝ)/(q:ℝ) + (j:ℝ)) + (105:ℝ)/((q:ℝ)*n))

theorem ballR_vol (n : ℕ) (hq : 0 < q) (a : ℕ) (j : ℤ) :
    volume (ballR n q a j) = ENNReal.ofReal ((210:ℝ)/((q:ℝ)*n)) := by
  rw [ballR, Real.volume_Icc]
  have h2 : ((a:ℝ)/(q:ℝ) + (j:ℝ)) + (105:ℝ)/((q:ℝ)*n)
      - (((a:ℝ)/(q:ℝ) + (j:ℝ)) - (105:ℝ)/((q:ℝ)*n)) = (210:ℝ)/((q:ℝ)*n) := by
    ring
  rw [h2]


/-! ### Part 3: arithmetic bounds -/

/-- The count of odd numbers in `[1, x]` is at most `x/2 + 1`. -/
theorem card_odd_le (x : ℕ) :
    ((Finset.Icc (1:ℕ) x).filter (fun k => k % 2 = 1)).card ≤ x / 2 + 1 := by
  have hsub : (Finset.Icc (1:ℕ) x).filter (fun k => k % 2 = 1) ⊆
      (Finset.range (x / 2 + 1)).image (fun i => 2 * i + 1) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range, Finset.mem_image] at hk ⊢
    exact ⟨(k - 1) / 2, by omega, by omega⟩
  calc ((Finset.Icc (1:ℕ) x).filter (fun k => k % 2 = 1)).card
      ≤ ((Finset.range (x / 2 + 1)).image (fun i => 2 * i + 1)).card := Finset.card_le_card hsub
    _ ≤ (Finset.range (x / 2 + 1)).card := Finset.card_image_le
    _ = x / 2 + 1 := Finset.card_range _

/-- Removing 2 from the prime filter leaves only odd primes. -/
theorem prime_erase_subset (x : ℕ) :
    ((Finset.Icc (1:ℕ) x).filter Nat.Prime).erase 2 ⊆
      (Finset.Icc (1:ℕ) x).filter (fun k => Nat.Prime k ∧ k % 2 = 1) := by
  intro k hk
  obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hk
  obtain ⟨hmem2, hp⟩ := Finset.mem_filter.mp hmem
  refine Finset.mem_filter.mpr ⟨hmem2, hp, ?_⟩
  rcases hp.eq_two_or_odd with h | h
  · exact absurd h hne
  · exact h

/-- The count of primes in `[1, x]` is at most `x/2 + 2`. -/
theorem prime_card_le (x : ℕ) (hx : 2 ≤ x) :
    ((Finset.Icc (1:ℕ) x).filter Nat.Prime).card ≤ x / 2 + 2 := by
  have h2mem : (2:ℕ) ∈ (Finset.Icc (1:ℕ) x).filter Nat.Prime := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by norm_num, hx⟩, Nat.prime_two⟩
  have hsplit : ((Finset.Icc (1:ℕ) x).filter Nat.Prime).card
      = (((Finset.Icc (1:ℕ) x).filter Nat.Prime).erase 2).card + 1 := by
    rw [Finset.card_erase_of_mem h2mem]
    grind
  have hodd := card_odd_le x
  have hchain : (((Finset.Icc (1:ℕ) x).filter Nat.Prime).erase 2).card + 1
      ≤ x / 2 + 2 := by
    have h1 : Finset.card (((Finset.Icc (1:ℕ) x).filter Nat.Prime).erase 2)
        ≤ ((Finset.Icc (1:ℕ) x).filter (fun k => Nat.Prime k ∧ k % 2 = 1)).card :=
      Finset.card_le_card (prime_erase_subset x)
    have h2 : ((Finset.Icc (1:ℕ) x).filter (fun k => Nat.Prime k ∧ k % 2 = 1)).card
        ≤ ((Finset.Icc (1:ℕ) x).filter (fun k => k % 2 = 1)).card :=
      Finset.card_le_card (fun a ha =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2.2⟩)
    have h3 : ((Finset.Icc (1:ℕ) x).filter (fun k => k % 2 = 1)).card
        ≤ x / 2 + 1 := hodd
    omega
  rw [hsplit]
  exact hchain

-- The prime log sum is at most `(x/2 + 2) * log x`
set_option maxHeartbeats 4000000 in
/-- Cast chain: ℕ card bound transfers to ℝ division bound. -/
theorem cast_chain (x : ℕ)
    (h1 : Finset.card (((Finset.Icc (1:ℕ) x).filter Nat.Prime).erase 2) ≤ x / 2 + 1) :
    ((((Finset.Icc (1:ℕ) x).filter Nat.Prime).erase 2).card : ℝ) ≤ (x:ℝ)/2 + 1 := by
  have h7 : ((((Finset.Icc (1:ℕ) x).filter Nat.Prime).erase 2).card : ℝ)
      ≤ (((x:ℕ)/2 + 1 : ℕ) : ℝ) := Nat.cast_le.mpr h1
  have h8 : (((x:ℕ)/2 : ℕ) : ℝ) ≤ (x:ℝ)/2 := Nat.cast_div_le
  rw [Nat.cast_add] at h7
  linarith

set_option maxHeartbeats 4000000 in
theorem wtSum_le (x : ℕ) (hx : 2 ≤ x) :
    ∑ k ∈ (Finset.Icc (1:ℕ) x).filter Nat.Prime, wt k ≤ ((x:ℝ)/2 + 2) * Real.log (x:ℝ) := by
  have h2mem : (2:ℕ) ∈ (Finset.Icc (1:ℕ) x).filter Nat.Prime := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by norm_num, hx⟩, Nat.prime_two⟩
  have hlogle : ∀ k ∈ (Finset.Icc (1:ℕ) x).filter Nat.Prime, wt k ≤ Real.log (x:ℝ) := by
    intro k hk
    obtain ⟨hmemIcc, hp⟩ := Finset.mem_filter.mp hk
    have hpos1 : (1:ℕ) ≤ k := (Finset.mem_Icc.mp hmemIcc).1
    have hpos2 : k ≤ x := (Finset.mem_Icc.mp hmemIcc).2
    by_cases hpk : Nat.Prime k
    · have hwtp : wt k = Real.log k := by
        unfold wt
        rw [if_pos hpk]
      rw [hwtp]
      exact Real.log_le_log (by exact_mod_cast hpos1) (by exact_mod_cast hpos2)
    · have hwtn : wt k = 0 := by
        unfold wt
        rw [if_neg hpk]
      rw [hwtn]
      have hpos : (1:ℝ) ≤ ((2:ℕ) : ℝ) := by exact_mod_cast (by norm_num)
      have h32 : ((2:ℕ) : ℝ) ≤ (x:ℝ) := by exact_mod_cast hx
      exact Real.log_nonneg (le_trans hpos h32)
  have hsum1 : ∑ k ∈ ((Finset.Icc (1:ℕ) x).filter Nat.Prime).erase 2, wt k
      ≤ (((Finset.Icc (1:ℕ) x).filter Nat.Prime).erase 2).card * Real.log (x:ℝ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum (fun k hk => hlogle k (Finset.mem_erase.mp hk).right)
  have hwt2 : wt (2:ℕ) = Real.log 2 := by
    unfold wt
    simp only [Nat.prime_two, if_true, Nat.cast_ofNat]
  have hodd := card_odd_le x
  have hsplit : ∑ k ∈ (Finset.Icc (1:ℕ) x).filter Nat.Prime, wt k
      = wt 2 + ∑ k ∈ ((Finset.Icc (1:ℕ) x).filter Nat.Prime).erase 2, wt k := by
    conv_lhs => rw [← Finset.insert_erase h2mem]
    rw [Finset.sum_insert (Finset.notMem_erase 2 _)]
  have hchain : Real.log 2 + (((Finset.Icc (1:ℕ) x).filter Nat.Prime).erase 2).card * Real.log (x:ℝ)
      ≤ ((x:ℝ)/2 + 2) * Real.log (x:ℝ) := by
    have hcard := prime_card_le x hx
    have h1 : Finset.card (((Finset.Icc (1:ℕ) x).filter Nat.Prime).erase 2)
        ≤ x / 2 + 1 := by
      have h2 : ((Finset.Icc (1:ℕ) x).filter (fun k => Nat.Prime k ∧ k % 2 = 1)).card
          ≤ ((Finset.Icc (1:ℕ) x).filter (fun k => k % 2 = 1)).card :=
        Finset.card_le_card (fun a ha => Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2.2⟩)
      have h3 := le_trans (le_trans (Finset.card_le_card (prime_erase_subset x)) h2) hodd
      have hceq : ((Finset.Icc (1:ℕ) x).filter Nat.Prime).card
          = (((Finset.Icc (1:ℕ) x).filter Nat.Prime).erase 2).card + 1 := by
        rw [Finset.card_erase_of_mem h2mem]
        grind
      rw [hceq] at hcard
      omega
    have h2 : ((((Finset.Icc (1:ℕ) x).filter Nat.Prime).erase 2).card : ℝ)
        ≤ (x:ℝ)/2 + 1 := cast_chain x h1
    have hnonneg : (0:ℝ) ≤ Real.log (x:ℝ) := by
      exact Real.log_nonneg (by exact_mod_cast (show (1:ℕ) ≤ x by omega))
    have hmul : ((((Finset.Icc (1:ℕ) x).filter Nat.Prime).erase 2).card : ℝ) * Real.log (x:ℝ)
        ≤ ((x:ℝ)/2 + 1) * Real.log (x:ℝ) :=
      mul_le_mul_of_nonneg_right h2 hnonneg
    have hlog2 : Real.log (2:ℝ) ≤ Real.log (x:ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hx)
    have hring : ((x:ℝ)/2 + 1) * Real.log (x:ℝ) + Real.log (x:ℝ)
        = ((x:ℝ)/2 + 2) * Real.log (x:ℝ) := by ring
    calc
      Real.log (2:ℝ) + ((((Finset.Icc (1:ℕ) x).filter Nat.Prime).erase 2).card : ℝ) * Real.log (x:ℝ)
          ≤ Real.log (x:ℝ) + ((x:ℝ)/2 + 1) * Real.log (x:ℝ) := add_le_add hlog2 hmul
      _ = ((x:ℝ)/2 + 2) * Real.log (x:ℝ) := by rw [add_comm]; exact hring
  have hpos : (1:ℝ) ≤ ((2:ℕ) : ℝ) := Nat.cast_le.mpr (by norm_num)
  have h32 : ((2:ℕ) : ℝ) ≤ (x:ℝ) := Nat.cast_le.mpr (by exact_mod_cast hx)
  have h3 : (0:ℝ) ≤ Real.log (x:ℝ) := Real.log_nonneg (le_trans hpos h32)
  calc ∑ k ∈ (Finset.Icc (1:ℕ) x).filter Nat.Prime, wt k
      = wt 2 + ∑ k ∈ ((Finset.Icc (1:ℕ) x).filter Nat.Prime).erase 2, wt k := hsplit
    _ ≤ ((x:ℝ)/2 + 2) * Real.log (x:ℝ) := by
        refine le_trans (add_le_add_right hsum1 (Real.log 2)) hchain

/-! ### Arcs intersecting the unit interval -/

set_option maxHeartbeats 2000000 in
theorem arcs_mem_shift (n : ℕ) (hn : 110 < n) {q a : ℕ} (hq1 : 1 ≤ q) (hq105 : q ≤ 105)
    (ha : a < q) (hc : Nat.Coprime a q) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {j : ℤ} (hball : t ∈ ballR n q a j) :
    j = 0 ∨ (q = 1 ∧ a = 0 ∧ j = 1) := by
  have hqpos : (0:ℝ) < q := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hq1)
  have hnposNat : 0 < n := by omega
  have hnpos : (0:ℝ) < n := by exact_mod_cast hnposNat
  have hr_lt : (105:ℝ)/((q:ℝ)*n) < 1/(q:ℝ) := by
    rw [div_lt_div_iff₀ (mul_pos hqpos hnpos) hqpos]
    have hnreal : (105:ℝ) < n := by exact_mod_cast (show 105 < n by omega)
    nlinarith
  have hball' : |t - ((a:ℝ)/(q:ℝ) + (j:ℝ))| ≤ (105:ℝ)/((q:ℝ)*n) := by
    rw [ballR, Set.mem_Icc] at hball
    rw [abs_le]
    constructor <;> linarith
  by_cases hj0 : j = 0
  · exact Or.inl hj0
  by_cases hj1 : j = 1
  · right
    subst j
    have ha0 : a = 0 := by
      by_contra hane
      have haposNat : 1 ≤ a := Nat.succ_le_iff.mpr (Nat.pos_of_ne_zero hane)
      have h1qa : (1:ℝ)/(q:ℝ) ≤ (a:ℝ)/(q:ℝ) := by
        exact div_le_div_of_nonneg_right (by exact_mod_cast haposNat) (le_of_lt hqpos)
      have hdiff_le : t - ((a:ℝ)/(q:ℝ) + (1:ℝ)) ≤ -(1/(q:ℝ)) := by
        linarith
      have hbound : (1/(q:ℝ)) ≤ (105:ℝ)/((q:ℝ)*n) := by
        have habs := abs_le.mp hball'
        linarith
      linarith [hr_lt, hbound]
    have hqeq : q = 1 := by
      rw [ha0] at hc
      simpa [Nat.coprime_zero_left] using hc
    exact ⟨hqeq, ha0, rfl⟩
  · have hjcases : j ≤ -1 ∨ 2 ≤ j := by omega
    rcases hjcases with hjle | hjge
    · have hjreal : (j:ℝ) ≤ -1 := by exact_mod_cast hjle
      have ha_le : (a:ℝ)/(q:ℝ) ≤ 1 - 1/(q:ℝ) := by
        have haq : a + 1 ≤ q := by omega
        have hdiv : ((a:ℝ)+1)/(q:ℝ) ≤ 1 := by
          rw [div_le_one hqpos]
          exact_mod_cast haq
        rw [add_div] at hdiv
        linarith
      have hdiff_ge : (1/(q:ℝ)) ≤ t - ((a:ℝ)/(q:ℝ) + (j:ℝ)) := by
        linarith
      have hbound : (1/(q:ℝ)) ≤ (105:ℝ)/((q:ℝ)*n) := by
        have habs := abs_le.mp hball'
        linarith
      linarith [hr_lt, hbound]
    · have hjreal : (2:ℝ) ≤ (j:ℝ) := by exact_mod_cast hjge
      have hqge : (1:ℝ) ≤ q := by exact_mod_cast hq1
      have h1q_le_one : (1:ℝ)/(q:ℝ) ≤ 1 := by
        rw [div_le_one hqpos]
        exact hqge
      have ha_nonneg : (0:ℝ) ≤ (a:ℝ)/(q:ℝ) := div_nonneg (by positivity) (le_of_lt hqpos)
      have hdiff_le : t - ((a:ℝ)/(q:ℝ) + (j:ℝ)) ≤ -(1/(q:ℝ)) := by
        linarith
      have hbound : (1/(q:ℝ)) ≤ (105:ℝ)/((q:ℝ)*n) := by
        have habs := abs_le.mp hball'
        linarith
      linarith [hr_lt, hbound]

/-! ### Measure of the arcs inside the unit interval -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem vol_arcs_inter_le (n : ℕ) (hn : 4 * 10^18 < n) :
    volume (arcsSet n ∩ Set.Icc (0:ℝ) 1) ≤ ENNReal.ofReal ((22260:ℝ)/(n:ℝ)) := by
  have hn110 : 110 < n := by omega
  have hnposNat : 0 < n := by omega
  have hnpos : (0:ℝ) < n := by exact_mod_cast hnposNat
  let s : Finset (ℕ × ℕ) := (Finset.Icc (1:ℕ) 105) ×ˢ (Finset.Icc (0:ℕ) 104)
  let balls : ℕ × ℕ → Set ℝ := fun p =>
    if p.2 < p.1 ∧ Nat.Coprime p.2 p.1 then ballR n p.1 p.2 0 else ∅
  have hsubset : arcsSet n ∩ Set.Icc (0:ℝ) 1 ⊆ (⋃ p ∈ s, balls p) ∪ ballR n 1 0 1 := by
    intro t ht
    obtain ⟨htarcs, htI⟩ := ht
    obtain ⟨ht0, ht1⟩ := Set.mem_Icc.mp htI
    rcases htarcs with ⟨q, a, j, hq1, hq105, ha, hc, hballineq⟩
    have htball : t ∈ ballR n q a j := by
      rw [ballR, Set.mem_Icc]
      rw [abs_le] at hballineq
      constructor <;> linarith
    have hres := arcs_mem_shift n hn110 hq1 hq105 ha hc ht0 ht1 htball
    rcases hres with hj0 | hspecial
    · left
      refine Set.mem_iUnion.mpr ⟨(q, a), ?_⟩
      refine Set.mem_iUnion.mpr ⟨?_, ?_⟩
      · refine Finset.mem_product.mpr ⟨?_, ?_⟩
        · exact Finset.mem_Icc.mpr ⟨hq1, hq105⟩
        · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · dsimp [balls]
        rw [if_pos ⟨ha, hc⟩]
        simpa [hj0] using htball
    · rcases hspecial with ⟨hqeq, haeq, hj1⟩
      right
      simpa [hqeq, haeq, hj1] using htball
  have hsumreal :
      ∑ p ∈ s, (if p.2 < p.1 ∧ Nat.Coprime p.2 p.1 then (210:ℝ)/((p.1:ℝ)*n) else 0)
        ≤ (22050:ℝ)/n := by
    calc
      ∑ p ∈ s, (if p.2 < p.1 ∧ Nat.Coprime p.2 p.1 then (210:ℝ)/((p.1:ℝ)*n) else 0)
          = ∑ q ∈ Finset.Icc (1:ℕ) 105, ∑ a ∈ Finset.Icc (0:ℕ) 104,
              (if a < q ∧ Nat.Coprime a q then (210:ℝ)/((q:ℝ)*n) else 0) := by
                dsimp [s]
                rw [Finset.sum_product]
      _ = ∑ q ∈ Finset.Icc (1:ℕ) 105, ∑ a ∈ Finset.Icc (0:ℕ) 104,
              ((210:ℝ)/n) * (if a < q ∧ Nat.Coprime a q then (1:ℝ)/q else 0) := by
                apply Finset.sum_congr rfl
                intro q hq
                have hqposNat : 0 < q := by
                  exact lt_of_lt_of_le (by norm_num) (Finset.mem_Icc.mp hq).1
                have hqpos : (0:ℝ) < q := by exact_mod_cast hqposNat
                apply Finset.sum_congr rfl
                intro a ha
                by_cases hgood : a < q ∧ Nat.Coprime a q
                · rw [if_pos hgood, if_pos hgood]
                  field_simp [hqpos.ne', hnpos.ne']
                · rw [if_neg hgood, if_neg hgood]
                  ring
      _ = ∑ q ∈ Finset.Icc (1:ℕ) 105,
              ((210:ℝ)/n) * (∑ a ∈ Finset.Icc (0:ℕ) 104,
                (if a < q ∧ Nat.Coprime a q then (1:ℝ)/q else 0)) := by
                apply Finset.sum_congr rfl
                intro q hq
                rw [Finset.mul_sum]
      _ ≤ ∑ q ∈ Finset.Icc (1:ℕ) 105, ((210:ℝ)/n) * 1 := by
                apply Finset.sum_le_sum
                intro q hq
                have hqposNat : 0 < q := by
                  exact lt_of_lt_of_le (by norm_num) (Finset.mem_Icc.mp hq).1
                have hinner := inner_sum_le q hqposNat
                simpa using (mul_le_mul_of_nonneg_left hinner
                  (show 0 ≤ (210:ℝ)/n by positivity))
      _ = (22050:ℝ)/n := by
                rw [Finset.sum_const, nsmul_eq_mul]
                norm_num
                field_simp [hnpos.ne']
                ring
  have hsum : ∑ p ∈ s, volume (balls p) ≤ ENNReal.ofReal ((22050:ℝ)/n) := by
    calc
      ∑ p ∈ s, volume (balls p)
          = ∑ p ∈ s, ENNReal.ofReal
              (if p.2 < p.1 ∧ Nat.Coprime p.2 p.1 then (210:ℝ)/((p.1:ℝ)*n) else 0) := by
                apply Finset.sum_congr rfl
                intro p hp
                dsimp [balls]
                by_cases hgood : p.2 < p.1 ∧ Nat.Coprime p.2 p.1
                · rw [if_pos hgood, if_pos hgood]
                  have hqposNat : 0 < p.1 := lt_of_lt_of_le (by norm_num)
                    (Finset.mem_Icc.mp (Finset.mem_product.mp hp).1).1
                  rw [ballR_vol n hqposNat p.2 0]
                · simp [hgood]
      _ = ENNReal.ofReal (∑ p ∈ s,
              (if p.2 < p.1 ∧ Nat.Coprime p.2 p.1 then (210:ℝ)/((p.1:ℝ)*n) else 0)) := by
                rw [ENNReal.ofReal_sum_of_nonneg]
                intro p hp
                by_cases hgood : p.2 < p.1 ∧ Nat.Coprime p.2 p.1
                · rw [if_pos hgood]
                  have hqposNat : 0 < p.1 := lt_of_lt_of_le (by norm_num)
                    (Finset.mem_Icc.mp (Finset.mem_product.mp hp).1).1
                  have hqpos : (0:ℝ) < p.1 := by exact_mod_cast hqposNat
                  exact show 0 ≤ (210:ℝ)/((p.1:ℝ)*n) by positivity
                · simp [hgood]
      _ ≤ ENNReal.ofReal ((22050:ℝ)/n) := ENNReal.ofReal_le_ofReal hsumreal
  calc
    volume (arcsSet n ∩ Set.Icc (0:ℝ) 1)
        ≤ volume ((⋃ p ∈ s, balls p) ∪ ballR n 1 0 1) := measure_mono hsubset
    _ ≤ volume (⋃ p ∈ s, balls p) + volume (ballR n 1 0 1) := measure_union_le _ _
    _ ≤ (∑ p ∈ s, volume (balls p)) + ENNReal.ofReal ((210:ℝ)/n) := by
          gcongr
          · exact measure_biUnion_finset_le s balls
          · rw [ballR_vol n (by norm_num) 0 1]
            norm_num
    _ ≤ ENNReal.ofReal ((22050:ℝ)/n) + ENNReal.ofReal ((210:ℝ)/n) := by gcongr
    _ = ENNReal.ofReal ((22260:ℝ)/n) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring

/-! ### Coefficient positivity and Chebyshev budgets -/

theorem wt_nonneg (k : ℕ) : 0 ≤ wt k := by
  unfold wt
  split_ifs with h
  · exact Real.log_nonneg (by exact_mod_cast (Nat.Prime.one_le h))
  · norm_num

theorem pw_nonneg (k : ℕ) : 0 ≤ pw k := by
  unfold pw
  split_ifs with h
  · exact_mod_cast ArithmeticFunction.vonMangoldt_nonneg
  · norm_num

theorem norm_psum_le (n : ℕ) (t : ℝ) :
    ‖psum n t‖ ≤ ∑ k ∈ (Finset.Icc (1:ℕ) n).filter Nat.Prime, wt k := by
  unfold psum
  calc
    ‖∑ k ∈ (Finset.Icc (1:ℕ) n).filter Nat.Prime, (wt k : ℂ) * ph ((k:ℝ) * t)‖
        ≤ ∑ k ∈ (Finset.Icc (1:ℕ) n).filter Nat.Prime, ‖(wt k : ℂ) * ph ((k:ℝ) * t)‖ :=
          norm_sum_le _ _
    _ = ∑ k ∈ (Finset.Icc (1:ℕ) n).filter Nat.Prime, wt k := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [norm_mul, ph_abs, mul_one, Complex.norm_real, Real.norm_of_nonneg (wt_nonneg k)]

theorem norm_wsum_le (n : ℕ) (t : ℝ) :
    ‖wsum n t‖ ≤ ∑ k ∈ (Finset.Icc (1:ℕ) n).filter (fun k => IsPrimePow k ∧ ¬ Nat.Prime k), pw k := by
  unfold wsum
  calc
    ‖∑ k ∈ (Finset.Icc (1:ℕ) n).filter (fun k => IsPrimePow k ∧ ¬ Nat.Prime k),
        (pw k : ℂ) * ph ((k:ℝ) * t)‖
        ≤ ∑ k ∈ (Finset.Icc (1:ℕ) n).filter (fun k => IsPrimePow k ∧ ¬ Nat.Prime k),
            ‖(pw k : ℂ) * ph ((k:ℝ) * t)‖ := norm_sum_le _ _
    _ = ∑ k ∈ (Finset.Icc (1:ℕ) n).filter (fun k => IsPrimePow k ∧ ¬ Nat.Prime k), pw k := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [norm_mul, ph_abs, mul_one, Complex.norm_real, Real.norm_of_nonneg (pw_nonneg k)]

theorem wtSum_eq_theta (n : ℕ) :
    ∑ k ∈ (Finset.Icc (1:ℕ) n).filter Nat.Prime, wt k = Chebyshev.theta n := by
  rw [Chebyshev.theta_eq_sum_Icc]
  simp only [Nat.floor_natCast]
  apply Finset.sum_congr
  · ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, hn⟩, hp⟩
      exact ⟨⟨by omega, hn⟩, hp⟩
    · rintro ⟨⟨h0, hn⟩, hp⟩
      exact ⟨⟨Nat.Prime.one_le hp, hn⟩, hp⟩
  · intro k hk
    unfold wt
    rw [if_pos ((Finset.mem_filter.mp hk).2)]

set_option maxHeartbeats 4000000 in
theorem setIntegral_Icc_ph_pair (k l n : ℕ) :
    ∫ x in Set.Icc (0:ℝ) (1:ℝ), ph (((k:ℝ) + (l:ℝ) - (n:ℝ)) * x) ∂volume
      = if k + l = n then (1:ℂ) else 0 := by
  by_cases h : k + l = n
  · subst n
    have hzero : ((k:ℝ) + (l:ℝ) - ((k + l : ℕ) : ℝ)) = 0 := by
      push_cast
      ring
    have hfun : (fun x : ℝ => ph (((k:ℝ) + (l:ℝ) - ((k + l : ℕ) : ℝ)) * x))
        = (fun _ : ℝ => (1:ℂ)) := by
      funext x
      rw [hzero, zero_mul, ph_zero]
    rw [hfun]
    simp
  · have hj : ((k:ℤ) + (l:ℤ) - (n:ℤ)) ≠ 0 := by omega
    have hEqint : (∫ x in Set.Icc (0:ℝ) (1:ℝ),
        ph (((k:ℝ) + (l:ℝ) - (n:ℝ)) * x) ∂volume) = 0 := by
      convert setIntegral_Icc_ph_zero ((k:ℤ) + (l:ℤ) - (n:ℤ)) hj using 1
      apply integral_congr_ae
      filter_upwards with x
      have hc : (k:ℝ) + (l:ℝ) - (n:ℝ)
          = (((k:ℤ) + (l:ℤ) - (n:ℤ) : ℤ) : ℝ) := by
        push_cast
        ring
      rw [hc]
    rw [hEqint]
    simp [h]

set_option maxHeartbeats 2000000 in
theorem norm_exp_interval_le (j : ℤ) (hj : j ≠ 0) (p q : ℝ) :
    ‖∫ x in p..q, Complex.exp (((((2 * Real.pi * (j:ℝ)) : ℝ) : ℂ) * Complex.I) * x)‖
      ≤ 1 / (Real.pi * |(j:ℝ)|) := by
  let c : ℂ := (((2 * Real.pi * (j:ℝ)) : ℝ) : ℂ) * Complex.I
  have hc : c ≠ 0 := by
    dsimp [c]
    apply mul_ne_zero
    · exact_mod_cast (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (by exact_mod_cast hj))
    · exact Complex.I_ne_zero
  rw [integral_exp_mul_complex hc]
  have hnorm_exp : ∀ x : ℝ, ‖Complex.exp (c * x)‖ = 1 := by
    intro x
    dsimp [c]
    have hrewrite : (((2 * Real.pi * (j:ℝ)) : ℝ) : ℂ) * Complex.I * (x : ℂ)
        = (((2 * Real.pi * (j:ℝ)) * x : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hrewrite, Complex.norm_exp_ofReal_mul_I]
  have hc_norm : ‖c‖ = 2 * Real.pi * |(j:ℝ)| := by
    dsimp [c]
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos]
  calc
    ‖(Complex.exp (c * q) - Complex.exp (c * p)) / c‖
        = ‖Complex.exp (c * q) - Complex.exp (c * p)‖ / ‖c‖ := norm_div _ _
    _ ≤ (‖Complex.exp (c * q)‖ + ‖Complex.exp (c * p)‖) / ‖c‖ := by
          gcongr
          exact norm_sub_le _ _
    _ = 2 / (2 * Real.pi * |(j:ℝ)|) := by rw [hnorm_exp, hnorm_exp, hc_norm]; ring
    _ = 1 / (Real.pi * |(j:ℝ)|) := by
          have hjabs : (0:ℝ) < |(j:ℝ)| := abs_pos.mpr (by exact_mod_cast hj)
          field_simp [Real.pi_ne_zero, hjabs.ne']

set_option maxHeartbeats 2000000 in
theorem norm_ball_exp_le (n q a : ℕ) (jz j : ℤ) (hj : j ≠ 0) :
    ‖∫ x in ballR n q a jz, ph ((j:ℝ) * x) ∂volume‖ ≤ 1 / (Real.pi * |(j:ℝ)|) := by
  rw [ballR, setIntegral_Icc_eq_interval (by linarith [show (0:ℝ) ≤ (105:ℝ)/((q:ℝ)*n) by positivity])]
  have hEq : (fun x : ℝ => ph ((j:ℝ) * x))
      = (fun x : ℝ => Complex.exp (((((2 * Real.pi * (j:ℝ)) : ℝ) : ℂ) * Complex.I) * x)) := by
    funext x
    unfold ph
    congr 1
    push_cast [Complex.ofReal_mul]
    ring
  rw [hEq]
  exact norm_exp_interval_le j hj _ _


set_option maxHeartbeats 4000000 in
theorem lin_sum_expand (n : ℕ) (x : ℝ) :
    (2:ℂ) * psum n x * wsum n x
    = ∑ k ∈ (Finset.Icc (1:ℕ) n).filter Nat.Prime,
         ∑ l ∈ (Finset.Icc (1:ℕ) n).filter (fun k => IsPrimePow k ∧ ¬ Nat.Prime k),
           ((2 * wt k * pw l : ℝ) : ℂ) * ph (((k:ℝ)+(l:ℝ))*x) := by
  simp [psum, wsum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro l hl
  have hkarg : ((k:ℝ) * x) = x * (k:ℝ) := by ring
  have hlarg : ((l:ℝ) * x) = x * (l:ℝ) := by ring
  have hsum : ((k:ℝ) + (l:ℝ)) * x = x * (k:ℝ) + x * (l:ℝ) := by ring
  rw [hkarg, hlarg, hsum, ← ph_mul]
  ring

set_option maxHeartbeats 4000000 in
theorem sq_sum_expand (n : ℕ) (x : ℝ) :
    (wsum n x)^2
    = ∑ k ∈ (Finset.Icc (1:ℕ) n).filter (fun k => IsPrimePow k ∧ ¬ Nat.Prime k),
         ∑ l ∈ (Finset.Icc (1:ℕ) n).filter (fun k => IsPrimePow k ∧ ¬ Nat.Prime k),
           ((pw k * pw l : ℝ) : ℂ) * ph (((k:ℝ)+(l:ℝ))*x) := by
  simp [wsum, pow_two, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro l hl
  have hkarg : ((k:ℝ) * x) = x * (k:ℝ) := by ring
  have hlarg : ((l:ℝ) * x) = x * (l:ℝ) := by ring
  have hsum : ((k:ℝ) + (l:ℝ)) * x = x * (k:ℝ) + x * (l:ℝ) := by ring
  rw [hkarg, hlarg, hsum, ← ph_mul]
  ring

theorem ph_mul_neg_shift (k l n : ℕ) (x : ℝ) :
    ph (((k:ℝ)+(l:ℝ))*x) * ph (-(n:ℝ)*x)
      = ph (((k:ℝ)+(l:ℝ)-(n:ℝ))*x) := by
  rw [ph_mul]
  congr 1
  ring


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem integral_full_eq_diag (n : ℕ) :
    ∫ x in Set.Icc (0:ℝ) (1:ℝ),
        ((2:ℂ) * psum n x * wsum n x + (wsum n x)^2) * ph (-(n:ℝ)*x) ∂volume
      = (∑ k ∈ (Finset.Icc (1:ℕ) n).filter Nat.Prime,
           ∑ l ∈ (Finset.Icc (1:ℕ) n).filter (fun k => IsPrimePow k ∧ ¬ Nat.Prime k),
             if k + l = n then ((2 * wt k * pw l : ℝ) : ℂ) else 0)
        + (∑ k ∈ (Finset.Icc (1:ℕ) n).filter (fun k => IsPrimePow k ∧ ¬ Nat.Prime k),
           ∑ l ∈ (Finset.Icc (1:ℕ) n).filter (fun k => IsPrimePow k ∧ ¬ Nat.Prime k),
             if k + l = n then ((pw k * pw l : ℝ) : ℂ) else 0) := by
  let PS := (Finset.Icc (1:ℕ) n).filter Nat.Prime
  let PP := (Finset.Icc (1:ℕ) n).filter (fun k => IsPrimePow k ∧ ¬ Nat.Prime k)
  let F1 : ℝ → ℂ := fun x => ∑ k ∈ PS, ∑ l ∈ PP,
    ((2 * wt k * pw l : ℝ) : ℂ) * ph (((k:ℝ)+(l:ℝ)-(n:ℝ))*x)
  let F2 : ℝ → ℂ := fun x => ∑ k ∈ PP, ∑ l ∈ PP,
    ((pw k * pw l : ℝ) : ℂ) * ph (((k:ℝ)+(l:ℝ)-(n:ℝ))*x)
  have hpoint : ∀ x : ℝ,
      ((2:ℂ) * psum n x * wsum n x + (wsum n x)^2) * ph (-(n:ℝ)*x) = F1 x + F2 x := by
    intro x
    dsimp [F1, F2]
    rw [lin_sum_expand, sq_sum_expand, add_mul]
    congr 1
    · rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro l hl
      rw [mul_assoc, ph_mul_neg_shift]
    · rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro l hl
      rw [mul_assoc, ph_mul_neg_shift]
  rw [integral_congr_ae (Filter.Eventually.of_forall hpoint)]
  have hcont1 : Continuous F1 := by
    dsimp [F1]
    apply continuous_finsetSum
    intro k hk
    apply continuous_finsetSum
    intro l hl
    exact continuous_const.mul (ph_continuous.comp (by fun_prop))
  have hcont2 : Continuous F2 := by
    dsimp [F2]
    apply continuous_finsetSum
    intro k hk
    apply continuous_finsetSum
    intro l hl
    exact continuous_const.mul (ph_continuous.comp (by fun_prop))
  rw [integral_add hcont1.integrableOn_Icc hcont2.integrableOn_Icc]
  have hinner1 : ∀ k ∈ PS, Integrable (fun x : ℝ => ∑ l ∈ PP,
      ((2 * wt k * pw l : ℝ) : ℂ) * ph (((k:ℝ)+(l:ℝ)-(n:ℝ))*x))
      (volume.restrict (Set.Icc (0:ℝ) (1:ℝ))) := by
    intro k hk
    have hc : Continuous (fun x : ℝ => ∑ l ∈ PP,
      ((2 * wt k * pw l : ℝ) : ℂ) * ph (((k:ℝ)+(l:ℝ)-(n:ℝ))*x)) := by
      apply continuous_finsetSum
      intro l hl
      exact continuous_const.mul (ph_continuous.comp (by fun_prop))
    exact hc.integrableOn_Icc
  have hinner2 : ∀ k ∈ PP, Integrable (fun x : ℝ => ∑ l ∈ PP,
      ((pw k * pw l : ℝ) : ℂ) * ph (((k:ℝ)+(l:ℝ)-(n:ℝ))*x))
      (volume.restrict (Set.Icc (0:ℝ) (1:ℝ))) := by
    intro k hk
    have hc : Continuous (fun x : ℝ => ∑ l ∈ PP,
      ((pw k * pw l : ℝ) : ℂ) * ph (((k:ℝ)+(l:ℝ)-(n:ℝ))*x)) := by
      apply continuous_finsetSum
      intro l hl
      exact continuous_const.mul (ph_continuous.comp (by fun_prop))
    exact hc.integrableOn_Icc
  rw [integral_finsetSum PS hinner1, integral_finsetSum PP hinner2]
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    have hterm : ∀ l ∈ PP, Integrable (fun x : ℝ =>
        ((2 * wt k * pw l : ℝ) : ℂ) * ph (((k:ℝ)+(l:ℝ)-(n:ℝ))*x))
        (volume.restrict (Set.Icc (0:ℝ) (1:ℝ))) := by
      intro l hl
      exact (continuous_const.mul (ph_continuous.comp (by fun_prop))).integrableOn_Icc
    rw [integral_finsetSum PP hterm]
    simp_rw [integral_const_mul]
    apply Finset.sum_congr rfl
    intro l hl
    rw [setIntegral_Icc_ph_pair]
    by_cases h : k + l = n
    · rw [if_pos h, if_pos h]
      ring
    · rw [if_neg h, if_neg h]
      ring
  · apply Finset.sum_congr rfl
    intro k hk
    have hterm : ∀ l ∈ PP, Integrable (fun x : ℝ =>
        ((pw k * pw l : ℝ) : ℂ) * ph (((k:ℝ)+(l:ℝ)-(n:ℝ))*x))
        (volume.restrict (Set.Icc (0:ℝ) (1:ℝ))) := by
      intro l hl
      exact (continuous_const.mul (ph_continuous.comp (by fun_prop))).integrableOn_Icc
    rw [integral_finsetSum PP hterm]
    simp_rw [integral_const_mul]
    apply Finset.sum_congr rfl
    intro l hl
    rw [setIntegral_Icc_ph_pair]
    by_cases h : k + l = n
    · rw [if_pos h, if_pos h]
      ring
    · rw [if_neg h, if_neg h]
      ring



theorem wt_le_log_of_mem (n k : ℕ)
    (hk : k ∈ (Finset.Icc (1:ℕ) n).filter Nat.Prime) : wt k ≤ Real.log (n:ℝ) := by
  obtain ⟨hmem, hp⟩ := Finset.mem_filter.mp hk
  obtain ⟨h1, hn⟩ := Finset.mem_Icc.mp hmem
  unfold wt
  rw [if_pos hp]
  exact Real.log_le_log (by exact_mod_cast (Nat.Prime.one_le hp)) (by exact_mod_cast hn)

theorem pw_le_log_of_mem (n k : ℕ)
    (hk : k ∈ (Finset.Icc (1:ℕ) n).filter (fun k => IsPrimePow k ∧ ¬ Nat.Prime k)) :
    pw k ≤ Real.log (n:ℝ) := by
  obtain ⟨hmem, hp⟩ := Finset.mem_filter.mp hk
  obtain ⟨h1, hn⟩ := Finset.mem_Icc.mp hmem
  unfold pw
  rw [if_pos hp]
  exact le_trans ArithmeticFunction.vonMangoldt_le_log
    (Real.log_le_log (by exact_mod_cast h1) (by exact_mod_cast hn))

set_option maxHeartbeats 4000000 in
theorem diag_real_le (n : ℕ) :
    (∑ k ∈ (Finset.Icc (1:ℕ) n).filter Nat.Prime,
       ∑ l ∈ (Finset.Icc (1:ℕ) n).filter (fun k => IsPrimePow k ∧ ¬ Nat.Prime k),
         if k + l = n then 2 * wt k * pw l else 0)
      + (∑ k ∈ (Finset.Icc (1:ℕ) n).filter (fun k => IsPrimePow k ∧ ¬ Nat.Prime k),
       ∑ l ∈ (Finset.Icc (1:ℕ) n).filter (fun k => IsPrimePow k ∧ ¬ Nat.Prime k),
         if k + l = n then pw k * pw l else 0)
      ≤ 3 * Real.log (n:ℝ) *
          (∑ l ∈ (Finset.Icc (1:ℕ) n).filter (fun k => IsPrimePow k ∧ ¬ Nat.Prime k), pw l) := by
  let PS := (Finset.Icc (1:ℕ) n).filter Nat.Prime
  let PP := (Finset.Icc (1:ℕ) n).filter (fun k => IsPrimePow k ∧ ¬ Nat.Prime k)
  have hinner1 : ∀ l ∈ PP, ∑ k ∈ PS, (if k + l = n then 2 * wt k * pw l else 0)
      ≤ 2 * Real.log (n:ℝ) * pw l := by
    intro l hl
    have hlog : 0 ≤ Real.log (n:ℝ) := by
      have : (1:ℕ) ≤ n := by
        obtain ⟨h1, hnle⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hl).1
        exact le_trans h1 hnle
      exact Real.log_nonneg (by exact_mod_cast this)
    by_cases hmem : (n - l) ∈ PS ∧ (n - l) + l = n
    · rw [Finset.sum_eq_single (n - l)]
      · rw [if_pos hmem.2]
        have hwt := wt_le_log_of_mem n (n - l) hmem.1
        have hpw := pw_nonneg l
        nlinarith
      · intro b hb hbne
        rw [if_neg]
        intro h
        have : b = n - l := by omega
        exact hbne this
      · intro hnot
        exact False.elim (hnot hmem.1)
    · rw [Finset.sum_eq_zero]
      · exact mul_nonneg (mul_nonneg (by norm_num) hlog) (pw_nonneg l)
      · intro k hk
        rw [if_neg]
        intro h
        apply hmem
        refine ⟨?_, ?_⟩
        · have : k = n - l := by omega
          simpa [this] using hk
        · omega
  have hinner2 : ∀ k ∈ PP, ∑ l ∈ PP, (if k + l = n then pw k * pw l else 0)
      ≤ Real.log (n:ℝ) * pw k := by
    intro k hk
    have hlog : 0 ≤ Real.log (n:ℝ) := by
      have : (1:ℕ) ≤ n := by
        obtain ⟨h1, hnle⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
        exact le_trans h1 hnle
      exact Real.log_nonneg (by exact_mod_cast this)
    by_cases hmem : (n - k) ∈ PP ∧ k + (n - k) = n
    · rw [Finset.sum_eq_single (n - k)]
      · rw [if_pos hmem.2]
        have hpwlead := pw_le_log_of_mem n (n - k) hmem.1
        have hpwk := pw_nonneg k
        nlinarith [mul_le_mul_of_nonneg_left hpwlead hpwk]
      · intro b hb hbne
        rw [if_neg]
        intro h
        have : b = n - k := by omega
        exact hbne this
      · intro hnot
        exact False.elim (hnot hmem.1)
    · rw [Finset.sum_eq_zero]
      · exact mul_nonneg hlog (pw_nonneg k)
      · intro l hl
        rw [if_neg]
        intro h
        apply hmem
        refine ⟨?_, ?_⟩
        · have : l = n - k := by omega
          simpa [this] using hl
        · omega
  calc
    (∑ k ∈ (Finset.Icc (1:ℕ) n).filter Nat.Prime,
       ∑ l ∈ (Finset.Icc (1:ℕ) n).filter (fun k => IsPrimePow k ∧ ¬ Nat.Prime k),
         if k + l = n then 2 * wt k * pw l else 0)
      + (∑ k ∈ (Finset.Icc (1:ℕ) n).filter (fun k => IsPrimePow k ∧ ¬ Nat.Prime k),
       ∑ l ∈ (Finset.Icc (1:ℕ) n).filter (fun k => IsPrimePow k ∧ ¬ Nat.Prime k),
         if k + l = n then pw k * pw l else 0)
        ≤ (∑ l ∈ (Finset.Icc (1:ℕ) n).filter (fun k => IsPrimePow k ∧ ¬ Nat.Prime k),
              2 * Real.log (n:ℝ) * pw l)
          + (∑ k ∈ (Finset.Icc (1:ℕ) n).filter (fun k => IsPrimePow k ∧ ¬ Nat.Prime k),
              Real.log (n:ℝ) * pw k) := by
            apply add_le_add
            · rw [Finset.sum_comm]
              exact Finset.sum_le_sum hinner1
            · exact Finset.sum_le_sum hinner2
    _ = 3 * Real.log (n:ℝ) *
          (∑ l ∈ (Finset.Icc (1:ℕ) n).filter (fun k => IsPrimePow k ∧ ¬ Nat.Prime k), pw l) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
            ring


set_option maxHeartbeats 4000000 in
theorem diag_norm_le (n : ℕ) :
    ‖(∑ k ∈ (Finset.Icc (1:ℕ) n).filter Nat.Prime,
           ∑ l ∈ (Finset.Icc (1:ℕ) n).filter (fun k => IsPrimePow k ∧ ¬ Nat.Prime k),
             if k + l = n then ((2 * wt k * pw l : ℝ) : ℂ) else 0)
        + (∑ k ∈ (Finset.Icc (1:ℕ) n).filter (fun k => IsPrimePow k ∧ ¬ Nat.Prime k),
           ∑ l ∈ (Finset.Icc (1:ℕ) n).filter (fun k => IsPrimePow k ∧ ¬ Nat.Prime k),
             if k + l = n then ((pw k * pw l : ℝ) : ℂ) else 0)‖
      ≤ 3 * Real.log (n:ℝ) *
          (∑ l ∈ (Finset.Icc (1:ℕ) n).filter (fun k => IsPrimePow k ∧ ¬ Nat.Prime k), pw l) := by
  let PS := (Finset.Icc (1:ℕ) n).filter Nat.Prime
  let PP := (Finset.Icc (1:ℕ) n).filter (fun k => IsPrimePow k ∧ ¬ Nat.Prime k)
  have h1 : ‖∑ k ∈ PS, ∑ l ∈ PP,
        if k + l = n then ((2 * wt k * pw l : ℝ) : ℂ) else 0‖
      ≤ ∑ k ∈ PS, ∑ l ∈ PP, if k + l = n then 2 * wt k * pw l else 0 := by
    calc
      ‖∑ k ∈ PS, ∑ l ∈ PP, if k + l = n then ((2 * wt k * pw l : ℝ) : ℂ) else 0‖
          ≤ ∑ k ∈ PS, ‖∑ l ∈ PP, if k + l = n then ((2 * wt k * pw l : ℝ) : ℂ) else 0‖ :=
            norm_sum_le _ _
      _ ≤ ∑ k ∈ PS, ∑ l ∈ PP, ‖if k + l = n then ((2 * wt k * pw l : ℝ) : ℂ) else 0‖ := by
            apply Finset.sum_le_sum
            intro k hk
            exact norm_sum_le _ _
      _ = ∑ k ∈ PS, ∑ l ∈ PP, if k + l = n then 2 * wt k * pw l else 0 := by
          apply Finset.sum_congr rfl
          intro k hk
          apply Finset.sum_congr rfl
          intro l hl
          by_cases h : k + l = n
          · rw [if_pos h, if_pos h]
            exact_mod_cast (abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (wt_nonneg k)) (pw_nonneg l)))
          · rw [if_neg h, if_neg h]
            norm_num
  have h2 : ‖∑ k ∈ PP, ∑ l ∈ PP,
        if k + l = n then ((pw k * pw l : ℝ) : ℂ) else 0‖
      ≤ ∑ k ∈ PP, ∑ l ∈ PP, if k + l = n then pw k * pw l else 0 := by
    calc
      ‖∑ k ∈ PP, ∑ l ∈ PP, if k + l = n then ((pw k * pw l : ℝ) : ℂ) else 0‖
          ≤ ∑ k ∈ PP, ‖∑ l ∈ PP, if k + l = n then ((pw k * pw l : ℝ) : ℂ) else 0‖ :=
            norm_sum_le _ _
      _ ≤ ∑ k ∈ PP, ∑ l ∈ PP, ‖if k + l = n then ((pw k * pw l : ℝ) : ℂ) else 0‖ := by
            apply Finset.sum_le_sum
            intro k hk
            exact norm_sum_le _ _
      _ = ∑ k ∈ PP, ∑ l ∈ PP, if k + l = n then pw k * pw l else 0 := by
          apply Finset.sum_congr rfl
          intro k hk
          apply Finset.sum_congr rfl
          intro l hl
          by_cases h : k + l = n
          · rw [if_pos h, if_pos h]
            exact_mod_cast (abs_of_nonneg (mul_nonneg (pw_nonneg k) (pw_nonneg l)))
          · rw [if_neg h, if_neg h]
            norm_num
  have hdiag := diag_real_le n
  dsimp [PS, PP] at h1 h2
  exact le_trans (norm_add_le _ _) (le_trans (add_le_add h1 h2) hdiag)

theorem pwSum_le_psi_sub_theta (n : ℕ) :
    ∑ k ∈ (Finset.Icc (1:ℕ) n).filter (fun k => IsPrimePow k ∧ ¬ Nat.Prime k), pw k
      ≤ Chebyshev.psi n - Chebyshev.theta n := by
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
  simp only [Nat.floor_natCast]
  calc
    ∑ k ∈ (Finset.Icc (1:ℕ) n).filter (fun k => IsPrimePow k ∧ ¬ Nat.Prime k), pw k
        = ∑ k ∈ (Finset.Icc (1:ℕ) n).filter (fun k => IsPrimePow k ∧ ¬ Nat.Prime k),
            (ArithmeticFunction.vonMangoldt k : ℝ) := by
              apply Finset.sum_congr rfl
              intro k hk
              unfold pw
              rw [if_pos (Finset.mem_filter.mp hk).2]
    _ ≤ ∑ k ∈ (Finset.Ioc (0:ℕ) n).filter (fun k => ¬ Nat.Prime k),
            (ArithmeticFunction.vonMangoldt k : ℝ) := by
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro k hk
                obtain ⟨hmem, hp⟩ := Finset.mem_filter.mp hk
                obtain ⟨h1, hn⟩ := Finset.mem_Icc.mp hmem
                refine Finset.mem_filter.mpr ⟨?_, hp.2⟩
                exact Finset.mem_Ioc.mpr ⟨by omega, hn⟩
              · intro k hk hnot
                exact_mod_cast ArithmeticFunction.vonMangoldt_nonneg

theorem pwSum_le_psi (n : ℕ) :
    ∑ k ∈ (Finset.Icc (1:ℕ) n).filter (fun k => IsPrimePow k ∧ ¬ Nat.Prime k), pw k
      ≤ Chebyshev.psi n := by
  rw [Chebyshev.psi_eq_sum_Icc]
  simp only [Nat.floor_natCast]
  calc
    ∑ k ∈ (Finset.Icc (1:ℕ) n).filter (fun k => IsPrimePow k ∧ ¬ Nat.Prime k), pw k
        = ∑ k ∈ (Finset.Icc (1:ℕ) n).filter (fun k => IsPrimePow k ∧ ¬ Nat.Prime k),
            (ArithmeticFunction.vonMangoldt k : ℝ) := by
              apply Finset.sum_congr rfl
              intro k hk
              unfold pw
              rw [if_pos (Finset.mem_filter.mp hk).2]
    _ ≤ ∑ k ∈ Finset.Icc (0:ℕ) n, (ArithmeticFunction.vonMangoldt k : ℝ) := by
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro k hk
                obtain ⟨hmem, hp⟩ := Finset.mem_filter.mp hk
                obtain ⟨h1, hn⟩ := Finset.mem_Icc.mp hmem
                exact Finset.mem_Icc.mpr ⟨by omega, hn⟩
              · intro k hk hnot
                exact_mod_cast ArithmeticFunction.vonMangoldt_nonneg

theorem log_n_le_83 (n : ℕ) (hn : 4*10^18 < n) (hnupper : (n:ℝ) < Real.exp (Real.exp (19/5))) :
    Real.log (n:ℝ) ≤ 83 := by
  have hpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hexp : Real.exp (19/5 : ℝ) < 83 := by
    have h1 : (19/5 : ℝ) < 4 := by norm_num
    have h2 : Real.exp (19/5 : ℝ) < Real.exp 4 := Real.exp_lt_exp.mpr h1
    have he1 := Real.exp_one_lt_d9
    have he4 : Real.exp 4 < 83 := by
      rw [show (4:ℝ) = (4:ℕ) * 1 by norm_num, Real.exp_nat_mul]
      have hp : (Real.exp 1)^4 < (2.7182818286:ℝ)^4 := by
        exact pow_lt_pow_left₀ he1 (le_of_lt (Real.exp_pos 1)) (by norm_num : (4:ℕ) ≠ 0)
      have hn' : (2.7182818286:ℝ)^4 < 83 := by norm_num
      exact lt_trans hp hn'
    exact lt_trans h2 he4
  have hle : (n:ℝ) < Real.exp 83 := lt_trans hnupper (Real.exp_lt_exp.mpr hexp)
  exact le_of_lt ((Real.log_lt_iff_lt_exp hpos).mpr hle)

theorem sqrt_n_le (n : ℕ) (hn : 4*10^18 < n) : Real.sqrt (n:ℝ) ≤ (n:ℝ)/10^9 := by
  have hpos : (0:ℝ) < n := by positivity
  rw [Real.sqrt_le_iff]
  constructor
  · positivity
  · nlinarith [show (4*10^18:ℝ) < n by exact_mod_cast hn]

theorem theta_le_3n (n : ℕ) : Chebyshev.theta n ≤ 3*(n:ℝ) := by
  have h := Chebyshev.theta_le_log4_mul_x (x := (n:ℝ)) (by exact_mod_cast (Nat.zero_le n))
  have hlog4 : Real.log 4 < (3:ℝ) := by
    have h := Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
    norm_num at h ⊢
    linarith
  nlinarith

theorem W_le (n : ℕ) (hn : 4*10^18 < n)
    (hnupper : (n:ℝ) < Real.exp (Real.exp (19/5))) :
    (∑ k ∈ (Finset.Icc (1:ℕ) n).filter (fun k => IsPrimePow k ∧ ¬ Nat.Prime k), pw k)
      ≤ (166:ℝ)*(n:ℝ)/10^9 := by
  have h1 := pwSum_le_psi_sub_theta n
  have h2 : Chebyshev.psi (n:ℝ) - Chebyshev.theta n ≤ 2 * Real.sqrt (n:ℝ) * Real.log (n:ℝ) :=
    Chebyshev.psi_sub_theta_le (by exact_mod_cast (show 1 ≤ n by omega))
  have h3 := sqrt_n_le n hn
  have h4 := log_n_le_83 n hn hnupper
  have hsqrt : 0 ≤ Real.sqrt (n:ℝ) := Real.sqrt_nonneg _
  have hlog : 0 ≤ Real.log (n:ℝ) := by positivity
  nlinarith [mul_le_mul h3 h4 hlog (by positivity)]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem final_proof (n : ℕ) (hn : 4 * 10^18 < n) (h30 : 30 ∣ n)
    (hnupper : (n:ℝ) < Real.exp (Real.exp (19/5))) :
    ‖∫ x in dom n, ((2:ℂ) * psum n x * wsum n x + (wsum n x)^2) * ph (-(n:ℝ)*x) ∂volume‖
      ≤ (n:ℝ)/5 := by
  let W : ℝ := ∑ k ∈ (Finset.Icc (1:ℕ) n).filter (fun k => IsPrimePow k ∧ ¬ Nat.Prime k), pw k
  let F : ℝ → ℂ := fun x => ((2:ℂ) * psum n x * wsum n x + (wsum n x)^2) * ph (-(n:ℝ)*x)
  let C : ℝ := 2 * Chebyshev.theta n * W + W^2
  have hnpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hWnonneg : 0 ≤ W := by
    dsimp [W]
    exact Finset.sum_nonneg (fun k hk => pw_nonneg k)
  have htheta_nonneg : 0 ≤ Chebyshev.theta n := Chebyshev.theta_nonneg n
  have hCnonneg : 0 ≤ C := by
    dsimp [C]
    positivity
  have hpsumcont : Continuous (fun x : ℝ => psum n x) := by
    dsimp [psum]
    apply continuous_finsetSum
    intro k hk
    exact continuous_const.mul (ph_continuous.comp (by fun_prop))
  have hwsumcont : Continuous (fun x : ℝ => wsum n x) := by
    dsimp [wsum]
    apply continuous_finsetSum
    intro k hk
    exact continuous_const.mul (ph_continuous.comp (by fun_prop))
  have hFcont : Continuous F := by
    dsimp [F]
    exact (((continuous_const.mul hpsumcont).mul hwsumcont).add (hwsumcont.pow 2)).mul
      (ph_continuous.comp (by fun_prop))
  have hintF : IntegrableOn F (Set.Icc (0:ℝ) 1) volume := hFcont.integrableOn_Icc
  have hseteq : dom n = Set.Icc (0:ℝ) 1 \ (arcsSet n ∩ Set.Icc (0:ℝ) 1) := by
    ext x
    simp [dom, and_assoc, and_comm]
  have hdecomp : (∫ x in dom n, F x ∂volume)
      = (∫ x in Set.Icc (0:ℝ) 1, F x ∂volume) - (∫ x in arcsSet n ∩ Set.Icc (0:ℝ) 1, F x ∂volume) := by
    rw [hseteq]
    exact setIntegral_sdiff ((measurableSet_arcsSet n).inter measurableSet_Icc) hintF
      (by intro x hx; exact hx.2)
  have hfull : (∫ x in Set.Icc (0:ℝ) 1, F x ∂volume)
      = (∑ k ∈ (Finset.Icc (1:ℕ) n).filter Nat.Prime,
           ∑ l ∈ (Finset.Icc (1:ℕ) n).filter (fun k => IsPrimePow k ∧ ¬ Nat.Prime k),
             if k + l = n then ((2 * wt k * pw l : ℝ) : ℂ) else 0)
        + (∑ k ∈ (Finset.Icc (1:ℕ) n).filter (fun k => IsPrimePow k ∧ ¬ Nat.Prime k),
           ∑ l ∈ (Finset.Icc (1:ℕ) n).filter (fun k => IsPrimePow k ∧ ¬ Nat.Prime k),
             if k + l = n then ((pw k * pw l : ℝ) : ℂ) else 0) := by
    dsimp [F]
    exact integral_full_eq_diag n
  have hdiag : ‖(∫ x in Set.Icc (0:ℝ) 1, F x ∂volume)‖ ≤ 3 * Real.log (n:ℝ) * W := by
    rw [hfull]
    simpa [W] using diag_norm_le n
  have hpoint : ∀ x ∈ arcsSet n ∩ Set.Icc (0:ℝ) 1, ‖F x‖ ≤ C := by
    intro x hx
    dsimp [F, C]
    calc
      ‖((2:ℂ) * psum n x * wsum n x + (wsum n x)^2) * ph (-(n:ℝ)*x)‖
          = ‖(2:ℂ) * psum n x * wsum n x + (wsum n x)^2‖ := by rw [norm_mul, ph_abs, mul_one]
      _ ≤ ‖(2:ℂ) * psum n x * wsum n x‖ + ‖(wsum n x)^2‖ := norm_add_le _ _
      _ = 2 * ‖psum n x‖ * ‖wsum n x‖ + ‖wsum n x‖^2 := by
          rw [norm_mul, norm_mul, norm_pow]
          norm_num
      _ ≤ 2 * Chebyshev.theta n * W + W^2 := by
          have hP0 := norm_psum_le n x
          have hP : ‖psum n x‖ ≤ Chebyshev.theta n := by
            rw [← wtSum_eq_theta]
            exact hP0
          have hQ := norm_wsum_le n x
          dsimp [W]
          gcongr
  have hfinite : volume (arcsSet n ∩ Set.Icc (0:ℝ) 1) < ⊤ :=
    lt_of_le_of_lt (measure_mono (Set.inter_subset_right)) (by simpa using (measure_Icc_lt_top : volume (Set.Icc (0:ℝ) 1) < ⊤))
  have hvolreal : volume.real (arcsSet n ∩ Set.Icc (0:ℝ) 1) ≤ (22260:ℝ)/n := by
    have h := ENNReal.toReal_mono (by simp) (vol_arcs_inter_le n hn)
    have hnonneg : (0:ℝ) ≤ (22260:ℝ)/n := by positivity
    simpa [Measure.real, ENNReal.toReal_ofReal, hnonneg] using h
  have harc0 : ‖∫ x in arcsSet n ∩ Set.Icc (0:ℝ) 1, F x ∂volume‖
      ≤ C * volume.real (arcsSet n ∩ Set.Icc (0:ℝ) 1) :=
    norm_setIntegral_le_of_norm_le_const hfinite hpoint
  have harc : ‖∫ x in arcsSet n ∩ Set.Icc (0:ℝ) 1, F x ∂volume‖
      ≤ C * ((22260:ℝ)/n) :=
    le_trans harc0 (mul_le_mul_of_nonneg_left hvolreal hCnonneg)
  have hWle : W ≤ (166:ℝ)*n/10^9 := by
    simpa [W] using W_le n hn hnupper
  have hlogle : Real.log (n:ℝ) ≤ 83 := log_n_le_83 n hn hnupper
  have hlognn : 0 ≤ Real.log (n:ℝ) := by positivity
  have htheta : Chebyshev.theta n ≤ 3*(n:ℝ) := theta_le_3n n
  have hCbound : C ≤ 6*(n:ℝ)*((166:ℝ)*n/10^9) + ((166:ℝ)*n/10^9)^2 := by
    dsimp [C]
    nlinarith [mul_le_mul_of_nonneg_left htheta (by positivity : 0 ≤ 2*W),
      mul_le_mul_of_nonneg_left hWle (by positivity : 0 ≤ 3*(n:ℝ)),
      mul_le_mul hWle hWle hWnonneg (by positivity : 0 ≤ (166:ℝ)*n/10^9)]
  have htotal : ‖∫ x in dom n, F x ∂volume‖
      ≤ 3 * Real.log (n:ℝ) * W + C * ((22260:ℝ)/n) := by
    rw [hdecomp]
    exact le_trans (norm_sub_le _ _) (add_le_add hdiag harc)
  have hnum : 3 * Real.log (n:ℝ) * W + C * ((22260:ℝ)/n) ≤ (n:ℝ)/5 := by
    have hnreal : (4*10^18:ℝ) < n := by exact_mod_cast hn
    have hposn : (0:ℝ) < n := by positivity
    have hdiagb : 3 * Real.log (n:ℝ) * W ≤ 41334 * (n:ℝ) / 10^9 := by
      have hm := mul_le_mul hlogle hWle hWnonneg (by norm_num : (0:ℝ) ≤ 83)
      nlinarith
    have harcb : C * ((22260:ℝ)/n) ≤ (22260:ℝ) * (6*n*((166:ℝ)*n/10^9) + ((166:ℝ)*n/10^9)^2) / n := by
      have hnonneg : (0:ℝ) ≤ (22260:ℝ)/n := by positivity
      calc
        C * ((22260:ℝ)/n) ≤ (6*n*((166:ℝ)*n/10^9) + ((166:ℝ)*n/10^9)^2) * ((22260:ℝ)/n) :=
          mul_le_mul_of_nonneg_right hCbound hnonneg
        _ = (22260:ℝ) * (6*n*((166:ℝ)*n/10^9) + ((166:ℝ)*n/10^9)^2) / n := by ring
    have hconst : 41334 * (n:ℝ) / 10^9 +
        (22260:ℝ) * (6*n*((166:ℝ)*n/10^9) + ((166:ℝ)*n/10^9)^2) / n ≤ (n:ℝ)/5 := by
      field_simp [hposn.ne']
      nlinarith [hnreal]
    exact le_trans (add_le_add hdiagb harcb) hconst
  exact le_trans htotal hnum

end Task51c

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem Conjectures.Cuts.Task51c90ad3e46ae7517e6a5b74 : (have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x1) * Complex.I); have x2 : ℕ → ℝ → ℂ := fun (x2 : ℕ) (x3 : ℝ) => ∑ x4 ∈ Finset.Icc (1 : ℕ) x2 with Nat.Prime x4, ↑(Real.log ↑x4) * x1 (↑x4 * x3); have x3 : ℕ → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℝ) => ∑ x5 ∈ Finset.Icc (1 : ℕ) x3 with IsPrimePow x5 ∧ ¬Nat.Prime x5, ↑(ArithmeticFunction.vonMangoldt x5) * x1 (↑x5 * x4); have x4 : ℕ → Set ℝ := fun (x4 : ℕ) => {x5 : ℝ | ∃ (x6 : ℕ) (x7 : ℕ) (x8 : ℤ), (1 : ℕ) ≤ x6 ∧ x6 ≤ (105 : ℕ) ∧ x7 < x6 ∧ x7.Coprime x6 ∧ |x5 - (↑x7 / ↑x6 + ↑x8)| ≤ (105 : ℝ) / (↑x6 * ↑x4)}; have x5 : ℕ → Set ℝ := fun (x5 : ℕ) => Set.Icc (0 : ℝ) (1 : ℝ) \ x4 x5; ∀ (x6 : ℕ), (4000000000000000000 : ℕ) < x6 → (30 : ℕ) ∣ x6 → ↑x6 < Real.exp (Real.exp (19 / 5 : ℝ)) → ‖∫ (x10 : ℝ) in x5 x6, ((2 : ℂ) * x2 x6 x10 * x3 x6 x10 + x3 x6 x10 ^ (2 : ℕ)) * x1 (-↑x6 * x10)‖ ≤ ↑x6 / (5 : ℝ)) := by
  dsimp only
  intro n hn h30 hnupper
  have hph (t : ℝ) : Complex.exp (↑((2:ℝ) * Real.pi * t) * Complex.I) = Task51c.ph t := by
    simp [Task51c.ph]
  simp_rw [hph]
  have hx4 : {x5 : ℝ | ∃ (x6 : ℕ) (x7 : ℕ) (x8 : ℤ), (1:ℕ) ≤ x6 ∧ x6 ≤ (105:ℕ) ∧ x7 < x6 ∧ x7.Coprime x6 ∧ |x5 - (↑x7 / ↑x6 + ↑x8)| ≤ (105:ℝ) / (↑x6 * ↑n)} = Task51c.arcsSet n := by
    rfl
  rw [hx4]
  have hpsum (t : ℝ) : (∑ k ∈ (Finset.Icc (1:ℕ) n).filter Nat.Prime, (Real.log (k:ℝ) : ℂ) * Task51c.ph ((k:ℝ)*t)) = Task51c.psum n t := by
    unfold Task51c.psum
    apply Finset.sum_congr rfl
    intro k hk
    have hkprime : Nat.Prime k := (Finset.mem_filter.mp hk).2
    simp [Task51c.wt, hkprime]
  simp_rw [hpsum]
  have hwsum (t : ℝ) : (∑ k ∈ (Finset.Icc (1:ℕ) n).filter (fun k => IsPrimePow k ∧ ¬ Nat.Prime k), (ArithmeticFunction.vonMangoldt k : ℂ) * Task51c.ph ((k:ℝ)*t)) = Task51c.wsum n t := by
    unfold Task51c.wsum
    apply Finset.sum_congr rfl
    intro k hk
    have hkpp : IsPrimePow k ∧ ¬ Nat.Prime k := (Finset.mem_filter.mp hk).2
    simp [Task51c.pw, hkpp]
  simp_rw [hwsum]
  exact Task51c.final_proof n hn h30 hnupper
