import Conjectures.EdgePublic.FerroOrderedDistinctCycleMoments.BlockSpin4

/-
Symmetrizer approximation and coherent-state Beta-integral identity for the
3D spin-1/2 Heisenberg ferromagnet.
Adapted from EDGE-Public (quantum-ferromagnets-cycles-diffusion V01, commit
966754083afb10833d85582cd4d2590ecd8db476).
-/

noncomputable section
namespace FerroODCM

open Equiv Equiv.Perm Finset Function Matrix Filter Topology MeasureTheory intervalIntegral
open scoped Classical BigOperators Matrix

section SphericalIntegrals

lemma ii_finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} {s : Finset ι} {f : ι → ℝ → E}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hs : IntervalIntegrable (fun y => ∑ i ∈ s, f i y) MeasureTheory.volume a b := by
      have : ∀ t : Finset ι, (∀ i ∈ t, IntervalIntegrable (f i) MeasureTheory.volume a b) →
          IntervalIntegrable (fun y => ∑ i ∈ t, f i y) MeasureTheory.volume a b := by
        intro t; induction t using Finset.induction_on with
        | empty => intro _; simp [intervalIntegrable_const]
        | @insert z t hz iht =>
          intro hft; simp_rw [Finset.sum_insert hz]
          exact (hft z (mem_insert_self z t)).add (iht fun i hi => hft i (mem_insert_of_mem hi))
      exact this s fun i hi => hf i (mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert hx]
    rw [intervalIntegral.integral_add (f := f x) (g := fun y => ∑ i ∈ s, f i y)
      (hf x (mem_insert_self x s)) hs, ih fun i hi => hf i (mem_insert_of_mem hi)]

/-- Explicit polynomial `a_k(η) = (1/2) ∫_{-1}^1 ((1 + η z)/2)^k dz`. -/
def ak (k : ℕ) (η : ℝ) : ℝ :=
  (2 : ℝ)⁻¹ ^ k * ∑ t ∈ Finset.range (k / 2 + 1),
    (k.choose (2 * t) : ℝ) / ((2 * t + 1 : ℕ) : ℝ) * η ^ (2 * t)

lemma ak_eq_integral (k : ℕ) (η : ℝ) :
    ak k η = (2 : ℝ)⁻¹ * ∫ z in (-1 : ℝ)..1, ((1 + η * z) / 2) ^ k := by
  have h1 : (fun z : ℝ => ((1 + η * z) / 2) ^ k) =
      fun z => (2 : ℝ)⁻¹ ^ k * ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * η ^ r * z ^ r := by
    funext z
    rw [div_eq_mul_inv, mul_pow, mul_comm _ ((2 : ℝ)⁻¹ ^ k)]
    congr 1; rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [one_pow, mul_one, mul_pow]; ring
  rw [h1, intervalIntegral.integral_const_mul,
    ii_finset_sum fun r _ => ((continuous_pow r).const_mul _).intervalIntegrable _ _]
  have hint : ∀ r : ℕ, ∫ z in (-1 : ℝ)..1, (k.choose r : ℝ) * η ^ r * z ^ r =
      if Even r then (2 : ℝ) * (k.choose r : ℝ) / ((r + 1 : ℕ) : ℝ) * η ^ r else 0 := by
    intro r
    rw [intervalIntegral.integral_const_mul, integral_pow]
    by_cases he : Even r
    · rw [ite_eq_left he]
      have ho : Odd (r + 1) := he.add_odd odd_one
      rw [one_pow, ho.neg_one_pow]; push_cast; ring
    · rw [ite_eq_right he]
      have he1 : Even (r + 1) := (Nat.not_even_iff_odd.mp he).add_odd odd_one
      rw [one_pow, he1.neg_one_pow]; ring
  simp_rw [hint]
  have hsum : ∑ r ∈ Finset.range (k + 1),
      (if Even r then (2 : ℝ) * (k.choose r : ℝ) / ((r + 1 : ℕ) : ℝ) * η ^ r else 0) =
      2 * ∑ t ∈ Finset.range (k / 2 + 1),
        (k.choose (2 * t) : ℝ) / ((2 * t + 1 : ℕ) : ℝ) * η ^ (2 * t) := by
    rw [Finset.mul_sum, ← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun t _ => 2 * t)
      (fun t ht => mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega),
        ⟨t, by ring⟩⟩)
      (fun _ _ _ _ h => by omega)
      (fun r hr => by
        obtain ⟨hr1, t, rfl⟩ := mem_filter.mp hr
        exact ⟨t, Finset.mem_range.mpr (by have := Finset.mem_range.mp hr1; omega), by ring⟩)
      (fun t _ => by ring)
  rw [hsum]; unfold ak; ring

lemma ak_nonneg {k : ℕ} {η : ℝ} (hη : 0 ≤ η) : 0 ≤ ak k η := by
  unfold ak
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ => by positivity)

lemma ak_le_one {k : ℕ} {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) : ak k η ≤ 1 := by
  rw [ak_eq_integral]
  have hbd : ∀ z ∈ Set.Icc (-1 : ℝ) 1, ((1 + η * z) / 2) ^ k ≤ 1 := fun z hz => by
    have h1 : 0 ≤ (1 + η * z) / 2 := by nlinarith [hz.1, hz.2]
    have h2 : (1 + η * z) / 2 ≤ 1 := by nlinarith [hz.1, hz.2]
    exact pow_le_one₀ h1 h2
  have hi : ∫ z in (-1 : ℝ)..1, ((1 + η * z) / 2) ^ k ≤ ∫ _z in (-1 : ℝ)..1, (1 : ℝ) :=
    intervalIntegral.integral_mono_on (by norm_num)
      ((((continuous_const.add (continuous_const.mul continuous_id)).div_const 2).pow k).intervalIntegrable _ _)
      intervalIntegrable_const hbd
  simp at hi; linarith

/-- Integral of `exp(i m θ)` over `[0, 2π]`. -/
lemma integral_exp_int_mul_I (m : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) =
    if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm; simp
  · rw [ite_eq_right hm]
    have hc : Complex.I * (m : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hm)
    have h := integral_exp_mul_complex (a := (0 : ℝ)) (b := 2 * Real.pi) hc
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h
    rw [show (fun x : ℝ => Complex.exp (Complex.I * (m : ℂ) * (x : ℂ))) =
        (fun x : ℝ => Complex.exp ((Complex.I * (m : ℂ)) * (x : ℂ))) from rfl, h]
    have hexp : Complex.exp (Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [show Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
          (m : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I m
    rw [hexp, sub_self, zero_div]

/-- Beta integral `∫_0^1 u^p (1-u)^q du = p! q! / (p + q + 1)!`. -/
lemma beta_integral_nat (p q : ℕ) :
    ∫ u in (0 : ℝ)..1, u ^ p * (1 - u) ^ q =
    (p.factorial : ℝ) * (q.factorial : ℝ) / ((p + q + 1).factorial : ℝ) := by
  induction q generalizing p with
  | zero =>
    simp [integral_pow, Nat.factorial_succ]; field_simp
  | succ q ih =>
    have hderiv_u : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ => u ^ (p + 1) / (p + 1 : ℝ)) (x ^ p) x := fun x _ => by
      have h := (hasDerivAt_pow (p + 1) x).div_const (p + 1 : ℝ)
      convert h using 1
      have : (p + 1 : ℝ) ≠ 0 := by positivity
      push_cast; field_simp
    have hderiv_v : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ => (1 - u) ^ (q + 1)) (-(q + 1 : ℝ) * (1 - x) ^ q) x := fun x _ => by
      have h1 : HasDerivAt (fun u : ℝ => 1 - u) (-1) x := (hasDerivAt_id x).const_sub 1
      have h2 := h1.pow (q + 1)
      convert h2 using 1; push_cast; ring
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hderiv_u hderiv_v
      (((continuous_pow p)).intervalIntegrable _ _)
      ((((continuous_const.sub continuous_id).pow q).const_mul _).intervalIntegrable _ _)
    have hbdry : (1 : ℝ) ^ (p + 1) / (p + 1 : ℝ) * (1 - 1) ^ (q + 1) -
        (0 : ℝ) ^ (p + 1) / (p + 1 : ℝ) * (1 - 0) ^ (q + 1) = 0 := by
      simp [zero_pow (Nat.succ_ne_zero q), zero_pow (Nat.succ_ne_zero p)]
    have heq : ∫ x in (0 : ℝ)..1, (1 - x) ^ (q + 1) * x ^ p =
        ((q + 1 : ℝ) / (p + 1 : ℝ)) * ∫ x in (0 : ℝ)..1, x ^ (p + 1) * (1 - x) ^ q := by
      have h1 : ∫ x in (0 : ℝ)..1, x ^ p * (1 - x) ^ (q + 1) =
          ∫ x in (0 : ℝ)..1, (1 - x) ^ (q + 1) * x ^ p :=
        intervalIntegral.integral_congr fun x _ => mul_comm _ _
      have h2 : ∫ x in (0 : ℝ)..1, (-(q + 1 : ℝ) * (1 - x) ^ q) * (x ^ (p + 1) / (p + 1 : ℝ)) =
          -((q + 1 : ℝ) / (p + 1 : ℝ)) * ∫ x in (0 : ℝ)..1, x ^ (p + 1) * (1 - x) ^ q := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun x _ => by ring
      have h3 : ∫ x in (0 : ℝ)..1, x ^ (p + 1) / (p + 1 : ℝ) * (-(q + 1 : ℝ) * (1 - x) ^ q) =
          -((q + 1 : ℝ) / (p + 1 : ℝ)) * ∫ x in (0 : ℝ)..1, x ^ (p + 1) * (1 - x) ^ q := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun x _ => by ring
      rw [h3, hbdry] at hibp
      linarith
    have hcomm : ∫ u in (0 : ℝ)..1, u ^ p * (1 - u) ^ (q + 1) =
        ∫ x in (0 : ℝ)..1, (1 - x) ^ (q + 1) * x ^ p :=
      intervalIntegral.integral_congr fun x _ => mul_comm _ _
    rw [hcomm, heq, ih (p + 1), Nat.factorial_succ p, Nat.factorial_succ q,
      show p + 1 + q + 1 = p + (q + 1) + 1 by omega]
    push_cast
    have h1 : (p + 1 : ℝ) ≠ 0 := by positivity
    have h2 : ((p + (q + 1) + 1).factorial : ℝ) ≠ 0 := by positivity
    field_simp

/-- `(1/2) ∫_{-1}^1 ((1+z)/2)^p ((1-z)/2)^q dz = p! q! / (p + q + 1)!`. -/
lemma beta_integral_sym (p q : ℕ) :
    (2 : ℝ)⁻¹ * ∫ z in (-1 : ℝ)..1, ((1 + z) / 2) ^ p * ((1 - z) / 2) ^ q =
    (p.factorial : ℝ) * (q.factorial : ℝ) / ((p + q + 1).factorial : ℝ) := by
  have hc := intervalIntegral.integral_comp_mul_add
    (f := fun u : ℝ => u ^ p * (1 - u) ^ q) (a := -1) (b := 1) (c := (2 : ℝ)⁻¹) (d := (2 : ℝ)⁻¹)
    (by norm_num)
  simp only [show (2 : ℝ)⁻¹ * (-1) + (2 : ℝ)⁻¹ = 0 by norm_num,
    show (2 : ℝ)⁻¹ * 1 + (2 : ℝ)⁻¹ = 1 by norm_num, inv_inv] at hc
  have hfun : (fun z : ℝ => ((1 + z) / 2) ^ p * ((1 - z) / 2) ^ q) =
      fun z => ((2 : ℝ)⁻¹ * z + (2 : ℝ)⁻¹) ^ p * (1 - ((2 : ℝ)⁻¹ * z + (2 : ℝ)⁻¹)) ^ q := by
    funext z; congr 1 <;> ring
  rw [hfun, hc, beta_integral_nat]; ring

/-- Average of `cos(θ)^(2a)` over `[0, 2π]`. -/
lemma avg_cos_even_pow (a : ℕ) :
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos θ) ^ (2 * a) =
    ((2 * a).choose a : ℝ) / (4 : ℝ) ^ a := by
  have hC : (((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos θ) ^ (2 * a) : ℝ) : ℂ) =
      (((2 * a).choose a : ℝ) / (4 : ℝ) ^ a : ℂ) := by
    rw [Complex.ofReal_mul, ← intervalIntegral.integral_ofReal]
    have hcos : ∀ θ : ℝ, ((Real.cos θ : ℂ) ^ (2 * a)) =
        (2 : ℂ)⁻¹ ^ (2 * a) * ∑ r ∈ Finset.range (2 * a + 1),
          ((2 * a).choose r : ℂ) *
            Complex.exp (Complex.I * ((2 * (r : ℤ) - 2 * (a : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
      intro θ
      have hc : (Real.cos θ : ℂ) =
          (2 : ℂ)⁻¹ * (Complex.exp (Complex.I * θ) + Complex.exp (-(Complex.I * θ))) := by
        rw [Complex.ofReal_cos, Complex.cos]; ring
      rw [hc, mul_pow]; congr 1; rw [add_pow]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrl : r ≤ 2 * a := by have := Finset.mem_range.mp hr; omega
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
      rw [mul_comm _ ((2 * a).choose r : ℂ)]
      congr 2; push_cast
      have hsub : ((2 * a - r : ℕ) : ℂ) = (2 * a : ℂ) - (r : ℂ) := by exact_mod_cast (rfl : 2 * a - r = 2 * a - r)
      have : ((2 * a - r : ℕ) : ℂ) = 2 * (a : ℂ) - (r : ℂ) := by
        rw [Nat.cast_sub hrl]; push_cast; ring
      rw [this]; ring
    simp_rw [Complex.ofReal_pow, hcos]
    rw [intervalIntegral.integral_const_mul,
      ii_finset_sum (f := fun r (θ : ℝ) => ((2 * a).choose r : ℂ) *
        Complex.exp (Complex.I * ((2 * (r : ℤ) - 2 * (a : ℤ) : ℤ) : ℂ) * (θ : ℂ))) fun r _ =>
        ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).const_mul _).intervalIntegrable _ _]
    have ht : ∀ r ∈ Finset.range (2 * a + 1),
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((2 * a).choose r : ℂ) *
            Complex.exp (Complex.I * ((2 * (r : ℤ) - 2 * (a : ℤ) : ℤ) : ℂ) * (θ : ℂ)) =
        if r = a then ((2 * a).choose a : ℂ) * (2 * Real.pi : ℂ) else 0 := by
      intro r _
      rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
      by_cases hra : r = a
      · subst hra; simp
      · have hne : (2 * (r : ℤ) - 2 * (a : ℤ) : ℤ) ≠ 0 := by omega
        simp [hne, hra]
    rw [Finset.sum_congr rfl ht, Finset.sum_ite_eq' _ a (fun _ => _)]
    have hmem : a ∈ Finset.range (2 * a + 1) := Finset.mem_range.mpr (by omega)
    rw [ite_eq_left hmem]
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
    have h4 : ((2 : ℂ)⁻¹) ^ (2 * a) = (4 : ℂ)⁻¹ ^ a := by
      rw [pow_mul]; norm_num
    rw [h4]; push_cast; field_simp; rw [mul_right_comm, ← mul_pow]; norm_num
  exact_mod_cast hC

lemma avg_cos_odd_pow (a : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos θ) ^ (2 * a + 1) = 0 := by
  have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (a := (0 : ℝ)) (b := Real.pi)
    (c := 2 * Real.pi) (f := fun θ => (Real.cos θ) ^ (2 * a + 1))
    ((Real.continuous_cos.pow _).intervalIntegrable _ _)
    ((Real.continuous_cos.pow _).intervalIntegrable _ _)
  have h2 := intervalIntegral.integral_comp_add_right
    (f := fun θ => (Real.cos θ) ^ (2 * a + 1)) (a := (0 : ℝ)) (b := Real.pi) Real.pi
  simp only [zero_add] at h2
  rw [show Real.pi + Real.pi = 2 * Real.pi by ring] at h2
  have hneg : ∫ θ in (0 : ℝ)..Real.pi, (Real.cos (θ + Real.pi)) ^ (2 * a + 1) =
      -(∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ) ^ (2 * a + 1)) := by
    rw [← intervalIntegral.integral_neg (μ := MeasureTheory.volume)
      (f := fun θ => (Real.cos θ) ^ (2 * a + 1))]
    exact intervalIntegral.integral_congr fun θ _ => by
      rw [Real.cos_add_pi, Odd.neg_pow ⟨a, rfl⟩]
  rw [hneg] at h2
  linarith

/-- Recursion for `I(a, b) = (1/2) ∫_{-1}^1 (1 - z^2)^a z^{2b} dz`. -/
def sphZInt (a b : ℕ) : ℝ :=
  (2 : ℝ)⁻¹ * ∫ z in (-1 : ℝ)..1, (1 - z ^ 2) ^ a * z ^ (2 * b)

lemma sphZInt_zero (b : ℕ) : sphZInt 0 b = 1 / ((2 * b + 1 : ℕ) : ℝ) := by
  unfold sphZInt
  simp only [pow_zero, one_mul, integral_pow, one_pow]
  have ho : Odd (2 * b + 1) := ⟨b, rfl⟩
  rw [ho.neg_one_pow]; push_cast; ring

lemma sphZInt_succ (a b : ℕ) :
    sphZInt (a + 1) b = (2 * (a + 1 : ℝ)) / ((2 * (a + b) + 3 : ℕ) : ℝ) * sphZInt a b := by
  have hd1 : ∀ z ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun z : ℝ => (1 - z ^ 2) ^ (a + 1))
        (-(2 * (a + 1 : ℝ)) * z * (1 - z ^ 2) ^ a) z := fun z _ => by
    have h1 : HasDerivAt (fun z : ℝ => 1 - z ^ 2) (-(2 * z)) z := by
      have := (hasDerivAt_pow 2 z).const_sub 1
      convert this using 1; ring
    have h2 := h1.pow (a + 1)
    convert h2 using 1; push_cast; ring
  have hd2 : ∀ z ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun z : ℝ => z ^ (2 * b + 1) / ((2 * b + 1 : ℕ) : ℝ)) (z ^ (2 * b)) z := fun z _ => by
    have h := (hasDerivAt_pow (2 * b + 1) z).div_const ((2 * b + 1 : ℕ) : ℝ)
    convert h using 1
    have : ((2 * b + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [Nat.add_sub_cancel]; field_simp
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hd1 hd2
    ((continuous_const.mul continuous_id |>.mul
      ((continuous_const.sub (continuous_pow 2)).pow a)).intervalIntegrable _ _)
    ((continuous_pow (2 * b)).intervalIntegrable _ _)
  have hbd : (1 - (1 : ℝ) ^ 2) ^ (a + 1) * ((1 : ℝ) ^ (2 * b + 1) / ((2 * b + 1 : ℕ) : ℝ)) -
      (1 - (-1 : ℝ) ^ 2) ^ (a + 1) * ((-1 : ℝ) ^ (2 * b + 1) / ((2 * b + 1 : ℕ) : ℝ)) = 0 := by
    simp [zero_pow (Nat.succ_ne_zero a)]
  have hrel : ∫ z in (-1 : ℝ)..1, (1 - z ^ 2) ^ (a + 1) * z ^ (2 * b) =
      (2 * (a + 1 : ℝ)) / ((2 * b + 1 : ℕ) : ℝ) *
        ∫ z in (-1 : ℝ)..1, (1 - z ^ 2) ^ a * z ^ (2 * b + 2) := by
    rw [hbd] at hibp
    have : ∫ z in (-1 : ℝ)..1, (-(2 * (a + 1 : ℝ)) * z * (1 - z ^ 2) ^ a) *
          (z ^ (2 * b + 1) / ((2 * b + 1 : ℕ) : ℝ)) =
        -((2 * (a + 1 : ℝ)) / ((2 * b + 1 : ℕ) : ℝ)) *
          ∫ z in (-1 : ℝ)..1, (1 - z ^ 2) ^ a * z ^ (2 * b + 2) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun z _ => by ring
    linarith
  have hsplit : ∫ z in (-1 : ℝ)..1, (1 - z ^ 2) ^ a * z ^ (2 * b + 2) =
      (∫ z in (-1 : ℝ)..1, (1 - z ^ 2) ^ a * z ^ (2 * b)) -
      (∫ z in (-1 : ℝ)..1, (1 - z ^ 2) ^ (a + 1) * z ^ (2 * b)) := by
    have hsub := intervalIntegral.integral_sub
      (μ := MeasureTheory.volume) (a := (-1 : ℝ)) (b := 1)
      (f := fun z : ℝ => (1 - z ^ 2) ^ a * z ^ (2 * b))
      (g := fun z : ℝ => (1 - z ^ 2) ^ (a + 1) * z ^ (2 * b))
      ((((continuous_const (y := (1 : ℝ))).sub (continuous_pow 2)).pow a |>.mul (continuous_pow _)).intervalIntegrable _ _)
      ((((continuous_const (y := (1 : ℝ))).sub (continuous_pow 2)).pow (a + 1) |>.mul (continuous_pow _)).intervalIntegrable _ _)
    rw [← hsub]
    exact intervalIntegral.integral_congr fun z _ => by ring
  rw [hsplit] at hrel
  have hb0 : ((2 * b + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hden : ((2 * (a + b) + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  have h1 : ((2 * b + 1 : ℕ) : ℝ) * ∫ z in (-1 : ℝ)..1, (1 - z ^ 2) ^ (a + 1) * z ^ (2 * b) =
      (2 * (a + 1 : ℝ)) * ((∫ z in (-1 : ℝ)..1, (1 - z ^ 2) ^ a * z ^ (2 * b)) -
        (∫ z in (-1 : ℝ)..1, (1 - z ^ 2) ^ (a + 1) * z ^ (2 * b))) := by
    have hm := congrArg (fun x => ((2 * b + 1 : ℕ) : ℝ) * x) hrel
    field_simp at hm; linarith
  unfold sphZInt
  have hsum : ((2 * b + 1 : ℕ) : ℝ) + 2 * (a + 1 : ℝ) = ((2 * (a + b) + 3 : ℕ) : ℝ) := by
    push_cast; ring
  have h2 : ((2 * (a + b) + 3 : ℕ) : ℝ) *
      ∫ z in (-1 : ℝ)..1, (1 - z ^ 2) ^ (a + 1) * z ^ (2 * b) =
      2 * (a + 1 : ℝ) * ∫ z in (-1 : ℝ)..1, (1 - z ^ 2) ^ a * z ^ (2 * b) := by
    rw [← hsum]; linarith
  field_simp; linarith

/-- Unit vector on `S^2` in spherical coordinates `(z, θ) ∈ [-1, 1] × [0, 2π]`. -/
def nVec (z θ : ℝ) : Fin 3 → ℝ :=
  ![Real.sqrt (1 - z ^ 2) * Real.cos θ, Real.sqrt (1 - z ^ 2) * Real.sin θ, z]

/-- Exact 2t-th directional moment on `S^2`:
    `(1/(4π)) ∫_{-1}^1 ∫_0^{2π} (n(z, θ) · u)^{2t} dθ dz = (1/(2t+1)) |u|^{2t}`. -/
lemma sph_dot_even_pow (t : ℕ) (u : Fin 3 → ℝ) :
    (4 * Real.pi)⁻¹ * ∫ z in (-1 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (∑ a : Fin 3, nVec z θ a * u a) ^ (2 * t) =
    (1 / ((2 * t + 1 : ℕ) : ℝ)) * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) ^ t := by
  set r := Real.sqrt (u 0 ^ 2 + u 1 ^ 2)
  have hr2 : r ^ 2 = u 0 ^ 2 + u 1 ^ 2 := Real.sq_sqrt (by positivity)
  have hφ : ∃ φ : ℝ, r * Real.cos φ = u 0 ∧ r * Real.sin φ = u 1 := by
    by_cases hr0 : r = 0
    · have h0 : u 0 = 0 := by nlinarith
      have h1 : u 1 = 0 := by nlinarith
      exact ⟨0, by simp [hr0, h0], by simp [hr0, h1]⟩
    · have hsum : (u 0 / r) ^ 2 + (u 1 / r) ^ 2 = 1 := by
        rw [div_pow, div_pow, ← add_div, ← hr2, div_self (pow_ne_zero 2 hr0)]
      refine ⟨Complex.arg ⟨u 0 / r, u 1 / r⟩, ?_, ?_⟩
      · have hn : ‖(⟨u 0 / r, u 1 / r⟩ : ℂ)‖ = 1 := by
          rw [Complex.norm_def, Complex.normSq_mk]; simp [← sq, hsum]
        have harg := Complex.norm_mul_cos_arg (⟨u 0 / r, u 1 / r⟩ : ℂ)
        rw [hn, one_mul] at harg
        change Real.cos _ = u 0 / r at harg
        rw [harg, mul_div_cancel₀ _ hr0]
      · have hn : ‖(⟨u 0 / r, u 1 / r⟩ : ℂ)‖ = 1 := by
          rw [Complex.norm_def, Complex.normSq_mk]; simp [← sq, hsum]
        have harg := Complex.norm_mul_sin_arg (⟨u 0 / r, u 1 / r⟩ : ℂ)
        rw [hn, one_mul] at harg
        change Real.sin _ = u 1 / r at harg
        rw [harg, mul_div_cancel₀ _ hr0]
  obtain ⟨φ, hφ0, hφ1⟩ := hφ
  have hθ_int : ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (∑ a : Fin 3, nVec z θ a * u a) ^ (2 * t) =
      ∑ a ∈ Finset.range (t + 1),
        ((2 * t).choose (2 * a) : ℝ) * (((2 * a).choose a : ℝ) / (4 : ℝ) ^ a) *
        (1 - z ^ 2) ^ a * z ^ (2 * (t - a)) * (r ^ 2) ^ a * (u 2 ^ 2) ^ (t - a) := by
    intro z hz
    have hdot : ∀ θ : ℝ, ∑ a : Fin 3, nVec z θ a * u a =
        Real.sqrt (1 - z ^ 2) * r * Real.cos (θ - φ) + z * u 2 := fun θ => by
      rw [Fin.sum_univ_three]
      change Real.sqrt (1 - z ^ 2) * Real.cos θ * u 0 +
        Real.sqrt (1 - z ^ 2) * Real.sin θ * u 1 + z * u 2 = _
      rw [Real.cos_sub, ← hφ0, ← hφ1]; ring
    simp_rw [hdot]
    have hper : Function.Periodic (fun θ : ℝ =>
        (Real.sqrt (1 - z ^ 2) * r * Real.cos θ + z * u 2) ^ (2 * t)) (2 * Real.pi) :=
      fun θ => by simp [Real.cos_add_two_pi]
    have hshift := hper.intervalIntegral_add_eq (-φ) 0
    simp only [zero_add] at hshift
    have hcomp := intervalIntegral.integral_comp_sub_right
      (f := fun θ : ℝ => (Real.sqrt (1 - z ^ 2) * r * Real.cos θ + z * u 2) ^ (2 * t))
      (a := 0) (b := 2 * Real.pi) φ
    simp only [zero_sub] at hcomp
    rw [hcomp, show 2 * Real.pi - φ = -φ + 2 * Real.pi by ring, hshift]
    have hexp : ∀ θ : ℝ, (Real.sqrt (1 - z ^ 2) * r * Real.cos θ + z * u 2) ^ (2 * t) =
        ∑ j ∈ Finset.range (2 * t + 1),
          ((2 * t).choose j : ℝ) * (Real.sqrt (1 - z ^ 2) * r) ^ j *
          (z * u 2) ^ (2 * t - j) * (Real.cos θ) ^ j := by
      intro θ; rw [add_pow]
      exact Finset.sum_congr rfl fun j _ => by rw [mul_pow]; ring
    simp_rw [hexp]
    rw [ii_finset_sum (f := fun j θ => ((2 * t).choose j : ℝ) * (Real.sqrt (1 - z ^ 2) * r) ^ j *
        (z * u 2) ^ (2 * t - j) * (Real.cos θ) ^ j) fun j _ =>
      ((Real.continuous_cos.pow j).const_mul _).intervalIntegrable _ _, Finset.mul_sum]
    have hterm : ∀ j ∈ Finset.range (2 * t + 1),
        (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((2 * t).choose j : ℝ) * (Real.sqrt (1 - z ^ 2) * r) ^ j *
          (z * u 2) ^ (2 * t - j) * (Real.cos θ) ^ j =
        if Even j then ((2 * t).choose j : ℝ) * (((j).choose (j / 2) : ℝ) / (4 : ℝ) ^ (j / 2)) *
          (1 - z ^ 2) ^ (j / 2) * z ^ (2 * t - j) * (r ^ 2) ^ (j / 2) * (u 2) ^ (2 * t - j)
        else 0 := by
      intro j _
      rw [intervalIntegral.integral_const_mul, ← mul_assoc,
        mul_comm (2 * Real.pi)⁻¹, mul_assoc]
      rcases Nat.even_or_odd j with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · rw [show a + a = 2 * a by ring, ite_eq_left ⟨a, by ring⟩, avg_cos_even_pow a,
          show 2 * a / 2 = a by omega, mul_pow, pow_mul (Real.sqrt _),
          Real.sq_sqrt (by nlinarith [hz.1, hz.2]), pow_mul r, mul_pow z]
        ring
      · rw [ite_eq_right (Nat.not_even_iff_odd.mpr ⟨a, rfl⟩), avg_cos_odd_pow a, mul_zero, mul_zero]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun a _ => 2 * a)
      (fun a ha => mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp ha; omega),
        ⟨a, by ring⟩⟩)
      (fun _ _ _ _ h => by omega)
      (fun j hj => by
        obtain ⟨hj1, a, rfl⟩ := mem_filter.mp hj
        exact ⟨a, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj1; omega), by ring⟩)
      (fun a ha => by
        have hal : a ≤ t := by have := Finset.mem_range.mp ha; omega
        rw [show 2 * a / 2 = a by omega, show 2 * t - 2 * a = 2 * (t - a) by omega,
          pow_mul (u 2)])
  have hrew : (4 * Real.pi)⁻¹ * ∫ z in (-1 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (∑ a : Fin 3, nVec z θ a * u a) ^ (2 * t) =
      (2 : ℝ)⁻¹ * ∫ z in (-1 : ℝ)..1,
        (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (∑ a : Fin 3, nVec z θ a * u a) ^ (2 * t) := by
    rw [intervalIntegral.integral_const_mul]; ring
  rw [hrew, intervalIntegral.integral_congr fun z hz =>
    hθ_int z (by rwa [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hz)]
  rw [ii_finset_sum (f := fun a z =>
      ((2 * t).choose (2 * a) : ℝ) * (((2 * a).choose a : ℝ) / (4 : ℝ) ^ a) *
      (1 - z ^ 2) ^ a * z ^ (2 * (t - a)) * (r ^ 2) ^ a * (u 2 ^ 2) ^ (t - a)) fun a _ =>
    ((((continuous_const (y := (1 : ℝ))).sub (continuous_pow 2)).pow a).mul
      (continuous_pow (2 * (t - a))) |>.const_mul
      (((2 * t).choose (2 * a) : ℝ) * (((2 * a).choose a : ℝ) / (4 : ℝ) ^ a) *
        (r ^ 2) ^ a * (u 2 ^ 2) ^ (t - a)) |>.congr fun z => by
        change _ * ((1 - z ^ 2) ^ a * z ^ (2 * (t - a))) = _; ring).intervalIntegrable _ _]
  rw [Finset.mul_sum]
  have hcf : ∀ a' b' : ℕ, sphZInt a' b' =
      (4 : ℝ) ^ a' * (a'.factorial : ℝ) * ((2 * b').factorial : ℝ) *
      ((a' + b').factorial : ℝ) /
      ((b'.factorial : ℝ) * ((2 * (a' + b') + 1).factorial : ℝ)) := by
    intro a'; induction a' with
    | zero =>
      intro b'
      simp only [sphZInt_zero, pow_zero, Nat.factorial_zero, one_mul, zero_add]
      rw [Nat.factorial_succ (2 * b')]
      have h1 : (b'.factorial : ℝ) ≠ 0 := by positivity
      have h2 : ((2 * b').factorial : ℝ) ≠ 0 := by positivity
      have h3 : ((2 * b' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast; field_simp
    | succ a' iha =>
      intro b'
      rw [sphZInt_succ a' b', iha b', Nat.factorial_succ a',
        show a' + 1 + b' = (a' + b') + 1 by omega, Nat.factorial_succ (a' + b'),
        show 2 * (a' + b' + 1) + 1 = (2 * (a' + b') + 1) + 2 by omega,
        Nat.factorial_succ (2 * (a' + b') + 1 + 1),
        Nat.factorial_succ (2 * (a' + b') + 1)]
      have h1 : (b'.factorial : ℝ) ≠ 0 := by positivity
      have h2 : ((2 * (a' + b') + 1).factorial : ℝ) ≠ 0 := by positivity
      have h3 : ((2 * (a' + b') + 3 : ℕ) : ℝ) ≠ 0 := by positivity
      have h4 : ((2 * (a' + b') + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [show 2 * (a' + b') + 1 + 1 = 2 * (a' + b') + 2 by omega]
      push_cast; field_simp; ring
  have hcoeff : ∀ a : ℕ, a ≤ t →
      ((2 * t).choose (2 * a) : ℝ) * (((2 * a).choose a : ℝ) / (4 : ℝ) ^ a) *
      sphZInt a (t - a) = (1 / ((2 * t + 1 : ℕ) : ℝ)) * (t.choose a : ℝ) := by
    intro a ha
    rw [hcf a (t - a), show a + (t - a) = t by omega, Nat.factorial_succ (2 * t)]
    have hcb1 : ((2 * t).choose (2 * a) : ℝ) * (((2 * a).factorial : ℝ) * ((2 * (t - a)).factorial : ℝ)) =
        ((2 * t).factorial : ℝ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (show 2 * a ≤ 2 * t by omega)
      rw [show 2 * t - 2 * a = 2 * (t - a) by omega] at h
      exact_mod_cast (by linarith : (2 * t).choose (2 * a) * ((2 * a).factorial * (2 * (t - a)).factorial) = (2 * t).factorial)
    have hcb2 : ((2 * a).choose a : ℝ) * ((a.factorial : ℝ) * (a.factorial : ℝ)) =
        ((2 * a).factorial : ℝ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (show a ≤ 2 * a by omega)
      rw [show 2 * a - a = a by omega] at h
      exact_mod_cast (by linarith : (2 * a).choose a * (a.factorial * a.factorial) = (2 * a).factorial)
    have hcb3 : (t.choose a : ℝ) * ((a.factorial : ℝ) * ((t - a).factorial : ℝ)) =
        (t.factorial : ℝ) := by
      have h := Nat.choose_mul_factorial_mul_factorial ha
      exact_mod_cast (by linarith : t.choose a * (a.factorial * (t - a).factorial) = t.factorial)
    have h4 : (4 : ℝ) ^ a ≠ 0 := by positivity
    have hfa : (a.factorial : ℝ) ≠ 0 := by positivity
    have hfb : ((t - a).factorial : ℝ) ≠ 0 := by positivity
    have hf2a : ((2 * a).factorial : ℝ) ≠ 0 := by positivity
    have hf2b : ((2 * (t - a)).factorial : ℝ) ≠ 0 := by positivity
    have hf2t : ((2 * t).factorial : ℝ) ≠ 0 := by positivity
    have h2t1 : ((2 * t + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hc1 : ((2 * t).choose (2 * a) : ℝ) = ((2 * t).factorial : ℝ) / (((2 * a).factorial : ℝ) * ((2 * (t - a)).factorial : ℝ)) := by
      field_simp; linarith
    have hc2 : ((2 * a).choose a : ℝ) = ((2 * a).factorial : ℝ) / ((a.factorial : ℝ) * (a.factorial : ℝ)) := by
      field_simp; linarith
    have hc3 : (t.choose a : ℝ) = (t.factorial : ℝ) / ((a.factorial : ℝ) * ((t - a).factorial : ℝ)) := by
      field_simp; linarith
    rw [hc1, hc2, hc3]
    push_cast; field_simp
  -- Replace the loop cleanly with direct closed form of sphZInt!
  have hterm : ∀ a ∈ Finset.range (t + 1),
      (2 : ℝ)⁻¹ * ∫ z in (-1 : ℝ)..1,
        ((2 * t).choose (2 * a) : ℝ) * (((2 * a).choose a : ℝ) / (4 : ℝ) ^ a) *
        (1 - z ^ 2) ^ a * z ^ (2 * (t - a)) * (r ^ 2) ^ a * (u 2 ^ 2) ^ (t - a) =
      (1 / ((2 * t + 1 : ℕ) : ℝ)) * ((t.choose a : ℝ) * (r ^ 2) ^ a * (u 2 ^ 2) ^ (t - a)) := by
    intro a ha
    have hal : a ≤ t := by have := Finset.mem_range.mp ha; omega
    have hpull : (2 : ℝ)⁻¹ * ∫ z in (-1 : ℝ)..1,
        ((2 * t).choose (2 * a) : ℝ) * (((2 * a).choose a : ℝ) / (4 : ℝ) ^ a) *
        (1 - z ^ 2) ^ a * z ^ (2 * (t - a)) * (r ^ 2) ^ a * (u 2 ^ 2) ^ (t - a) =
        ((2 * t).choose (2 * a) : ℝ) * (((2 * a).choose a : ℝ) / (4 : ℝ) ^ a) *
        sphZInt a (t - a) * (r ^ 2) ^ a * (u 2 ^ 2) ^ (t - a) := by
      unfold sphZInt
      have hfn : (fun z : ℝ =>
          ((2 * t).choose (2 * a) : ℝ) * (((2 * a).choose a : ℝ) / (4 : ℝ) ^ a) *
          (1 - z ^ 2) ^ a * z ^ (2 * (t - a)) * (r ^ 2) ^ a * (u 2 ^ 2) ^ (t - a)) =
          fun z => (((2 * t).choose (2 * a) : ℝ) * (((2 * a).choose a : ℝ) / (4 : ℝ) ^ a) *
            (r ^ 2) ^ a * (u 2 ^ 2) ^ (t - a)) * ((1 - z ^ 2) ^ a * z ^ (2 * (t - a))) := by
        funext z; ring
      rw [hfn, intervalIntegral.integral_const_mul]; ring
    rw [hpull, hcoeff a hal]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    show ∑ i ∈ Finset.range (t + 1), (t.choose i : ℝ) * (r ^ 2) ^ i * (u 2 ^ 2) ^ (t - i) =
      ∑ i ∈ Finset.range (t + 1), (r ^ 2) ^ i * (u 2 ^ 2) ^ (t - i) * (t.choose i : ℝ) from
      Finset.sum_congr rfl fun i _ => by ring,
    ← add_pow, hr2]

end SphericalIntegrals

end FerroODCM
end
