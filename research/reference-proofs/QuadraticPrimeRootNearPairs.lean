import Mathlib

/-!
# Short separations among roots of r² = -1 modulo primes

For prime denominators in (P,2P], distinct normalized roots are separated by
at least 1/(2P) on the circle. This controls the absolute contribution of
[0,P^(-1/3)/log P] at the scale in the registered one-sided discrepancy bound.
The last theorem identifies the remaining signed integral with the literal
frozen proposition, up to the quantified absolute constant.
-/

section

namespace QuadraticPrimeRootSeparation

/-- Numerator after moving the second fraction by the integer shift. -/
def numerator (p q r s shift : ℤ) : ℤ :=
  r * q - s * p - shift * p * q

/-- The congruences at the two denominators combine by coprimality. -/
theorem conic_dvd {p q r s : ℤ} (hcop : IsCoprime p q)
    (hr : p ∣ r ^ 2 + 1) (hs : q ∣ s ^ 2 + 1) (shift : ℤ) :
    p * q ∣ (numerator p q r s shift) ^ 2 + (p - q) ^ 2 := by
  obtain ⟨a, ha⟩ := hr
  obtain ⟨b, hb⟩ := hs
  let u := -s - shift * q
  let v := r - shift * p
  have hpForm : numerator p q r s shift = r * q + p * u := by
    dsimp [numerator, u]
    ring
  have hqForm : numerator p q r s shift = -s * p + q * v := by
    dsimp [numerator, v]
    ring
  apply hcop.mul_dvd
  · refine ⟨a * q ^ 2 + 2 * r * q * u + p * u ^ 2 + p - 2 * q, ?_⟩
    rw [hpForm]
    linear_combination q ^ 2 * ha
  · refine ⟨b * p ^ 2 - 2 * s * p * v + q * v ^ 2 + q - 2 * p, ?_⟩
    rw [hqForm]
    linear_combination p ^ 2 * hb

/-- A difference between distinct-denominator roots supplies a positive integral conic level. -/
theorem positive_conic_level {p q D : ℤ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q)
    (hdiv : p * q ∣ D ^ 2 + (p - q) ^ 2) :
    ∃ m : ℤ, 1 ≤ m ∧ D ^ 2 + p ^ 2 + q ^ 2 = (m + 2) * p * q := by
  obtain ⟨m, hm⟩ := hdiv
  have hpos : 0 < D ^ 2 + (p - q) ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg D) (sq_pos_of_ne_zero (sub_ne_zero.mpr hpq))
  have hmpos : 0 < m := by
    by_contra! h
    have hn := mul_nonpos_of_nonneg_of_nonpos (mul_pos hp hq).le h
    omega
  refine ⟨m, by omega, ?_⟩
  linear_combination hm

/-- A conic level gives the original divisibility in the reverse direction. -/
theorem conic_dvd_of_level {p q D m : ℤ}
    (h : D ^ 2 + p ^ 2 + q ^ 2 = (m + 2) * p * q) :
    p * q ∣ D ^ 2 + (p - q) ^ 2 := by
  refine ⟨m, ?_⟩
  linear_combination h

/-- Bézout coefficients recover both roots from the integer numerator. -/
private theorem roots_of_dvd {p q D : ℤ} (hcop : IsCoprime p q)
    (hdiv : p * q ∣ D ^ 2 + (p - q) ^ 2) :
    ∃ r s : ℤ, p ∣ r ^ 2 + 1 ∧ q ∣ s ^ 2 + 1 ∧ D = r * q - s * p := by
  obtain ⟨a, b, hab⟩ := hcop
  obtain ⟨m, hm⟩ := hdiv
  refine ⟨b * D, -(a * D), ?_, ?_, ?_⟩
  · refine ⟨b ^ 2 * (q * m - p + 2 * q) + a * (1 + b * q), ?_⟩
    linear_combination b ^ 2 * hm - (1 + b * q) * hab
  · refine ⟨a ^ 2 * (p * m - q + 2 * p) + b * (1 + a * p), ?_⟩
    linear_combination a ^ 2 * hm - (1 + a * p) * hab
  · linear_combination -D * hab

private theorem root_emod {p r : ℤ} (h : p ∣ r ^ 2 + 1) : p ∣ (r % p) ^ 2 + 1 := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a - (r / p) * (r + r % p), ?_⟩
  linear_combination ha + (r + r % p) * Int.emod_add_ediv_mul r p

/-- Positive conic levels characterize numerators of lifts of canonical quadratic roots. -/
theorem normalized_roots_iff_conic {p q D : ℤ} (hp : 0 < p) (hq : 0 < q)
    (hne : p ≠ q) (hcop : IsCoprime p q) :
    (∃ r s k : ℤ, 0 ≤ r ∧ r < p ∧ 0 ≤ s ∧ s < q ∧ p ∣ r ^ 2 + 1 ∧
        q ∣ s ^ 2 + 1 ∧ D = numerator p q r s k) ↔
      ∃ m : ℤ, 1 ≤ m ∧ D ^ 2 + p ^ 2 + q ^ 2 = (m + 2) * p * q := by
  constructor
  · rintro ⟨r, s, k, _, _, _, _, hr, hs, rfl⟩
    exact positive_conic_level hp hq hne (conic_dvd hcop hr hs k)
  · rintro ⟨m, _, hm⟩
    obtain ⟨r, s, hr, hs, hD⟩ := roots_of_dvd hcop (conic_dvd_of_level hm)
    refine ⟨r % p, s % q, s / q - r / p,
      Int.emod_nonneg _ hp.ne', Int.emod_lt_of_pos _ hp,
      Int.emod_nonneg _ hq.ne', Int.emod_lt_of_pos _ hq,
      root_emod hr, root_emod hs, ?_⟩
    unfold numerator
    linear_combination hD - q * Int.emod_add_ediv_mul r p + p * Int.emod_add_ediv_mul s q

/-- The numerator of every integer lift is at least the smaller denominator in modulus. -/
theorem numerator_lower {p q D : ℤ} (hp : 0 < p) (hpq : p < q) (hq₂ : q ≤ 2 * p)
    (hdiv : p * q ∣ D ^ 2 + (p - q) ^ 2) : p ≤ |D| := by
  have hpos : 0 < D ^ 2 + (p - q) ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg D) (sq_pos_of_ne_zero (sub_ne_zero.mpr hpq.ne))
  have hlower := Int.le_of_dvd hpos hdiv
  have hgap := mul_nonneg (sub_nonneg.mpr hpq.le) (sub_nonneg.mpr hq₂)
  have hsquares : p ^ 2 ≤ |D| ^ 2 := by
    rw [sq_abs]
    nlinarith only [hlower, hgap]
  exact (sq_le_sq₀ hp.le (abs_nonneg D)).mp hsquares

theorem prime_pair_dvd {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (hr : p ∣ r ^ 2 + 1) (hs : q ∣ s ^ 2 + 1) (shift : ℤ) :
    (p : ℤ) * q ∣ (numerator p q r s shift) ^ 2 + ((p : ℤ) - q) ^ 2 := by
  apply conic_dvd ((Nat.coprime_primes hp hq).2 hne).isCoprime
  · exact_mod_cast hr
  · exact_mod_cast hs

/-- The lower bound holds for every integer lift, including both lifts across zero. -/
theorem prime_root_lift {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hq₂ : q ≤ 2 * p)
    (hr : p ∣ r ^ 2 + 1) (hs : q ∣ s ^ 2 + 1) (shift : ℤ) :
    (1 : ℝ) / q ≤ |(r : ℝ) / p - (s : ℝ) / q - (shift : ℝ)| := by
  let D : ℤ := numerator p q r s shift
  have hD : (p : ℤ) ≤ |D| :=
    numerator_lower (by exact_mod_cast hp.pos) (by exact_mod_cast hpq)
      (by exact_mod_cast hq₂) (prime_pair_dvd hp hq hpq.ne hr hs shift)
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hDR : (p : ℝ) ≤ |(D : ℝ)| := by exact_mod_cast hD
  have hlift : (r : ℝ) / p - (s : ℝ) / q - (shift : ℝ) =
      (D : ℝ) / ((p : ℝ) * q) := by
    dsimp [D, numerator]
    push_cast
    field_simp [hpR.ne', hqR.ne']
  rw [hlift, abs_div, abs_of_pos (mul_pos hpR hqR)]
  apply (le_div_iff₀ (mul_pos hpR hqR)).2
  calc
    (1 : ℝ) / q * ((p : ℝ) * q) = (p : ℝ) := by field_simp [hqR.ne']
    _ ≤ |(D : ℝ)| := hDR

/-- Distance used by the frozen statement on normalized fractions. -/
noncomputable def circleDist (x y : ℝ) : ℝ :=
  min |x - y| (1 - |x - y|)

theorem circleDist_sym (x y : ℝ) : circleDist x y = circleDist y x := by
  unfold circleDist
  rw [abs_sub_comm x y]

private theorem lower_circleDist {x y c : ℝ} (hxy : |x - y| ≤ 1)
    (h₀ : c ≤ |x - y|) (h₁ : c ≤ |x - y - 1|) (hn₁ : c ≤ |x - y + 1|) :
    c ≤ circleDist x y := by
  change c ≤ min |x - y| (1 - |x - y|)
  apply le_min h₀
  by_cases hsign : 0 ≤ x - y
  · rw [abs_of_nonneg hsign] at hxy ⊢
    rw [abs_of_nonpos (by linarith : x - y - 1 ≤ 0)] at h₁
    linarith
  · rw [abs_of_neg (lt_of_not_ge hsign)] at hxy ⊢
    rw [abs_of_nonneg (by linarith : 0 ≤ x - y + 1)] at hn₁
    linarith

theorem sorted_circle_separation {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hq₂ : q ≤ 2 * p) (hrp : r < p) (hsq : s < q)
    (hr : p ∣ r ^ 2 + 1) (hs : q ∣ s ^ 2 + 1) :
    (1 : ℝ) / q ≤ circleDist ((r : ℝ) / p) ((s : ℝ) / q) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hx₀ : (0 : ℝ) ≤ (r : ℝ) / p := by positivity
  have hy₀ : (0 : ℝ) ≤ (s : ℝ) / q := by positivity
  have hx₁ : (r : ℝ) / p ≤ 1 := (div_le_one hpR).2 (by exact_mod_cast hrp.le)
  have hy₁ : (s : ℝ) / q ≤ 1 := (div_le_one hqR).2 (by exact_mod_cast hsq.le)
  apply lower_circleDist
  · exact abs_le.mpr ⟨by linarith, by linarith⟩
  · simpa using prime_root_lift hp hq hpq hq₂ hr hs 0
  · simpa using prime_root_lift hp hq hpq hq₂ hr hs 1
  · simpa using prime_root_lift hp hq hpq hq₂ hr hs (-1)

/-- Distinct prime denominators in the dyadic block give the same circle separation. -/
theorem dyadic_circle_separation {P p q r s : ℕ}
    (hPp : P < p) (hpP : p ≤ 2 * P) (hPq : P < q) (hqP : q ≤ 2 * P)
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (hrp : r < p) (hsq : s < q)
    (hr : p ∣ r ^ 2 + 1) (hs : q ∣ s ^ 2 + 1) :
    (1 : ℝ) / (2 * (P : ℝ)) ≤ circleDist ((r : ℝ) / p) ((s : ℝ) / q) := by
  have hP : 0 < P := by omega
  have hPR : (0 : ℝ) < P := by exact_mod_cast hP
  have hscale {a : ℕ} (ha : 0 < a) (haP : a ≤ 2 * P) :
      (1 : ℝ) / (2 * (P : ℝ)) ≤ 1 / (a : ℝ) := by
    have haR : (0 : ℝ) < a := by exact_mod_cast ha
    apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * P) haR).2
    simpa using (show (a : ℝ) ≤ 2 * (P : ℝ) by exact_mod_cast haP)
  rcases lt_or_gt_of_ne hne with hpq | hqp
  · exact (hscale hq.pos hqP).trans
      (sorted_circle_separation hp hq hpq (by omega) hrp hsq hr hs)
  · rw [circleDist_sym]
    exact (hscale hp.pos hpP).trans
      (sorted_circle_separation hq hp hqp (by omega) hsq hrp hs hr)

/-- Two different canonical residues with a common denominator have the usual grid spacing. -/
theorem same_denominator_separation {p r s : ℕ} (hp : 0 < p)
    (hrp : r < p) (hsp : s < p) (hne : r ≠ s) :
    (1 : ℝ) / p ≤ circleDist ((r : ℝ) / p) ((s : ℝ) / p) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hsorted {a b : ℕ} (hab : a < b) (hbp : b < p) :
      (1 : ℝ) / p ≤ circleDist ((a : ℝ) / p) ((b : ℝ) / p) := by
    have habR : (a : ℝ) + 1 ≤ b := by exact_mod_cast (show a + 1 ≤ b by omega)
    have hbpR : (b : ℝ) + 1 ≤ p := by exact_mod_cast (show b + 1 ≤ p by omega)
    have haR : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    have horder : (a : ℝ) / p ≤ (b : ℝ) / p :=
      div_le_div_of_nonneg_right (by linarith) hpR.le
    have habs : |(a : ℝ) / p - (b : ℝ) / p| = ((b : ℝ) - a) / p := by
      rw [abs_of_nonpos (sub_nonpos.mpr horder), neg_sub, sub_div]
    unfold circleDist
    rw [habs]
    apply le_min
    · exact div_le_div_of_nonneg_right (by linarith) hpR.le
    · have hsum : (1 : ℝ) / p + ((b : ℝ) - a) / p ≤ 1 := by
        rw [← add_div]
        exact (div_le_one hpR).2 (by linarith)
      linarith
  rcases lt_or_gt_of_ne hne with hrs | hsr
  · exact hsorted hrs hsp
  · rw [circleDist_sym]
    exact hsorted hsr hrp

/-- A syntax-level check for the centering in the frozen double root sum. -/
example (s t : Finset ℕ) (f : ℕ → ℕ → ℝ) (c : ℝ) :
    (∑ r ∈ s, ∑ z ∈ t, f r z - c) = (∑ r ∈ s, ∑ z ∈ t, f r z) - c := rfl

end QuadraticPrimeRootSeparation

end

section

namespace QuadraticPrimeRootWeights

open Finset

/-- Every prime in the dyadic block divides the central binomial coefficient. -/
theorem prime_log_sum (P : ℕ) :
    (∑ p ∈ (Ioc P (2 * P)).filter Nat.Prime, Real.log (p : ℝ)) ≤
      2 * (P : ℝ) * Real.log 2 := by
  classical
  let ps := (Ioc P (2 * P)).filter Nat.Prime
  have hsub : ps ⊆ P.centralBinom.primeFactors := by
    intro p hp
    obtain ⟨hI, hprime⟩ := mem_filter.mp hp
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hI
    refine Nat.mem_primeFactors.mpr ⟨hprime, ?_, (Nat.centralBinom_pos P).ne'⟩
    rw [Nat.centralBinom_eq_two_mul_choose]
    exact hprime.dvd_choose hlo (by omega) hhi
  have hd : (∏ p ∈ ps, p) ∣ P.centralBinom :=
    (prod_dvd_prod_of_subset ps P.centralBinom.primeFactors id hsub).trans
      (Nat.prod_primeFactors_dvd P.centralBinom)
  have hle := (Nat.le_of_dvd (Nat.centralBinom_pos P) hd).trans (Nat.centralBinom_le_four_pow P)
  have hpos (p : ℕ) (hp : p ∈ ps) : 0 < (p : ℝ) := by
    exact_mod_cast (mem_filter.mp hp).2.pos
  change (∑ p ∈ ps, Real.log (p : ℝ)) ≤ _
  rw [← Real.log_prod (fun p hp => (hpos p hp).ne')]
  calc
    Real.log (∏ p ∈ ps, (p : ℝ)) ≤ Real.log ((4 : ℝ) ^ P) := by
      apply Real.log_le_log (prod_pos hpos)
      have hcast : ((∏ p ∈ ps, p : ℕ) : ℝ) ≤ ((4 ^ P : ℕ) : ℝ) :=
        Nat.cast_le.mpr hle
      simpa only [Nat.cast_prod, Nat.cast_pow, Nat.cast_ofNat] using hcast
    _ = 2 * (P : ℝ) * Real.log 2 := by
      rw [Real.log_pow, show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
      ring

/-- Once one square root of -1 is known in the field, every other root is its
    positive or negative residue. Representatives in the range are unique. -/
theorem root_card {p : ℕ} (hp : p.Prime) :
    ((range p).filter (fun r => p ∣ r ^ 2 + 1)).card ≤ 2 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let R := (range p).filter (fun r => p ∣ r ^ 2 + 1)
  change R.card ≤ 2
  by_cases hn : R.Nonempty
  · obtain ⟨a, ha⟩ := hn
    let A : ZMod p := a
    have square (r : ℕ) (hr : r ∈ R) : (r : ZMod p) ^ 2 = -1 := by
      apply eq_neg_of_add_eq_zero_left
      have h := (ZMod.natCast_eq_zero_iff (r^2 + 1) p).mpr (mem_filter.mp hr).2
      simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] using h
    have hinj : Set.InjOn (fun r : ℕ => (r : ZMod p)) (R : Set ℕ) := by
      intro x hx y hy hxy
      have hx' := mem_range.mp (mem_filter.mp hx).1
      have hy' := mem_range.mp (mem_filter.mp hy).1
      simpa only [ZMod.val_natCast_of_lt hx', ZMod.val_natCast_of_lt hy'] using
        congrArg ZMod.val hxy
    have hmap : Set.MapsTo (fun r : ℕ => (r : ZMod p)) (R : Set ℕ)
        (({A, -A} : Finset (ZMod p)) : Set (ZMod p)) := by
      intro r hr
      have h : (r : ZMod p)^2 = A^2 := (square r hr).trans (square a ha).symm
      simpa only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] using
        (sq_eq_sq_iff_eq_or_eq_neg.mp h)
    exact (card_le_card_of_injOn _ hmap hinj).trans (card_le_two ..)
  · rw [not_nonempty_iff_eq_empty.mp hn]
    simp

end QuadraticPrimeRootWeights

end

section

open Finset MeasureTheory Set

namespace QuadraticPrimeRootShortIntegral

noncomputable def octaveKernel (H : ℕ) (t : ℝ) : ℝ :=
  ∑ h ∈ Finset.Ioc (H / 2) H, Real.cos (2 * Real.pi * (h : ℝ) * t)

noncomputable def octaveKernelPrime (H : ℕ) (t : ℝ) : ℝ :=
  ∑ h ∈ Finset.Ioc (H / 2) H, -(2 * Real.pi * (h : ℝ)) *
    Real.sin (2 * Real.pi * (h : ℝ) * t)

theorem octaveKernel_hasDerivAt (H : ℕ) (t : ℝ) :
    HasDerivAt (octaveKernel H) (octaveKernelPrime H t) t := by
  unfold octaveKernel octaveKernelPrime
  apply HasDerivAt.fun_sum
  intro h _
  let a : ℝ := 2 * Real.pi * (h : ℝ)
  have ha : HasDerivAt (fun y : ℝ => a * y) a t := hasDerivAt_const_mul a
  simpa only [neg_mul, mul_comm (Real.sin (a * t)) a] using ha.cos

/-- The derivative grows at most linearly away from any common zero of the octave sines. -/
theorem octaveKernelPrime_abs_at (H : ℕ) (b : ℝ)
    (hb : ∀ h ∈ Finset.Ioc (H / 2) H, Real.sin (2 * Real.pi * (h : ℝ) * b) = 0)
    (t : ℝ) :
    |octaveKernelPrime H t| ≤ 4 * Real.pi ^ 2 * (H : ℝ) ^ 3 * |t-b| := by
  let S := Finset.Ioc (H / 2) H
  let B : ℝ := 2 * Real.pi * H
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hcard : (S.card : ℝ) ≤ H := by
    exact_mod_cast (show S.card ≤ H by simp [S])
  have hterm (h : ℕ) (hh : h ∈ S) :
      |-(2 * Real.pi * (h : ℝ)) * Real.sin (2 * Real.pi * (h : ℝ) * t)| ≤
        B * (B * |t-b|) := by
    let a : ℝ := 2 * Real.pi * h
    have ha : 0 ≤ a := by dsimp [a]; positivity
    have hhR : (h : ℝ) ≤ H := by exact_mod_cast (Finset.mem_Ioc.mp hh).2
    have haB : a ≤ B :=
      mul_le_mul_of_nonneg_left hhR (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    have hsin := Real.abs_sin_sub_sin_le (a*t) (a*b)
    rw [show Real.sin (a*b) = 0 from hb h hh, sub_zero, ← mul_sub, abs_mul, abs_of_nonneg ha] at hsin
    change |(-a) * Real.sin (a * t)| ≤ _
    rw [abs_mul, abs_neg, abs_of_nonneg ha]
    calc
      a * |Real.sin (a * t)| ≤ a * (a * |t-b|) := mul_le_mul_of_nonneg_left hsin ha
      _ ≤ B * (B * |t-b|) :=
        mul_le_mul haB (mul_le_mul_of_nonneg_right haB (abs_nonneg _)) (mul_nonneg ha (abs_nonneg _)) hB
  calc
    |octaveKernelPrime H t| ≤ ∑ h ∈ S,
        |-(2 * Real.pi * (h : ℝ)) * Real.sin (2 * Real.pi * (h : ℝ) * t)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _h ∈ S, B * (B * |t-b|) := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * (B * (B * |t-b|)) := by simp
    _ ≤ (H : ℝ) * (B * (B * |t-b|)) :=
      mul_le_mul_of_nonneg_right hcard (mul_nonneg hB (mul_nonneg hB (abs_nonneg _)))
    _ = 4 * Real.pi ^ 2 * (H : ℝ) ^ 3 * |t-b| := by dsimp [B]; ring

theorem octaveKernelPrime_abs (H : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    |octaveKernelPrime H t| ≤ 4 * Real.pi ^ 2 * (H : ℝ) ^ 3 * t := by
  simpa only [sub_zero, abs_of_nonneg ht] using
    octaveKernelPrime_abs_at H 0 (by intro h _; simp) t

/-- One-sided arc packing, with the basepoint at zero and omitted from the count. -/
theorem one_sided_packing (S : Finset ℝ) (δ : ℝ) :
    ∀ t : ℝ, 0 ≤ t → (∀ x ∈ S, δ ≤ x ∧ x ≤ t) →
      (∀ x ∈ S, ∀ y ∈ S, x < y → δ ≤ y - x) → (S.card : ℝ) * δ ≤ t := by
  classical
  induction S using Finset.induction_on_max with
  | empty => intros t ht _ _; simpa using ht
  | insert a S hmax ih =>
    intro t _ hb hs
    have ha : a ∈ insert a S := Finset.mem_insert_self _ _
    have haδ := (hb a ha).1
    have hat := (hb a ha).2
    have hnot : a ∉ S := fun h => (lt_irrefl a) (hmax a h)
    have hrest := ih (a - δ) (sub_nonneg.mpr haδ)
      (fun x hx => ⟨(hb x (Finset.mem_insert_of_mem hx)).1,
        by linarith [hs x (Finset.mem_insert_of_mem hx) a ha (hmax x hx)]⟩)
      (fun x hx y hy => hs x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy))
    rw [Finset.card_insert_of_notMem hnot, Nat.cast_add, Nat.cast_one]
    linarith [show ((S.card : ℝ) + 1) * δ = (S.card : ℝ) * δ + δ by ring]

private theorem image_packing {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) (hb : ∀ a ∈ S, δ ≤ f a ∧ f a ≤ t)
    (hs : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → δ ≤ |f a - f b|) :
    (S.card : ℝ) * δ ≤ t := by
  classical
  have hinj : Set.InjOn f S := by
    intro a ha b hb' he
    by_contra hne
    have bad := hs a ha b hb' hne
    rw [he, sub_self, abs_zero] at bad
    linarith
  rw [← Finset.card_image_of_injOn hinj]
  apply one_sided_packing _ _ _ ht
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact hb a ha
  · intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb', rfl⟩ := Finset.mem_image.mp hy
    have hne : a ≠ b := fun h => hxy.ne (congrArg f h)
    have h := hs a ha b hb' hne
    rwa [abs_of_nonpos (sub_nonpos.mpr hxy.le), neg_sub] at h

noncomputable def circleDistance (x y : ℝ) : ℝ := min |x-y| (1-|x-y|)

private noncomputable def forward (x y : ℝ) : ℝ := if x ≤ y then y-x else 1+y-x

private theorem circleDistance_forward (x y : ℝ) :
    circleDistance x y = min (forward x y) (1 - forward x y) := by
  unfold circleDistance forward
  by_cases h : x ≤ y
  · rw [ite_eq_left h, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
  · rw [ite_eq_right h, abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]
    rw [show 1 + y - x = 1 - (x - y) by ring, sub_sub_cancel, min_comm]

private theorem forward_separates (x y z δ : ℝ) (h : δ ≤ circleDistance y z) :
    δ ≤ |forward x y - forward x z| := by
  have hd := h.trans (min_le_left |y-z| (1-|y-z|))
  have hw := h.trans (min_le_right |y-z| (1-|y-z|))
  unfold forward
  split_ifs with hxy hxz hxz
  · rwa [show y - x - (z - x) = y-z by ring]
  · rw [abs_of_nonneg (by linarith : 0 ≤ y-z)] at hw
    linarith [neg_le_abs (y-x-(1+z-x))]
  · rw [abs_of_nonpos (by linarith : y-z ≤ 0)] at hw
    linarith [le_abs_self (1+y-x-(z-x))]
  · rwa [show 1 + y - x - (1 + z - x) = y-z by ring]

/-- In a separated circle set, the two arcs of radius $t$ around a member contain at
most $2t/\delta$ other points. Both orientations and the wrap at zero are included. -/
theorem circle_packing (S : Finset ℝ) {x δ t : ℝ} (hx : x ∈ S)
    (hδ : 0 < δ) (ht : 0 ≤ t)
    (hs : ∀ y ∈ S, ∀ z ∈ S, y ≠ z → δ ≤ circleDistance y z) :
    (((S.erase x).filter fun y => circleDistance x y ≤ t).card : ℝ) * δ ≤ 2*t := by
  classical
  let N := (S.erase x).filter fun y => circleDistance x y ≤ t
  let U := (S.erase x).filter fun y => forward x y ≤ t
  let V := (S.erase x).filter fun y => 1-forward x y ≤ t
  have hpoint (y : ℝ) (hy : y ∈ S.erase x) :
      δ ≤ forward x y ∧ δ ≤ 1-forward x y := by
    obtain ⟨hne, hyS⟩ := Finset.mem_erase.mp hy
    have h := hs x hx y hyS hne.symm
    rw [circleDistance_forward] at h
    exact le_min_iff.mp h
  have hdist (y : ℝ) (hy : y ∈ S.erase x) (z : ℝ) (hz : z ∈ S.erase x) (hne : y ≠ z) :
      δ ≤ |forward x y - forward x z| :=
    forward_separates x y z δ (hs y (Finset.mem_of_mem_erase hy) z (Finset.mem_of_mem_erase hz) hne)
  have hU : (U.card : ℝ) * δ ≤ t := by
    apply image_packing U (forward x) hδ ht
    · intro a ha
      obtain ⟨haS, hat⟩ := Finset.mem_filter.mp ha
      exact ⟨(hpoint a haS).1, hat⟩
    · intro a ha b hb hne
      exact hdist a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hne
  have hV : (V.card : ℝ) * δ ≤ t := by
    apply image_packing V (fun y => 1-forward x y) hδ ht
    · intro a ha
      obtain ⟨haS, hat⟩ := Finset.mem_filter.mp ha
      exact ⟨(hpoint a haS).2, hat⟩
    · intro a ha b hb hne
      rw [show 1 - forward x a - (1 - forward x b) = forward x b - forward x a by ring]
      exact hdist b (Finset.mem_filter.mp hb).1 a (Finset.mem_filter.mp ha).1 hne.symm
  have hsub : N ⊆ U ∪ V := by
    intro y hy
    obtain ⟨her, hg⟩ := Finset.mem_filter.mp hy
    rw [circleDistance_forward] at hg
    rcases min_le_iff.mp hg with h | h
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨her,h⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨her,h⟩))
  have counts : (N.card : ℝ) ≤ (U.card : ℝ) + V.card := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le U V)
  change (N.card : ℝ) * δ ≤ 2*t
  calc
    _ ≤ ((U.card : ℝ) + V.card) * δ := mul_le_mul_of_nonneg_right counts hδ.le
    _ ≤ _ := by linarith [add_mul (U.card : ℝ) (V.card : ℝ) δ]

noncomputable def shortBudget (H : ℕ) (A T : ℝ) : ℝ :=
  (A * (4 * Real.pi ^ 2 * (H : ℝ) ^ 3)) * T ^ 3 / 3

/-- Integrating the linear discrepancy envelope and the exact octave derivative costs $T^3$. -/
theorem short_integral_abs (F : ℝ → ℝ) (H : ℕ) {A T : ℝ} (hA : 0 ≤ A) (hT : 0 ≤ T)
    (hF : ∀ t ∈ Set.Icc (0 : ℝ) T, |F t| ≤ A * t) :
    (∫ t in (0 : ℝ)..T, |F t * octaveKernelPrime H t|) ≤ shortBudget H A T := by
  let B := A * (4 * Real.pi ^ 2 * (H : ℝ) ^ 3)
  have hdom (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
      |F t * octaveKernelPrime H t| ≤ B * t ^ 2 := by
    rw [abs_mul]
    calc
      |F t| * |octaveKernelPrime H t| ≤
          (A * t) * (4 * Real.pi ^ 2 * (H : ℝ) ^ 3 * t) :=
        mul_le_mul (hF t ht) (octaveKernelPrime_abs H ht.1) (abs_nonneg _) (mul_nonneg hA ht.1)
      _ = B * t ^ 2 := by dsimp [B]; ring
  have hpoly : IntervalIntegrable (fun t : ℝ => B * t ^ 2) volume 0 T :=
    (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable 0 T
  have hint : ‖∫ t in (0 : ℝ)..T, |F t * octaveKernelPrime H t|‖ ≤
      ∫ t in (0 : ℝ)..T, B * t ^ 2 := by
    apply intervalIntegral.norm_integral_le_of_norm_le hT _ hpoly
    exact Filter.Eventually.of_forall fun t ht => by
      rw [Real.norm_eq_abs, abs_abs]
      exact hdom t ⟨ht.1.le, ht.2⟩
  have heval : (∫ t in (0 : ℝ)..T, B * t ^ 2) = shortBudget H A T := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num [shortBudget, B]
    ring
  rw [Real.norm_eq_abs, heval] at hint
  exact (le_abs_self _).trans hint

/-- The two directions compare the signed frozen integral and the signed retained interval. -/
theorem trim_signed_kernel (F : ℝ → ℝ) (H : ℕ) {A T b : ℝ} (hA : 0 ≤ A) (hT : 0 ≤ T)
    (hF : ∀ t ∈ Set.Icc (0 : ℝ) T, |F t| ≤ A * t)
    (hleft : IntervalIntegrable (fun t => F t * octaveKernelPrime H t) volume 0 T)
    (hright : IntervalIntegrable (fun t => F t * octaveKernelPrime H t) volume T b) :
    ∀ C : ℝ,
      ((-(∫ t in T..b, F t * octaveKernelPrime H t) ≤ C) →
        -(∫ t in (0 : ℝ)..b, F t * octaveKernelPrime H t) ≤ C + shortBudget H A T) ∧
      ((-(∫ t in (0 : ℝ)..b, F t * octaveKernelPrime H t) ≤ C) →
        -(∫ t in T..b, F t * octaveKernelPrime H t) ≤ C + shortBudget H A T) := by
  intro C
  have habs : |∫ t in (0 : ℝ)..T, F t * octaveKernelPrime H t| ≤ shortBudget H A T :=
    (intervalIntegral.abs_integral_le_integral_abs hT).trans (short_integral_abs F H hA hT hF)
  have hadd := intervalIntegral.integral_add_adjacent_intervals hleft hright
  obtain ⟨hlo, hhi⟩ := abs_le.mp habs
  constructor <;> intro h <;> linarith

def frequencyCutoff (P : ℕ) : ℕ := Nat.sqrt (Nat.sqrt (2 * P))

noncomputable def shortRadius (x : ℝ) : ℝ := x ^ (-(1 : ℝ) / 3) / Real.log x

theorem frequencyCutoff_fourth (P : ℕ) :
    (frequencyCutoff P : ℝ)^4 ≤ 2*(P : ℝ) := by
  have hnat : (frequencyCutoff P) ^ 4 ≤ 2 * P := by
    calc
      (frequencyCutoff P) ^ 4 = ((frequencyCutoff P) ^ 2) ^ 2 := by ring
      _ ≤ (Nat.sqrt (2 * P)) ^ 2 := Nat.pow_le_pow_left (Nat.sqrt_le' _) 2
      _ ≤ 2 * P := Nat.sqrt_le' _
  exact_mod_cast hnat

theorem frequencyCutoff_cube (P : ℕ) :
    (frequencyCutoff P : ℝ) ^ 3 ≤ 2 * (P : ℝ) ^ (3/4 : ℝ) := by
  have hreal := frequencyCutoff_fourth P
  have htwo : (2 : ℝ) ^ (3/4 : ℝ) ≤ 2 := by
    calc
      _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  calc
    (frequencyCutoff P : ℝ) ^ 3 = ((frequencyCutoff P : ℝ) ^ 4) ^ (3/4 : ℝ) := by
      rw [← Real.rpow_natCast (frequencyCutoff P : ℝ) 4, ← Real.rpow_mul (by positivity)]
      norm_num
    _ ≤ (2 * (P : ℝ)) ^ (3/4 : ℝ) := Real.rpow_le_rpow (by positivity) hreal (by norm_num)
    _ = (2 : ℝ) ^ (3/4 : ℝ) * (P : ℝ) ^ (3/4 : ℝ) :=
      Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg (Nat.cast_nonneg P) _)

theorem shortRadius_cube {x : ℝ} (hx : 0 < x) :
    (shortRadius x) ^ 3 = x⁻¹ / (Real.log x) ^ 3 := by
  unfold shortRadius
  rw [div_pow, ← Real.rpow_natCast (x ^ (-(1 : ℝ) / 3)) 3, ← Real.rpow_mul hx.le]
  norm_num
  rw [Real.rpow_neg_one]

theorem shortBudget_scaled {P : ℕ} (hP : 2 ≤ P) :
    shortBudget (frequencyCutoff P) (32 * (P : ℝ) ^ 2 * Real.log P) (shortRadius P) ≤
      1024 * (P : ℝ) ^ (7/4 : ℝ) / (Real.log P) ^ 2 := by
  let x : ℝ := P
  have htwo : 2 ≤ x := by
    dsimp [x]
    exact_mod_cast hP
  have hx : 0 < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  have hA : 0 ≤ 32 * x ^ 2 * Real.log x := by positivity
  have hH : (frequencyCutoff P : ℝ) ^ 3 ≤ 2 * x ^ (3/4 : ℝ) := frequencyCutoff_cube P
  have hprod : x * x ^ (3/4 : ℝ) = x ^ (7/4 : ℝ) := by
    calc
      _ = x ^ (1 : ℝ) * x ^ (3/4 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hx]; norm_num
  have hπ : Real.pi ≤ (3.2 : ℝ) := by linarith [Real.pi_lt_d2]
  have hcoeff : (256/3 : ℝ) * Real.pi ^ 2 ≤ 1024 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hπ) (add_nonneg Real.pi_pos.le (by norm_num : (0:ℝ) ≤ 3.2))]
  change (32 * x ^ 2 * Real.log x * (4 * Real.pi ^ 2 * (frequencyCutoff P : ℝ) ^ 3)) *
    shortRadius x ^ 3 / 3 ≤ 1024 * x ^ (7/4 : ℝ) / (Real.log x) ^ 2
  rw [shortRadius_cube hx]
  calc
    _ ≤ (32 * x ^ 2 * Real.log x * (4 * Real.pi ^ 2 * (2 * x ^ (3/4 : ℝ)))) *
          (x⁻¹ / (Real.log x) ^ 3) / 3 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hH (by positivity)) hA
    _ = ((256/3 : ℝ) * Real.pi ^ 2) * (x * x ^ (3/4 : ℝ)) / (Real.log x) ^ 2 := by
      field_simp [hx.ne', hl.ne']
      ring
    _ ≤ _ := by
      rw [hprod]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hx.le _)) (sq_nonneg _)

/-- Numerical form at the original frequency cutoff. The sole arithmetic input is the
pointwise short-range packing bound for the discrepancy supplied to the theorem. -/
theorem frozen_short_integral {P : ℕ} (hP : 2 ≤ P) (F : ℝ → ℝ)
    (hF : ∀ t ∈ Set.Icc (0 : ℝ) (shortRadius P),
      |F t| ≤ (16 * Real.log 2 * (P : ℝ) ^ 2 * Real.log (2 * (P : ℝ))) * t) :
    (∫ t in (0 : ℝ)..shortRadius P, |F t * octaveKernelPrime (frequencyCutoff P) t|) ≤
      1024 * (P : ℝ) ^ (7/4 : ℝ) / (Real.log P) ^ 2 := by
  have htwo : (2 : ℝ) ≤ P := by exact_mod_cast hP
  have hx : (0 : ℝ) < P := by linarith
  have hl : 0 < Real.log (P : ℝ) := Real.log_pos (by linarith)
  have hl2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hl2x : Real.log (2 * (P : ℝ)) ≤ 2 * Real.log (P : ℝ) := by
    rw [Real.log_mul (by norm_num) hx.ne']
    linarith [Real.log_le_log (by norm_num : (0:ℝ) < 2) htwo]
  have hslope : 16 * Real.log 2 * (P : ℝ) ^ 2 * Real.log (2 * (P : ℝ)) ≤
      32 * (P : ℝ) ^ 2 * Real.log P := by
    have hmul := mul_le_mul hl2 hl2x (Real.log_nonneg (by linarith : (1:ℝ) ≤ 2 * P))
      (by norm_num : (0:ℝ) ≤ 1)
    nlinarith only [mul_le_mul_of_nonneg_left hmul
      (by positivity : (0:ℝ) ≤ 16 * (P : ℝ) ^ 2)]
  have hT : 0 ≤ shortRadius P := div_nonneg (Real.rpow_nonneg hx.le _) hl.le
  exact (short_integral_abs F (frequencyCutoff P) (by positivity) hT
    fun t ht => (hF t ht).trans (mul_le_mul_of_nonneg_right hslope ht.1)).trans
      (shortBudget_scaled hP)

end QuadraticPrimeRootShortIntegral

end

section

open Finset MeasureTheory
open QuadraticPrimeRootShortIntegral

namespace QuadraticPrimeRootFrozen

def primes (P : ℕ) := (Finset.Ioc P (2*P)).filter Nat.Prime
def roots (p : ℕ) := (Finset.range p).filter (fun r => p ∣ r^2+1)
def nodes (P : ℕ) :=
  ((primes P).product (Finset.range (2*P))).filter (fun a => a.2 ∈ roots a.1)

noncomputable def phase (a : ℕ × ℕ) : ℝ := (a.2 : ℝ) / a.1
noncomputable def weight (p : ℕ) : ℝ := Real.log p
noncomputable def flag (p q r s : ℕ) (t : ℝ) : ℝ :=
  if circleDistance (phase (p,r)) (phase (q,s)) ≤ t then 1 else 0

noncomputable def actualMass (P : ℕ) (t : ℝ) : ℝ :=
  ∑ p ∈ primes P, ∑ q ∈ (primes P).erase p, weight p * weight q *
    (∑ r ∈ roots p, ∑ s ∈ roots q, flag p q r s t)

noncomputable def background (P : ℕ) : ℝ :=
  ∑ p ∈ primes P, ∑ q ∈ (primes P).erase p, weight p * weight q

/-- The subtraction has the same scope as in the frozen target. -/
noncomputable def discrepancy (P : ℕ) (t : ℝ) : ℝ :=
  ∑ p ∈ primes P, ∑ q ∈ (primes P).erase p, weight p * weight q *
    (∑ r ∈ roots p, ∑ s ∈ roots q, flag p q r s t - 2*t)

theorem discrepancy_eq (P : ℕ) (t : ℝ) :
    discrepancy P t = actualMass P t - 2*t*background P := by
  unfold discrepancy actualMass background
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  congr 1
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  ring

theorem mem_node {P : ℕ} {a : ℕ × ℕ} :
    a ∈ nodes P ↔ a.1 ∈ primes P ∧ a.2 ∈ roots a.1 := by
  simp only [nodes, Finset.mem_filter]
  constructor
  · rintro ⟨h,hr⟩
    exact ⟨(Finset.mem_product.mp h).1,hr⟩
  · rintro ⟨hp,hr⟩
    have hprimeBound := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
    have hrootBound := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    exact ⟨Finset.mem_product.mpr ⟨hp, Finset.mem_range.mpr (lt_of_lt_of_le hrootBound hprimeBound)⟩,hr⟩

theorem sum_nodes (P : ℕ) (f : ℕ × ℕ → ℝ) :
    ∑ a ∈ nodes P, f a = ∑ p ∈ primes P, ∑ r ∈ roots p, f (p,r) :=
  Finset.sum_finset_product (nodes P) (primes P) roots (fun _ => mem_node)

theorem wt_nonneg {P p : ℕ} (hp : p ∈ primes P) : 0 ≤ weight p :=
  Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)

theorem wt_upper {P p : ℕ} (hp : p ∈ primes P) :
    weight p ≤ Real.log (2*(P : ℝ)) := by
  have pp := (Finset.mem_filter.mp hp).2
  exact Real.log_le_log (by exact_mod_cast pp.pos)
    (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2)

theorem node_separation {P : ℕ} {a b : ℕ × ℕ} (ha : a ∈ nodes P)
    (hb : b ∈ nodes P) (hne : a ≠ b) :
    (1 : ℝ) / (2*(P : ℝ)) ≤ circleDistance (phase a) (phase b) := by
  rcases a with ⟨p,r⟩
  rcases b with ⟨q,s⟩
  obtain ⟨hp,hr⟩ := mem_node.mp ha
  obtain ⟨hq,hs⟩ := mem_node.mp hb
  obtain ⟨hpI,hpP⟩ := Finset.mem_filter.mp hp
  obtain ⟨hqI,hqP⟩ := Finset.mem_filter.mp hq
  obtain ⟨hrI,hrP⟩ := Finset.mem_filter.mp hr
  obtain ⟨hsI,hsP⟩ := Finset.mem_filter.mp hs
  obtain ⟨hpL,hpU⟩ := Finset.mem_Ioc.mp hpI
  obtain ⟨hqL,hqU⟩ := Finset.mem_Ioc.mp hqI
  have hrlt := Finset.mem_range.mp hrI
  have hslt := Finset.mem_range.mp hsI
  by_cases h : p = q
  · subst q
    have hrs : r ≠ s := fun he => hne (by cases he; rfl)
    have hPR : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
    have hpR : (0 : ℝ) < p := by exact_mod_cast hpP.pos
    have hscale : (1 : ℝ) / (2*(P : ℝ)) ≤ 1 / (p : ℝ) := by
      apply (div_le_div_iff₀ (by positivity : (0:ℝ) < 2*P) hpR).2
      simpa using (show (p : ℝ) ≤ 2*(P : ℝ) by exact_mod_cast hpU)
    exact hscale.trans (QuadraticPrimeRootSeparation.same_denominator_separation hpP.pos hrlt hslt hrs)
  · exact QuadraticPrimeRootSeparation.dyadic_circle_separation hpL hpU hqL hqU hpP hqP h hrlt hslt hrP hsP

private noncomputable def neighbours (P : ℕ) (a : ℕ × ℕ) (t : ℝ) :=
  (nodes P).filter fun b => b.1 ≠ a.1 ∧ circleDistance (phase a) (phase b) ≤ t

private theorem neighbour_count {P : ℕ} (hP : 2 ≤ P) {a : ℕ × ℕ} (ha : a ∈ nodes P)
    {t : ℝ} (ht : 0 ≤ t) : ((neighbours P a t).card : ℝ) ≤ 4*(P : ℝ)*t := by
  classical
  let S := (nodes P).image phase
  let δ : ℝ := 1/(2*(P : ℝ))
  have hPR : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hinj : Set.InjOn phase (nodes P) := by
    intro u hu v hv he
    by_contra hne
    have bad := node_separation hu hv hne
    rw [he] at bad
    have hz : circleDistance (phase v) (phase v) = 0 := by simp [circleDistance]
    rw [hz] at bad
    exact (not_le_of_gt hδ) bad
  have hx : phase a ∈ S := Finset.mem_image.mpr ⟨a,ha,rfl⟩
  have hsep (x : ℝ) (hx' : x ∈ S) (y : ℝ) (hy' : y ∈ S) (hxy : x ≠ y) :
      δ ≤ circleDistance x y := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx'
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy'
    exact node_separation hu hv (fun e => hxy (congrArg phase e))
  have hsub : ((neighbours P a t).image phase) ⊆
      (S.erase (phase a)).filter (fun x => circleDistance (phase a) x ≤ t) := by
    intro x hx'
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx'
    obtain ⟨hvS,hne,hnear⟩ := Finset.mem_filter.mp hv
    have hneq : v ≠ a := fun he => hne (congrArg Prod.fst he)
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
      ⟨fun he => hneq (hinj hvS ha he), Finset.mem_image.mpr ⟨v,hvS,rfl⟩⟩,hnear⟩
  have heq : ((neighbours P a t).image phase).card = (neighbours P a t).card := by
    apply Finset.card_image_of_injOn
    exact hinj.mono (by intro x hx'; exact (Finset.mem_filter.mp hx').1)
  have hcard := Finset.card_le_card hsub
  rw [heq] at hcard
  have hcardR : ((neighbours P a t).card : ℝ) ≤
      (((S.erase (phase a)).filter (fun x => circleDistance (phase a) x ≤ t)).card : ℝ) := by
    exact_mod_cast hcard
  have hpack := (mul_le_mul_of_nonneg_right hcardR hδ.le).trans
    (circle_packing S hx hδ ht hsep)
  calc
    ((neighbours P a t).card : ℝ) =
        (((neighbours P a t).card : ℝ) * δ) * (2*(P:ℝ)) := by dsimp [δ]; field_simp
    _ ≤ (2*t) * (2*(P:ℝ)) := mul_le_mul_of_nonneg_right hpack (by positivity)
    _ = _ := by ring

private theorem mass_reindex (P : ℕ) (t : ℝ) :
    actualMass P t = ∑ a ∈ nodes P, weight a.1 *
      (∑ b ∈ neighbours P a t, weight b.1) := by
  classical
  unfold actualMass neighbours
  simp_rw [Finset.sum_filter, sum_nodes]
  apply Finset.sum_congr rfl
  intro p _
  have he : (primes P).erase p = (primes P).filter (fun q => q ≠ p) := by
    ext q
    simp [and_comm]
  calc
    _ = ∑ q ∈ (primes P).erase p, ∑ r ∈ roots p, ∑ s ∈ roots q,
        weight p * (if circleDistance (phase (p,r)) (phase (q,s)) ≤ t then weight q else 0) := by
      apply Finset.sum_congr rfl
      intro q _
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro s _
      unfold flag
      split <;> simp
    _ = ∑ r ∈ roots p, ∑ q ∈ (primes P).erase p, ∑ s ∈ roots q,
        weight p * (if circleDistance (phase (p,r)) (phase (q,s)) ≤ t then weight q else 0) :=
      Finset.sum_comm
    _ = _ := by
      rw [he]
      simp only [Finset.sum_filter, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro q _
      by_cases h : q = p
      · subst q
        simp
      · simp [h]

theorem actual_nonneg (P : ℕ) (t : ℝ) : 0 ≤ actualMass P t := by
  rw [mass_reindex]
  apply Finset.sum_nonneg
  intro a ha
  apply mul_nonneg (wt_nonneg (mem_node.mp ha).1)
  exact Finset.sum_nonneg fun b hb => wt_nonneg (mem_node.mp (Finset.mem_filter.mp hb).1).1

theorem total_node_weight (P : ℕ) :
    ∑ a ∈ nodes P, weight a.1 ≤ 4*(P:ℝ)*Real.log 2 := by
  rw [sum_nodes]
  calc
    _ = ∑ p ∈ primes P, ((roots p).card : ℝ) * weight p := by simp
    _ ≤ ∑ p ∈ primes P, 2 * weight p := Finset.sum_le_sum fun p hp =>
      mul_le_mul_of_nonneg_right
        (by exact_mod_cast QuadraticPrimeRootWeights.root_card (Finset.mem_filter.mp hp).2)
        (wt_nonneg hp)
    _ = 2*(∑ p ∈ primes P, weight p) := (Finset.mul_sum ..).symm
    _ ≤ 2*(2*(P:ℝ)*Real.log 2) :=
      mul_le_mul_of_nonneg_left (QuadraticPrimeRootWeights.prime_log_sum P) (by norm_num)
    _ = _ := by ring

theorem actual_upper {P : ℕ} (hP : 2 ≤ P) {t : ℝ} (ht : 0 ≤ t) :
    actualMass P t ≤ (16 * Real.log 2 * (P:ℝ)^2 * Real.log (2*(P:ℝ))) * t := by
  have hPR : (2:ℝ) ≤ P := by exact_mod_cast hP
  have hl : 0 ≤ Real.log (2*(P:ℝ)) := Real.log_nonneg (by linarith)
  have hn (a : ℕ × ℕ) (ha : a ∈ nodes P) :
      ∑ b ∈ neighbours P a t, weight b.1 ≤ (4*(P:ℝ)*t) * Real.log (2*(P:ℝ)) := by
    calc
      _ ≤ ∑ _b ∈ neighbours P a t, Real.log (2*(P:ℝ)) := Finset.sum_le_sum fun b hb =>
        wt_upper (mem_node.mp (Finset.mem_filter.mp hb).1).1
      _ = ((neighbours P a t).card : ℝ) * Real.log (2*(P:ℝ)) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (neighbour_count hP ha ht) hl
  rw [mass_reindex]
  calc
    _ ≤ ∑ a ∈ nodes P, weight a.1 * ((4*(P:ℝ)*t) * Real.log (2*(P:ℝ))) :=
      Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hn a ha) (wt_nonneg (mem_node.mp ha).1)
    _ = (∑ a ∈ nodes P, weight a.1) * ((4*(P:ℝ)*t) * Real.log (2*(P:ℝ))) :=
      (Finset.sum_mul ..).symm
    _ ≤ (4*(P:ℝ)*Real.log 2) * ((4*(P:ℝ)*t) * Real.log (2*(P:ℝ))) :=
      mul_le_mul_of_nonneg_right (total_node_weight P) (by positivity)
    _ = _ := by ring

private theorem background_bounds (P : ℕ) :
    0 ≤ background P ∧ background P ≤ (2*(P:ℝ)*Real.log 2)^2 := by
  have hsum : 0 ≤ ∑ p ∈ primes P, weight p := Finset.sum_nonneg fun _ => wt_nonneg
  have hup : ∑ p ∈ primes P, weight p ≤ 2*(P:ℝ)*Real.log 2 :=
    QuadraticPrimeRootWeights.prime_log_sum P
  constructor
  · exact Finset.sum_nonneg fun p hp => Finset.sum_nonneg fun q hq =>
      mul_nonneg (wt_nonneg hp) (wt_nonneg (Finset.mem_of_mem_erase hq))
  · unfold background
    calc
      _ ≤ ∑ p ∈ primes P, ∑ q ∈ primes P, weight p * weight q := by
        apply Finset.sum_le_sum
        intro p hp
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        intro q hq _
        exact mul_nonneg (wt_nonneg hp) (wt_nonneg hq)
      _ = (∑ p ∈ primes P, weight p)^2 := by
        simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_comm
      _ ≤ _ := (sq_le_sq₀ hsum (hsum.trans hup)).2 hup

theorem discrepancy_packing {P : ℕ} (hP : 2 ≤ P) {t : ℝ} (ht : 0 ≤ t) :
    |discrepancy P t| ≤ (16 * Real.log 2 * (P:ℝ)^2 * Real.log (2*(P:ℝ))) * t := by
  have hPR : (2:ℝ) ≤ P := by exact_mod_cast hP
  have hl2 : (0:ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog : Real.log 2 ≤ Real.log (2*(P:ℝ)) := Real.log_le_log (by norm_num) (by linarith)
  obtain ⟨hW, hWupper⟩ := background_bounds P
  have hweighted : 2*t*background P ≤
      (16 * Real.log 2 * (P:ℝ)^2 * Real.log (2*(P:ℝ))) * t := by
    calc
      _ ≤ 2*t*(2*(P:ℝ)*Real.log 2)^2 := mul_le_mul_of_nonneg_left hWupper (by positivity)
      _ = (8*(P:ℝ)^2*t*Real.log 2)*Real.log 2 := by ring
      _ ≤ (8*(P:ℝ)^2*t*Real.log 2)*Real.log (2*(P:ℝ)) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      _ ≤ _ := by
        have hn := mul_nonneg (by positivity : (0:ℝ) ≤ 8*(P:ℝ)^2*t*Real.log 2) (hl2.trans hlog)
        nlinarith only [hn]
  rw [discrepancy_eq]
  exact abs_le.mpr ⟨by linarith [actual_nonneg P t],
    by linarith [actual_upper hP ht, mul_nonneg (by positivity : 0 ≤ 2*t) hW]⟩

/-- The short interval of the frozen prime-root discrepancy has the target budget. -/
theorem prime_root_short_integral {P : ℕ} (hP : 2 ≤ P) :
    (∫ t in (0 : ℝ)..shortRadius P,
        |discrepancy P t * octaveKernelPrime (frequencyCutoff P) t|) ≤
      1024 * (P : ℝ) ^ (7/4 : ℝ) / (Real.log P) ^ 2 :=
  frozen_short_integral hP (discrepancy P) (fun _ ht => discrepancy_packing hP ht.1)

private theorem actual_monotone (P : ℕ) : Monotone (actualMass P) := by
  intro u v huv
  unfold actualMass
  apply Finset.sum_le_sum
  intro p hp
  apply Finset.sum_le_sum
  intro q hq
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (wt_nonneg hp) (wt_nonneg (Finset.mem_of_mem_erase hq)))
  apply Finset.sum_le_sum
  intro r _
  apply Finset.sum_le_sum
  intro s _
  unfold flag
  split_ifs <;> norm_num
  linarith

private theorem integrable (P : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun t => discrepancy P t * octaveKernelPrime (frequencyCutoff P) t)
      volume a b := by
  have hc : Continuous (fun t : ℝ => 2*t*background P) := by fun_prop
  have hf : IntervalIntegrable (discrepancy P) volume a b := by
    rw [show discrepancy P = (fun t => actualMass P t - 2*t*background P) from funext (discrepancy_eq P)]
    exact (actual_monotone P).intervalIntegrable.sub (hc.intervalIntegrable a b)
  have hk : Continuous (octaveKernelPrime (frequencyCutoff P)) := by
    unfold octaveKernelPrime
    fun_prop
  exact hf.mul_continuousOn hk.continuousOn

noncomputable def signedIntegral (P : ℕ) (a b : ℝ) : ℝ :=
  -(∫ t in a..b, discrepancy P t * octaveKernelPrime (frequencyCutoff P) t)

/-- The frozen full integral and the retained integral differ by at most one short budget. -/
theorem prime_root_integral_trim {P : ℕ} (hP : 2 ≤ P) :
    let T := shortRadius P
    let b := (frequencyCutoff P : ℝ)⁻¹
    |signedIntegral P 0 b - signedIntegral P T b| ≤
      1024 * (P : ℝ) ^ (7/4 : ℝ) / (Real.log P) ^ 2 := by
  dsimp only
  have hx : (1:ℝ) < P := by exact_mod_cast (show 1 < P by omega)
  have hT : 0 ≤ shortRadius P :=
    div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg P) _) (Real.log_pos hx).le
  have hshort : |∫ t in (0 : ℝ)..shortRadius P,
        discrepancy P t * octaveKernelPrime (frequencyCutoff P) t| ≤ _ :=
    (intervalIntegral.abs_integral_le_integral_abs hT).trans (prime_root_short_integral hP)
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (integrable P 0 (shortRadius P)) (integrable P (shortRadius P) (frequencyCutoff P : ℝ)⁻¹)
  unfold signedIntegral
  rw [← hadd]
  rw [show ∀ a b : ℝ, -(a+b) - (-b) = -a by intros; ring, abs_neg]
  exact hshort

noncomputable def signedBudget (start : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ P₀ : ℕ, 3 ≤ P₀ ∧ ∀ P ≥ P₀,
    signedIntegral P (start P) (frequencyCutoff P : ℝ)⁻¹ ≤
      C * (P : ℝ) ^ (7/4 : ℝ) / (Real.log P) ^ 2

/-- Both signs of the additive error transfer the entire quantified frozen budget. -/
theorem frozen_budget_iff_retained :
    signedBudget (fun _ => 0) ↔ signedBudget (fun P => shortRadius P) := by
  constructor <;> rintro ⟨C,hC,P₀,hP₀,h⟩ <;> refine ⟨C+1024, by linarith, P₀,hP₀,?_⟩
  all_goals
    intro P hP
    have hoff := abs_le.mp (prime_root_integral_trim (P := P) (by omega))
    have hcast : (C+1024) * (P:ℝ)^(7/4:ℝ) / (Real.log P)^2 =
        C * (P:ℝ)^(7/4:ℝ)/(Real.log P)^2 + 1024*(P:ℝ)^(7/4:ℝ)/(Real.log P)^2 := by ring
    have hprev := h P hP
    dsimp only at hprev ⊢
    rw [hcast]
    linarith [hoff.1, hoff.2]

/-- For every block above 16 the discarded interval is contained in the frozen interval. -/
theorem radius_within_frozen {P : ℕ} (hP : 16 ≤ P) :
    0 ≤ shortRadius P ∧ shortRadius P ≤ (frequencyCutoff P : ℝ)⁻¹ := by
  have h16 : (16:ℝ) ≤ P := by exact_mod_cast hP
  have hx : (0:ℝ) < P := by linarith
  have hl : 1 ≤ Real.log (P:ℝ) :=
    (Real.le_log_iff_exp_le hx).2 (by linarith [Real.exp_one_lt_d9])
  have hT : 0 ≤ shortRadius P :=
    div_nonneg (Real.rpow_nonneg hx.le _) (by linarith)
  have hH : 0 < frequencyCutoff P :=
    Nat.sqrt_pos.mpr (Nat.sqrt_pos.mpr (by omega : 0 < 2*P))
  have hHR : (0:ℝ) < frequencyCutoff P := by exact_mod_cast hH
  have hfourth : 2 ≤ (P:ℝ) ^ (1/4:ℝ) := by
    calc
      (2:ℝ) = (16:ℝ) ^ (1/4:ℝ) := by
        rw [show (16:ℝ) = (2:ℝ)^4 by norm_num, ← Real.rpow_natCast (2:ℝ) 4,
          ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) h16 (by norm_num)
  have hcube : (frequencyCutoff P:ℝ)^3 ≤ (P:ℝ) := by
    calc
      _ ≤ 2 * (P:ℝ) ^ (3/4:ℝ) := frequencyCutoff_cube P
      _ ≤ (P:ℝ)^(1/4:ℝ) * (P:ℝ)^(3/4:ℝ) :=
        mul_le_mul_of_nonneg_right hfourth (Real.rpow_nonneg hx.le _)
      _ = _ := by rw [← Real.rpow_add hx]; norm_num
  have hHscale : (frequencyCutoff P:ℝ) ≤ (P:ℝ)^(1/3:ℝ) := by
    calc
      _ = ((frequencyCutoff P:ℝ)^3)^(1/3:ℝ) := by
        rw [← Real.rpow_natCast (frequencyCutoff P:ℝ) 3, ← Real.rpow_mul hHR.le]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hcube (by norm_num)
  refine ⟨hT, ?_⟩
  rw [← one_div, le_div_iff₀ hHR]
  calc
    shortRadius P * (frequencyCutoff P:ℝ) ≤ shortRadius P * (P:ℝ)^(1/3:ℝ) :=
      mul_le_mul_of_nonneg_left hHscale hT
    _ = 1/Real.log (P:ℝ) := by
      unfold shortRadius
      rw [div_mul_eq_mul_div, ← Real.rpow_add hx]
      norm_num
    _ ≤ 1 := (div_le_one (by linarith)).2 hl


/-- The left side is the desk's complete frozen proposition, reproduced verbatim. -/
theorem frozen_statement_iff_retained : (by
  classical
  exact
    let roots := fun p : ℕ => (Finset.range p).filter (fun r => p ∣ r^2 + 1)
    let dist := fun (p q r s : ℕ) =>
      let a : ℝ := |(r : ℝ)/p - (s : ℝ)/q|
      min a (1-a)
    let Kprime := fun (H : ℕ) (t : ℝ) =>
      ∑ h ∈ Finset.Ioc (H/2) H,
        -(2 * Real.pi * (h : ℝ)) * Real.sin (2 * Real.pi * (h : ℝ) * t)
    ∃ C : ℝ, 0 < C ∧ ∃ P₀ : ℕ, 3 ≤ P₀ ∧ ∀ P ≥ P₀,
      let H := Nat.sqrt (Nat.sqrt (2*P))
      let ps := (Finset.Ioc P (2*P)).filter Nat.Prime
      let F := fun t : ℝ =>
        ∑ p ∈ ps, ∑ q ∈ ps.erase p, Real.log (p : ℝ) * Real.log (q : ℝ) *
          (∑ r ∈ roots p, ∑ s ∈ roots q,
            (if dist p q r s ≤ t then (1 : ℝ) else 0) - 2*t)
      let near : ℝ := ∫ t in (0 : ℝ)..((H : ℝ)⁻¹), F t * Kprime H t
      Neg.neg near ≤
        C * Real.rpow (P : ℝ) (7/4 : ℝ) / (Real.log (P : ℝ))^2) ↔ signedBudget (fun P => shortRadius P) :=
  frozen_budget_iff_retained

end QuadraticPrimeRootFrozen

end
