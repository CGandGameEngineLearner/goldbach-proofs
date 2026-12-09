import QuadraticPrimeRootNearPairs
import Conjectures.QuadraticPrimes.LeventRootPhaseReality

/-!
# The prime-root upper octave on a trimmed half circle

This companion to `QuadraticPrimeRootNearPairs` rewrites the registered
off-diagonal energy as a signed Stieltjes integral and bounds both endpoints
unconditionally. The retained signed interval is the remaining open estimate.

Contributor: Hachiwii, with Codex. The vanishing sine sum is the project's
existing theorem `Conjectures.QuadraticPrimes.LeventRootPhaseReality`.
-/


section

open Finset QuadraticPrimeRootShortIntegral QuadraticPrimeRootFrozen

namespace QuadraticPrimeRootOctave

noncomputable def wave (p h : ℕ) : ℝ :=
  Real.log (p : ℝ) * ∑ r ∈ roots p,
    Real.cos (2 * Real.pi * (h : ℝ) * (r : ℝ) / (p : ℝ))

def band (P : ℕ) := Finset.Ioc ((frequencyCutoff P)/2) (frequencyCutoff P)

noncomputable def energy (P : ℕ) : ℝ :=
  ∑ h ∈ band P, (∑ p ∈ primes P, wave p h)^2

noncomputable def offDiagonal (P : ℕ) : ℝ :=
  ∑ h ∈ band P, ∑ p ∈ primes P, ∑ q ∈ (primes P).erase p, wave p h * wave q h

noncomputable def diagonal (P : ℕ) : ℝ :=
  ∑ h ∈ band P, ∑ p ∈ primes P, (wave p h)^2

/-- The off-diagonal sum uses ordered pairs, exactly as in the frozen task. -/
theorem energy_eq (P : ℕ) : energy P = offDiagonal P + diagonal P := by
  classical
  have splitSum (s : Finset ℕ) (f : ℕ → ℝ) :
      (∑ p ∈ s, f p)^2 = (∑ p ∈ s, ∑ q ∈ s.erase p, f p * f q) +
        ∑ p ∈ s, (f p)^2 := by
    rw [← Finset.sum_add_distrib, pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.mul_sum, pow_two, Finset.sum_erase_add _ _ hp]
  unfold energy offDiagonal diagonal
  simp_rw [splitSum (primes P)]
  exact Finset.sum_add_distrib

theorem diagonal_nonneg (P : ℕ) : 0 ≤ diagonal P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem wave_sq_le {P p : ℕ} (hp : p ∈ primes P) (h : ℕ) :
    (wave p h)^2 ≤ 4 * Real.log (2*(P : ℝ)) * Real.log p := by
  have hpP := (Finset.mem_filter.mp hp).2
  have hpL : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpP.one_le)
  have hpU : Real.log (p : ℝ) ≤ Real.log (2*(P : ℝ)) :=
    Real.log_le_log (by exact_mod_cast hpP.pos)
      (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2)
  let f := fun r : ℕ => Real.cos (2 * Real.pi * (h : ℝ) * (r : ℝ) / (p : ℝ))
  have hcos : |∑ r ∈ roots p, f r| ≤ 2 := by
    calc
      _ ≤ ∑ r ∈ roots p, |f r| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ roots p, (1 : ℝ) := Finset.sum_le_sum fun r _ =>
        abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
      _ = ((roots p).card : ℝ) := by simp
      _ ≤ 2 := by exact_mod_cast QuadraticPrimeRootWeights.root_card hpP
  have habs : |wave p h| ≤ 2 * Real.log p := by
    change |Real.log (p : ℝ) * ∑ r ∈ roots p, f r| ≤ _
    rw [abs_mul, abs_of_nonneg hpL]
    exact (mul_le_mul_of_nonneg_left hcos hpL).trans_eq (mul_comm _ _)
  calc
    (wave p h)^2 = |wave p h|^2 := (sq_abs _).symm
    _ ≤ (2 * Real.log p)^2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hpU hpL]

theorem diagonal_prime_bound {P : ℕ} (hP : 2 ≤ P) :
    diagonal P ≤ 8 * (P : ℝ) * (frequencyCutoff P : ℝ) * Real.log 2 * Real.log (2*(P:ℝ)) := by
  have hpR : (2 : ℝ) ≤ P := by exact_mod_cast hP
  have hl : 0 ≤ Real.log (2*(P : ℝ)) := Real.log_nonneg (by linarith)
  have hl2 : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  have hcount : ((band P).card : ℝ) ≤ (frequencyCutoff P : ℝ) := by
    exact_mod_cast (show (band P).card ≤ frequencyCutoff P by simp [band])
  have inner (h : ℕ) :
      (∑ p ∈ primes P, (wave p h)^2) ≤
      (4 * Real.log (2*(P : ℝ))) * (2*(P : ℝ)*Real.log 2) := by
    calc
      _ ≤ ∑ p ∈ primes P, 4 * Real.log (2*(P : ℝ)) * Real.log p :=
        Finset.sum_le_sum fun _ hp => wave_sq_le hp h
      _ = _ := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (QuadraticPrimeRootWeights.prime_log_sum P) (by positivity)
  unfold diagonal
  calc
    _ ≤ ∑ _h ∈ band P, (4 * Real.log (2*(P : ℝ))) * (2*(P : ℝ)*Real.log 2) :=
      Finset.sum_le_sum fun h _ => inner h
    _ = ((band P).card : ℝ) * ((4 * Real.log (2*(P : ℝ))) * (2*(P : ℝ)*Real.log 2)) := by simp
    _ ≤ (frequencyCutoff P : ℝ) * ((4 * Real.log (2*(P : ℝ))) * (2*(P : ℝ)*Real.log 2)) :=
      mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = _ := by ring

private theorem frequencyCutoff_le (P : ℕ) :
    (frequencyCutoff P : ℝ) ≤ 2 * (P : ℝ) ^ (1/4 : ℝ) := by
  have hreal := frequencyCutoff_fourth P
  have htwo : (2 : ℝ) ^ (1/4 : ℝ) ≤ 2 := by
    calc
      _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  calc
    (frequencyCutoff P : ℝ) = ((frequencyCutoff P : ℝ) ^ 4) ^ (1/4 : ℝ) := by
      rw [← Real.rpow_natCast (frequencyCutoff P : ℝ) 4, ← Real.rpow_mul (by positivity)]
      norm_num
    _ ≤ (2 * (P : ℝ)) ^ (1/4 : ℝ) := Real.rpow_le_rpow (by positivity) hreal (by norm_num)
    _ = (2 : ℝ) ^ (1/4 : ℝ) * (P : ℝ) ^ (1/4 : ℝ) := Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg (Nat.cast_nonneg P) _)

private theorem log_cube {x : ℝ} (hx : 1 < x) : (Real.log x)^3 ≤ 216*x^(1/2 : ℝ) := by
  have hx' : 0 < x := by linarith
  have hy := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx' (1/6 : ℝ))
  rw [Real.log_rpow hx'] at hy
  have h := pow_le_pow_left₀ (Real.log_pos hx).le (show Real.log x ≤ 6*x^(1/6 : ℝ) by linarith) 3
  have he : (6*x^(1/6 : ℝ))^3 = 216*x^(1/2 : ℝ) := by
    rw [mul_pow, ← Real.rpow_natCast (x^(1/6 : ℝ)) 3, ← Real.rpow_mul hx'.le]
    norm_num
  exact h.trans_eq he

theorem diagonal_budget {P : ℕ} (hP : 2 ≤ P) :
    diagonal P ≤ 6912 * (P : ℝ)^(7/4 : ℝ)/(Real.log P)^2 := by
  let x : ℝ := P
  have htwo : 2 ≤ x := by dsimp [x]; exact_mod_cast hP
  have hx : 0 < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  have hl2 : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  have h2l : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h2x0 : 0 ≤ Real.log (2*x) := Real.log_nonneg (by linarith)
  have h2x : Real.log (2*x) ≤ 2*Real.log x := by
    rw [Real.log_mul (by norm_num) hx.ne']
    linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) htwo]
  have hH : (frequencyCutoff P : ℝ) ≤ 2*x^(1/4 : ℝ) := frequencyCutoff_le P
  have hb : diagonal P ≤ 32*x*x^(1/4 : ℝ)*Real.log x := by
    calc
      _ ≤ 8*x*(frequencyCutoff P : ℝ)*Real.log 2*Real.log (2*x) := diagonal_prime_bound hP
      _ ≤ 8*x*(2*x^(1/4 : ℝ))*1*(2*Real.log x) := by
        gcongr
      _ = _ := by ring
  have hprod : x*x^(1/4 : ℝ)*x^(1/2 : ℝ) = x^(7/4 : ℝ) := by
    calc
      _ = x^(1 : ℝ)*x^(1/4 : ℝ)*x^(1/2 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hx, ← Real.rpow_add hx]; norm_num
  change diagonal P ≤ 6912*x^(7/4 : ℝ)/(Real.log x)^2
  apply (le_div_iff₀ (sq_pos_of_pos hl)).2
  calc
    _ ≤ (32*x*x^(1/4 : ℝ)*Real.log x)*(Real.log x)^2 :=
      mul_le_mul_of_nonneg_right hb (sq_nonneg _)
    _ = (32*x*x^(1/4 : ℝ))*(Real.log x)^3 := by ring
    _ ≤ (32*x*x^(1/4 : ℝ))*(216*x^(1/2 : ℝ)) :=
      mul_le_mul_of_nonneg_left (log_cube (by linarith : 1 < x)) (by positivity)
    _ = 6912*(x*x^(1/4 : ℝ)*x^(1/2 : ℝ)) := by ring
    _ = _ := by rw [hprod]

noncomputable def hasBudget (metric : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ P₀ : ℕ, 3 ≤ P₀ ∧ ∀ P ≥ P₀,
    metric P ≤ C * (P : ℝ)^(7/4 : ℝ) / (Real.log P)^2

theorem budget_iff : hasBudget energy ↔ hasBudget offDiagonal := by
  constructor
  · rintro ⟨C,hC,P₀,h₀,h⟩
    refine ⟨C,hC,P₀,h₀,fun P hp => ?_⟩
    have he := h P hp
    rw [energy_eq] at he
    linarith [diagonal_nonneg P]
  · rintro ⟨C,hC,P₀,h₀,h⟩
    refine ⟨C+6912,by linarith,P₀,h₀,fun P hp => ?_⟩
    rw [energy_eq, add_mul, add_div]
    exact add_le_add (h P hp) (diagonal_budget (by omega))

/-- The published upper-octave formula with its final expression aligned under the last let. -/
noncomputable def frozenUpperOctave : Prop := by
  classical
  exact
    let roots := fun p : ℕ =>
      (Finset.range p).filter (fun r => p ∣ r^2 + 1)
    let wave := fun P Y h : ℕ =>
      ∑ p ∈ (Finset.Ioc P Y).filter Nat.Prime,
        Real.log (p : ℝ) * ∑ r ∈ roots p,
          Real.cos (2 * Real.pi * (h : ℝ) * (r : ℝ) / (p : ℝ))
    ∃ C : ℝ, 0 < C ∧ ∃ P₀ : ℕ, 3 ≤ P₀ ∧ ∀ P ≥ P₀,
      let H := Nat.sqrt (Nat.sqrt (2 * P))

      (∑ h ∈ Finset.Ioc (H/2) H, (wave P (2*P) h)^2) ≤
          C * Real.rpow (P : ℝ) (7/4 : ℝ) / (Real.log (P : ℝ))^2

/-- Verbatim statement of `L-quadratic-primes-prime-root-upper-octave-off-diagonal`. -/
noncomputable def frozenUpperOctaveOffDiagonal : Prop := by
  classical
  exact
    let roots := fun p : ℕ => (Finset.range p).filter (fun r => p ∣ r^2 + 1)
    let wave := fun p h : ℕ => Real.log (p : ℝ) * ∑ r ∈ roots p,
      Real.cos (2 * Real.pi * (h : ℝ) * (r : ℝ) / (p : ℝ))
    ∃ C : ℝ, 0 < C ∧ ∃ P₀ : ℕ, 3 ≤ P₀ ∧ ∀ P ≥ P₀,
      let H := Nat.sqrt (Nat.sqrt (2*P))
      let ps := (Finset.Ioc P (2*P)).filter Nat.Prime
      (∑ h ∈ Finset.Ioc (H/2) H,
        ∑ p ∈ ps, ∑ q ∈ ps.erase p, wave p h * wave q h) ≤
        C * Real.rpow (P : ℝ) (7/4 : ℝ) / (Real.log (P : ℝ))^2

theorem frozen_upper_octave_iff_off_diagonal :
    frozenUpperOctave ↔ frozenUpperOctaveOffDiagonal := budget_iff

end QuadraticPrimeRootOctave

end

section

open Finset MeasureTheory
open QuadraticPrimeRootShortIntegral QuadraticPrimeRootFrozen QuadraticPrimeRootOctave

namespace QuadraticPrimeRootStieltjes

abbrev PrimePair := Σ _p : ℕ, ℕ
abbrev Atom := Σ _pq : PrimePair, ℕ × ℕ

def atoms (P : ℕ) : Finset Atom :=
  ((primes P).sigma (fun p => (primes P).erase p)).sigma
    (fun pq => (roots pq.1).product (roots pq.2))

noncomputable def distance (i : Atom) :=
  circleDistance (phase (i.1.1,i.2.1)) (phase (i.1.2,i.2.2))
noncomputable def coefficient (i : Atom) : ℝ := weight i.1.1 * weight i.1.2

noncomputable def rootDiscrepancy (P : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ atoms P, coefficient i * ((if distance i ≤ t then 1 else 0) - 2*t)

theorem distance_range {P : ℕ} {i : Atom} (hi : i ∈ atoms P) :
    distance i ∈ Set.Icc (0 : ℝ) (1/2) := by
  obtain ⟨hpq,hrs⟩ := Finset.mem_sigma.mp hi
  obtain ⟨hp,hq⟩ := Finset.mem_sigma.mp hpq
  obtain ⟨hr,hs⟩ := Finset.mem_product.mp hrs
  have hphase {p r : ℕ} (h : r ∈ roots p) : phase (p,r) ∈ Set.Icc (0 : ℝ) 1 := by
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp h).1
    have hpR : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
    exact ⟨div_nonneg (Nat.cast_nonneg r) hpR.le,
      (div_le_one hpR).2 (by exact_mod_cast hlt.le)⟩
  have h1 := hphase hr
  have h2 := hphase hs
  let d := |phase (i.1.1,i.2.1) - phase (i.1.2,i.2.2)|
  have hu : d ≤ 1 := abs_le.mpr ⟨by linarith [h1.1,h2.2],by linarith [h1.2,h2.1]⟩
  change 0 ≤ min d (1-d) ∧ min d (1-d) ≤ 1/2
  refine ⟨le_min (abs_nonneg _) (by linarith),?_⟩
  by_cases hd : d ≤ 1/2
  · exact (min_le_left _ _).trans hd
  · exact (min_le_right _ _).trans (by linarith)

theorem cos_circleDistance (h : ℕ) (x y : ℝ) :
    Real.cos (2*Real.pi*(h : ℝ)*circleDistance x y) =
      Real.cos (2*Real.pi*(h : ℝ)*(x-y)) := by
  let a : ℝ := 2*Real.pi*h
  have hc (t : ℝ) : Real.cos (a*(1-t)) = Real.cos (a*t) := by
    rw [show a*(1-t) = -(a*t)+(h : ℤ)*(2*Real.pi) by dsimp [a]; push_cast; ring,
      Real.cos_add_int_mul_two_pi, Real.cos_neg]
  have ha : Real.cos (a*|x-y|) = Real.cos (a*(x-y)) := by
    by_cases hy : 0 ≤ x-y
    · rw [abs_of_nonneg hy]
    · rw [abs_of_neg (lt_of_not_ge hy), mul_neg, Real.cos_neg]
  change Real.cos (a*min |x-y| (1-|x-y|)) = _
  rcases le_total |x-y| (1-|x-y|) with H | H
  · rw [min_eq_left H]; exact ha
  · rw [min_eq_right H, hc]; exact ha

noncomputable def angle (p h r : ℕ) := 2*Real.pi*(h : ℝ)*(r : ℝ)/(p : ℝ)

private theorem sine_sum {q : ℕ} (hq : 0 < q) (h : ℕ) :
    ∑ s ∈ roots q, Real.sin (angle q h s) = 0 := by
  have hz := Conjectures.QuadraticPrimes.LeventRootPhaseReality q h hq
  simpa only [Complex.im_sum, Complex.exp_ofReal_mul_I_im, roots, angle] using hz

private theorem cosine_product (p q h : ℕ) (hq : 0 < q) :
    wave p h * wave q h =
    weight p * weight q * ∑ r ∈ roots p, ∑ s ∈ roots q,
      Real.cos (2*Real.pi*(h : ℝ)*circleDistance (phase (p,r)) (phase (q,s))) := by
  have hangle (r s : ℕ) :
      2*Real.pi*(h : ℝ)*(phase (p,r)-phase (q,s)) = angle p h r-angle q h s := by
    unfold phase angle
    ring
  have hpair : (∑ r ∈ roots p, ∑ s ∈ roots q,
      Real.cos (2*Real.pi*(h : ℝ)*circleDistance (phase (p,r)) (phase (q,s)))) =
      (∑ r ∈ roots p, Real.cos (angle p h r)) * (∑ s ∈ roots q, Real.cos (angle q h s)) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r _
    simp only [cos_circleDistance, hangle, Real.cos_sub, Finset.sum_add_distrib,
      ← Finset.mul_sum, sine_sum hq, mul_zero, add_zero]
  rw [hpair]
  unfold wave weight angle
  ring

/-- Exact Fourier expansion on ordered pairs of distinct primes. The root index
set retains multiplicities of pairs with the same circular distance. -/
theorem offDiagonal_eq_kernel (P : ℕ) :
    offDiagonal P = ∑ i ∈ atoms P, coefficient i * octaveKernel (frequencyCutoff P) (distance i) := by
  classical
  unfold offDiagonal octaveKernel
  simp_rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  unfold atoms
  conv_rhs => simp only [Finset.sum_sigma, coefficient, distance, ← Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q hq
  rw [Finset.sum_finset_product ((roots p).product (roots q)) (roots p)
    (fun _ => roots q) (fun _ => Finset.mem_product)]
  exact cosine_product p q h (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq)).2.pos

private theorem kernelPrime_cont (H : ℕ) : Continuous (octaveKernelPrime H) := by
  unfold octaveKernelPrime
  fun_prop

theorem kernel_mean_zero (H : ℕ) :
    (∫ t in (0 : ℝ)..(1/2 : ℝ), octaveKernel H t) = 0 := by
  unfold octaveKernel
  rw [intervalIntegral.integral_finsetSum (by intro h _; exact (by fun_prop : Continuous
    (fun t : ℝ => Real.cos (2*Real.pi*(h : ℝ)*t))).intervalIntegrable _ _)]
  apply Finset.sum_eq_zero
  intro h hh
  have hhn : 0 < h := (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hh).1
  have hpos : (0 : ℝ) < h := by exact_mod_cast hhn
  rw [intervalIntegral.integral_comp_mul_left Real.cos (by positivity),
    integral_cos, mul_zero, Real.sin_zero, sub_zero]
  rw [show 2*Real.pi*(h : ℝ)*(1/2) = (h : ℝ)*Real.pi by ring, Real.sin_nat_mul_pi]
  simp

private theorem kernel_FTC (H : ℕ) (a b : ℝ) :
    (∫ t in a..b, octaveKernelPrime H t) = octaveKernel H b - octaveKernel H a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => octaveKernel_hasDerivAt H t)
    ((kernelPrime_cont H).intervalIntegrable a b)

private theorem linear_center_integral (H : ℕ) :
    (∫ t in (0 : ℝ)..(1/2 : ℝ), 2*t*octaveKernelPrime H t) = octaveKernel H (1/2) := by
  have hk : Continuous (octaveKernel H) := by unfold octaveKernel; fun_prop
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (0 : ℝ)) (b := (1/2 : ℝ)) (u := fun t : ℝ => 2*t) (u' := fun _ => (2 : ℝ))
    (v := octaveKernel H) (v' := octaveKernelPrime H) (by fun_prop) hk.continuousOn
    (fun t _ => hasDerivAt_const_mul 2) (fun t _ => octaveKernel_hasDerivAt H t)
    (by exact continuous_const.intervalIntegrable _ _) ((kernelPrime_cont H).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul, kernel_mean_zero] at h
  linarith

noncomputable def jump (d t : ℝ) : ℝ := if d ≤ t then 1 else 0

private theorem jump_monotone (d : ℝ) : Monotone (jump d) := by
  intro a b hab
  unfold jump
  split_ifs <;> norm_num
  linarith

private theorem jump_integrable (H : ℕ) (d a b : ℝ) :
    IntervalIntegrable (fun t => jump d t * octaveKernelPrime H t) volume a b :=
  (jump_monotone d).intervalIntegrable.mul_continuousOn (kernelPrime_cont H).continuousOn

private theorem jump_integral (H : ℕ) {d : ℝ} (hd : d ∈ Set.Icc (0:ℝ) (1/2)) :
    (∫ t in (0:ℝ)..(1/2:ℝ), jump d t * octaveKernelPrime H t) =
      octaveKernel H (1/2) - octaveKernel H d := by
  have hleft : (∫ t in (0 : ℝ)..d, jump d t * octaveKernelPrime H t) = 0 := by
    apply intervalIntegral.integral_zero_ae
    filter_upwards [volume.ae_ne d] with t hne ht
    rw [Set.uIoc_of_le hd.1] at ht
    have hlt : t < d := lt_of_le_of_ne ht.2 hne
    simp [jump,not_le.mpr hlt]
  have hright : (∫ t in d..(1/2:ℝ), jump d t * octaveKernelPrime H t) =
      ∫ t in d..(1/2:ℝ), octaveKernelPrime H t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hd.2] at ht
    simp [jump,ht.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (jump_integrable H d 0 d) (jump_integrable H d d (1/2)),
    hleft, hright, zero_add, kernel_FTC]

private theorem atom_integrable (H : ℕ) (d a b : ℝ) :
    IntervalIntegrable (fun t => (jump d t - 2*t) * octaveKernelPrime H t) volume a b := by
  have hl : Continuous (fun t : ℝ => 2*t) := by fun_prop
  exact ((jump_monotone d).intervalIntegrable.sub (hl.intervalIntegrable a b)).mul_continuousOn
    (kernelPrime_cont H).continuousOn

private theorem centered_atom (H : ℕ) {d : ℝ} (hd : d ∈ Set.Icc (0:ℝ) (1/2)) :
    (∫ t in (0:ℝ)..(1/2:ℝ), (jump d t - 2*t) * octaveKernelPrime H t) = -octaveKernel H d := by
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub (jump_integrable H d _ _) (by
    have hc := kernelPrime_cont H
    exact (by fun_prop : Continuous (fun t : ℝ => 2*t*octaveKernelPrime H t)).intervalIntegrable _ _),
    jump_integral H hd,linear_center_integral]
  ring

private theorem expanded_root_product (P H : ℕ) (t : ℝ) :
    rootDiscrepancy P t * octaveKernelPrime H t =
      ∑ i ∈ atoms P, coefficient i * ((jump (distance i) t - 2*t)*octaveKernelPrime H t) := by
  unfold rootDiscrepancy jump
  rw [Finset.sum_mul]
  simp only [mul_assoc]

theorem weighted_kernel_integrable (P : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun t => rootDiscrepancy P t * octaveKernelPrime (frequencyCutoff P) t)
      volume a b := by
  let H := frequencyCutoff P
  change IntervalIntegrable (fun t => rootDiscrepancy P t * octaveKernelPrime H t) volume a b
  simp_rw [expanded_root_product P H]
  let g := fun (i : Atom) (t : ℝ) => coefficient i * ((jump (distance i) t - 2*t)*octaveKernelPrime H t)
  have he : (fun t => ∑ i ∈ atoms P, g i t) = ∑ i ∈ atoms P, g i := by
    funext t
    simp only [Finset.sum_apply]
  rw [show (fun t => ∑ i ∈ atoms P, coefficient i * ((jump (distance i) t - 2*t)*octaveKernelPrime H t)) =
    ∑ i ∈ atoms P, g i from he]
  exact IntervalIntegrable.sum (atoms P) (fun i _ => (atom_integrable H (distance i) a b).const_mul (coefficient i))

theorem offDiagonal_eq_stieltjes (P : ℕ) :
    offDiagonal P =
      -(∫ t in (0:ℝ)..(1/2:ℝ), rootDiscrepancy P t * octaveKernelPrime (frequencyCutoff P) t) := by
  let H := frequencyCutoff P
  change offDiagonal P = -(∫ t in (0:ℝ)..(1/2:ℝ), rootDiscrepancy P t * octaveKernelPrime H t)
  simp_rw [expanded_root_product P H]
  rw [intervalIntegral.integral_finsetSum (by intro i _; exact (atom_integrable H (distance i) _ _).const_mul _)]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [offDiagonal_eq_kernel, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [centered_atom H (distance_range hi)]
  ring

end QuadraticPrimeRootStieltjes

end

section

open Finset MeasureTheory QuadraticPrimeRootShortIntegral

namespace QuadraticPrimeRootEndpointGeometry

/-- Cardinality control in an arbitrary translated interval. The extra separation
length accounts for the first point, including intervals of length zero. -/
theorem interval_packing {ι : Type*} (S : Finset ι) (f : ι → ℝ) {δ l r : ℝ}
    (hδ : 0 < δ) (hlr : l ≤ r) (hb : ∀ i ∈ S, f i ∈ Set.Icc l r)
    (hs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → δ ≤ |f i - f j|) :
    (S.card : ℝ) * δ ≤ r-l+δ := by
  classical
  let g := fun i => f i - l + δ
  have hinj : Set.InjOn g S := by
    intro a ha b hb' he
    by_contra hne
    have h := hs a ha b hb' hne
    have heq : f a = f b := by dsimp [g] at he; linarith
    simp [heq] at h
    linarith
  rw [← Finset.card_image_of_injOn hinj]
  apply one_sided_packing _ _ _ (by linarith)
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    have h := hb i hi
    dsimp [g]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · intro x hx y hy hxy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    have hij : j ≠ i := fun e => hxy.ne (congrArg g e.symm)
    have jf : f i < f j := by dsimp [g] at hxy; linarith
    have h := hs j hj i hi hij
    rw [abs_of_nonneg (sub_nonneg.mpr jf.le)] at h
    dsimp [g]
    linarith

/-- Points lying near the antipode occupy two Euclidean intervals of length
twice the radius. The centre need not belong to the separated family. -/
theorem antipodal_packing {ι : Type*} (S : Finset ι) (f : ι → ℝ) {δ u : ℝ} (x : ℝ)
    (hδ : 0 < δ) (hu : 0 ≤ u)
    (hs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → δ ≤ |f i - f j|) :
    (((S.filter fun i => 1/2-u < circleDistance x (f i)).card : ℝ) * δ) ≤ 2*δ+4*u := by
  classical
  let A (c : ℝ) := S.filter fun i => f i ∈ Set.Icc (c-u) (c+u)
  have hA (c : ℝ) : ((A c).card : ℝ)*δ ≤ 2*u+δ := by
    have h := interval_packing (A c) f hδ (by linarith : c-u ≤ c+u)
      (fun _ hi => (Finset.mem_filter.mp hi).2)
      (fun i hi j hj => hs i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1)
    linarith
  let F := S.filter fun i => 1/2-u < circleDistance x (f i)
  have hsub : F ⊆ A (x-1/2) ∪ A (x+1/2) := by
    intro i hi
    obtain ⟨hiS,hnear⟩ := Finset.mem_filter.mp hi
    obtain ⟨hlo,hhi⟩ := lt_min_iff.mp hnear
    by_cases hxf : f i ≤ x
    · rw [abs_of_nonneg (sub_nonneg.mpr hxf)] at hlo hhi
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hiS,by constructor <;> linarith⟩))
    · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hxf)), neg_sub] at hlo hhi
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hiS,by constructor <;> linarith⟩))
  have hc : (F.card : ℝ) ≤ ((A (x-1/2)).card : ℝ) + (A (x+1/2)).card := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  calc
    _ ≤ (((A (x-1/2)).card : ℝ) + (A (x+1/2)).card)*δ := mul_le_mul_of_nonneg_right hc hδ.le
    _ ≤ _ := by rw [add_mul]; linarith [hA (x-1/2), hA (x+1/2)]

/-- All octave sines vanish at the half-turn, giving the same cubic frequency
scale for the derivative there as at zero. -/
theorem derivative_at_antipode (H : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    |octaveKernelPrime H (1/2-u)| ≤ 4*Real.pi^2*(H : ℝ)^3*u := by
  have hz (h : ℕ) (_ : h ∈ Finset.Ioc (H/2) H) :
      Real.sin (2*Real.pi*(h:ℝ)*(1/2)) = 0 := by
    rw [show 2*Real.pi*(h:ℝ)*(1/2) = (h:ℝ)*Real.pi by ring, Real.sin_nat_mul_pi]
  have he := octaveKernelPrime_abs_at H (1/2) hz (1/2-u)
  simpa only [show (1/2:ℝ)-u-1/2 = -u by ring, abs_neg, abs_of_nonneg hu] using he

end QuadraticPrimeRootEndpointGeometry

end

section

open Finset MeasureTheory
open QuadraticPrimeRootShortIntegral QuadraticPrimeRootFrozen QuadraticPrimeRootOctave
open QuadraticPrimeRootStieltjes QuadraticPrimeRootEndpointGeometry

namespace QuadraticPrimeRootEndpoints

noncomputable def rootTotal (P : ℕ) : ℝ := ∑ i ∈ atoms P, coefficient i
noncomputable def tailMass (P : ℕ) (u : ℝ) : ℝ :=
  ∑ i ∈ atoms P, coefficient i * (if 1/2-u < distance i then 1 else 0)

private theorem sum_atoms (P : ℕ) (f : Atom → ℝ) :
    ∑ i ∈ atoms P, f i =
    ∑ p ∈ primes P, ∑ q ∈ (primes P).erase p, ∑ r ∈ roots p, ∑ s ∈ roots q,
      f ⟨⟨p,q⟩,(r,s)⟩ := by
  unfold atoms
  simp only [Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  exact Finset.sum_finset_product ((roots p).product (roots q)) (roots p)
    (fun _ => roots q) (fun _ => Finset.mem_product)

private theorem coefficient_nonneg {P : ℕ} {i : Atom} (hi : i ∈ atoms P) :
    0 ≤ coefficient i := by
  obtain ⟨hp,hq⟩ := Finset.mem_sigma.mp (Finset.mem_sigma.mp hi).1
  exact mul_nonneg (wt_nonneg hp) (wt_nonneg (Finset.mem_of_mem_erase hq))

theorem discrepancy_from_zero (P : ℕ) (t : ℝ) :
    rootDiscrepancy P t = actualMass P t - 2*t*rootTotal P := by
  unfold rootDiscrepancy rootTotal
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  · rw [sum_atoms]
    unfold actualMass
    simp only [coefficient, distance, flag, Finset.mul_sum]
    rfl
  · apply Finset.sum_congr rfl
    intros
    ring

theorem discrepancy_from_half (P : ℕ) (u : ℝ) :
    rootDiscrepancy P (1/2-u) = 2*u*rootTotal P - tailMass P u := by
  unfold rootDiscrepancy rootTotal tailMass
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : distance i ≤ 1/2-u
  · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h)]
    ring
  · rw [ite_eq_right h, ite_eq_left (lt_of_not_ge h)]
    ring

/-- A nonnegative one-row bound survives the deletion of the equal-prime terms. -/
private theorem pair_bound (P : ℕ) (k : (ℕ × ℕ) → (ℕ × ℕ) → ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hk : ∀ a b, 0 ≤ k a b)
    (hrow : ∀ a ∈ nodes P, (∑ b ∈ nodes P, weight b.1 * k a b) ≤ B) :
    (∑ i ∈ atoms P, coefficient i * k (i.1.1,i.2.1) (i.1.2,i.2.2)) ≤
      (4*(P:ℝ)*Real.log 2)*B := by
  rw [sum_atoms]
  have hinner (p : ℕ) (hp : p ∈ primes P) (r : ℕ) (hr : r ∈ roots p) :
      (∑ q ∈ (primes P).erase p, ∑ s ∈ roots q, weight q*k (p,r) (q,s)) ≤ B := by
    calc
      _ ≤ ∑ q ∈ primes P, ∑ s ∈ roots q, weight q*k (p,r) (q,s) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset ..)
        intro q hq _
        exact Finset.sum_nonneg fun s _ => mul_nonneg (wt_nonneg hq) (hk _ _)
      _ = ∑ b ∈ nodes P, weight b.1*k (p,r) b := (sum_nodes P (fun b => weight b.1*k (p,r) b)).symm
      _ ≤ B := hrow (p,r) (mem_node.mpr ⟨hp,hr⟩)
  calc
    _ = ∑ p ∈ primes P, ∑ r ∈ roots p, weight p *
          ∑ q ∈ (primes P).erase p, ∑ s ∈ roots q, weight q*k (p,r) (q,s) := by
      apply Finset.sum_congr rfl
      intro p _
      simp only [Finset.mul_sum, coefficient, mul_assoc]
      exact Finset.sum_comm
    _ ≤ ∑ p ∈ primes P, ∑ _r ∈ roots p, weight p*B :=
      Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun r hr =>
        mul_le_mul_of_nonneg_left (hinner p hp r hr) (wt_nonneg hp)
    _ = (∑ a ∈ nodes P, weight a.1)*B := by rw [Finset.sum_mul, sum_nodes]
    _ ≤ _ := mul_le_mul_of_nonneg_right (total_node_weight P) hB

theorem rootTotal_bounds (P : ℕ) :
    0 ≤ rootTotal P ∧ rootTotal P ≤ (4*(P:ℝ)*Real.log 2)^2 := by
  have hl : 0 ≤ Real.log (2:ℝ) := Real.log_nonneg (by norm_num)
  refine ⟨Finset.sum_nonneg fun _ hi => coefficient_nonneg hi,?_⟩
  have h := pair_bound P (fun _ _ => (1:ℝ)) (B := 4*(P:ℝ)*Real.log 2) (by positivity)
    (fun _ _ => by norm_num) (fun a _ => by simpa using total_node_weight P)
  simpa [rootTotal, pow_two] using h

private theorem antipodal_count {P : ℕ} (hP : 2 ≤ P) (x : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    ((((nodes P).filter fun b => 1/2-u < circleDistance x (phase b)).card : ℝ)) ≤
      2+8*(P:ℝ)*u := by
  have hPR : (0:ℝ)<P := by exact_mod_cast (show 0<P by omega)
  let δ : ℝ := 1/(2*(P:ℝ))
  have hδ : 0<δ := by dsimp [δ]; positivity
  have h := antipodal_packing (nodes P) phase x hδ hu
    (fun a ha b hb hn => (node_separation ha hb hn).trans (min_le_left _ _))
  let n : ℝ := (((nodes P).filter fun b => 1/2-u < circleDistance x (phase b)).card : ℝ)
  change n*δ ≤ 2*δ+4*u at h
  change n ≤ _
  calc
    n = (n*δ)*(2*(P:ℝ)) := by dsimp [δ]; field_simp
    _ ≤ (2*δ+4*u)*(2*(P:ℝ)) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by dsimp [δ]; field_simp; ring

theorem tail_bounds {P : ℕ} (hP : 2 ≤ P) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ tailMass P u ∧ tailMass P u ≤ (4*(P:ℝ)*Real.log 2)*
      ((2+8*(P:ℝ)*u)*Real.log (2*(P:ℝ))) := by
  have hPR : (2:ℝ) ≤ P := by exact_mod_cast hP
  have hl : 0 ≤ Real.log (2*(P:ℝ)) := Real.log_nonneg (by linarith)
  refine ⟨Finset.sum_nonneg fun i hi => mul_nonneg (coefficient_nonneg hi) (by split <;> norm_num),?_⟩
  apply pair_bound P (fun a b => if 1/2-u < circleDistance (phase a) (phase b) then 1 else 0)
    (by positivity) (by intros; split <;> norm_num)
  intro a _
  let Q := (nodes P).filter fun b => 1/2-u < circleDistance (phase a) (phase b)
  calc
    _ = ∑ b ∈ Q, weight b.1 := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro b _
      split <;> simp_all
    _ ≤ ∑ _b ∈ Q, Real.log (2*(P:ℝ)) := Finset.sum_le_sum fun b hb =>
      wt_upper (mem_node.mp (Finset.mem_filter.mp hb).1).1
    _ = (Q.card : ℝ)*Real.log (2*(P:ℝ)) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (antipodal_count hP (phase a) hu) hl

private theorem shortRadius_lower {x : ℝ} (hx : 1 < x) : 2 ≤ 3*x*shortRadius x := by
  have hx' : 0 < x := by linarith
  have hl := Real.log_pos hx
  have hub := Real.log_le_rpow_div hx'.le (by norm_num : (0 : ℝ) < 2/3)
  have he : x*x^(-(1:ℝ)/3) = x^(2/3:ℝ) := by
    calc
      _ = x^(1:ℝ)*x^(-(1:ℝ)/3) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hx']; norm_num
  unfold shortRadius
  rw [← mul_div_assoc, (le_div_iff₀ hl), mul_assoc, he]
  linarith

/-- At either end of the half circle, the signed discrepancy shares a uniform
bound of size P² log(P) T for all displacements at most T. -/
theorem endpoint_discrepancies {P : ℕ} (hP : 2 ≤ P) {u : ℝ} (hu : 0 ≤ u) (huT : u ≤ shortRadius P) :
    |rootDiscrepancy P u| ≤ 96*(P:ℝ)^2*Real.log P*shortRadius P ∧
    |rootDiscrepancy P (1/2-u)| ≤ 96*(P:ℝ)^2*Real.log P*shortRadius P := by
  let x : ℝ := P
  let T := shortRadius x
  have h2 : 2 ≤ x := by dsimp [x]; exact_mod_cast hP
  have hx : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog2 : 0 ≤ Real.log (2:ℝ) := Real.log_nonneg (by norm_num)
  have hlog2x : 0 ≤ Real.log (2*x) := Real.log_nonneg (by linarith)
  have hlog2le : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hlog2P : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) h2
  have hlog2P' : Real.log (2*x) ≤ 2*Real.log x := by rw [Real.log_mul (by norm_num) hx.ne']; linarith
  have hu' : u ≤ T := huT
  have hT : 0 ≤ T := hu.trans hu'
  have hscale : 2 ≤ 3*x*T := shortRadius_lower (by linarith)
  obtain ⟨hW0,hW⟩ := rootTotal_bounds P
  have hsquare : Real.log 2 * Real.log 2 ≤ Real.log x := by
    calc
      _ ≤ 1 * Real.log x := mul_le_mul hlog2le hlog2P hlog2 (by norm_num)
      _ = _ := one_mul _
  have hbackground : 2*u*rootTotal P ≤ 32*x^2*Real.log x*T := by
    calc
      _ ≤ 2*T*(4*x*Real.log 2)^2 := mul_le_mul (by linarith) hW hW0 (by positivity)
      _ = (32*x^2*T)*(Real.log 2*Real.log 2) := by ring
      _ ≤ (32*x^2*T)*Real.log x := mul_le_mul_of_nonneg_left hsquare (by positivity)
      _ = _ := by ring
  have hnear : actualMass P u ≤ 32*x^2*Real.log x*T := by
    calc
      _ ≤ 16*Real.log 2*x^2*Real.log (2*x)*u := actual_upper hP hu
      _ ≤ 16*1*x^2*(2*Real.log x)*T := by gcongr
      _ = _ := by ring
  have hcount : 2+8*x*u ≤ 11*x*T := by
    linarith [mul_le_mul_of_nonneg_left hu' (by positivity : 0 ≤ 8*x)]
  obtain ⟨hfar0,hfar⟩ := tail_bounds hP hu
  have htail : tailMass P u ≤ 88*x^2*Real.log x*T := by
    calc
      _ ≤ (4*x*Real.log 2)*((2+8*x*u)*Real.log (2*x)) := hfar
      _ ≤ (4*x*1)*((11*x*T)*(2*Real.log x)) := by gcongr
      _ = _ := by ring
  have hsmall : 0 ≤ x^2*Real.log x*T := by positivity
  have hmodel : 0 ≤ 2*u*rootTotal P := by positivity
  change |rootDiscrepancy P u| ≤ 96*x^2*Real.log x*T ∧
    |rootDiscrepancy P (1/2-u)| ≤ 96*x^2*Real.log x*T
  rw [discrepancy_from_zero, discrepancy_from_half]
  exact ⟨abs_le.mpr ⟨by linarith [actual_nonneg P u],by linarith⟩,
    abs_le.mpr ⟨by linarith,by linarith⟩⟩

end QuadraticPrimeRootEndpoints

end

section

open Finset MeasureTheory
open QuadraticPrimeRootShortIntegral QuadraticPrimeRootFrozen QuadraticPrimeRootOctave
open QuadraticPrimeRootStieltjes QuadraticPrimeRootEndpointGeometry QuadraticPrimeRootEndpoints

namespace QuadraticPrimeRootTrimmedOctave

private theorem endpoint_majorant (F K : ℝ → ℝ) {A B T : ℝ}
    (hA : 0 ≤ A) (hT : 0 ≤ T)
    (hF : ∀ u ∈ Set.Icc (0:ℝ) T, |F u| ≤ A*T)
    (hK : ∀ u ∈ Set.Icc (0:ℝ) T, |K u| ≤ B*u) :
    (∫ u in (0:ℝ)..T, |F u*K u|) ≤ A*B*T^3/2 := by
  let M := A*T*B
  have hc : Continuous (fun u : ℝ => M*u) := by fun_prop
  have hi : ‖∫ u in (0:ℝ)..T, |F u*K u|‖ ≤ ∫ u in (0:ℝ)..T, M*u := by
    apply intervalIntegral.norm_integral_le_of_norm_le hT _ (hc.intervalIntegrable _ _)
    apply Filter.Eventually.of_forall
    intro u hu
    have hmem : u ∈ Set.Icc (0:ℝ) T := ⟨hu.1.le,hu.2⟩
    rw [Real.norm_eq_abs,abs_abs,abs_mul]
    exact (mul_le_mul (hF u hmem) (hK u hmem) (abs_nonneg _) (mul_nonneg hA hT)).trans_eq
      (by dsimp [M]; ring)
  rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, integral_id] at hi
  calc
    _ ≤ _ := (le_abs_self _).trans hi
    _ = A*B*T^3/2 := by dsimp [M]; ring

/-- The short-radius half arcs are disjoint from P=128 onward. -/
theorem radius_within_half {P : ℕ} (hP : 128 ≤ P) :
    0 ≤ shortRadius P ∧ shortRadius P ≤ 1/2 - shortRadius P := by
  obtain ⟨hT, hH⟩ := radius_within_frozen (P := P) (by omega)
  have hm : 4 ≤ frequencyCutoff P := by
    unfold frequencyCutoff
    apply Nat.le_sqrt.mpr
    apply Nat.le_sqrt.mpr
    omega
  have hfour : (4:ℝ) ≤ frequencyCutoff P := by exact_mod_cast hm
  have hr : (frequencyCutoff P : ℝ)⁻¹ ≤ 1/4 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hfour
  exact ⟨hT, by linarith⟩

/-- Either discarded endpoint costs at most 4608 times the original budget. -/
theorem endpoint_integrals {P : ℕ} (hP : 2 ≤ P) :
    let T := shortRadius P
    let H := frequencyCutoff P
    (∫ t in (0:ℝ)..T, |rootDiscrepancy P t*octaveKernelPrime H t|) ≤
        4608*(P:ℝ)^(7/4:ℝ)/(Real.log P)^2 ∧
    (∫ t in ((1/2:ℝ)-T)..(1/2:ℝ), |rootDiscrepancy P t*octaveKernelPrime H t|) ≤
        4608*(P:ℝ)^(7/4:ℝ)/(Real.log P)^2 := by
  let x : ℝ := P
  let T := shortRadius x
  let H := frequencyCutoff P
  let A := 96*x^2*Real.log x
  let B := 4*Real.pi^2*(H:ℝ)^3
  have h2 : 2 ≤ x := by dsimp [x]; exact_mod_cast hP
  have hx : 0 < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hT : 0 ≤ T := div_nonneg (Real.rpow_nonneg hx.le _) hl.le
  have hb : A*B*T^3/2 ≤ 4608*x^(7/4:ℝ)/(Real.log x)^2 := by
    calc
      _ = (9/2:ℝ)*shortBudget H (32*x^2*Real.log x) T := by unfold shortBudget; dsimp [A,B]; ring
      _ ≤ (9/2:ℝ)*(1024*x^(7/4:ℝ)/(Real.log x)^2) :=
        mul_le_mul_of_nonneg_left (shortBudget_scaled hP) (by norm_num)
      _ = _ := by ring
  have h0 := endpoint_majorant (rootDiscrepancy P) (octaveKernelPrime H) (A := A) (B := B) hA hT
    (fun u hu => (endpoint_discrepancies hP hu.1 hu.2).1)
    (fun u hu => octaveKernelPrime_abs H hu.1)
  have h1 := endpoint_majorant (fun u => rootDiscrepancy P (1/2-u))
    (fun u => octaveKernelPrime H (1/2-u)) (A := A) (B := B) hA hT
    (fun u hu => (endpoint_discrepancies hP hu.1 hu.2).2)
    (fun u hu => derivative_at_antipode H hu.1)
  have hchange := intervalIntegral.integral_comp_sub_left
    (a := (0:ℝ)) (b := T) (fun t => |rootDiscrepancy P t*octaveKernelPrime H t|) (1/2:ℝ)
  rw [sub_zero] at hchange
  exact ⟨h0.trans hb, hchange.symm.le.trans (h1.trans hb)⟩

noncomputable def retained (P : ℕ) : ℝ :=
  -(∫ t in shortRadius P..((1/2:ℝ)-shortRadius P),
      rootDiscrepancy P t * octaveKernelPrime (frequencyCutoff P) t)

/-- The absolute cost of trimming both ends of the exact Stieltjes identity. -/
theorem offDiagonal_trim {P : ℕ} (hP : 2 ≤ P) :
    |offDiagonal P - retained P| ≤ 9216*(P:ℝ)^(7/4:ℝ)/(Real.log P)^2 := by
  let T := shortRadius P
  let g := fun t : ℝ => rootDiscrepancy P t*octaveKernelPrime (frequencyCutoff P) t
  let M := 4608*(P:ℝ)^(7/4:ℝ)/(Real.log P)^2
  have hP1 : (1:ℝ) < P := by exact_mod_cast (show 1 < P by omega)
  have hT : 0 ≤ T := div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg P) _) (Real.log_pos hP1).le
  obtain ⟨hA,hB⟩ := endpoint_integrals hP
  have hl : |∫ t in (0:ℝ)..T, g t| ≤ M :=
    (intervalIntegral.abs_integral_le_integral_abs hT).trans hA
  have hr : |∫ t in ((1/2:ℝ)-T)..(1/2:ℝ), g t| ≤ M :=
    (intervalIntegral.abs_integral_le_integral_abs (by linarith : (1/2:ℝ)-T ≤ 1/2)).trans hB
  have hi (a b : ℝ) : IntervalIntegrable g volume a b := weighted_kernel_integrable P a b
  have hadd : (∫ t in (0:ℝ)..(1/2:ℝ), g t) =
      ((∫ t in (0:ℝ)..T, g t)+(∫ t in T..((1/2:ℝ)-T),g t))+
        ∫ t in ((1/2:ℝ)-T)..(1/2:ℝ),g t := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _),
      intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]
  rw [offDiagonal_eq_stieltjes]
  change |-(∫ t in (0:ℝ)..(1/2:ℝ),g t)- (-(∫ t in T..((1/2:ℝ)-T),g t))| ≤ _
  rw [hadd]
  calc
    _ = |-(∫ t in (0:ℝ)..T,g t) - (∫ t in ((1/2:ℝ)-T)..(1/2:ℝ),g t)| := by congr 1; ring
    _ ≤ |-(∫ t in (0:ℝ)..T,g t)| + |∫ t in ((1/2:ℝ)-T)..(1/2:ℝ),g t| := abs_sub _ _
    _ ≤ M + M := by rw [abs_neg]; exact add_le_add hl hr
    _ = _ := by dsimp [M]; ring

/-- The exact, frozen off-diagonal target is equivalent to the retained signed
integral with the same power and logarithmic budget. -/
theorem frozen_offDiagonal_iff_retained : frozenUpperOctaveOffDiagonal ↔ hasBudget retained := by
  change hasBudget offDiagonal ↔ hasBudget retained
  constructor
  · rintro ⟨C,hC,P₀,h₀,h⟩
    refine ⟨C+9216,by linarith,P₀,h₀,fun P hp => ?_⟩
    have he := (abs_le.mp (offDiagonal_trim (P := P) (by omega))).1
    rw [add_mul,add_div]
    linarith [h P hp]
  · rintro ⟨C,hC,P₀,h₀,h⟩
    refine ⟨C+9216,by linarith,P₀,h₀,fun P hp => ?_⟩
    have he := (abs_le.mp (offDiagonal_trim (P := P) (by omega))).2
    rw [add_mul,add_div]
    linarith [h P hp]

theorem upperOctave_iff_retained : frozenUpperOctave ↔ hasBudget retained :=
  frozen_upper_octave_iff_off_diagonal.trans frozen_offDiagonal_iff_retained

end QuadraticPrimeRootTrimmedOctave

end
