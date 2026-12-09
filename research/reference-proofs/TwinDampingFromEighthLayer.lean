import Mathlib
import Conjectures.Goldbach.KcOmegaSieveBeyondPb.Hardy

/-!
# Two shifted-prime damping estimates from the eighth squarefree layer

`frozen_damping_of_registered_lower` derives the two registered RED-B damping
statements from the Karalis–Cleveland fixed-shift lower bound. Its sole hypothesis
is the frozen proposition `L-goldbach-kc-omega-shift2-lower-j8`; only its case
`j = 8` is used. Both conclusions hold independently of the finite-twin hypothesis
in their statements.

For `A = X / (log X)^2` and `L = log (log (X + 16))`, the square mean of the
Möbius damping polynomial on `[0,1]` is bounded below by a constant times
`(A / L)^2`. A shifted Legendre moment isolates the degree-eight coefficient on
a fixed subinterval. The project's `KcSieve.hardy` gives a uniform bound on
the normalized factorial tail.
-/

section

namespace TwinDampingProjection

/-- Frozen statement of `L-twin-primes-red-b-mean-square-damping`. -/
noncomputable def FrozenMeanSquare : Prop := by
  classical
  exact
    (∃ B : ℕ, ∀ p>B, Nat.Prime p → ¬Nat.Prime (p+2)) →
      ∃ c : ℝ, 0<c ∧ ∃ X₀ : ℕ, 16≤X₀ ∧ ∀ X≥X₀,
        let L := Real.log (Real.log ((X : ℝ)+16))
        let S := fun u : ℝ => ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime,
          (ArithmeticFunction.moebius (p+2) : ℝ)*(u/L)^ArithmeticFunction.cardFactors (p+2)
        (c*(X : ℝ)/((Real.log X)^2*L^2*Real.log (L+2)))^2 ≤ ∫ u in (0:ℝ)..1, (S u)^2

/-- Frozen statement of `L-twin-primes-red-b-finite-twins-damped-curvature`. -/
noncomputable def FrozenCurvature : Prop := by
  classical
  exact
    (∃ B : ℕ, ∀ p>B, Nat.Prime p → ¬Nat.Prime (p+2)) →
      ∃ c : ℝ, 0<c ∧ ∃ X₀ : ℕ, 16≤X₀ ∧ ∀ X≥X₀,
        let L := Real.log (Real.log ((X : ℝ)+16))
        ∃ t : ℝ, 0≤t ∧ t≤1/L ∧
          c*(X : ℝ)/((Real.log (X : ℝ))^2*L^2) ≤
            |∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime,
              (ArithmeticFunction.moebius (p+2) : ℝ)*t^ArithmeticFunction.cardFactors (p+2)|

/-- Frozen statement of `L-goldbach-kc-omega-shift2-lower-j8`. -/
noncomputable def FrozenKcEight : Prop := by
  classical
  exact
    let C₂ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1
    ∀ j : ℕ, 8 ≤ j → ∃ c : ℝ, 0 < c ∧ ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
      c * (x:ℝ) * (Real.log (Real.log (x:ℝ)))^(j-1) / (Real.log (x:ℝ))^2 ≤
        (((Finset.range (x+1)).filter (fun p => Nat.Prime p ∧ Squarefree (p+2) ∧ (p+2).primeFactors.card = j)).card : ℝ)

end TwinDampingProjection

end

section

open Finset MeasureTheory

namespace TwinDampingProjection

/-- Coefficients of the shifted Legendre polynomial of degree eight. -/
private def coeff : Fin 9 → ℝ :=
  ![1, -72, 1260, -9240, 34650, -72072, 84084, -51480, 12870]

def testPoly (x : ℝ) : ℝ := ∑ k : Fin 9, coeff k * x ^ (k : ℕ)

noncomputable def moment (j : ℕ) : ℝ := ∑ k : Fin 9, coeff k / ((j : ℝ) + (k : ℕ) + 1)

theorem moment_lt_eight {j : ℕ} (hj : j < 8) : moment j = 0 := by
  interval_cases j <;> norm_num [moment, coeff, Fin.sum_univ_succ]

theorem moment_eight : moment 8 = 1 / 218790 := by
  norm_num [moment, coeff, Fin.sum_univ_succ]

private theorem coeff_sum_abs : ∑ k : Fin 9, |coeff k| = 265729 := by
  norm_num [coeff, Fin.sum_univ_succ]

theorem abs_moment_le (j : ℕ) : |moment j| ≤ 265729 := by
  unfold moment
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← coeff_sum_abs]
  apply sum_le_sum
  intro k _
  rw [abs_div, abs_of_pos (by positivity : 0 < (j : ℝ) + (k : ℕ) + 1)]
  apply div_le_self (abs_nonneg _)
  have hj : (0 : ℝ) ≤ (j : ℝ) := by positivity
  have hk : (0 : ℝ) ≤ ((k : ℕ) : ℝ) := by positivity
  linarith

theorem integral_test_monomial (j : ℕ) :
    (∫ x in (0 : ℝ)..1, x ^ j * testPoly x) = moment j := by
  simp only [testPoly, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum (fun k _ =>
    (by fun_prop : Continuous fun x : ℝ => x ^ j * (coeff k * x ^ (k : ℕ))).intervalIntegrable _ _)]
  unfold moment
  refine sum_congr rfl fun k _ => ?_
  have he : (fun x : ℝ => x ^ j * (coeff k * x ^ (k : ℕ))) =
      (fun x : ℝ => coeff k * x ^ (j + (k : ℕ))) := by
    funext x
    rw [pow_add]
    ring
  rw [he, intervalIntegral.integral_const_mul, integral_pow]
  simp [Nat.cast_add, div_eq_mul_inv]

/-- The term of degree eight is the first to survive projection. The full
coefficient mass controls the higher-order remainder uniformly in the degree. -/
theorem projection_error (s : Finset ℕ) (a : ℕ → ℝ) (h8 : 8 ∈ s)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    |(∑ j ∈ s, a j * t ^ j * moment j) - a 8 * t ^ 8 / 218790| ≤
      (∑ j ∈ s, |a j|) * (t ^ 9 * 265729) := by
  let f := fun j : ℕ => a j * t ^ j * moment j
  have h8v : f 8 = a 8 * t ^ 8 / 218790 := by simp [f, moment_eight, div_eq_mul_inv]
  change |s.sum f - _| ≤ _
  rw [← h8v, ← s.sum_erase_add f h8, add_sub_cancel_right]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ s.erase 8, |a j| * (t ^ 9 * 265729) := by
      apply sum_le_sum
      intro j hj
      by_cases hsmall : j < 8
      · simp only [f, moment_lt_eight hsmall, mul_zero, abs_zero]
        positivity
      · have hne : j ≠ 8 := (mem_erase.mp hj).1
        have hpow : t ^ j ≤ t ^ 9 := pow_le_pow_of_le_one ht ht' (by omega)
        simp only [f, abs_mul, abs_pow, abs_of_nonneg ht, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact mul_le_mul hpow (abs_moment_le j) (abs_nonneg _) (pow_nonneg ht _)
    _ = (∑ j ∈ s.erase 8, |a j|) * (t ^ 9 * 265729) := (sum_mul ..).symm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact sum_le_sum_of_subset_of_nonneg (erase_subset ..) (by intros; positivity)

def dampedPoly (s : Finset ℕ) (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ j ∈ s, a j * x ^ j

theorem integral_project (s : Finset ℕ) (a : ℕ → ℝ) (t : ℝ) :
    (∫ x in (0 : ℝ)..1, dampedPoly s a (t * x) * testPoly x) =
      ∑ j ∈ s, a j * t ^ j * moment j := by
  have hterm (j : ℕ) : (fun x : ℝ => a j * (t * x)^j * testPoly x) =
      fun x : ℝ => (a j * t ^ j) * (x ^ j * testPoly x) := by
    funext x
    rw [mul_pow]
    ring
  have hc : Continuous testPoly := by unfold testPoly; fun_prop
  simp only [dampedPoly, Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum (fun j _ =>
    (by fun_prop : Continuous fun x : ℝ => a j * (t * x)^j * testPoly x).intervalIntegrable _ _)]
  refine sum_congr rfl fun j _ => ?_
  rw [hterm, intervalIntegral.integral_const_mul, integral_test_monomial]

end TwinDampingProjection

end

section

open Finset MeasureTheory Filter

namespace TwinDampingProjection

private theorem cont_damped (s : Finset ℕ) (a : ℕ → ℝ) :
    Continuous (dampedPoly s a) := by
  unfold dampedPoly
  fun_prop

private theorem cont_test : Continuous testPoly := by
  unfold testPoly
  fun_prop

/-- On the unit interval a fixed nonzero moment forces a positive square mean.
The constants come only from the fixed test polynomial. -/
private theorem energy_from_test (f : ℝ → ℝ) (hf : Continuous f) {d : ℝ} (hd : 0 < d)
    (h : d ≤ ∫ x in (0 : ℝ)..1, f x * testPoly x) :
    d ^ 2 / (1 + ∫ x in (0 : ℝ)..1, (testPoly x)^2) ≤
      ∫ x in (0 : ℝ)..1, (f x)^2 := by
  have hcTest := cont_test
  let B := 1 + ∫ x in (0 : ℝ)..1, (testPoly x)^2
  have hq := intervalIntegral.integral_nonneg_of_forall (a := (0 : ℝ)) (b := 1)
    (by norm_num) (μ := volume) (fun x => sq_nonneg (testPoly x))
  have hB : 0 < B := by dsimp [B]; linarith
  let t := d / B
  have ht : 0 < t := div_pos hd hB
  have hsq : (∫ x in (0 : ℝ)..1, 2 * t * (f x * testPoly x)) ≤
      ∫ x in (0 : ℝ)..1, (f x)^2 + t^2 * (testPoly x)^2 := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      ((by fun_prop : Continuous fun x => 2*t*(f x*testPoly x)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun x => (f x)^2+t^2*(testPoly x)^2).intervalIntegrable _ _)
    intro x _
    nlinarith [sq_nonneg (f x - t * testPoly x)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    ((by fun_prop : Continuous fun x => (f x)^2).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun x => t^2 * (testPoly x)^2).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at hsq
  have hI := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*t by positivity)
  have hq' : (∫ x in (0 : ℝ)..1, (testPoly x)^2) ≤ B := by dsimp [B]; linarith
  have hright := mul_le_mul_of_nonneg_left hq' (sq_nonneg t)
  have hcancel : t ^ 2 * B = t*d := by
    dsimp [t]
    field_simp [hB.ne']
  change d ^ 2 / B ≤ _
  have htarget : d ^ 2 / B = t*d := by dsimp [t]; ring
  rw [htarget]
  linarith

/-- Any real polynomial with a uniformly positive eighth coefficient and
bounded absolute coefficient sum has uniformly positive square mean. -/
theorem uniform_fixed_layer_floor (c M : ℝ) (hc : 0 < c) (hM : 0 < M) :
    ∃ η : ℝ, 0 < η ∧ ∀ (s : Finset ℕ) (a : ℕ → ℝ), 8 ∈ s →
      c ≤ a 8 → (∑ j ∈ s, |a j|) ≤ M →
      η ≤ ∫ u in (0 : ℝ)..1, (dampedPoly s a u)^2 := by
  let t := min 1 (c / (2 * 218790 * (265729 * M)))
  have ht : 0 < t := lt_min (by norm_num) (by positivity)
  have ht' : t ≤ 1 := min_le_left _ _
  have htB : t * (2 * 218790 * (265729*M)) ≤ c :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let d := c * t^8 / (2*218790)
  have hd : 0 < d := by dsimp [d]; positivity
  let B := 1 + ∫ x in (0 : ℝ)..1, (testPoly x)^2
  have htest := intervalIntegral.integral_nonneg_of_forall (a := (0 : ℝ)) (b := 1)
    (by norm_num) (μ := volume) (fun x => sq_nonneg (testPoly x))
  have hB : 0 < B := by dsimp [B]; linarith
  refine ⟨t * (d^2/B), by positivity, ?_⟩
  intro s a h8 hcoef hmass
  have hE := projection_error s a h8 ht.le ht'
  have hsmall : (∑ j ∈ s, |a j|) * (t ^ 9 * 265729) ≤ d := by
    refine (mul_le_mul_of_nonneg_right hmass (by positivity)).trans ?_
    have hmul := mul_le_mul_of_nonneg_right htB (pow_nonneg ht.le 8)
    dsimp [d]
    nlinarith
  have hbase : 2*d ≤ a 8*t^8/218790 := by
    have hv := mul_le_mul_of_nonneg_right hcoef (pow_nonneg ht.le 8)
    dsimp [d]
    linarith
  have hproj : d ≤ ∫ x in (0 : ℝ)..1, dampedPoly s a (t*x) * testPoly x := by
    rw [integral_project]
    linarith [(abs_le.mp (hE.trans hsmall)).1]
  have henergy := energy_from_test (fun x => dampedPoly s a (t*x))
    ((cont_damped s a).comp (continuous_const.mul continuous_id)) hd hproj
  have hscale := intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
    (fun x => (dampedPoly s a x)^2) t
  simp only [smul_eq_mul, mul_zero, mul_one] at hscale
  calc
    t * (d^2/B) ≤ t * ∫ x in (0 : ℝ)..1, (dampedPoly s a (t*x))^2 :=
      mul_le_mul_of_nonneg_left henergy ht.le
    _ = ∫ x in (0 : ℝ)..t, (dampedPoly s a x)^2 := hscale
    _ ≤ ∫ x in (0 : ℝ)..1, (dampedPoly s a x)^2 :=
      intervalIntegral.integral_mono_interval le_rfl ht.le ht'
        (Eventually.of_forall (fun x => sq_nonneg (dampedPoly s a x)))
        (((cont_damped s a).pow 2).intervalIntegrable _ _)

end TwinDampingProjection

end

section

open Finset ArithmeticFunction

namespace TwinDampingProjection

noncomputable def squarePrimes (X : ℕ) : Finset ℕ := by
  classical
  exact ((Icc 1 X).filter Nat.Prime).filter (fun p => Squarefree (p+2))

def factorCount (p : ℕ) : ℕ := cardFactors (p+2)

noncomputable def layerCount (X j : ℕ) : ℕ :=
  ((squarePrimes X).filter (fun p => factorCount p = j)).card

noncomputable def maxLayer (X : ℕ) : ℕ := max 8 ((squarePrimes X).sup factorCount)

noncomputable def normalizedCoeff (X : ℕ) (A L : ℝ) (j : ℕ) : ℝ :=
  (-1 : ℝ)^j * layerCount X j / (A * L^(j-1))

theorem layer_zero (X : ℕ) : layerCount X 0 = 0 := by
  classical
  unfold layerCount
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  intro p _ he
  obtain h | h := cardFactors_eq_zero_iff_eq_zero_or_one.mp he
  all_goals omega

theorem layer_eq_distinct (X j : ℕ) : layerCount X j =
    ((range (X+1)).filter (fun p =>
      p.Prime ∧ Squarefree (p+2) ∧ (p+2).primeFactors.card = j)).card := by
  classical
  unfold layerCount
  apply congrArg Finset.card
  ext p
  simp only [squarePrimes, mem_filter, mem_Icc, mem_range]
  constructor
  · rintro ⟨⟨⟨⟨_,hX⟩,hp⟩,hsq⟩,hdeg⟩
    have hu := (cardDistinctFactors_eq_cardFactors_iff_squarefree (n := p+2) (by omega)).mpr hsq
    rw [cardDistinctFactors_eq_card_primeFactors] at hu
    exact ⟨by omega, hp, hsq, hu.trans hdeg⟩
  · rintro ⟨hX,hp,hsq,hdeg⟩
    have hu := (cardDistinctFactors_eq_cardFactors_iff_squarefree (n := p+2) (by omega)).mpr hsq
    rw [cardDistinctFactors_eq_card_primeFactors] at hu
    have := hp.two_le
    exact ⟨⟨⟨⟨by omega,by omega⟩,hp⟩,hsq⟩,hu.symm.trans hdeg⟩

theorem normalized_eight (X : ℕ) (A L c : ℝ) (hA : 0 < A) (hL : 0 < L)
    (h : c * (A * L^7) ≤ (layerCount X 8 : ℝ)) :
    c ≤ normalizedCoeff X A L 8 := by
  unfold normalizedCoeff
  norm_num
  exact (le_div_iff₀ (by positivity)).2 h

/-- The Hardy--Ramanujan upper estimate for squarefree shifted primes gives
a total coefficient bound independent of X, including the entire high tail. -/
theorem normalized_mass (X : ℕ) (A L K : ℝ) (hA : 0 < A) (hL : 0 < L) (hK : 0 < K)
    (hFord : ∀ j : ℕ, 1 ≤ j → (layerCount X j : ℝ) ≤
      K * A * (2 * L)^(j-1) / (j-1).factorial) :
    (∑ j ∈ range (maxLayer X + 1), |normalizedCoeff X A L j|) ≤ K * Real.exp 2 := by
  have hcoef (j : ℕ) : |normalizedCoeff X A L (j+1)| ≤ K * ((2:ℝ)^j / j.factorial) := by
    have h := hFord (j+1) (by omega)
    simp only [Nat.add_sub_cancel, mul_pow] at h
    simp only [normalizedCoeff, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (layerCount X (j+1))), one_mul, Nat.add_sub_cancel, abs_of_pos hA, abs_of_pos hL]
    apply (div_le_iff₀ (by positivity)).mpr
    convert h using 1
    ring
  have hzero : |normalizedCoeff X A L 0| = 0 := by simp [normalizedCoeff, layer_zero]
  rw [sum_range_succ', hzero, add_zero]
  calc
    _ ≤ ∑ j ∈ range (maxLayer X), K*((2:ℝ)^j / j.factorial) := sum_le_sum fun j _ => hcoef j
    _ = K * ∑ j ∈ range (maxLayer X), (2:ℝ)^j / j.factorial := (mul_sum ..).symm
    _ ≤ K * Real.exp 2 := mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (by norm_num) _) hK.le

/-- Exact finite partition of the signed sum into squarefree prime-factor layers. -/
theorem signed_prime_layers (X : ℕ) (u : ℝ) :
    (∑ p ∈ (Icc 1 X).filter Nat.Prime, (moebius (p+2) : ℝ) * u^(cardFactors (p+2))) =
    ∑ j ∈ range (maxLayer X + 1), (layerCount X j : ℝ) * ((-1 : ℝ)^j * u^j) := by
  classical
  have hm (p : ℕ) : (moebius (p+2) : ℝ) * u^(cardFactors (p+2)) =
      if Squarefree (p+2) then (-1 : ℝ)^(factorCount p) * u^(factorCount p) else 0 := by
    by_cases hp : Squarefree (p+2)
    · simp [hp, factorCount]
    · simp [hp]
  simp_rw [hm]
  rw [← sum_filter]
  change (∑ p ∈ squarePrimes X, (-1 : ℝ)^(factorCount p) * u^(factorCount p)) = _
  have hs (p : ℕ) (hp : p ∈ squarePrimes X) : factorCount p ∈ range (maxLayer X + 1) := by
    have h := le_sup (s := squarePrimes X) (f := factorCount) hp
    exact mem_range.mpr (Nat.lt_succ_of_le (h.trans (le_max_right ..)))
  rw [← sum_fiberwise_of_maps_to' hs (fun j => (-1 : ℝ)^j * u^j)]
  simp [layerCount, nsmul_eq_mul]

theorem signed_normalization (X : ℕ) (A L u : ℝ) (hA : 0 < A) (hL : 0 < L) :
    (∑ p ∈ (Icc 1 X).filter Nat.Prime, (moebius (p+2) : ℝ) * (u/L)^(cardFactors (p+2))) =
      (A / L) * ∑ j ∈ range (maxLayer X + 1), normalizedCoeff X A L j * u^j := by
  rw [signed_prime_layers, mul_sum]
  apply sum_congr rfl
  intro j _
  cases j with
  | zero => simp [layer_zero, normalizedCoeff]
  | succ k =>
    simp only [normalizedCoeff, Nat.succ_sub_one, div_pow, pow_succ]
    field_simp [hA.ne',hL.ne']

end TwinDampingProjection

end

section

open Finset Filter MeasureTheory ArithmeticFunction Set

namespace TwinDampingProjection

noncomputable def logScale (X : ℕ) : ℝ := Real.log (Real.log ((X : ℝ) + 16))

noncomputable def primeScale (X : ℕ) : ℝ := (X : ℝ) / (Real.log (X : ℝ))^2

noncomputable def primePolynomial (X : ℕ) (u : ℝ) : ℝ := by
  classical
  exact ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime,
    (moebius (p+2) : ℝ) * (u / logScale X)^(cardFactors (p+2))

/-- The uniform Hardy--Ramanujan upper envelope, in a normalization that is
weaker than Ford's estimate and sufficient for all the coefficients together. -/
def FordUpper : Prop := ∃ K : ℝ, 0 < K ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ j : ℕ, 1 ≤ j →
  (layerCount X j : ℝ) ≤ K * primeScale X * (2 * logScale X)^(j-1) / (j-1).factorial

theorem parameter_bounds : ∀ᶠ X : ℕ in atTop,
    16 ≤ X ∧ 0 < primeScale X ∧ 1 ≤ logScale X ∧
    1 ≤ Real.log (logScale X+2) ∧ logScale X ≤ 2 * Real.log (Real.log (X : ℝ)) := by
  have ht : Tendsto (fun x : ℕ => (x : ℝ) + 16) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hL : Tendsto logScale atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp ht)
  have hlogL : Tendsto (fun x : ℕ => Real.log (logScale x + 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ _ hL)
  have hL0 : Tendsto (fun x : ℕ => Real.log (Real.log (x : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop (16 : ℕ), hL.eventually_ge_atTop 1,
    hlogL.eventually_ge_atTop 1, hL0.eventually_ge_atTop (Real.log 2)] with X h16 hL hlogL hL0
  have hx : (16 : ℝ) ≤ X := by exact_mod_cast h16
  have hx1 : (1 : ℝ) < X := by linarith
  have hp := Real.log_pos hx1
  have hx16 : (1 : ℝ) < X+16 := by linarith
  have h1 : Real.log ((X : ℝ)+16) ≤ 2 * Real.log (X : ℝ) := by
    calc
      _ ≤ Real.log ((X : ℝ)^2) := Real.log_le_log (by linarith) (by
        nlinarith [sq_nonneg ((X : ℝ) - 10)])
      _ = _ := by rw [Real.log_pow]; norm_num
  have h2 : logScale X ≤ Real.log (2 * Real.log (X : ℝ)) :=
    Real.log_le_log (Real.log_pos hx16) h1
  rw [Real.log_mul (by norm_num) hp.ne'] at h2
  refine ⟨h16, ?_, hL, hlogL, by linarith⟩
  unfold primeScale
  positivity

private theorem kc_lower (hk : FrozenKcEight) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
    c * (primeScale X * (logScale X)^7) ≤ (layerCount X 8 : ℝ) := by
  obtain ⟨k, hkpos, N, h⟩ := hk 8 (by decide)
  refine ⟨k / 2^7, by positivity, ?_⟩
  filter_upwards [parameter_bounds, eventually_ge_atTop N] with X hX hN
  obtain ⟨_,hA, hl, _, hcomp⟩ := hX
  have hpow := pow_le_pow_left₀ (by linarith : 0 ≤ logScale X) hcomp 7
  have hscale := mul_le_mul_of_nonneg_left hpow (show 0 ≤ k * primeScale X by positivity)
  have hraw := h X hN
  rw [← layer_eq_distinct] at hraw
  have hraw' : k * primeScale X * (Real.log (Real.log (X : ℝ)))^7 ≤ (layerCount X 8 : ℝ) := by
    convert hraw using 1
    norm_num [primeScale]
    ring
  nlinarith

/-- The two arithmetic inputs give a square mean on the stronger scale
X / ((log X)^2 loglog(X+16)), for every sufficiently large X. -/
theorem square_mean_of_layers (hk : FrozenKcEight) (hf : FordUpper) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ X : ℕ in atTop,
      η * (primeScale X / logScale X)^2 ≤
      ∫ u in (0 : ℝ)..1, (primePolynomial X u)^2 := by
  obtain ⟨c,hc,hkc⟩ := kc_lower hk
  obtain ⟨K,hK,N,hF⟩ := hf
  obtain ⟨η,hη,hfloor⟩ := uniform_fixed_layer_floor c (K*Real.exp 2) hc (by positivity)
  refine ⟨η,hη,?_⟩
  filter_upwards [hkc, parameter_bounds, eventually_ge_atTop N] with X hlow hX hN
  obtain ⟨_,hA,hL,_,_⟩ := hX
  have hL' : 0 < logScale X := by linarith
  let s := range (maxLayer X + 1)
  let a := normalizedCoeff X (primeScale X) (logScale X)
  have h8 : 8 ∈ s := mem_range.mpr (Nat.lt_succ_of_le (le_max_left ..))
  have hcenter := normalized_eight X _ _ _ hA hL' hlow
  have hsum := normalized_mass X _ _ _ hA hL' hK (hF X hN)
  have h := hfloor s a h8 hcenter hsum
  have hfun (u : ℝ) : (primePolynomial X u)^2 =
      (primeScale X / logScale X)^2 * (dampedPoly s a u)^2 := by
    have he := signed_normalization X (primeScale X) (logScale X) u hA hL'
    change _ ^ 2 = _ ^ 2 * _ ^ 2
    rw [← mul_pow]
    exact congrArg (fun z : ℝ => z^2) he
  simp_rw [hfun, intervalIntegral.integral_const_mul]
  simpa only [mul_comm η] using mul_le_mul_of_nonneg_left h (sq_nonneg (primeScale X / logScale X))

end TwinDampingProjection

end

section

open Set Filter MeasureTheory

namespace TwinDampingProjection

private theorem mean_le_max_square {f : ℝ → ℝ} (hf : Continuous f) :
    ∃ u ∈ Icc (0 : ℝ) 1, (∫ y in (0 : ℝ)..1, (f y)^2) ≤ (f u)^2 := by
  have hc : Continuous (fun y => (f y)^2) := by fun_prop
  obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)) hc.continuousOn
  refine ⟨u, hu, ?_⟩
  have hI := intervalIntegral.integral_mono_on (μ := volume)
    (by norm_num : (0 : ℝ) ≤ 1) (hc.intervalIntegrable _ _)
    ((continuous_const : Continuous (fun _ : ℝ => (f u)^2)).intervalIntegrable 0 1)
    (fun y hy => isMaxOn_iff.mp hmax y hy)
  simpa using hI

/-- Conditional Lean reduction of both frozen damping targets to the registered
eighth-layer lower bound and Ford's uniform upper envelope. -/
theorem frozen_damping_of_layers (hk : FrozenKcEight) (hf : FordUpper) :
    FrozenMeanSquare ∧ FrozenCurvature := by
  obtain ⟨η, hη, hmean⟩ := square_mean_of_layers hk hf
  let c := min η 1
  have hc : 0 < c := lt_min hη (by norm_num)
  have hcη : c ≤ η := min_le_left _ _
  have hc1 : c ≤ 1 := min_le_right _ _
  have hc2 : c^2 ≤ η := by nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hc1)]
  have hfinal : ∀ᶠ X : ℕ in atTop,
      (c*(X : ℝ) / ((Real.log X)^2*(logScale X)^2*Real.log (logScale X+2)))^2 ≤
        (∫ u in (0 : ℝ)..1, (primePolynomial X u)^2) ∧
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 / logScale X ∧
        c*(X : ℝ) / ((Real.log X)^2*(logScale X)^2) ≤
          |∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, (ArithmeticFunction.moebius (p+2) : ℝ) *
            t ^ ArithmeticFunction.cardFactors (p+2)| := by
    filter_upwards [parameter_bounds, hmean] with X hX hs
    obtain ⟨h16,hA,hL,hlog,_⟩ := hX
    have hlogX : 0 < Real.log (X : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < X by omega))
    have hLp : 0 < logScale X := by linarith
    have hlogp : 0 < Real.log (logScale X+2) := by linarith
    let D := c * (primeScale X / logScale X)
    have hD : 0 ≤ D := by dsimp [D]; positivity
    have hdsq : D^2 ≤ ∫ u in (0 : ℝ)..1, (primePolynomial X u)^2 := by
      have h := mul_le_mul_of_nonneg_right hc2 (sq_nonneg (primeScale X/logScale X))
      dsimp [D]
      rw [mul_pow]
      exact h.trans hs
    have hcurve : c*(X : ℝ) / ((Real.log X)^2*(logScale X)^2) ≤ D := by
      calc
        _ = D / logScale X := by dsimp [D, primeScale]; field_simp [hlogX.ne',hLp.ne']
        _ ≤ D := div_le_self hD hL
    have hsquare : c*(X : ℝ) / ((Real.log X)^2*(logScale X)^2*Real.log (logScale X+2)) ≤ D := by
      calc
        _ = (c*(X : ℝ) / ((Real.log X)^2*(logScale X)^2)) / Real.log (logScale X+2) := by
          rw [div_div]
        _ ≤ c*(X : ℝ) / ((Real.log X)^2*(logScale X)^2) := div_le_self (by positivity) hlog
        _ ≤ D := hcurve
    refine ⟨((sq_le_sq₀ (by positivity) hD).mpr hsquare).trans hdsq, ?_⟩
    have hcont : Continuous (primePolynomial X) := by unfold primePolynomial; fun_prop
    obtain ⟨u,hu,hm⟩ := mean_le_max_square hcont
    have hval : D ≤ |primePolynomial X u| :=
      le_of_sq_le_sq (by simpa only [sq_abs] using hdsq.trans hm) (abs_nonneg _)
    exact ⟨u/logScale X, div_nonneg hu.1 hLp.le,
      div_le_div_of_nonneg_right hu.2 hLp.le, hcurve.trans hval⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp hfinal
  constructor
  · intro _
    exact ⟨c,hc,max 16 N,le_max_left _ _,fun X hX => (hN X ((le_max_right ..).trans hX)).1⟩
  · intro _
    exact ⟨c,hc,max 16 N,le_max_left _ _,fun X hX => (hN X ((le_max_right ..).trans hX)).2⟩

end TwinDampingProjection

end

open Finset Filter

namespace TwinDampingProjection

/-- A counted prime maps to the squarefree cofactor `m = p + 2` in the
uniform Hardy--Ramanujan theorem for `b = -2` and `a = 1`. -/
theorem layer_le_cofactor (X j : ℕ) :
    layerCount X j ≤ (KcSieve.Nf (-2) 1 j (X+2)).card := by
  classical
  rw [layer_eq_distinct]
  apply card_le_card_of_injOn (fun p : ℕ => p+2)
  · intro p hp
    obtain ⟨hpX,hprime,hsq,hdegree⟩ := mem_filter.mp hp
    have hpX' := mem_range.mp hpX
    have hp2 : p ≠ 2 := by
      intro he
      subst p
      exact Nat.squarefree_iff_prime_squarefree.mp hsq 2 Nat.prime_two (by decide)
    obtain ⟨r,hr⟩ := hprime.odd_of_ne_two hp2
    have hcop : (p+2).Coprime 2 := Nat.coprime_two_right.mpr ⟨r+1, by omega⟩
    have hmem : p+2 ∈ Finset.Icc 1 (X+2) := mem_Icc.mpr ⟨by omega, by omega⟩
    apply mem_filter.mpr
    refine ⟨hmem, hsq, hdegree, hcop, ?_⟩
    simpa using hprime
  · intro p _ q _ hpq
    exact Nat.add_right_cancel hpq

/-- The existing project sieve bound already implies the entire upper
coefficient estimate. Its degree includes `k = 0`, the twin-prime layer. -/
theorem fordUpper_of_registered_sieve : FordUpper := by
  obtain ⟨K,hK,c,hc,hHardy⟩ := KcSieve.hardy (-2) (by decide) ⟨-1, by norm_num⟩
  have hsing : CentralSelberg.singular 1 = 1 := by simp [CentralSelberg.singular]
  have ht : Tendsto (fun x : ℕ => (x : ℝ) + 16) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hL : Tendsto logScale atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp ht)
  refine ⟨2*K, by positivity, eventually_atTop.mp ?_⟩
  filter_upwards [parameter_bounds, hL.eventually_ge_atTop (c + Real.log 2)] with X hX hbig
  obtain ⟨h16,hA,hLone,_,_⟩ := hX
  have hx : (16 : ℝ) ≤ X := by exact_mod_cast h16
  have hx1 : (1 : ℝ) < X := by linarith
  have hx16 : (1 : ℝ) < (X : ℝ)+16 := by linarith
  have hx18 : (1 : ℝ) < (X : ℝ)+2+16 := by linarith
  have hlog := Real.log_pos hx1
  have hlog16 := Real.log_pos hx16
  have hlog18 := Real.log_pos hx18
  have hden : Real.log (X : ℝ) ≤ Real.log ((X : ℝ)+2+16) :=
    Real.log_le_log (by linarith) (by linarith)
  have hquot : K*((X : ℝ)+2) / (Real.log ((X : ℝ)+2+16))^2 ≤ (2*K)*primeScale X := by
    calc
      _ ≤ K*((X : ℝ)+2)/(Real.log (X : ℝ))^2 := div_le_div_of_nonneg_left
        (by positivity) (by positivity) (pow_le_pow_left₀ hlog.le hden 2)
      _ ≤ K*(2*(X : ℝ))/(Real.log (X : ℝ))^2 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) hK.le) (sq_nonneg _)
      _ = _ := by unfold primeScale; ring
  have hlin : Real.log ((X : ℝ)+2+16) ≤ 2*Real.log ((X : ℝ)+16) := by
    calc
      _ ≤ Real.log (((X : ℝ)+16)^2) := Real.log_le_log (by linarith)
        (by nlinarith [sq_nonneg (X : ℝ)])
      _ = _ := by rw [Real.log_pow]; norm_num
  have hlogup := Real.log_le_log hlog18 hlin
  rw [Real.log_mul (by norm_num) hlog16.ne'] at hlogup
  have hloglo : logScale X ≤ Real.log (Real.log ((X : ℝ)+2+16)) :=
    Real.log_le_log hlog16 (Real.log_le_log (by linarith) (by linarith))
  have hnonneg : 0 ≤ Real.log (Real.log ((X : ℝ)+2+16)) + c := by linarith
  have hbase : Real.log (Real.log ((X : ℝ)+2+16)) + c ≤ 2 * logScale X := by
    change c + Real.log 2 ≤ Real.log (Real.log ((X : ℝ)+16)) at hbig
    change _ ≤ 2 * Real.log (Real.log ((X : ℝ)+16))
    linarith
  intro j hj
  cases j with
  | zero => omega
  | succ k =>
    simp only [Nat.succ_sub_one]
    have h := hHardy k 1 (X+2) (by decide) (by decide)
    rw [hsing, mul_one] at h
    push_cast at h
    calc
      _ ≤ ((KcSieve.Nf (-2) 1 (k+1) (X+2)).card : ℝ) := by
        exact_mod_cast layer_le_cofactor X (k+1)
      _ ≤ _ := h
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul hquot (pow_le_pow_left₀ hnonneg hbase k) (pow_nonneg hnonneg k)
          (show 0 ≤ (2*K)*primeScale X by positivity)) (by positivity)

/-- The single registered lower-bound hypothesis suffices for both frozen
RED-B targets, since the upper sieve estimate is already available. -/
theorem frozen_damping_of_registered_lower (hk : FrozenKcEight) :
    FrozenMeanSquare ∧ FrozenCurvature :=
  frozen_damping_of_layers hk fordUpper_of_registered_sieve

end TwinDampingProjection
