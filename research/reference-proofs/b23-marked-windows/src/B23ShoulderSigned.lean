import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Exact finite layer of the B23 cube-root shoulder.  The kernel argument in
the permutation identities is arbitrary, including the original deep kernel. -/
namespace B23ShoulderSigned

open Finset
open scoped BigOperators
noncomputable section

def window (lo hi i a : ℕ) : Prop :=
  lo < a ∧ a ≤ hi ∧ 2 ^ i ≤ a ∧ a < 2 ^ (i + 1)

theorem window_unique {lo hi a : ℕ} (ha : lo < a) (hb : a ≤ hi) :
    ∃! i, window lo hi i a := by
  refine ⟨Nat.log 2 a, ⟨ha, hb, Nat.pow_log_le_self 2 (Nat.ne_of_gt (Nat.zero_lt_of_lt ha)),
    Nat.lt_pow_succ_log_self (by decide) a⟩, ?_⟩
  intro i h
  exact (Nat.log_eq_of_pow_le_of_lt_pow h.2.2.1 h.2.2.2).symm

theorem window_iff_clipped (lo hi i a : ℕ) :
    window lo hi i a ↔ a ∈ Ioc (max lo (2^i-1)) (min hi (2^(i+1)-1)) := by
  have hp : 0 < (2 : ℕ)^i := pow_pos (by decide) _
  have hq : 0 < (2 : ℕ)^(i+1) := pow_pos (by decide) _
  rw [mem_Ioc, max_lt_iff, le_min_iff]
  unfold window
  omega

theorem half_box_scales {Q a b : ℕ} (ha : Q / 2 < a ∧ a ≤ Q)
    (hb : Q < b ∧ b ≤ 2 * Q) :
    (Q + 1) / 2 ≤ a ∧ a ≤ 2 * ((Q + 1) / 2) ∧
      Q ≤ b ∧ b ≤ 2 * Q ∧ Q - Q / 2 = (Q + 1) / 2 ∧
      (Q + 1) / 2 ≤ Q / 2 + 1 := by omega

abbrev Row := ℕ × ℕ
def rows (n lo hi U : ℕ) : Finset Row :=
  ((Ioc lo hi) ×ˢ (Ioc U n)).filter (fun z => z.1 * z.2 ≤ n)

def shortWeight (U a : ℕ) : ℝ :=
  ∑ d ∈ a.divisors.filter (fun d => U < d), ((ArithmeticFunction.moebius d : ℤ) : ℝ)

theorem shortWeight_eq_neg_prefix (U a : ℕ) (ha : a ≠ 1) :
    shortWeight U a = -(∑ d ∈ a.divisors.filter (fun d => d ≤ U),
      ((ArithmeticFunction.moebius d : ℤ) : ℝ)) := by
  have hi : (∑ d ∈ a.divisors, (ArithmeticFunction.moebius d : ℤ)) = 0 := by
    rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta]
    simp [ha]
  have hr : (∑ d ∈ a.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ)) = 0 := by
    exact_mod_cast hi
  have hs := Finset.sum_filter_add_sum_filter_not a.divisors (fun d => d ≤ U)
    (fun d => ((ArithmeticFunction.moebius d : ℤ) : ℝ))
  rw [hr] at hs
  simp only [not_le] at hs
  unfold shortWeight
  linarith only [hs]

def rowWeight (U : ℕ) (r : Row) : ℂ :=
  ((shortWeight U r.1 * ArithmeticFunction.vonMangoldt r.2 : ℝ) : ℂ)

def physical (r : Row) : ℕ := r.1 * r.2

def term (n U : ℕ) (K : ℤ → ℂ) (r s : Row) : ℂ :=
  rowWeight U r * rowWeight U s * K ((physical r : ℤ) + physical s - n)

theorem term_swap (n U : ℕ) (K : ℤ → ℂ) (r s : Row) :
    term n U K r s = term n U K s r := by
  unfold term
  rw [add_comm (physical r : ℤ) (physical s : ℤ), mul_comm (rowWeight U r) (rowWeight U s)]

def block (n U : ℕ) (K : ℤ → ℂ) (s t : Finset Row) : ℂ :=
  ∑ r ∈ s, ∑ v ∈ t, term n U K r v

theorem block_swap (n U : ℕ) (K : ℤ → ℂ) (s t : Finset Row) :
    block n U K s t = block n U K t s := by
  unfold block
  rw [Finset.sum_comm]
  exact sum_congr rfl fun v _ => sum_congr rfl fun r _ => term_swap n U K r v

theorem block_partition_left (n U : ℕ) (K : ℤ → ℂ) (s t : Finset Row)
    (P : Row → Prop) [DecidablePred P] :
    block n U K s t = block n U K (s.filter P) t +
      block n U K (s.filter (fun r => ¬P r)) t := by
  unfold block
  exact (Finset.sum_filter_add_sum_filter_not s P _).symm

/-- Priority goes to the original left row. In the second summand the original
right band moves to the first coordinate, together with all its row data. -/
theorem signed_mark_reconstruction (n U : ℕ) (K : ℤ → ℂ) (s t : Finset Row)
    (P : Row → Prop) [DecidablePred P] :
    block n U K s t =
      block n U K (s.filter P) t +
      block n U K (t.filter P) (s.filter (fun r => ¬P r)) +
      block n U K (s.filter (fun r => ¬P r)) (t.filter (fun r => ¬P r)) := by
  let s₀ := s.filter (fun r => ¬P r)
  calc
    _ = block n U K (s.filter P) t + block n U K s₀ t :=
      block_partition_left n U K s t P
    _ = block n U K (s.filter P) t + block n U K t s₀ := by rw [block_swap n U K s₀ t]
    _ = _ := by
      rw [block_partition_left n U K t s₀ P, block_swap n U K (t.filter (fun r => ¬P r)) s₀]
      simp only [s₀, add_assoc]

def Q (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1/3 : ℝ)⌋₊
def B₁ (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1/4 : ℝ)⌋₊
def B₃ (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (2/3 : ℝ)⌋₊

/-- Both wings of the shoulder really restrict the two frozen bands for
every sufficiently large target. -/
theorem shoulder_in_frozen_bands :
    ∃ N : ℕ, ∀ n ≥ N, B₁ n ≤ Q n / 2 ∧ 2 * Q n ≤ B₃ n := by
  open Filter in
  have hsmall := ((tendsto_rpow_atTop (show (0 : ℝ) < 1/12 by norm_num)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (2 : ℝ)
  open Filter in
  have hlarge := ((tendsto_rpow_atTop (show (0 : ℝ) < 1/3 by norm_num)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (2 : ℝ)
  open Filter in
  have h : ∀ᶠ n : ℕ in atTop, B₁ n ≤ Q n / 2 ∧ 2 * Q n ≤ B₃ n := by
    filter_upwards [hsmall, hlarge, eventually_ge_atTop (1 : ℕ)] with n hs hl hn
    have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have h₁ := Nat.floor_le (Real.rpow_nonneg hn₀.le (1/4 : ℝ))
    have h₃ := Nat.floor_le (Real.rpow_nonneg hn₀.le (1/3 : ℝ))
    have hs' : 2 * (n : ℝ)^(1/4 : ℝ) ≤ (n : ℝ)^(1/3 : ℝ) := by
      calc
        _ ≤ (n : ℝ)^(1/4 : ℝ) * (n : ℝ)^(1/12 : ℝ) := by
          rw [mul_comm (2 : ℝ)]
          exact mul_le_mul_of_nonneg_left hs (by positivity)
        _ = _ := by rw [← Real.rpow_add hn₀]; norm_num
    have hl' : 2 * (n : ℝ)^(1/3 : ℝ) ≤ (n : ℝ)^(2/3 : ℝ) := by
      calc
        _ ≤ (n : ℝ)^(1/3 : ℝ) * (n : ℝ)^(1/3 : ℝ) := by
          rw [mul_comm (2 : ℝ)]
          exact mul_le_mul_of_nonneg_left hl (by positivity)
        _ = _ := by rw [← Real.rpow_add hn₀]; norm_num
    have hB₁ : 2 * B₁ n ≤ Q n := by
      apply Nat.le_floor
      push_cast
      exact (mul_le_mul_of_nonneg_left h₁ (by norm_num)).trans hs'
    refine ⟨by omega, ?_⟩
    apply Nat.le_floor
    push_cast
    exact (mul_le_mul_of_nonneg_left h₃ (by norm_num)).trans hl'
  exact Filter.eventually_atTop.mp h

def cutoff (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1/16 : ℝ)⌋₊
def wide (n : ℕ) : Set ℝ := {t | ∃ q c : ℕ, 1 ≤ q ∧ q ≤ Q n ∧ c ≤ q ∧
  c.Coprime q ∧ |t - (c : ℝ) / q| ≤
  ((256 * Q n * (Nat.log 2 (n+2))^2 : ℕ) : ℝ) / ((q : ℝ) * n)}
def kernel (n : ℕ) (h : ℤ) : ℂ :=
  ∫ t in (0 : ℝ)..1, (wide n)ᶜ.indicator
    (fun x => Complex.exp (((2 * Real.pi * ((h : ℝ) * x) : ℝ) : ℂ) * Complex.I)) t

def shoulder (n : ℕ) : ℂ :=
  block n (cutoff n) (kernel n) (rows n (Q n / 2) (Q n) (cutoff n))
    (rows n (Q n) (2 * Q n) (cutoff n))

def phase (h : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * ((h : ℝ) * x) : ℝ) : ℂ) * Complex.I)

def polynomial (U : ℕ) (s : Finset Row) (x : ℝ) : ℂ :=
  ∑ r ∈ s, rowWeight U r * phase (physical r) x

theorem phase_add (h k : ℤ) (x : ℝ) :
    phase (h+k) x = phase h x * phase k x := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem measurable_wide (n : ℕ) : MeasurableSet (wide n) := by
  let region (q c : ℕ) : Set ℝ :=
    if 1 ≤ q ∧ q ≤ Q n ∧ c ≤ q ∧ c.Coprime q then
      {t | |t - (c : ℝ) / q| ≤
        ((256 * Q n * (Nat.log 2 (n+2))^2 : ℕ) : ℝ) / ((q : ℝ) * n)}
    else ∅
  have hr (q c : ℕ) : MeasurableSet (region q c) := by
    unfold region
    split
    · exact measurableSet_le (by fun_prop) measurable_const
    · exact MeasurableSet.empty
  have he : wide n = ⋃ q : ℕ, ⋃ c : ℕ, region q c := by
    ext t
    simp only [wide, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨q,c,hq,hQ,hc,hcop,h⟩
      have hh : 1 ≤ q ∧ q ≤ Q n ∧ c ≤ q ∧ c.Coprime q := ⟨hq,hQ,hc,hcop⟩
      exact ⟨q,c,by simpa only [region, ite_eq_left hh, Set.mem_ofPred_eq] using h⟩
    · rintro ⟨q,c,h⟩
      by_cases hc : 1 ≤ q ∧ q ≤ Q n ∧ c ≤ q ∧ c.Coprime q
      · refine ⟨q,c,hc.1,hc.2.1,hc.2.2.1,hc.2.2.2,?_⟩
        simpa only [region, ite_eq_left hc, Set.mem_ofPred_eq] using h
      · simp only [region, ite_eq_right hc, Set.notMem_empty] at h
  rw [he]
  exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion (hr q)

set_option maxHeartbeats 1000000 in
/-- Link the finite kernel formulation to the unmodified product integral.
Both exponentials have the same sign and the target has the opposite sign. -/
theorem block_eq_integral (n U : ℕ) (s t : Finset Row) :
    block n U (kernel n) s t =
      ∫ x in (0 : ℝ)..1, (wide n)ᶜ.indicator
        (fun y => polynomial U s y * polynomial U t y * phase (-(n : ℤ)) y) x := by
  let f (r v : Row) (x : ℝ) := rowWeight U r * rowWeight U v *
    (wide n)ᶜ.indicator (phase ((physical r : ℤ) + physical v - n)) x
  have hf (r v : Row) : IntervalIntegrable (f r v) MeasureTheory.volume 0 1 := by
    have hc : Continuous (phase ((physical r : ℤ) + physical v - n)) := by
      unfold phase
      fun_prop
    have hi := hc.intervalIntegrable (μ := MeasureTheory.volume) (0 : ℝ) 1
    have hm := (measurable_wide n).compl
    have hj : IntervalIntegrable ((wide n)ᶜ.indicator (phase ((physical r : ℤ) + physical v - n)))
        MeasureTheory.volume 0 1 := ⟨hi.1.indicator hm, hi.2.indicator hm⟩
    exact hj.const_mul _
  have hpoint (x : ℝ) :
      (wide n)ᶜ.indicator (fun y => polynomial U s y * polynomial U t y * phase (-(n : ℤ)) y) x =
        ∑ r ∈ s, ∑ v ∈ t, f r v x := by
    by_cases hx : x ∈ (wide n)ᶜ
    · simp only [Set.indicator_of_mem hx, f, sub_eq_add_neg, phase_add]
      unfold polynomial
      rw [sum_mul, sum_mul]
      apply sum_congr rfl
      intro r _
      rw [mul_sum, sum_mul]
      exact sum_congr rfl fun v _ => by ring
    · simp [f, Set.indicator_of_notMem hx]
  rw [show ((wide n)ᶜ.indicator (fun y =>
      polynomial U s y * polynomial U t y * phase (-(n : ℤ)) y)) =
      (fun x => ∑ r ∈ s, ∑ v ∈ t, f r v x) from funext hpoint]
  have hsum (r : Row) :
      IntervalIntegrable (fun x => ∑ v ∈ t, f r v x) MeasureTheory.volume 0 1 := by
    rw [show (fun x => ∑ v ∈ t, f r v x) = ∑ v ∈ t, f r v from by
      funext x
      simp only [Finset.sum_apply]]
    exact IntervalIntegrable.sum t (fun v _ => hf r v)
  rw [intervalIntegral.integral_finsetSum (s := s) (fun r _ => hsum r)]
  unfold block
  apply sum_congr rfl
  intro r _
  rw [intervalIntegral.integral_finsetSum (fun v _ => hf r v)]
  apply sum_congr rfl
  intro v _
  unfold f
  rw [intervalIntegral.integral_const_mul]
  rfl

/-- The exact quantified statement studied in the analytic manuscript. -/
def ShoulderEstimate : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 10^12 < n → Even n →
    ‖shoulder n‖ ≤ ε * (n : ℝ)

/-- The coefficient as in the frozen statement, restricted only by the two
arguments that prescribe a short-factor interval. -/
def divisorCoefficient (U lo hi m : ℕ) : ℝ :=
  ∑ a ∈ m.divisors.filter (fun a => lo < a ∧ a ≤ hi ∧ U < m / a),
    shortWeight U a * ArithmeticFunction.vonMangoldt (m / a)

theorem polynomial_eq_divisor_sum (n lo hi U : ℕ) (x : ℝ) :
    polynomial U (rows n lo hi U) x =
      ∑ m ∈ range (n+1), (divisorCoefficient U lo hi m : ℂ) * phase (m : ℤ) x := by
  let s := (range (n+1)).sigma (fun m =>
    m.divisors.filter (fun a => lo < a ∧ a ≤ hi ∧ U < m / a))
  have he :
      (∑ m ∈ range (n+1), (divisorCoefficient U lo hi m : ℂ) * phase (m : ℤ) x) =
        ∑ z ∈ s, rowWeight U (z.2, z.1 / z.2) * phase (z.1 : ℤ) x := by
    simp only [divisorCoefficient, s, sum_sigma, rowWeight, Complex.ofReal_sum, sum_mul]
  rw [he]
  unfold polynomial
  symm
  refine sum_bij' (fun z _ => (z.2, z.1 / z.2)) (fun r _ => ⟨physical r, r.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨m,a⟩ hz
    obtain ⟨hm,ha⟩ := mem_sigma.mp hz
    obtain ⟨hd,hlo,hhi,hp⟩ := mem_filter.mp ha
    have hmul := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
    have hmn := Nat.le_of_lt_succ (mem_range.mp hm)
    have hap : a * (m/a) ≤ n := hmul.trans_le hmn
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Ioc.mpr ⟨hlo,hhi⟩,
      mem_Ioc.mpr ⟨hp,(Nat.div_le_self m a).trans hmn⟩⟩,hap⟩
  · rintro ⟨a,p⟩ hr
    obtain ⟨⟨ha,hp⟩,hn⟩ := (mem_filter.mp hr).imp_left mem_product.mp
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp ha
    have ha₀ := Nat.zero_lt_of_lt hlo
    have hp₀ := Nat.zero_lt_of_lt (mem_Ioc.mp hp).1
    refine mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hn),
      mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right a p,
        (Nat.mul_pos ha₀ hp₀).ne'⟩, hlo, hhi, ?_⟩⟩
    change U < a * p / a
    rw [Nat.mul_div_cancel_left _ ha₀]
    exact (mem_Ioc.mp hp).1
  · rintro ⟨m,a⟩ hz
    have hd := (Nat.mem_divisors.mp (mem_filter.mp (mem_sigma.mp hz).2).1).1
    change (⟨a * (m/a),a⟩ : Σ _ : ℕ, ℕ) = ⟨m,a⟩
    rw [Nat.mul_div_cancel' hd]
  · rintro ⟨a,p⟩ hz
    have ha := (mem_Ioc.mp (mem_product.mp (mem_filter.mp hz).1).1).1
    change (a, a * p / a) = (a,p)
    rw [Nat.mul_div_cancel_left _ (Nat.zero_lt_of_lt ha)]
  · rintro ⟨m,a⟩ hz
    have hd := (Nat.mem_divisors.mp (mem_filter.mp (mem_sigma.mp hz).2).1).1
    simp only [physical, Nat.mul_div_cancel' hd]

theorem shoulder_eq_frozen_divisor_integral (n : ℕ) :
    let S := fun lo hi x =>
      ∑ m ∈ range (n+1), (divisorCoefficient (cutoff n) lo hi m : ℂ) * phase (m : ℤ) x
    shoulder n = ∫ x in (0 : ℝ)..1, (wide n)ᶜ.indicator
      (fun y => S (Q n / 2) (Q n) y * S (Q n) (2*Q n) y * phase (-(n : ℤ)) y) x := by
  dsimp only
  unfold shoulder
  rw [block_eq_integral]
  simp_rw [polynomial_eq_divisor_sum]

theorem integral_phase (h : ℤ) :
    (∫ x in (0 : ℝ)..1, phase h x) = if h = 0 then 1 else 0 := by
  by_cases hh : h = 0
  · subst h
    simp [phase]
  · let c : ℂ := (h : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
    have hc : c ≠ 0 := mul_ne_zero (by exact_mod_cast hh)
      (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
        Complex.I_ne_zero)
    have hp (t : ℝ) : phase h t = Complex.exp (c * (t : ℂ)) := by
      unfold phase c
      congr 1
      push_cast
      ring
    simp_rw [hp]
    rw [integral_exp_mul_complex hc, ite_eq_right hh]
    simp [c, Complex.exp_int_mul_two_pi_mul_I]

def wideKernel (n : ℕ) (h : ℤ) : ℂ :=
  ∫ x in (0 : ℝ)..1, (wide n).indicator (phase h) x

theorem kernel_eq_exact_sub_wide (n : ℕ) (h : ℤ) :
    kernel n h = (if h = 0 then 1 else 0) - wideKernel n h := by
  have hc : Continuous (phase h) := by
    unfold phase
    fun_prop
  have hi := hc.intervalIntegrable (μ := MeasureTheory.volume) (0 : ℝ) 1
  have hm := measurable_wide n
  have hsum : (fun x => (wide n)ᶜ.indicator (phase h) x +
      (wide n).indicator (phase h) x) = phase h := by
    funext x
    by_cases hx : x ∈ wide n
    · have hx' : x ∉ (wide n)ᶜ := by simpa using hx
      simp [Set.indicator_of_mem hx, Set.indicator_of_notMem hx']
    · simp [Set.indicator_of_notMem hx, Set.indicator_of_mem (show x ∈ (wide n)ᶜ from hx)]
  have hw : IntervalIntegrable ((wide n).indicator (phase h)) MeasureTheory.volume 0 1 :=
    ⟨hi.1.indicator hm, hi.2.indicator hm⟩
  have hd : IntervalIntegrable ((wide n)ᶜ.indicator (phase h)) MeasureTheory.volume 0 1 :=
    ⟨hi.1.indicator hm.compl, hi.2.indicator hm.compl⟩
  have he := intervalIntegral.integral_add hd hw
  rw [hsum, integral_phase] at he
  exact eq_sub_of_add_eq he.symm

def exactShoulder (n : ℕ) : ℂ :=
  block n (cutoff n) (fun h => if h = 0 then 1 else 0)
    (rows n (Q n / 2) (Q n) (cutoff n)) (rows n (Q n) (2*Q n) (cutoff n))

def wideShoulder (n : ℕ) : ℂ :=
  block n (cutoff n) (wideKernel n)
    (rows n (Q n / 2) (Q n) (cutoff n)) (rows n (Q n) (2*Q n) (cutoff n))

theorem shoulder_eq_exact_sub_wide (n : ℕ) :
    shoulder n = exactShoulder n - wideShoulder n := by
  unfold shoulder exactShoulder wideShoulder block term
  simp only [kernel_eq_exact_sub_wide, mul_sub, sum_sub_distrib]

/-- Assembly of the two analytic estimates, with the original even-target
quantifier and the original strict numerical lower threshold. -/
theorem shoulderEstimate_of_bounds
    (exactBound : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 10^12 < n → Even n →
      ‖exactShoulder n‖ ≤ ε * (n : ℝ))
    (wideBound : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 10^12 < n → Even n →
      ‖wideShoulder n‖ ≤ ε * (n : ℝ)) : ShoulderEstimate := by
  intro ε hε
  obtain ⟨N₁,h₁⟩ := exactBound (ε/2) (by linarith)
  obtain ⟨N₂,h₂⟩ := wideBound (ε/2) (by linarith)
  refine ⟨max N₁ N₂, fun n hn hLarge hEven => ?_⟩
  rw [shoulder_eq_exact_sub_wide]
  calc
    ‖exactShoulder n - wideShoulder n‖ ≤ ‖exactShoulder n‖ + ‖wideShoulder n‖ := norm_sub_le _ _
    _ ≤ ε/2 * (n : ℝ) + ε/2 * (n : ℝ) :=
      (add_le_add (h₁ n ((le_max_left _ _).trans hn) hLarge hEven)
        (h₂ n ((le_max_right _ _).trans hn) hLarge hEven))
    _ = _ := by ring

def marked (α : ℝ) (k n a : ℕ) : Prop :=
  let L := Real.log (n : ℝ)
  let count := ⌊(1/2 - α/4) * Real.log L / Real.log 2⌋₊
  ∃ jset : Finset ℕ, (∀ j ∈ jset, j < count ∧ ∃ p : ℕ, p.Prime ∧
    ¬p ∣ n ∧ p ∣ a ∧ Real.exp ((2:ℝ)^j * L^(α/8)) < p ∧
    (p:ℝ) ≤ Real.exp (2 * ((2:ℝ)^j * L^(α/8)))) ∧
    jset.card = 2*k ∧ ∀ i ∈ jset, ∀ j ∈ jset, i < j → i+3 ≤ j

theorem shoulder_partition (n : ℕ) (P : Row → Prop) [DecidablePred P] :
    let u := cutoff n
    let i := rows n (Q n / 2) (Q n) u
    let j := rows n (Q n) (2 * Q n) u
    shoulder n = block n u (kernel n) (i.filter P) j +
      block n u (kernel n) (j.filter P) (i.filter (fun r => ¬P r)) +
      block n u (kernel n) (i.filter (fun r => ¬P r)) (j.filter (fun r => ¬P r)) :=
  signed_mark_reconstruction _ _ _ _ _ _

theorem original_mark_partition (α : ℝ) (k n : ℕ) : (by
    classical
    let u := cutoff n
    let i := rows n (Q n / 2) (Q n) u
    let j := rows n (Q n) (2*Q n) u
    let P := fun r : Row => marked α k n r.1
    exact shoulder n = block n u (kernel n) (i.filter P) j +
      block n u (kernel n) (j.filter P) (i.filter (fun r => ¬P r)) +
      block n u (kernel n) (i.filter (fun r => ¬P r)) (j.filter (fun r => ¬P r))) := by
  classical
  exact shoulder_partition n (fun r => marked α k n r.1)

/-- Once a label meets the frozen guards, it gets its full (possibly
overlapping) bump mass. This is the pointwise finite allocation step. -/
theorem allocation_eq_indicator {ι : Type*} (labels : Finset ι)
    (β : ι → ℝ) (keep : ι → Prop) [DecidablePred keep]
    (original : Prop) [Decidable original] (hβ : ∑ j ∈ labels, β j = 1)
    (complete : original → ∀ j ∈ labels, β j ≠ 0 → keep j)
    (sound : ∀ j ∈ labels, keep j → original) :
    (∑ j ∈ labels.filter keep, β j) = if original then 1 else 0 := by
  rw [sum_filter]
  by_cases h : original
  · rw [ite_eq_left h, ← hβ]
    apply sum_congr rfl
    intro j hj
    by_cases hzero : β j = 0
    · simp [hzero]
    · simp [complete h j hj hzero]
  · rw [ite_eq_right h]
    exact sum_eq_zero fun j hj => ite_eq_right (fun hk => h (sound j hj hk))

/-- The complex discrepancy, with its sign, is supported on the bad records.
Taking norms can be deferred until after this identity. -/
theorem signed_exception_identity {ι : Type*} (records : Finset ι)
    (original bad : ι → Prop) [DecidablePred original] [DecidablePred bad]
    (ω : ι → ℝ) (c : ι → ℂ)
    (good : ∀ z ∈ records, ¬bad z → ω z = if original z then 1 else 0) :
    (∑ z ∈ records.filter original, c z) - (∑ z ∈ records, (ω z : ℂ) * c z) =
      ∑ z ∈ records.filter bad, ((if original z then c z else 0) - (ω z : ℂ) * c z) := by
  rw [sum_filter, ← sum_sub_distrib, sum_filter]
  apply sum_congr rfl
  intro z hz
  by_cases hbad : bad z
  · rw [ite_eq_left hbad]
  · rw [ite_eq_right hbad, good z hz hbad]
    by_cases h : original z <;> simp [h]

/-- Logarithmic comparison for a strict lower endpoint and a non-strict
upper endpoint. The boundary error stays on the original side. -/
theorem window_guard {lo hi x f E : ℝ} (err : |x-f| ≤ E) :
    (lo+E < f ∧ f ≤ hi-E → lo < x ∧ x ≤ hi) ∧
      (lo < x ∧ x ≤ hi → ¬(lo+E < f ∧ f ≤ hi-E) →
        |x-lo| ≤ 2*E ∨ |x-hi| ≤ 2*E) := by
  have he := abs_le.mp err
  constructor
  · rintro ⟨hl,hh⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hl,hh⟩ hmiss
    by_cases hlo : lo+E < f
    · have hhi : hi-E < f := lt_of_not_ge (fun h => hmiss ⟨hlo,h⟩)
      right
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have hlo' := le_of_not_gt hlo
      left
      exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem cutoff_guard {T d c fd fc E : ℝ}
    (hd : |d-fd| ≤ E) (hc : |c-fc| ≤ E) :
    (fd ≤ T-E ∧ T+E < fc → d ≤ T ∧ T < c) ∧
      (d ≤ T ∧ T < c → ¬(fd ≤ T-E ∧ T+E < fc) →
        |d-T| ≤ 2*E ∨ |c-T| ≤ 2*E) := by
  have hd' := abs_le.mp hd
  have hc' := abs_le.mp hc
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h₁,h₂⟩ hmiss
    by_cases hfd : fd ≤ T-E
    · have hfc : fc ≤ T+E := le_of_not_gt (fun h => hmiss ⟨hfd,h⟩)
      right
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have hfd' := lt_of_not_ge hfd
      left
      exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Finite bound for grouped signed exceptions, once the two fibre counts
give the indicated pointwise domination. -/
theorem sparse_position_moment {ι : Type*} (A : Finset ι) (L : ℝ) (c : ι → ℂ)
    (a b : ι → ℝ) (hw : ∀ x ∈ A, ‖c x‖ ≤ L^2 * (a x * b x)) :
    ‖∑ x ∈ A, c x‖^2 ≤
      L^4 * ((A.card : ℝ) * ((∑ x ∈ A, a x^4) + (∑ x ∈ A, b x^4)) / 2) := by
  have htriangle : ‖∑ x ∈ A, c x‖ ≤ L^2 * ∑ x ∈ A, a x * b x := by
    rw [mul_sum]
    exact (norm_sum_le _ _).trans (sum_le_sum hw)
  have hmoment :
      (∑ x ∈ A, (a x*b x)^2) ≤ ((∑ x ∈ A, a x^4) + (∑ x ∈ A, b x^4))/2 := by
    calc
      _ ≤ ∑ x ∈ A, (a x^4+b x^4)/2 :=
        sum_le_sum fun x _ => by nlinarith only [sq_nonneg (a x^2-b x^2)]
      _ = _ := by rw [← sum_div, sum_add_distrib]
  have hsq := (sq_sum_le_card_mul_sum_sq (s := A) (f := fun x => a x * b x)).trans
    (mul_le_mul_of_nonneg_left hmoment (Nat.cast_nonneg _))
  calc
    _ ≤ (L^2 * ∑ x ∈ A, a x * b x)^2 := pow_le_pow_left₀ (norm_nonneg _) htriangle _
    _ = L^4 * (∑ x ∈ A, a x * b x)^2 := by ring
    _ ≤ _ := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hsq (by positivity)

theorem sparse_divisor_moment (A : Finset ℕ) (n : ℕ) (L : ℝ) (c : ℕ → ℂ)
    (hw : ∀ x ∈ A, ‖c x‖ ≤ L^2 *
      ((x.divisors.card : ℝ)^4 * ((n-x).divisors.card : ℝ)^3)) :
    ‖∑ x ∈ A, c x‖^2 ≤ L^4 * ((A.card : ℝ) *
      ((∑ x ∈ A, (x.divisors.card : ℝ)^16) +
        (∑ x ∈ A, ((n-x).divisors.card : ℝ)^12)) / 2) := by
  simpa only [← pow_mul] using
    sparse_position_moment A L c (fun x => (x.divisors.card : ℝ)^4)
      (fun x => ((n-x).divisors.card : ℝ)^3) hw

end
end B23ShoulderSigned
