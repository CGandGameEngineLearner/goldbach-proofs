import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

open MeasureTheory Finset Complex
open scoped BigOperators Interval

namespace Goldbach.LinnikFiveDirect

noncomputable section

/-- Additive character e(t) = exp(2 * pi * i * t). -/
def e (t : ℝ) : ℂ := Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

lemma e_zero : e 0 = 1 := by
  unfold e
  simp

lemma norm_e (t : ℝ) : ‖e t‖ = 1 := by
  unfold e
  exact Complex.norm_exp_ofReal_mul_I _

lemma e_cont : Continuous e := by
  unfold e
  fun_prop

/-- Finite-sum continuity helper. -/
lemma continuous_finset_sum_fun {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Finite-sum interval integrability helper. -/
lemma intervalIntegrable_finset_sum_fun {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 1) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume 0 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Finite-sum linearity of interval integrals. -/
lemma integral_finset_sum_complex {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 1) :
    (∫ t in (0 : ℝ)..1, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in (0 : ℝ)..1, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hfa : IntervalIntegrable (f a) volume 0 1 := hf a (Finset.mem_insert_self a s)
    have hfs : IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume 0 1 :=
      intervalIntegrable_finset_sum_fun s f fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [intervalIntegral.integral_add hfa hfs, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- Fundamental orthogonality of integer characters on the unit interval. -/
lemma integral_e_int (m : ℤ) :
    (∫ t in (0 : ℝ)..1, e ((m : ℝ) * t)) = if m = 0 then (1 : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp [e_zero]
  · simp only [hm, ↓reduceIte]
    let c : ℂ := ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I
    have hc : c ≠ 0 := by
      dsimp [c]
      apply mul_ne_zero _ Complex.I_ne_zero
      exact_mod_cast mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hm)
    have hfun : (fun t : ℝ => e ((m : ℝ) * t)) = fun t : ℝ => Complex.exp (c * (t : ℂ)) := by
      ext t
      unfold e
      dsimp [c]
      congr 1
      push_cast
      ring
    rw [hfun]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)) / c)
          (Complex.exp (c * (t : ℂ))) t := by
      intro t _
      have h0 : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) t :=
        Complex.ofRealCLM.hasDerivAt
      have h1 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c t := by
        simpa [mul_one] using h0.const_mul c
      have h2 : HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)))
          (Complex.exp (c * (t : ℂ)) * c) t :=
        HasDerivAt.cexp h1
      have h3 := h2.div_const c
      simpa [mul_div_cancel_right₀ _ hc] using h3
    have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (c * (t : ℂ))) volume 0 1 :=
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h1 : Complex.exp c = 1 := by
      dsimp [c]
      have harg : ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        ring
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I m
    simp [h1]

/-- Prime logarithmic exponential sum with cutoff N1 < p <= N. -/
def primeSum (N1 N : ℕ) (t : ℝ) : ℂ :=
  ∑ p ∈ (Finset.Ioc N1 N).filter Nat.Prime, ((Real.log (p : ℝ) : ℝ) : ℂ) * e ((p : ℝ) * t)

/-- Unweighted dyadic exponential sum G(t) = sum_{j=0}^{L-1} e(2^(j+1) * t). -/
def dyadicSum (L : ℕ) (t : ℝ) : ℂ :=
  ∑ j ∈ Finset.range L, e (((2 : ℕ) ^ (j + 1) : ℝ) * t)

/-- Parity-twisted dyadic sum Gtilde(t) = sum_{j=0}^{L-1} (-1)^(j+1) * e(2^(j+1) * t). -/
def parityDyadicSum (L : ℕ) (t : ℝ) : ℂ :=
  ∑ j ∈ Finset.range L, ((-1 : ℂ) ^ (j + 1)) * e (((2 : ℕ) ^ (j + 1) : ℝ) * t)

lemma primeSum_cont (N1 N : ℕ) : Continuous (primeSum N1 N) := by
  unfold primeSum
  exact continuous_finset_sum_fun _ _ fun p _ =>
    continuous_const.mul (e_cont.comp (continuous_const.mul continuous_id))

lemma dyadicSum_cont (L : ℕ) : Continuous (dyadicSum L) := by
  unfold dyadicSum
  exact continuous_finset_sum_fun _ _ fun j _ =>
    e_cont.comp (continuous_const.mul continuous_id)

lemma parityDyadicSum_cont (L : ℕ) : Continuous (parityDyadicSum L) := by
  unfold parityDyadicSum
  exact continuous_finset_sum_fun _ _ fun j _ =>
    continuous_const.mul (e_cont.comp (continuous_const.mul continuous_id))

/-- Unweighted ordered Goldbach-Linnik count with two primes and k powers of two. -/
def repCount (N1 N L k : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Ioc N1 N).filter Nat.Prime,
    ∑ q ∈ (Finset.Ioc N1 N).filter Nat.Prime,
      ∑ a : Fin k → Fin L,
        if p + q + ∑ i : Fin k, 2 ^ ((a i : ℕ) + 1) = N
        then Real.log (p : ℝ) * Real.log (q : ℝ)
        else 0

/-- Parity-twisted ordered count for k = 5 with sign (-1)^(a0 + a1). -/
def parityTwistedCount5 (N1 N L : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Ioc N1 N).filter Nat.Prime,
    ∑ q ∈ (Finset.Ioc N1 N).filter Nat.Prime,
      ∑ a : Fin 5 → Fin L,
        if p + q + ∑ i : Fin 5, 2 ^ ((a i : ℕ) + 1) = N
        then ((-1 : ℝ) ^ (((a 0 : ℕ) + 1) + ((a 1 : ℕ) + 1))) *
          (Real.log (p : ℝ) * Real.log (q : ℝ))
        else 0

lemma repCount_nonneg (N1 N L k : ℕ) : 0 ≤ repCount N1 N L k := by
  unfold repCount
  refine Finset.sum_nonneg fun p hp => Finset.sum_nonneg fun q hq => Finset.sum_nonneg fun a _ => ?_
  split_ifs
  · have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (Finset.mem_filter.mp hp).2.one_le
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast (Finset.mem_filter.mp hq).2.one_le
    exact mul_nonneg (Real.log_nonneg hp1) (Real.log_nonneg hq1)
  · exact le_rfl

/-- Key elementary inequality: parity-coupled weight 1 + (-1)^(a0+a1) lies in [0, 2]. -/
lemma parity_coupled_le_two_mul (N1 N L : ℕ) :
    repCount N1 N L 5 + parityTwistedCount5 N1 N L ≤ 2 * repCount N1 N L 5 := by
  have hle : parityTwistedCount5 N1 N L ≤ repCount N1 N L 5 := by
    unfold parityTwistedCount5 repCount
    refine Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun a _ => ?_
    split_ifs
    · have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hq).2.one_le
      have hlog : 0 ≤ Real.log (p : ℝ) * Real.log (q : ℝ) :=
        mul_nonneg (Real.log_nonneg hp1) (Real.log_nonneg hq1)
      have hsign : ((-1 : ℝ) ^ (((a 0 : ℕ) + 1) + ((a 1 : ℕ) + 1))) ≤ 1 := by
        rcases neg_one_pow_eq_or ℝ (((a 0 : ℕ) + 1) + ((a 1 : ℕ) + 1)) with h | h <;> linarith
      nlinarith
    · exact le_rfl
  linarith

/-- Positive representation count implies an explicit Linnik-Goldbach representation. -/
lemma exists_repr_of_repCount_pos {N1 N L k : ℕ} (hpos : 0 < repCount N1 N L k) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧
      ∃ a : Fin k → ℕ, (∀ i, a i < L) ∧ N = p + q + ∑ i : Fin k, 2 ^ (a i + 1) := by
  by_contra hnone
  have hzero : repCount N1 N L k = 0 := by
    unfold repCount
    refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun q hq => Finset.sum_eq_zero fun a _ => ?_
    have hneq : p + q + ∑ i : Fin k, 2 ^ ((a i : ℕ) + 1) ≠ N := by
      intro heq
      exact hnone ⟨p, q, (Finset.mem_filter.mp hp).2, (Finset.mem_filter.mp hq).2,
        fun i => (a i : ℕ), fun i => (a i).2, heq.symm⟩
    simp [hneq]
  linarith

/-- Power of a finite sum indexed by Finset.range L expanded over Fin k -> Fin L. -/
lemma sum_range_pow_eq_fintype_sum {R : Type*} [CommSemiring R]
    (L k : ℕ) (f : ℕ → R) :
    (∑ j ∈ Finset.range L, f j) ^ k = ∑ a : Fin k → Fin L, ∏ i : Fin k, f (a i : ℕ) := by
  have h1 : (∑ j ∈ Finset.range L, f j) = ∑ j : Fin L, f (j : ℕ) :=
    (Fin.sum_univ_eq_sum_range f L).symm
  rw [h1]
  rw [Fintype.sum_pow (fun j : Fin L => f (j : ℕ)) k]

/-- Exact circle-method Fourier integral identity for repCount. -/
theorem repCount_eq_integral (N1 N L k : ℕ) :
    (repCount N1 N L k : ℂ) =
      ∫ t in (0 : ℝ)..1,
        (primeSum N1 N t) ^ 2 * (dyadicSum L t) ^ k * e (-(N : ℝ) * t) := by
  let P := (Finset.Ioc N1 N).filter Nat.Prime
  have hpowG (t : ℝ) :
      (dyadicSum L t) ^ k =
        ∑ a : Fin k → Fin L, e (((∑ i : Fin k, 2 ^ ((a i : ℕ) + 1) : ℕ) : ℝ) * t) := by
    unfold dyadicSum
    rw [sum_range_pow_eq_fintype_sum]
    have hprod : ∀ (m : ℕ) (a : Fin m → Fin L),
        (∏ i : Fin m, e (((2 : ℕ) ^ ((a i : ℕ) + 1) : ℝ) * t)) =
          e (((∑ i : Fin m, 2 ^ ((a i : ℕ) + 1) : ℕ) : ℝ) * t) := by
      intro m
      induction m with
      | zero => intro a; simp [e_zero]
      | succ m ih =>
        intro a
        rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc, ih (fun i => a i.castSucc)]
        rw [← e_add]
        congr 1
        push_cast
        ring
    exact Finset.sum_congr rfl fun a _ => hprod k a
  have hexp (t : ℝ) :
      (primeSum N1 N t) ^ 2 * (dyadicSum L t) ^ k * e (-(N : ℝ) * t) =
        ∑ p ∈ P, ∑ q ∈ P, ∑ a : Fin k → Fin L,
          (((Real.log (p : ℝ) * Real.log (q : ℝ) : ℝ) : ℂ) *
            e (((((p + q + ∑ i : Fin k, 2 ^ ((a i : ℕ) + 1) : ℕ) : ℤ) - (N : ℤ) : ℤ) : ℝ) * t)) := by
    rw [sq, hpowG t]
    unfold primeSum
    change (∑ p ∈ P, ((Real.log (p : ℝ) : ℝ) : ℂ) * e ((p : ℝ) * t)) *
        (∑ q ∈ P, ((Real.log (q : ℝ) : ℝ) : ℂ) * e ((q : ℝ) * t)) *
        (∑ a : Fin k → Fin L, e (((∑ i : Fin k, 2 ^ ((a i : ℕ) + 1) : ℕ) : ℝ) * t)) *
        e (-(N : ℝ) * t) = _
    have hsum3 {ι₁ ι₂ ι₃ : Type} (s₁ : Finset ι₁) (s₂ : Finset ι₂) (s₃ : Finset ι₃)
        (f₁ : ι₁ → ℂ) (f₂ : ι₂ → ℂ) (f₃ : ι₃ → ℂ) (c : ℂ) :
        (∑ x ∈ s₁, f₁ x) * (∑ y ∈ s₂, f₂ y) * (∑ z ∈ s₃, f₃ z) * c =
          ∑ x ∈ s₁, ∑ y ∈ s₂, ∑ z ∈ s₃, f₁ x * f₂ y * f₃ z * c := by
      have h2 : (∑ x ∈ s₁, f₁ x) * (∑ y ∈ s₂, f₂ y) = ∑ x ∈ s₁, ∑ y ∈ s₂, f₁ x * f₂ y := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => Finset.mul_sum s₂ _ (f₁ x)
      rw [h2, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [hsum3 P P Finset.univ]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun a _ => ?_
    have hphase :
        e ((p : ℝ) * t) * e ((q : ℝ) * t) *
          e (((∑ i : Fin k, 2 ^ ((a i : ℕ) + 1) : ℕ) : ℝ) * t) * e (-(N : ℝ) * t) =
        e (((((p + q + ∑ i : Fin k, 2 ^ ((a i : ℕ) + 1) : ℕ) : ℤ) - (N : ℤ) : ℤ) : ℝ) * t) := by
      rw [← e_add, ← e_add, ← e_add]
      congr 1
      push_cast
      ring
    rw [← hphase, Complex.ofReal_mul]
    ring
  simp_rw [hexp]
  have hint_term : ∀ p ∈ P, ∀ q ∈ P, ∀ a : Fin k → Fin L,
      IntervalIntegrable
        (fun t : ℝ => ((Real.log (p : ℝ) * Real.log (q : ℝ) : ℝ) : ℂ) *
          e (((((p + q + ∑ i : Fin k, 2 ^ ((a i : ℕ) + 1) : ℕ) : ℤ) - (N : ℤ) : ℤ) : ℝ) * t))
        volume 0 1 := by
    intro p _ q _ a
    exact (continuous_const.mul (e_cont.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
  rw [integral_finset_sum_complex]
  · simp only [repCount, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [integral_finset_sum_complex]
    · refine Finset.sum_congr rfl fun q hq => ?_
      rw [integral_finset_sum_complex]
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [intervalIntegral.integral_const_mul, integral_e_int]
        have hiff : p + q + ∑ i : Fin k, 2 ^ ((a i : ℕ) + 1) = N ↔
            ((p + q + ∑ i : Fin k, 2 ^ ((a i : ℕ) + 1) : ℕ) : ℤ) - (N : ℤ) = 0 := by
          rw [sub_eq_zero]
          exact_mod_cast Iff.rfl
        by_cases h : p + q + ∑ i : Fin k, 2 ^ ((a i : ℕ) + 1) = N
        · have hz : ((p + q + ∑ i : Fin k, 2 ^ ((a i : ℕ) + 1) : ℕ) : ℤ) - (N : ℤ) = 0 := hiff.mp h
          rw [if_pos hz, if_pos h, mul_one]
        · have hnz : ((p + q + ∑ i : Fin k, 2 ^ ((a i : ℕ) + 1) : ℕ) : ℤ) - (N : ℤ) ≠ 0 :=
            fun hz => h (hiff.mpr hz)
          rw [if_neg hnz, if_neg h, mul_zero, Complex.ofReal_zero]
      · intro a _
        exact hint_term p hp q hq a
    · intro q hq
      exact intervalIntegrable_finset_sum_fun Finset.univ _ fun a _ => hint_term p hp q hq a
  · intro p hp
    exact intervalIntegrable_finset_sum_fun P _ fun q hq =>
      intervalIntegrable_finset_sum_fun Finset.univ _ fun a _ => hint_term p hp q hq a

/-- Exact circle-method Fourier integral identity for parityTwistedCount5. -/
theorem parityTwistedCount5_eq_integral (N1 N L : ℕ) :
    (parityTwistedCount5 N1 N L : ℂ) =
      ∫ t in (0 : ℝ)..1,
        (primeSum N1 N t) ^ 2 * (dyadicSum L t) ^ 3 * (parityDyadicSum L t) ^ 2 *
          e (-(N : ℝ) * t) := by
  let P := (Finset.Ioc N1 N).filter Nat.Prime
  have hprodG (t : ℝ) :
      (dyadicSum L t) ^ 3 * (parityDyadicSum L t) ^ 2 =
        ∑ a : Fin 5 → Fin L,
          ((-1 : ℂ) ^ (((a 0 : ℕ) + 1) + ((a 1 : ℕ) + 1))) *
            e (((∑ i : Fin 5, 2 ^ ((a i : ℕ) + 1) : ℕ) : ℝ) * t) := by
    let eEquiv : (Fin 5 → Fin L) ≃ (Fin L × Fin L × Fin L × Fin L × Fin L) :=
      { toFun := fun a => (a 0, a 1, a 2, a 3, a 4)
        invFun := fun ⟨j0, j1, j2, j3, j4⟩ i =>
          match i with
          | ⟨0, _⟩ => j0
          | ⟨1, _⟩ => j1
          | ⟨2, _⟩ => j2
          | ⟨3, _⟩ => j3
          | ⟨4, _⟩ => j4
        left_inv := by
          intro a
          funext i
          fin_cases i <;> rfl
        right_inv := by
          rintro ⟨j0, j1, j2, j3, j4⟩
          rfl }
    have hRHS :
        (∑ a : Fin 5 → Fin L,
          ((-1 : ℂ) ^ (((a 0 : ℕ) + 1) + ((a 1 : ℕ) + 1))) *
            e (((∑ i : Fin 5, 2 ^ ((a i : ℕ) + 1) : ℕ) : ℝ) * t)) =
        ∑ j0 : Fin L, ∑ j1 : Fin L, ∑ j2 : Fin L, ∑ j3 : Fin L, ∑ j4 : Fin L,
          ((-1 : ℂ) ^ (((j0 : ℕ) + 1) + ((j1 : ℕ) + 1))) *
            e (((2 ^ ((j0 : ℕ) + 1) + 2 ^ ((j1 : ℕ) + 1) + 2 ^ ((j2 : ℕ) + 1) +
              2 ^ ((j3 : ℕ) + 1) + 2 ^ ((j4 : ℕ) + 1) : ℕ) : ℝ) * t) := by
      rw [Fintype.sum_equiv eEquiv _ (fun x : Fin L × Fin L × Fin L × Fin L × Fin L =>
        ((-1 : ℂ) ^ (((x.1 : ℕ) + 1) + ((x.2.1 : ℕ) + 1))) *
          e (((2 ^ ((x.1 : ℕ) + 1) + 2 ^ ((x.2.1 : ℕ) + 1) + 2 ^ ((x.2.2.1 : ℕ) + 1) +
            2 ^ ((x.2.2.2.1 : ℕ) + 1) + 2 ^ ((x.2.2.2.2 : ℕ) + 1) : ℕ) : ℝ) * t))]
      · simp_rw [Fintype.sum_prod_type]
      · intro a
        dsimp [eEquiv]
        rw [Fin.sum_univ_five]
    rw [hRHS]
    have hG : dyadicSum L t = ∑ j : Fin L, e (((2 : ℕ) ^ ((j : ℕ) + 1) : ℝ) * t) := by
      unfold dyadicSum
      exact (Fin.sum_univ_eq_sum_range _ L).symm
    have hGt : parityDyadicSum L t =
        ∑ j : Fin L, ((-1 : ℂ) ^ ((j : ℕ) + 1)) * e (((2 : ℕ) ^ ((j : ℕ) + 1) : ℝ) * t) := by
      unfold parityDyadicSum
      exact (Fin.sum_univ_eq_sum_range _ L).symm
    rw [mul_comm, hG, hGt, pow_two, pow_three]
    have hsum2 (u v : Fin L → ℂ) :
        (∑ i : Fin L, u i) * (∑ j : Fin L, v j) = ∑ i : Fin L, ∑ j : Fin L, u i * v j := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => Finset.mul_sum Finset.univ v (u i)
    have hsum5 (f0 f1 f2 : Fin L → ℂ) :
        ((∑ j0 : Fin L, f0 j0) * (∑ j1 : Fin L, f1 j1)) *
          ((∑ j2 : Fin L, f2 j2) * ((∑ j3 : Fin L, f2 j3) * (∑ j4 : Fin L, f2 j4))) =
        ∑ j0 : Fin L, ∑ j1 : Fin L, ∑ j2 : Fin L, ∑ j3 : Fin L, ∑ j4 : Fin L,
          (f0 j0 * f1 j1) * (f2 j2 * (f2 j3 * f2 j4)) := by
      rw [hsum2 f0 f1, hsum2 f2 f2]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j0 _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j1 _ => ?_
      rw [Finset.sum_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j2 _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j3 _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    rw [hsum5]
    refine Finset.sum_congr rfl fun j0 _ => Finset.sum_congr rfl fun j1 _ =>
      Finset.sum_congr rfl fun j2 _ => Finset.sum_congr rfl fun j3 _ => Finset.sum_congr rfl fun j4 _ => ?_
    have he :
        e (((2 : ℕ) ^ ((j0 : ℕ) + 1) : ℝ) * t) * e (((2 : ℕ) ^ ((j1 : ℕ) + 1) : ℝ) * t) *
          (e (((2 : ℕ) ^ ((j2 : ℕ) + 1) : ℝ) * t) *
            (e (((2 : ℕ) ^ ((j3 : ℕ) + 1) : ℝ) * t) * e (((2 : ℕ) ^ ((j4 : ℕ) + 1) : ℝ) * t))) =
        e (((2 ^ ((j0 : ℕ) + 1) + 2 ^ ((j1 : ℕ) + 1) + 2 ^ ((j2 : ℕ) + 1) +
          2 ^ ((j3 : ℕ) + 1) + 2 ^ ((j4 : ℕ) + 1) : ℕ) : ℝ) * t) := by
      rw [← e_add, ← e_add, ← e_add, ← e_add]
      congr 1
      push_cast
      ring
    rw [← he, pow_add]
    ring
  have hexp (t : ℝ) :
      (primeSum N1 N t) ^ 2 * (dyadicSum L t) ^ 3 * (parityDyadicSum L t) ^ 2 * e (-(N : ℝ) * t) =
        ∑ p ∈ P, ∑ q ∈ P, ∑ a : Fin 5 → Fin L,
          (((((-1 : ℝ) ^ (((a 0 : ℕ) + 1) + ((a 1 : ℕ) + 1))) *
            (Real.log (p : ℝ) * Real.log (q : ℝ)) : ℝ) : ℂ) *
            e (((((p + q + ∑ i : Fin 5, 2 ^ ((a i : ℕ) + 1) : ℕ) : ℤ) - (N : ℤ) : ℤ) : ℝ) * t)) := by
    rw [mul_assoc ((primeSum N1 N t) ^ 2), hprodG t, sq]
    unfold primeSum
    change (∑ p ∈ P, ((Real.log (p : ℝ) : ℝ) : ℂ) * e ((p : ℝ) * t)) *
        (∑ q ∈ P, ((Real.log (q : ℝ) : ℝ) : ℂ) * e ((q : ℝ) * t)) *
        (∑ a : Fin 5 → Fin L, ((-1 : ℂ) ^ (((a 0 : ℕ) + 1) + ((a 1 : ℕ) + 1))) *
          e (((∑ i : Fin 5, 2 ^ ((a i : ℕ) + 1) : ℕ) : ℝ) * t)) *
        e (-(N : ℝ) * t) = _
    have hsum3 {ι₁ ι₂ ι₃ : Type} (s₁ : Finset ι₁) (s₂ : Finset ι₂) (s₃ : Finset ι₃)
        (f₁ : ι₁ → ℂ) (f₂ : ι₂ → ℂ) (f₃ : ι₃ → ℂ) (c : ℂ) :
        (∑ x ∈ s₁, f₁ x) * (∑ y ∈ s₂, f₂ y) * (∑ z ∈ s₃, f₃ z) * c =
          ∑ x ∈ s₁, ∑ y ∈ s₂, ∑ z ∈ s₃, f₁ x * f₂ y * f₃ z * c := by
      have h2 : (∑ x ∈ s₁, f₁ x) * (∑ y ∈ s₂, f₂ y) = ∑ x ∈ s₁, ∑ y ∈ s₂, f₁ x * f₂ y := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => Finset.mul_sum s₂ _ (f₁ x)
      rw [h2, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [hsum3 P P Finset.univ]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun a _ => ?_
    have hphase :
        e ((p : ℝ) * t) * e ((q : ℝ) * t) *
          e (((∑ i : Fin 5, 2 ^ ((a i : ℕ) + 1) : ℕ) : ℝ) * t) * e (-(N : ℝ) * t) =
        e (((((p + q + ∑ i : Fin 5, 2 ^ ((a i : ℕ) + 1) : ℕ) : ℤ) - (N : ℤ) : ℤ) : ℝ) * t) := by
      rw [← e_add, ← e_add, ← e_add]
      congr 1
      push_cast
      ring
    rw [← hphase]
    push_cast
    ring
  simp_rw [hexp]
  have hint_term : ∀ p ∈ P, ∀ q ∈ P, ∀ a : Fin 5 → Fin L,
      IntervalIntegrable
        (fun t : ℝ => (((((-1 : ℝ) ^ (((a 0 : ℕ) + 1) + ((a 1 : ℕ) + 1))) *
          (Real.log (p : ℝ) * Real.log (q : ℝ)) : ℝ) : ℂ) *
          e (((((p + q + ∑ i : Fin 5, 2 ^ ((a i : ℕ) + 1) : ℕ) : ℤ) - (N : ℤ) : ℤ) : ℝ) * t)))
        volume 0 1 := by
    intro p _ q _ a
    exact (continuous_const.mul (e_cont.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
  rw [integral_finset_sum_complex]
  · simp only [parityTwistedCount5, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [integral_finset_sum_complex]
    · refine Finset.sum_congr rfl fun q hq => ?_
      rw [integral_finset_sum_complex]
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [intervalIntegral.integral_const_mul, integral_e_int]
        have hiff : p + q + ∑ i : Fin 5, 2 ^ ((a i : ℕ) + 1) = N ↔
            ((p + q + ∑ i : Fin 5, 2 ^ ((a i : ℕ) + 1) : ℕ) : ℤ) - (N : ℤ) = 0 := by
          rw [sub_eq_zero]
          exact_mod_cast Iff.rfl
        by_cases h : p + q + ∑ i : Fin 5, 2 ^ ((a i : ℕ) + 1) = N
        · have hz : ((p + q + ∑ i : Fin 5, 2 ^ ((a i : ℕ) + 1) : ℕ) : ℤ) - (N : ℤ) = 0 := hiff.mp h
          rw [if_pos hz, if_pos h, mul_one]
        · have hnz : ((p + q + ∑ i : Fin 5, 2 ^ ((a i : ℕ) + 1) : ℕ) : ℤ) - (N : ℤ) ≠ 0 :=
            fun hz => h (hiff.mpr hz)
          rw [if_neg hnz, if_neg h, mul_zero, Complex.ofReal_zero]
      · intro a _
        exact hint_term p hp q hq a
    · intro q hq
      exact intervalIntegrable_finset_sum_fun Finset.univ _ fun a _ => hint_term p hp q hq a
  · intro p hp
    exact intervalIntegrable_finset_sum_fun P _ fun q hq =>
      intervalIntegrable_finset_sum_fun Finset.univ _ fun a _ => hint_term p hp q hq a

/-- Direct signed-polynomial circle-method reduction for K = 5 (unweighted Case 1: 3 does not divide N,
and parity-twisted Case 2: 3 divides N, unified via twist parameter d in {0, 1}). -/
theorem linnik_five_direct_reduction
    {N1 N L : ℕ} (hL : 0 < L)
    {c4 c3 d H Mfac lhs err_exc : ℝ}
    (hc4 : 0 ≤ c4) (hc3 : 0 ≤ c3) (hd : d = 0 ∨ d = 1)
    (hH : 0 ≤ H) (_hMfac : 0 ≤ Mfac)
    (Mset Eset : Set ℝ)
    (hMmeas : MeasurableSet Mset) (hEmeas : MeasurableSet Eset)
    (hmaj :
      2 * (N : ℝ) * (L : ℝ) ^ 5 * lhs ≤
        (∫ t in Set.Ioc (0 : ℝ) 1 ∩ Mset,
          (primeSum N1 N t) ^ 2 * (dyadicSum L t) ^ 2 *
            ((dyadicSum L t) ^ 3 + (d : ℂ) * dyadicSum L t * (parityDyadicSum L t) ^ 2 -
              (c4 * (L : ℝ) : ℂ) * (dyadicSum L t) ^ 2 -
              (c3 * ((L : ℝ) ^ 2) : ℂ) * dyadicSum L t) *
            e (-(N : ℝ) * t)).re)
    (hpoly : ∀ t ∈ (Set.Ioc (0 : ℝ) 1 \ Mset) \ Eset,
      ‖(dyadicSum L t / (L : ℂ)) ^ 3 +
          (d : ℂ) * (dyadicSum L t / (L : ℂ)) * (parityDyadicSum L t / (L : ℂ)) ^ 2 -
          (c4 : ℂ) * (dyadicSum L t / (L : ℂ)) ^ 2 -
          (c3 : ℂ) * (dyadicSum L t / (L : ℂ))‖ ≤ H)
    (hsieve :
      ∫ t in Set.Ioc (0 : ℝ) 1 \ Mset, ‖primeSum N1 N t * dyadicSum L t‖ ^ 2 ≤
        2 * Mfac * (N : ℝ) * (L : ℝ) ^ 2)
    (hexc :
      ∫ t in (Set.Ioc (0 : ℝ) 1 \ Mset) ∩ Eset,
        ‖(primeSum N1 N t) ^ 2 * (dyadicSum L t) ^ 2 *
          ((dyadicSum L t) ^ 3 + (d : ℂ) * dyadicSum L t * (parityDyadicSum L t) ^ 2 -
            (c4 * (L : ℝ) : ℂ) * (dyadicSum L t) ^ 2 -
            (c3 * ((L : ℝ) ^ 2) : ℂ) * dyadicSum L t) *
          e (-(N : ℝ) * t)‖ ≤
        2 * (N : ℝ) * (L : ℝ) ^ 5 * err_exc)
    (hmargin : H * Mfac + err_exc < lhs)
    (hN : 0 < N) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧
      ∃ a : Fin 5 → ℕ, (∀ i, a i < L) ∧ N = p + q + ∑ i : Fin 5, 2 ^ (a i + 1) := by
  let Ppoly : ℝ → ℂ := fun t =>
    (dyadicSum L t) ^ 3 + (d : ℂ) * dyadicSum L t * (parityDyadicSum L t) ^ 2 -
      (c4 * (L : ℝ) : ℂ) * (dyadicSum L t) ^ 2 -
      (c3 * ((L : ℝ) ^ 2) : ℂ) * dyadicSum L t
  let F : ℝ → ℂ := fun t =>
    (primeSum N1 N t) ^ 2 * (dyadicSum L t) ^ 2 * Ppoly t * e (-(N : ℝ) * t)
  have hFcont : Continuous F := by
    have h1 := primeSum_cont N1 N
    have h2 := dyadicSum_cont L
    have h3 := parityDyadicSum_cont L
    have h4 := e_cont
    have hP : Continuous Ppoly := by
      dsimp [Ppoly]
      fun_prop
    dsimp [F]
    fun_prop
  have hFint : IntegrableOn F (Set.Ioc (0 : ℝ) 1) volume :=
    hFcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hcomb_eq :
      ((repCount N1 N L 5 + d * parityTwistedCount5 N1 N L -
          c4 * (L : ℝ) * repCount N1 N L 4 -
          c3 * ((L : ℝ) ^ 2) * repCount N1 N L 3 : ℝ) : ℂ) =
        ∫ t in (0 : ℝ)..1, F t := by
    have h5 := repCount_eq_integral N1 N L 5
    have h5t := parityTwistedCount5_eq_integral N1 N L
    have h4 := repCount_eq_integral N1 N L 4
    have h3 := repCount_eq_integral N1 N L 3
    have hFsplit : ∀ t : ℝ, F t =
        (primeSum N1 N t) ^ 2 * (dyadicSum L t) ^ 5 * e (-(N : ℝ) * t) +
        (d : ℂ) * ((primeSum N1 N t) ^ 2 * (dyadicSum L t) ^ 3 * (parityDyadicSum L t) ^ 2 * e (-(N : ℝ) * t)) -
        ((c4 * (L : ℝ) : ℝ) : ℂ) * ((primeSum N1 N t) ^ 2 * (dyadicSum L t) ^ 4 * e (-(N : ℝ) * t)) -
        ((c3 * ((L : ℝ) ^ 2) : ℝ) : ℂ) * ((primeSum N1 N t) ^ 2 * (dyadicSum L t) ^ 3 * e (-(N : ℝ) * t)) := by
      intro t
      dsimp [F, Ppoly]
      push_cast
      ring
    simp_rw [hFsplit]
    have hi5 : IntervalIntegrable (fun t => (primeSum N1 N t) ^ 2 * (dyadicSum L t) ^ 5 * e (-(N : ℝ) * t)) volume 0 1 :=
      (Continuous.intervalIntegrable (by have := primeSum_cont N1 N; have := dyadicSum_cont L; have := e_cont; fun_prop) 0 1)
    have hi5t : IntervalIntegrable (fun t => (d : ℂ) * ((primeSum N1 N t) ^ 2 * (dyadicSum L t) ^ 3 * (parityDyadicSum L t) ^ 2 * e (-(N : ℝ) * t))) volume 0 1 :=
      (Continuous.intervalIntegrable (by have := primeSum_cont N1 N; have := dyadicSum_cont L; have := parityDyadicSum_cont L; have := e_cont; fun_prop) 0 1)
    have hi4 : IntervalIntegrable (fun t => ((c4 * (L : ℝ) : ℝ) : ℂ) * ((primeSum N1 N t) ^ 2 * (dyadicSum L t) ^ 4 * e (-(N : ℝ) * t))) volume 0 1 :=
      (Continuous.intervalIntegrable (by have := primeSum_cont N1 N; have := dyadicSum_cont L; have := e_cont; fun_prop) 0 1)
    have hi3 : IntervalIntegrable (fun t => ((c3 * ((L : ℝ) ^ 2) : ℝ) : ℂ) * ((primeSum N1 N t) ^ 2 * (dyadicSum L t) ^ 3 * e (-(N : ℝ) * t))) volume 0 1 :=
      (Continuous.intervalIntegrable (by have := primeSum_cont N1 N; have := dyadicSum_cont L; have := e_cont; fun_prop) 0 1)
    rw [intervalIntegral.integral_sub ((hi5.add hi5t).sub hi4) hi3,
      intervalIntegral.integral_sub (hi5.add hi5t) hi4,
      intervalIntegral.integral_add hi5 hi5t,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      ← h5, ← h5t, ← h4, ← h3]
    push_cast
    ring
  have hcomb_re :
      repCount N1 N L 5 + d * parityTwistedCount5 N1 N L -
        c4 * (L : ℝ) * repCount N1 N L 4 -
        c3 * ((L : ℝ) ^ 2) * repCount N1 N L 3 =
      (∫ t in Set.Ioc (0 : ℝ) 1, F t).re := by
    have h0 := congrArg Complex.re hcomb_eq
    simp only [Complex.ofReal_re] at h0
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] at h0
    exact h0
  have hsplit_M :
      (∫ t in Set.Ioc (0 : ℝ) 1, F t) =
        (∫ t in Set.Ioc (0 : ℝ) 1 ∩ Mset, F t) +
        (∫ t in Set.Ioc (0 : ℝ) 1 \ Mset, F t) := by
    have hU : Set.Ioc (0 : ℝ) 1 = (Set.Ioc (0 : ℝ) 1 ∩ Mset) ∪ (Set.Ioc (0 : ℝ) 1 \ Mset) := by
      ext t; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]; tauto
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1 ∩ Mset) (Set.Ioc (0 : ℝ) 1 \ Mset) :=
      Set.disjoint_left.mpr fun t ht1 ht2 => ht2.2 ht1.2
    conv_lhs => rw [hU]
    exact setIntegral_union hdisj (measurableSet_Ioc.diff hMmeas)
      (hFint.mono_set Set.inter_subset_left) (hFint.mono_set Set.sdiff_subset)
  have hsplit_E :
      (∫ t in Set.Ioc (0 : ℝ) 1 \ Mset, F t) =
        (∫ t in (Set.Ioc (0 : ℝ) 1 \ Mset) \ Eset, F t) +
        (∫ t in (Set.Ioc (0 : ℝ) 1 \ Mset) ∩ Eset, F t) := by
    have hU : Set.Ioc (0 : ℝ) 1 \ Mset =
        ((Set.Ioc (0 : ℝ) 1 \ Mset) \ Eset) ∪ ((Set.Ioc (0 : ℝ) 1 \ Mset) ∩ Eset) := by
      ext t; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]; tauto
    have hdisj : Disjoint ((Set.Ioc (0 : ℝ) 1 \ Mset) \ Eset) ((Set.Ioc (0 : ℝ) 1 \ Mset) ∩ Eset) :=
      Set.disjoint_left.mpr fun t ht1 ht2 => ht1.2 ht2.2
    conv_lhs => rw [hU]
    exact setIntegral_union hdisj ((measurableSet_Ioc.diff hMmeas).inter hEmeas)
      (hFint.mono_set (Set.sdiff_subset.trans Set.sdiff_subset))
      (hFint.mono_set (Set.inter_subset_left.trans Set.sdiff_subset))
  have hgood_bound :
      ‖∫ t in (Set.Ioc (0 : ℝ) 1 \ Mset) \ Eset, F t‖ ≤
        2 * (N : ℝ) * (L : ℝ) ^ 5 * (H * Mfac) := by
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
    have hLne : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    have hpt : ∀ t ∈ (Set.Ioc (0 : ℝ) 1 \ Mset) \ Eset,
        ‖F t‖ ≤ H * (L : ℝ) ^ 3 * ‖primeSum N1 N t * dyadicSum L t‖ ^ 2 := by
      intro t ht
      have hPnorm : ‖Ppoly t‖ ≤ H * (L : ℝ) ^ 3 := by
        have hscale : Ppoly t = ((L : ℂ) ^ 3) *
            ((dyadicSum L t / (L : ℂ)) ^ 3 +
              (d : ℂ) * (dyadicSum L t / (L : ℂ)) * (parityDyadicSum L t / (L : ℂ)) ^ 2 -
              (c4 : ℂ) * (dyadicSum L t / (L : ℂ)) ^ 2 -
              (c3 : ℂ) * (dyadicSum L t / (L : ℂ))) := by
          dsimp [Ppoly]
          field_simp [hLne]
        rw [hscale, norm_mul, norm_pow, Complex.norm_natCast]
        have hp := hpoly t ht
        nlinarith [pow_nonneg hLpos.le 3]
      calc
        ‖F t‖ = ‖primeSum N1 N t‖ ^ 2 * ‖dyadicSum L t‖ ^ 2 * ‖Ppoly t‖ * ‖e (-(N : ℝ) * t)‖ := by
          dsimp [F]
          simp only [norm_mul, norm_pow]
        _ = ‖Ppoly t‖ * ‖primeSum N1 N t * dyadicSum L t‖ ^ 2 := by
          rw [norm_e, mul_one, norm_mul, mul_pow]
          ring
        _ ≤ H * (L : ℝ) ^ 3 * ‖primeSum N1 N t * dyadicSum L t‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hPnorm (sq_nonneg _)
    have hSG_cont : Continuous (fun t => ‖primeSum N1 N t * dyadicSum L t‖ ^ 2) := by
      have := primeSum_cont N1 N
      have := dyadicSum_cont L
      fun_prop
    have hSG_int : IntegrableOn (fun t => ‖primeSum N1 N t * dyadicSum L t‖ ^ 2)
        (Set.Ioc (0 : ℝ) 1 \ Mset) volume :=
      (hSG_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).mono_set Set.sdiff_subset
    have hnorm_le := MeasureTheory.norm_integral_le_integral_norm
      (f := F) (μ := volume.restrict ((Set.Ioc (0 : ℝ) 1 \ Mset) \ Eset))
    have hint1 : ∫ t in (Set.Ioc (0 : ℝ) 1 \ Mset) \ Eset, ‖F t‖ ≤
        ∫ t in (Set.Ioc (0 : ℝ) 1 \ Mset) \ Eset, H * (L : ℝ) ^ 3 * ‖primeSum N1 N t * dyadicSum L t‖ ^ 2 := by
      refine setIntegral_mono_on (hFint.mono_set (Set.sdiff_subset.trans Set.sdiff_subset)).norm
        ((hSG_int.mono_set Set.sdiff_subset).const_mul _)
        ((measurableSet_Ioc.diff hMmeas).diff hEmeas) hpt
    have hint2 : ∫ t in (Set.Ioc (0 : ℝ) 1 \ Mset) \ Eset, ‖primeSum N1 N t * dyadicSum L t‖ ^ 2 ≤
        ∫ t in Set.Ioc (0 : ℝ) 1 \ Mset, ‖primeSum N1 N t * dyadicSum L t‖ ^ 2 :=
      setIntegral_mono_set hSG_int
        (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        (Filter.Eventually.of_forall Set.sdiff_subset)
    calc
      ‖∫ t in (Set.Ioc (0 : ℝ) 1 \ Mset) \ Eset, F t‖
        ≤ ∫ t in (Set.Ioc (0 : ℝ) 1 \ Mset) \ Eset, ‖F t‖ := hnorm_le
      _ ≤ ∫ t in (Set.Ioc (0 : ℝ) 1 \ Mset) \ Eset,
            H * (L : ℝ) ^ 3 * ‖primeSum N1 N t * dyadicSum L t‖ ^ 2 := hint1
      _ = H * (L : ℝ) ^ 3 *
            ∫ t in (Set.Ioc (0 : ℝ) 1 \ Mset) \ Eset, ‖primeSum N1 N t * dyadicSum L t‖ ^ 2 :=
        integral_const_mul _ _
      _ ≤ H * (L : ℝ) ^ 3 *
            ∫ t in Set.Ioc (0 : ℝ) 1 \ Mset, ‖primeSum N1 N t * dyadicSum L t‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hint2 (mul_nonneg hH (pow_nonneg hLpos.le 3))
      _ ≤ H * (L : ℝ) ^ 3 * (2 * Mfac * (N : ℝ) * (L : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hsieve (mul_nonneg hH (pow_nonneg hLpos.le 3))
      _ = 2 * (N : ℝ) * (L : ℝ) ^ 5 * (H * Mfac) := by ring
  have hexc_bound :
      ‖∫ t in (Set.Ioc (0 : ℝ) 1 \ Mset) ∩ Eset, F t‖ ≤
        2 * (N : ℝ) * (L : ℝ) ^ 5 * err_exc :=
    (MeasureTheory.norm_integral_le_integral_norm _).trans hexc
  have hre_minor :
      -(2 * (N : ℝ) * (L : ℝ) ^ 5 * (H * Mfac + err_exc)) ≤
        (∫ t in Set.Ioc (0 : ℝ) 1 \ Mset, F t).re := by
    rw [hsplit_E, Complex.add_re]
    have h1 : -(‖∫ t in (Set.Ioc (0 : ℝ) 1 \ Mset) \ Eset, F t‖) ≤
        (∫ t in (Set.Ioc (0 : ℝ) 1 \ Mset) \ Eset, F t).re := by
      linarith [Complex.abs_re_le_norm (∫ t in (Set.Ioc (0 : ℝ) 1 \ Mset) \ Eset, F t),
        neg_abs_le (∫ t in (Set.Ioc (0 : ℝ) 1 \ Mset) \ Eset, F t).re]
    have h2 : -(‖∫ t in (Set.Ioc (0 : ℝ) 1 \ Mset) ∩ Eset, F t‖) ≤
        (∫ t in (Set.Ioc (0 : ℝ) 1 \ Mset) ∩ Eset, F t).re := by
      linarith [Complex.abs_re_le_norm (∫ t in (Set.Ioc (0 : ℝ) 1 \ Mset) ∩ Eset, F t),
        neg_abs_le (∫ t in (Set.Ioc (0 : ℝ) 1 \ Mset) ∩ Eset, F t).re]
    linarith
  have hcomb_pos :
      0 < repCount N1 N L 5 + d * parityTwistedCount5 N1 N L -
        c4 * (L : ℝ) * repCount N1 N L 4 -
        c3 * ((L : ℝ) ^ 2) * repCount N1 N L 3 := by
    rw [hcomb_re, hsplit_M, Complex.add_re]
    have hNL : 0 < 2 * (N : ℝ) * (L : ℝ) ^ 5 := by positivity
    have hdiff : 0 < 2 * (N : ℝ) * (L : ℝ) ^ 5 * (lhs - (H * Mfac + err_exc)) :=
      mul_pos hNL (sub_pos.mpr hmargin)
    linarith
  have hr5_pos : 0 < repCount N1 N L 5 := by
    have hr4 : 0 ≤ c4 * (L : ℝ) * repCount N1 N L 4 :=
      mul_nonneg (mul_nonneg hc4 (Nat.cast_nonneg L)) (repCount_nonneg N1 N L 4)
    have hr3 : 0 ≤ c3 * ((L : ℝ) ^ 2) * repCount N1 N L 3 :=
      mul_nonneg (mul_nonneg hc3 (sq_nonneg _)) (repCount_nonneg N1 N L 3)
    rcases hd with rfl | rfl
    · linarith
    · have htw := parity_coupled_le_two_mul N1 N L
      linarith
  exact exists_repr_of_repCount_pos hr5_pos

end
end Goldbach.LinnikFiveDirect
