import Mathlib
import Conjectures.Bsd.ClosureHwCelltestsRadial.Part1

noncomputable section

open MeasureTheory ProbabilityTheory Polynomial

namespace Conjectures.Bsd.GHF

open Conjectures.Bsd.SeedTests.Window

/-! ## Gaussian moments -/

lemma intg_pow (k : ℕ) : Integrable (fun x : ℝ => x ^ k) gauss := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have h := (memLp_id_gaussianReal' (μ := 0) (v := 2) (k : ENNReal) (by simp)).integrable_norm_pow
    hk.ne'
  refine h.mono' (continuous_pow k).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  simp [norm_pow]

lemma gm (a : ℝ) : ∫ x, Real.exp (a * x) ∂gauss = Real.exp (a ^ 2) := by
  have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := 2)) a
  simp only [mgf, id_eq] at h
  show ∫ x, Real.exp (a * x) ∂(gaussianReal 0 2) = _
  rw [h]
  congr 1
  push_cast
  ring

def fm (n : ℕ) (t : ℝ) : ℝ := ∫ x, x ^ n * Real.exp (t * x) ∂gauss

lemma fm_deriv (n : ℕ) (t : ℝ) : HasDerivAt (fm n) (fm (n+1) t) t := by
  have h : t ∈ interior (integrableExpSet id gauss) := by
    rw [integrableExpSet_id_gaussianReal, interior_univ]; exact Set.mem_univ _
  exact hasDerivAt_integral_pow_mul_exp_real h n

lemma fm_zero (t : ℝ) : fm 0 t = Real.exp (t ^ 2) := by
  simp only [fm, pow_zero, one_mul]
  exact gm t

lemma fm_one (t : ℝ) : fm 1 t = 2 * t * Real.exp (t ^ 2) := by
  have h2 : HasDerivAt (fm 0) (Real.exp (t ^ 2) * (2 * t)) t := by
    have e : fm 0 = fun t => Real.exp (t ^ 2) := funext fm_zero
    rw [e]
    have a := (hasDerivAt_pow 2 t).exp
    convert a using 1
    simp
  have h1 := (fm_deriv 0 t).unique h2
  simp only [zero_add] at h1
  rw [h1]
  ring

lemma fm_rec (n : ℕ) : ∀ t, fm (n+2) t = 2 * t * fm (n+1) t + 2 * ((n:ℝ)+1) * fm n t := by
  induction n with
  | zero =>
    intro t
    have e : fm 1 = fun t => 2 * t * Real.exp (t ^ 2) := funext fm_one
    have h2 : HasDerivAt (fm 1) (2 * Real.exp (t ^ 2) + 2 * t * (Real.exp (t ^ 2) * (2 * t))) t := by
      rw [e]
      have a := ((hasDerivAt_id t).const_mul (2:ℝ)).mul ((hasDerivAt_pow 2 t).exp)
      convert a using 1 <;> first | (funext y; simp) | simp
    have h1 := (fm_deriv 1 t).unique h2
    simp only [show (1:ℕ) + 1 = 2 from rfl] at h1
    simp only [Nat.cast_zero, zero_add]
    rw [h1, fm_one, fm_zero]
    ring
  | succ n ih =>
    intro t
    have a := ((hasDerivAt_id t).const_mul (2:ℝ)).mul (fm_deriv (n+1) t)
    have b := (fm_deriv n t).const_mul (2 * ((n:ℝ)+1))
    have hg : HasDerivAt (fm (n+2))
        (2 * 1 * fm (n+1) t + 2 * id t * fm (n+1+1) t + 2 * ((n:ℝ)+1) * fm (n+1) t) t :=
      (a.add b).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ih s)
    have h1 := (fm_deriv (n+2) t).unique hg
    simp only [show n + 1 + 1 = n + 2 from rfl, id] at h1
    show fm (n+2+1) t = 2 * t * fm (n+2) t + 2 * (((n+1:ℕ):ℝ)+1) * fm (n+1) t
    rw [h1]
    push_cast
    ring

lemma mom_rec (k : ℕ) : ∫ x, x ^ (k+2) ∂gauss = 2 * ((k:ℝ)+1) * ∫ x, x ^ k ∂gauss := by
  have h := fm_rec k 0
  simp only [fm, zero_mul, Real.exp_zero, mul_one, mul_zero, zero_add] at h
  exact h

/-! ## Stein identity for polynomials -/

lemma intg_poly (p : Polynomial ℝ) : Integrable (fun x => p.eval x) gauss := by
  have e : (fun x => p.eval x) = fun x => ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * x ^ i := by
    funext x; exact eval_eq_sum_range x
  rw [e]
  exact integrable_finsetSum _ fun i _ => (intg_pow i).const_mul _

lemma intg_xpoly (p : Polynomial ℝ) : Integrable (fun x => x * p.eval x) gauss := by
  refine (intg_poly (X * p)).congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [eval_mul, eval_X]

lemma stein (p : Polynomial ℝ) :
    ∫ x, x * p.eval x ∂gauss = 2 * ∫ x, (derivative p).eval x ∂gauss := by
  refine Polynomial.induction_on' p (fun p q hp hq => ?_) (fun n a => ?_)
  · simp only [eval_add, mul_add, derivative_add]
    rw [integral_add (intg_xpoly p) (intg_xpoly q), integral_add (intg_poly _) (intg_poly _), hp, hq,
      mul_add]
  · simp only [eval_monomial, derivative_monomial]
    rw [show (fun x : ℝ => x * (a * x ^ n)) = fun x => a * x ^ (n+1) from funext fun x => by ring,
      integral_const_mul, integral_const_mul]
    rcases n with _ | k
    · simp
    · rw [show k + 1 + 1 = k + 2 from rfl, Nat.add_sub_cancel, mom_rec]
      push_cast
      ring

def Eg (R : Polynomial ℝ) : ℝ := ∫ x, R.eval x ∂gauss

lemma Eg_add (R S : Polynomial ℝ) : Eg (R + S) = Eg R + Eg S := by
  simp only [Eg, eval_add]; exact integral_add (intg_poly R) (intg_poly S)

lemma Eg_sub (R S : Polynomial ℝ) : Eg (R - S) = Eg R - Eg S := by
  simp only [Eg, eval_sub]; exact integral_sub (intg_poly R) (intg_poly S)

lemma Eg_Cmul (c : ℝ) (R : Polynomial ℝ) : Eg (C c * R) = c * Eg R := by
  simp only [Eg, eval_mul, eval_C]; exact integral_const_mul c _

lemma Eg_X (R : Polynomial ℝ) : Eg (X * R) = 2 * Eg (derivative R) := by
  simp only [Eg, eval_mul, eval_X]; exact stein R

lemma Eg_one : Eg 1 = 1 := by simp [Eg]

/-! ## Hermite polynomials -/

def hp : ℕ → Polynomial ℝ
  | 0 => 1
  | n+1 => X * hp n - C 2 * derivative (hp n)

lemma hp_succ (n : ℕ) : hp (n+1) = X * hp n - C 2 * derivative (hp n) := rfl

lemma hp_deriv (n : ℕ) : derivative (hp (n+1)) = C ((n:ℝ)+1) * hp n := by
  induction n with
  | zero => simp [hp]
  | succ n ih =>
    rw [hp_succ (n+1), derivative_sub, derivative_mul, derivative_X, derivative_C_mul, ih,
      derivative_C_mul, hp_succ n]
    simp only [Nat.cast_succ, map_add, map_one]
    ring

lemma hp_eval_rec (n : ℕ) (u : ℝ) :
    (hp (n+2)).eval u = u * (hp (n+1)).eval u - 2 * ((n:ℝ)+1) * (hp n).eval u := by
  show (X * hp (n+1) - C 2 * derivative (hp (n+1))).eval u = _
  rw [hp_deriv]
  simp only [eval_sub, eval_mul, eval_X, eval_C]
  ring

lemma hp_neg (n : ℕ) (u : ℝ) : (hp n).eval (-u) = (-1) ^ n * (hp n).eval u ∧
    (hp (n+1)).eval (-u) = (-1) ^ (n+1) * (hp (n+1)).eval u := by
  induction n with
  | zero => constructor <;> simp [hp]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    show (hp (n+2)).eval (-u) = (-1) ^ (n+2) * (hp (n+2)).eval u
    rw [hp_eval_rec, hp_eval_rec, ih.1, ih.2]
    ring

def cf (k j : ℕ) : ℝ :=
  if 2 * j ≤ k then (k.factorial : ℝ) * (-1) ^ j / ((j.factorial : ℝ) * ((k - 2 * j).factorial : ℝ))
  else 0

def ES (k : ℕ) (u : ℝ) : ℝ := ∑ j ∈ Finset.range (k+1), cf k j * u ^ (k - 2 * j)

lemma cf_zero (k : ℕ) : cf k 0 = 1 := by
  simp [cf, Nat.factorial_ne_zero]

set_option maxHeartbeats 1000000 in
lemma cf_step (n j : ℕ) :
    cf (n+2) (j+1) = cf (n+1) (j+1) - 2 * ((n:ℝ)+1) * cf n j := by
  rcases lt_trichotomy (2*j) n with h | h | h
  · obtain ⟨r, rfl⟩ : ∃ r, n = 2*j+1+r := ⟨n - (2*j+1), by omega⟩
    have c1 : 2*(j+1) ≤ 2*j+1+r+2 := by omega
    have c2 : 2*(j+1) ≤ 2*j+1+r+1 := by omega
    have c3 : 2*j ≤ 2*j+1+r := by omega
    rw [cf, cf, cf, if_pos c1, if_pos c2, if_pos c3,
      show 2*j+1+r+2 - 2*(j+1) = r+1 by omega, show 2*j+1+r+1 - 2*(j+1) = r by omega,
      show 2*j+1+r - 2*j = r+1 by omega]
    simp only [Nat.factorial_succ]
    have h1 : (j.factorial : ℝ) ≠ 0 := by positivity
    have h2 : (r.factorial : ℝ) ≠ 0 := by positivity
    have h3 : ((2*j+1+r).factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  · subst h
    have c1 : 2*(j+1) ≤ 2*j+2 := by omega
    have c2 : ¬ 2*(j+1) ≤ 2*j+1 := by omega
    have c3 : 2*j ≤ 2*j := le_rfl
    rw [cf, cf, cf, if_pos c1, if_neg c2, if_pos c3, show 2*j+2 - 2*(j+1) = 0 by omega,
      Nat.sub_self]
    simp only [Nat.factorial_succ, Nat.factorial_zero]
    have h1 : (j.factorial : ℝ) ≠ 0 := by positivity
    have h3 : ((2*j).factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  · have c1 : ¬ 2*(j+1) ≤ n+2 := by omega
    have c2 : ¬ 2*(j+1) ≤ n+1 := by omega
    have c3 : ¬ 2*j ≤ n := by omega
    rw [cf, cf, cf, if_neg c1, if_neg c2, if_neg c3]
    ring

lemma ES_ext (k M : ℕ) (hM : k + 1 ≤ M) (u : ℝ) :
    ES k u = ∑ j ∈ Finset.range M, cf k j * u ^ (k - 2 * j) := by
  unfold ES
  refine Finset.sum_subset (Finset.range_mono hM) fun j _ hj => ?_
  rw [Finset.mem_range, not_lt] at hj
  rw [cf, if_neg (show ¬ 2 * j ≤ k by omega), zero_mul]

lemma ESR (n : ℕ) (u : ℝ) : ES (n+2) u = u * ES (n+1) u - 2 * ((n:ℝ)+1) * ES n u := by
  rw [ES_ext (n+1) (n+2+1) (by omega) u, ES_ext n (n+2) (by omega) u]
  unfold ES
  rw [Finset.sum_range_succ' _ (n+2), Finset.sum_range_succ' _ (n+2), mul_add,
    Finset.mul_sum, Finset.mul_sum, cf_zero, cf_zero]
  have key : ∀ j ∈ Finset.range (n+2), cf (n+2) (j+1) * u ^ (n+2 - 2*(j+1))
      = u * (cf (n+1) (j+1) * u ^ (n+1 - 2*(j+1))) - 2 * ((n:ℝ)+1) * (cf n j * u ^ (n - 2*j)) := by
    intro j _
    rw [cf_step, show n + 2 - 2 * (j+1) = n - 2*j by omega]
    rcases le_or_gt (2*(j+1)) (n+1) with h | h
    · rw [show n - 2*j = (n + 1 - 2*(j+1)) + 1 by omega]
      ring
    · rw [cf, if_neg (show ¬ 2*(j+1) ≤ n+1 by omega)]
      ring
  rw [Finset.sum_congr rfl key, Finset.sum_sub_distrib]
  simp only [mul_zero, Nat.sub_zero, one_mul]
  ring

lemma hp_eval2 (n : ℕ) (u : ℝ) : (hp n).eval u = ES n u ∧ (hp (n+1)).eval u = ES (n+1) u := by
  induction n with
  | zero =>
    constructor
    · simp [hp, ES, cf]
    · simp [hp, ES, cf, Finset.sum_range_succ]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    show (hp (n+2)).eval u = ES (n+2) u
    rw [hp_eval_rec, ESR, ih.1, ih.2]

lemma HS (k : ℕ) (u : ℝ) :
    (Nat.factorial k : ℝ) * Finset.sum (Finset.range (k / 2 + 1)) (fun j =>
        (-1 : ℝ) ^ j * u ^ (k - 2 * j) / ((Nat.factorial j : ℝ) * (Nat.factorial (k - 2 * j) : ℝ)))
      = ES k u := by
  have h : ES k u = ∑ j ∈ Finset.range (k/2+1), cf k j * u ^ (k - 2*j) := by
    unfold ES
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_
    rw [Finset.mem_range, not_lt] at hj
    rw [cf, if_neg (show ¬ 2 * j ≤ k by omega), zero_mul]
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [cf, if_pos (show 2 * j ≤ k by omega)]
  ring

/-! ## Pair integrals -/

lemma intg_comp2 (A B : Polynomial ℝ) (a b : ℝ) :
    Integrable (fun z : ℝ × ℝ => A.eval z.1 * B.eval (a * z.1 + b * z.2)) (gauss.prod gauss) := by
  have e : (fun z : ℝ × ℝ => A.eval z.1 * B.eval (a * z.1 + b * z.2)) = fun z =>
      ∑ i ∈ Finset.range (B.natDegree + 1), ∑ k ∈ Finset.range (i + 1),
        (B.coeff i * a ^ k * b ^ (i - k) * (i.choose k : ℝ)) * ((A.eval z.1 * z.1 ^ k) * z.2 ^ (i - k)) := by
    funext z
    rw [eval_eq_sum_range (p := B), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_pow, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [e]
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => ?_
  refine Integrable.const_mul ?_ _
  have h1 : Integrable (fun x : ℝ => A.eval x * x ^ k) gauss := by
    refine (intg_poly (A * X ^ k)).congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [eval_mul, eval_pow, eval_X]
  exact Integrable.mul_prod (f := fun x : ℝ => A.eval x * x ^ k) (g := fun y : ℝ => y ^ (i - k)) h1
    (intg_pow (i - k))

lemma cont2 (A B : Polynomial ℝ) : Continuous (fun z : ℝ × ℝ => A.eval z.1 * B.eval z.2) :=
  ((Polynomial.continuous A).comp continuous_fst).mul ((Polynomial.continuous B).comp continuous_snd)

lemma intg2 (φ : ℝ) (A B : Polynomial ℝ) :
    Integrable (fun z : ℝ × ℝ => A.eval z.1 * B.eval z.2) (pair φ) := by
  unfold pair
  rw [integrable_map_measure (cont2 A B).aestronglyMeasurable (measurable_pairAt φ).aemeasurable]
  exact intg_comp2 A B (Real.cos φ) (Real.sin φ)

lemma int_pair (φ : ℝ) (F : ℝ × ℝ → ℝ) (hF : Continuous F) :
    ∫ z, F z ∂pair φ = ∫ z, F (pairAt φ z) ∂(gauss.prod gauss) :=
  (int_map (pair_mp φ) F hF.aestronglyMeasurable).symm

lemma pair_E (φ : ℝ) (A B : Polynomial ℝ) :
    ∫ z, A.eval z.1 * B.eval z.2 ∂pair φ
      = ∫ y, Eg (A * B.comp (C (Real.cos φ) * X + C (Real.sin φ * y))) ∂gauss := by
  rw [int_pair φ _ (cont2 A B), integral_prod_symm _ ?_]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [Eg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp [pairAt]
  · exact intg_comp2 A B (Real.cos φ) (Real.sin φ)

lemma inner' (P Q : Polynomial ℝ) (a b : ℝ) :
    Eg ((X * P - C 2 * derivative P) * Q.comp (C a * X + C b))
      = 2 * a * Eg (P * (derivative Q).comp (C a * X + C b)) := by
  have hd : derivative (P * Q.comp (C a * X + C b))
      = derivative P * Q.comp (C a * X + C b) + C a * (P * (derivative Q).comp (C a * X + C b)) := by
    rw [derivative_mul, derivative_comp]
    simp only [derivative_add, derivative_mul, derivative_C, derivative_X, zero_mul, mul_one,
      zero_add, add_zero]
    ring
  rw [show (X * P - C 2 * derivative P) * Q.comp (C a * X + C b)
      = X * (P * Q.comp (C a * X + C b)) - C 2 * (derivative P * Q.comp (C a * X + C b)) by ring,
    Eg_sub, Eg_X, Eg_Cmul, hd, Eg_add, Eg_Cmul]
  ring

lemma key (φ : ℝ) (P Q : Polynomial ℝ) :
    ∫ z, (X * P - C 2 * derivative P).eval z.1 * Q.eval z.2 ∂pair φ
      = 2 * Real.cos φ * ∫ z, P.eval z.1 * (derivative Q).eval z.2 ∂pair φ := by
  rw [pair_E, pair_E, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  exact inner' P Q _ _

lemma Eg_hp (m : ℕ) : Eg (hp m) = if 0 = m then 1 else 0 := by
  rcases m with _ | k
  · simp [hp, Eg_one]
  · rw [hp_succ, Eg_sub, Eg_X, Eg_Cmul]
    simp

lemma ortho (φ : ℝ) : ∀ n m : ℕ, ∫ z, (hp n).eval z.1 * (hp m).eval z.2 ∂pair φ
    = if n = m then (n.factorial : ℝ) * (2 * Real.cos φ) ^ n else 0 := by
  intro n
  induction n with
  | zero =>
    intro m
    simp only [hp, eval_one, one_mul]
    have h := int_map (pair_snd φ) (fun y => (hp m).eval y) (Polynomial.continuous _).aestronglyMeasurable
    try simp only at h
    rw [h]
    have h2 := Eg_hp m
    simp only [Eg] at h2
    rw [h2]
    simp
  | succ n ih =>
    intro m
    rw [hp_succ n, key]
    rcases m with _ | k
    · simp [hp]
    · rw [hp_deriv k]
      simp only [eval_mul, eval_C]
      have e : (fun z : ℝ × ℝ => (hp n).eval z.1 * (((k:ℝ)+1) * (hp k).eval z.2))
          = fun z => ((k:ℝ)+1) * ((hp n).eval z.1 * (hp k).eval z.2) := by
        funext z; ring
      rw [e, integral_const_mul, ih k]
      by_cases h : n = k
      · subst h
        rw [if_pos rfl, if_pos rfl, Nat.factorial_succ, Nat.cast_mul]
        push_cast
        ring
      · rw [if_neg h, if_neg (by omega)]
        ring

lemma mgf_part (φ s t : ℝ) :
    ∫ z, Real.exp (s * z.1 + t * z.2 - s ^ 2 - t ^ 2) ∂pair φ = Real.exp (2 * s * t * Real.cos φ) := by
  rw [int_pair φ _ (by fun_prop)]
  calc ∫ z, Real.exp (s * (pairAt φ z).1 + t * (pairAt φ z).2 - s ^ 2 - t ^ 2) ∂(gauss.prod gauss)
      = ∫ z, Real.exp (-s ^ 2 - t ^ 2) * (Real.exp ((s + t * Real.cos φ) * z.1)
          * Real.exp ((t * Real.sin φ) * z.2)) ∂(gauss.prod gauss) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        simp only [pairAt]
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
    _ = Real.exp (2 * s * t * Real.cos φ) := by
        rw [integral_const_mul, integral_prod_mul (fun x => Real.exp ((s + t * Real.cos φ) * x))
          (fun y => Real.exp ((t * Real.sin φ) * y)), gm, gm, ← Real.exp_add, ← Real.exp_add]
        congr 1
        linear_combination t ^ 2 * Real.sin_sq_add_cos_sq φ

end Conjectures.Bsd.GHF

open Conjectures.Bsd.GHF in
theorem Conjectures.Bsd.ClosureHwGaussianHermiteFinite : (∀ (φ s t x : ℝ) (n m N : ℕ) (c d : ℕ → ℝ),
  let H : ℕ → ℝ → ℝ := fun k u =>
    (Nat.factorial k : ℝ) *
      Finset.sum (Finset.range (k / 2 + 1)) (fun j =>
        (-1 : ℝ) ^ j * u ^ (k - 2 * j) /
          ((Nat.factorial j : ℝ) * (Nat.factorial (k - 2 * j) : ℝ)))
  (MeasureTheory.integral (Conjectures.Bsd.SeedTests.Window.pair φ)
    (fun z : ℝ × ℝ => Real.exp (s * z.1 + t * z.2 - s ^ 2 - t ^ 2)) =
      Real.exp (2 * s * t * Real.cos φ)) ∧
  (H n (-x) = (-1 : ℝ) ^ n * H n x) ∧
  MeasureTheory.Integrable
    (fun z : ℝ × ℝ => H n z.1 * H m z.2) (Conjectures.Bsd.SeedTests.Window.pair φ) ∧
  (MeasureTheory.integral (Conjectures.Bsd.SeedTests.Window.pair φ)
    (fun z : ℝ × ℝ => H n z.1 * H m z.2) =
      (if n = m then (Nat.factorial n : ℝ) * (2 * Real.cos φ) ^ n else 0)) ∧
  (MeasureTheory.integral (Conjectures.Bsd.SeedTests.Window.pair φ)
    (fun z : ℝ × ℝ =>
      Finset.sum (Finset.range N) (fun i => c i * H i z.1) *
      Finset.sum (Finset.range N) (fun j => d j * H j z.2)) =
      Finset.sum (Finset.range N) (fun k =>
        c k * d k * (Nat.factorial k : ℝ) * (2 * Real.cos φ) ^ k))) := by
  intro φ s t x n m N c d H
  have hH : ∀ k u, H k u = (hp k).eval u := fun k u => by
    rw [(hp_eval2 k u).1]
    exact HS k u
  simp only [hH]
  refine ⟨mgf_part φ s t, (hp_neg n x).1, intg2 φ (hp n) (hp m), ortho φ n m, ?_⟩
  have e : (fun z : ℝ × ℝ => (∑ i ∈ Finset.range N, c i * (hp i).eval z.1)
        * (∑ j ∈ Finset.range N, d j * (hp j).eval z.2))
      = fun z => ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
          (c i * d j) * ((hp i).eval z.1 * (hp j).eval z.2) := by
    funext z
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e, integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
    (intg2 φ (hp i) (hp j)).const_mul _)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_finsetSum _ (fun j _ => (intg2 φ (hp i) (hp j)).const_mul _)]
  simp only [integral_const_mul, ortho φ]
  rw [Finset.sum_eq_single i]
  · rw [if_pos rfl]
    ring
  · intro j _ hj
    rw [if_neg (Ne.symm hj)]
    ring
  · intro h
    exact absurd hi h
