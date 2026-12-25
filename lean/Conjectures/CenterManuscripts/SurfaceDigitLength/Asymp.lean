import Mathlib

/-!
Explicit inequalities for integer polynomials at large integers (module A of Sec3).
-/

namespace SurfaceDigitLength

open Polynomial Finset

/-- Sum of the absolute values of all coefficients. -/
def cB (p : ℤ[X]) : ℤ := ∑ i ∈ range (p.natDegree + 1), |p.coeff i|

/-- Sum of the absolute values of the coefficients below the leading one. -/
def cL (p : ℤ[X]) : ℤ := ∑ i ∈ range p.natDegree, |p.coeff i|

lemma cB_nonneg (p : ℤ[X]) : 0 ≤ cB p := sum_nonneg (fun _ _ => abs_nonneg _)

lemma cL_nonneg (p : ℤ[X]) : 0 ≤ cL p := sum_nonneg (fun _ _ => abs_nonneg _)

lemma abs_sum_le_of_le (p : ℤ[X]) (n : ℕ) (T : ℤ) (hT : 1 ≤ T) (hn : ∀ i ∈ range n, i ≤ n - 1) :
    |∑ i ∈ range n, p.coeff i * T ^ i| ≤ (∑ i ∈ range n, |p.coeff i|) * T ^ (n - 1) := by
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [abs_mul, abs_of_nonneg (pow_nonneg (by linarith : (0 : ℤ) ≤ T) i)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT (hn i hi)) (abs_nonneg _)

/-- `|p(T)| ≤ cB p * T ^ deg p` for `T ≥ 1`. -/
lemma abs_eval_le (p : ℤ[X]) (T : ℤ) (hT : 1 ≤ T) : |p.eval T| ≤ cB p * T ^ p.natDegree := by
  rw [eval_eq_sum_range]
  have := abs_sum_le_of_le p (p.natDegree + 1) T hT (fun i hi => by
    simp only [mem_range] at hi; omega)
  simpa [cB] using this

/-- Lower bound by the leading term: `p(T) ≥ T ^ (n - 1) * (T - cL p)` for `T ≥ 1`
when the leading coefficient is positive and the degree `n` is positive. -/
lemma eval_ge (p : ℤ[X]) (hp : 0 < p.leadingCoeff) (hd : 0 < p.natDegree) (T : ℤ) (hT : 1 ≤ T) :
    T ^ (p.natDegree - 1) * (T - cL p) ≤ p.eval T := by
  rw [eval_eq_sum_range, sum_range_succ]
  have hlow : |∑ i ∈ range p.natDegree, p.coeff i * T ^ i| ≤ cL p * T ^ (p.natDegree - 1) :=
    abs_sum_le_of_le p p.natDegree T hT (fun i hi => by simp only [mem_range] at hi; omega)
  have hlc : (1 : ℤ) ≤ p.coeff p.natDegree := hp
  have hTn : (0 : ℤ) ≤ T ^ p.natDegree := pow_nonneg (by linarith) _
  have hlead : T ^ p.natDegree ≤ p.coeff p.natDegree * T ^ p.natDegree := by nlinarith
  have hsplit : T ^ (p.natDegree - 1) * (T - cL p) = T ^ p.natDegree - cL p * T ^ (p.natDegree - 1) := by
    have : T ^ p.natDegree = T ^ (p.natDegree - 1) * T := by
      rw [← pow_succ]; congr 1; omega
    rw [this]; ring
  have h1 := neg_abs_le (∑ i ∈ range p.natDegree, p.coeff i * T ^ i)
  linarith

/-- Domination: if `deg p < deg q` and `q` has positive leading coefficient, then for every
`M` eventually `M * |p(T)| < q(T)`. -/
lemma dominate (p q : ℤ[X]) (hq : 0 < q.leadingCoeff) (hpq : p.natDegree < q.natDegree)
    (M : ℤ) : ∃ T0 : ℤ, 1 ≤ T0 ∧ ∀ T : ℤ, T0 ≤ T → M * |p.eval T| < q.eval T := by
  refine ⟨|M| * cB p + cL q + 1, by nlinarith [abs_nonneg M, cB_nonneg p, cL_nonneg q], ?_⟩
  intro T hT
  have hB := cB_nonneg p
  have hL := cL_nonneg q
  have hT1 : 1 ≤ T := by nlinarith [abs_nonneg M]
  have h1 := abs_eval_le p T hT1
  have h2 := eval_ge q hq (by omega) T hT1
  have hpow : T ^ p.natDegree ≤ T ^ (q.natDegree - 1) := pow_le_pow_right₀ hT1 (by omega)
  have hpos : (0 : ℤ) < T ^ (q.natDegree - 1) := pow_pos (by linarith) _
  have h3 : M * |p.eval T| ≤ |M| * (cB p * T ^ (q.natDegree - 1)) := by
    calc M * |p.eval T| ≤ |M| * |p.eval T| := by
          exact mul_le_mul_of_nonneg_right (le_abs_self M) (abs_nonneg _)
      _ ≤ |M| * (cB p * T ^ p.natDegree) := mul_le_mul_of_nonneg_left h1 (abs_nonneg M)
      _ ≤ |M| * (cB p * T ^ (q.natDegree - 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hB) (abs_nonneg M)
  have h4 : |M| * (cB p * T ^ (q.natDegree - 1)) < T ^ (q.natDegree - 1) * (T - cL q) := by
    have : |M| * cB p < T - cL q := by linarith
    nlinarith
  linarith

/-- Eventual positivity of a polynomial with positive leading coefficient. -/
lemma eventually_pos (q : ℤ[X]) (hq : 0 < q.leadingCoeff) (hd : 0 < q.natDegree) :
    ∃ T0 : ℤ, 1 ≤ T0 ∧ ∀ T : ℤ, T0 ≤ T → 0 < q.eval T := by
  obtain ⟨T0, h1, h⟩ := dominate 0 q hq (by simpa using hd) 0
  exact ⟨T0, h1, fun T hT => by simpa using h T hT⟩

/-- Taking the larger of finitely many thresholds. -/
lemma thresholds (P Q : ℤ → Prop) (hP : ∃ T0 : ℤ, ∀ T, T0 ≤ T → P T)
    (hQ : ∃ T0 : ℤ, ∀ T, T0 ≤ T → Q T) : ∃ T0 : ℤ, ∀ T, T0 ≤ T → P T ∧ Q T := by
  obtain ⟨a, ha⟩ := hP
  obtain ⟨b, hb⟩ := hQ
  exact ⟨max a b, fun T hT => ⟨ha T (le_of_max_le_left hT), hb T (le_of_max_le_right hT)⟩⟩

end SurfaceDigitLength
