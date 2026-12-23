import Conjectures.TriangleLogSaving.Bn03.Residue

/-! Zeros on the residue classes of prime powers suppress every
oppositely signed term near the coefficient being tested. -/

noncomputable section
namespace WindowBN
open VariationBI
namespace Detect

variable {a y : ℝ} {Q n m : ℕ} {A : Finset ℕ}

/-- The factor corresponding to the centre residue is supplied by sinc. -/
lemma sinc_abs_eq (ha : 0 < a) (y : ℝ) :
    a * |y| * |Real.sinc (a*y)| = |Real.sin (a*y)| := by
  rw [← abs_of_pos ha, ← abs_mul, abs_of_pos ha, ← abs_mul]
  by_cases hz : a*y = 0
  · simp [hz]
  · rw [Real.sinc_of_ne_zero hz, mul_div_cancel₀ _ hz]

/-- A single small factor suffices, regardless of whether m and n
occupy the same residue class. -/
private lemma one_factor (hQ : 0 < Q) (ha : 0 < a) (haQ : a = Real.pi/Q)
    (hm : m % Q ∈ A) (n : ℕ) (hy : 1/2 ≤ |y|) :
    |Real.sinc (a*y)|^2 * sieve a (n % Q) (A.erase (n % Q)) y ≤
      (4+a^2) * |y-((n:ℝ)-m)|^2 := by
  have ht := residue_sin hQ haQ n m y
  have hs := sieve_bounds a (n % Q) (A.erase (n % Q)) y
  by_cases he : m % Q = n % Q
  · rw [he, sub_self, sub_zero, ← sinc_abs_eq ha] at ht
    have hsinc : |Real.sinc (a*y)| ≤ 2 * |y-((n:ℝ)-m)| := by
      rw [mul_assoc] at ht
      have H := le_of_mul_le_mul_left ht ha
      linarith only [H,mul_le_mul_of_nonneg_right hy (abs_nonneg (Real.sinc (a*y)))]
    calc
      _ ≤ (2 * |y-((n:ℝ)-m)|)^2 * 1 :=
        mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hsinc 2) hs.2 hs.1 (by positivity)
      _ ≤ _ := by nlinarith only [mul_nonneg (sq_nonneg a) (sq_nonneg |y-((n:ℝ)-m)|)]
  · have hh : m % Q ∈ A.erase (n % Q) := Finset.mem_erase.mpr ⟨he,hm⟩
    let t := osc a (((n % Q:ℕ):ℝ)-((m % Q:ℕ):ℝ)) y
    have h₁ : sieve a (n % Q) (A.erase (n % Q)) y ≤ t := by
      unfold sieve
      rw [← Finset.mul_prod_erase _ _ hh]
      exact mul_le_of_le_one_right (osc_bounds ..).1 (sieve_bounds a _ _ y).2
    have h₂ : t ≤ (a*|y-((n:ℝ)-m)|)^2 := by
      unfold t osc
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ht 2
    calc
      _ ≤ 1^2 * t := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sinc_le_one _) 2)
        h₁ hs.1 (by positivity)
      _ ≤ _ := by rw [one_pow,one_mul]; nlinarith only [h₂,sq_nonneg |y-((n:ℝ)-m)|]

/-- Uniform pointwise comparison of the two test choices. -/
lemma kernel_bound (b : Bool) (ha : 0 < a) (hy : 1/2 ≤ |y|) :
    0 ≤ kernel b a y ∧ kernel b a y ≤ cost a * |Real.sinc (a*y)|^10 := by
  have hpow : Real.sinc (a*y)^12 ≤ |Real.sinc (a*y)|^10 := by
    rw [← Even.pow_abs (by decide : Even 12)]
    exact pow_le_pow_of_le_one (abs_nonneg _) (Real.abs_sinc_le_one _) (by decide)
  constructor
  · unfold kernel
    apply mul_nonneg _ (by positivity)
    split
    · nlinarith only [hy,sq_abs y]
    · exact zero_le_one
  · unfold cost
    rw [add_mul, one_mul]
    cases b with
    | false =>
      simp only [kernel, Bool.false_eq_true, ↓reduceIte, one_mul]
      exact hpow.trans (le_add_of_nonneg_left (by positivity))
    | true =>
      rw [kernel_alt ha]
      have h : osc a 0 y * Real.sinc (a*y)^10 ≤ |Real.sinc (a*y)|^10 := by
        rw [Even.pow_abs (by decide : Even 10)]
        exact mul_le_of_le_one_left (by positivity) (osc_bounds ..).2
      rw [sub_eq_add_neg]
      exact add_le_add (mul_le_mul_of_nonneg_left h (by positivity))
        (by linarith [show 0 ≤ Real.sinc (a*y)^12 by positivity,
          show 0 ≤ |Real.sinc (a*y)|^10 by positivity])

def atten (a : ℝ) (Q : ℕ) (A : Finset ℕ) (n m : ℕ) : ℝ :=
  |Real.sinc (a * arg n m)|^10 * sieve a (n % Q) (A.erase (n % Q)) (arg n m)

lemma atten_nonneg (a : ℝ) (Q : ℕ) (A : Finset ℕ) (n m : ℕ) :
    0 ≤ atten a Q A n m := mul_nonneg (by positivity) (sieve_bounds ..).1

def closeCost (a : ℝ) : ℝ := 64 * (4+a^2) / a^4
def farCost (a : ℝ) : ℝ := 2^10 / a^10

set_option maxHeartbeats 800000 in
lemma close_bound (hQ : 0 < Q) (ha : 0 < a) (haQ : a = Real.pi/Q)
    (hp : m % Q ∈ A) (hn : 0 < n) (hm : 0 < m) (hne : m ≠ n)
    (h₁ : n ≤ 2*m) (h₂ : m ≤ 2*n) : (n:ℝ)^2 * atten a Q A n m ≤ closeCost a := by
  let y := arg n m
  let r := |Real.sinc (a*y)|
  let d := |y-((n:ℝ)-m)|
  let s := sieve a (n % Q) (A.erase (n % Q)) y
  have hr : 0 ≤ r := abs_nonneg _
  have h₃ : r^2 * s ≤ (4+a^2) * d^2 := one_factor hQ ha haQ hp n (arg_gap hn hm hne)
  have h₄ : ((n:ℝ)*d)^2 ≤ (8*|y|^2)^2 :=
    pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) (near hn hm h₁ h₂) 2
  have h₅ : (a * |y| * r)^4 ≤ 1 := by
    have hh : a * |y| * r ≤ 1 := (sinc_abs_eq ha _).trans_le (Real.abs_sin_le_one _)
    simpa using pow_le_pow_left₀ (by positivity) hh 4
  have h₆ : r^10 ≤ r^6 := pow_le_pow_of_le_one hr (Real.abs_sinc_le_one _) (by decide)
  unfold closeCost
  rw [le_div_iff₀ (by positivity : 0 < a^4)]
  change (n:ℝ)^2 * (r^10 * s) * a^4 ≤ _
  calc
    _ ≤ (n:ℝ)^2 * (r^6 * s) * a^4 := by
      have hs : 0 ≤ s := (sieve_bounds ..).1
      gcongr
    _ = ((n:ℝ)^2 * (a*r)^4) * (r^2*s) := by ring
    _ ≤ ((n:ℝ)^2 * (a*r)^4) * ((4+a^2)*d^2) :=
      mul_le_mul_of_nonneg_left h₃ (by positivity)
    _ = (a*r)^4 * (4+a^2) * ((n:ℝ)*d)^2 := by ring
    _ ≤ (a*r)^4 * (4+a^2) * (8*|y|^2)^2 :=
      mul_le_mul_of_nonneg_left h₄ (by positivity)
    _ = 64*(4+a^2) * (a*|y| * r)^4 := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) h₅

lemma far_bound (ha : 0 < a) (Q : ℕ) (A : Finset ℕ) (hn : 0 < n)
    (hm : 0 < m) (h : n > 2*m ∨ m > 2*n) :
    (n:ℝ)^10 * atten a Q A n m ≤ farCost a := by
  let y := arg n m
  let r := |Real.sinc (a*y)|
  have h₁ : a * |y| * r ≤ 1 := (sinc_abs_eq ha _).trans_le (Real.abs_sin_le_one _)
  have h₂ : (n:ℝ) * r * a ≤ 2 := by
    linarith only [mul_le_mul_of_nonneg_right (far hn hm h) (show 0 ≤ r*a from
      mul_nonneg (abs_nonneg _) ha.le),h₁]
  have hr : 0 ≤ r := abs_nonneg _
  have h₃ := pow_le_pow_left₀ (by positivity) h₂ 10
  rw [farCost, le_div_iff₀ (by positivity : 0 < a^10)]
  unfold atten
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity)
      (sieve_bounds ..).2) (by positivity)) (by positivity)).trans ?_
  rwa [mul_pow, mul_pow] at h₃

end Detect
end WindowBN
end
