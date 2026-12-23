import Conjectures.TriangleLogSaving.Bn03.Prelude

/-! Frequency budget for the nonnegative residue filter. Multiplication
by a squared sine is a sum of three translations with total absolute
weight one. The sign switch consumes just two further translations. -/

noncomputable section
namespace WindowBN
open VariationBI
namespace Detect

variable {P : ℕ → Bool} {n : ℕ} {a B u : ℝ}

def osc (a d y : ℝ) := Real.sin (a * (y - d)) ^ 2

def sieve (a : ℝ) (r : ℕ) (S : Finset ℕ) (y : ℝ) :=
  ∏ j ∈ S, osc a ((r:ℝ) - j) y

def cost (a : ℝ) := 4 / a ^ 2 + 1

def kernel (b : Bool) (a : ℝ) (y : ℝ) :=
  (if b then 4 * y ^ 2 - 1 else 1) * Real.sinc (a*y) ^ 12

private lemma phase_mul (v w t y : ℝ) :
    phase v t * phase w y = Complex.exp (((v*t+w*y : ℝ) : ℂ) * Complex.I) := by
  simp only [phase, ← Complex.exp_add, Complex.ofReal_add, add_mul]

private lemma osc_eq (d u y a : ℝ) :
    (osc a d y : ℂ) * phase u y =
      (1/2:ℂ) * phase u y -
        (1/4:ℂ) * (phase (-2*a) d * phase (u+2*a) y) -
        (1/4:ℂ) * (phase (2*a) d * phase (u-2*a) y) := by
  have ht (x : ℝ) : (Real.cos x : ℂ) =
      (phase 1 x + phase (-1) x) / 2 := by
    simp [Complex.ofReal_cos, Complex.cos, phase]
  rw [osc, Real.sin_sq_eq_half_sub, Complex.ofReal_sub, Complex.ofReal_div,
    Complex.ofReal_div, ht, Complex.ofReal_one, Complex.ofReal_ofNat]
  rw [phase_mul (-2*a), phase_mul (2*a), sub_mul, div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, add_mul,
    phase_mul 1, phase_mul (-1)]
  rw [show 1 * (2 * (a * (y-d))) + u*y = (-2*a)*d+(u+2*a)*y by ring,
    show -1 * (2 * (a * (y-d))) + u*y = (2*a)*d+(u-2*a)*y by ring]
  ring

private lemma osc_test (d : ℝ) (g : ℝ → ℝ)
    (h₀ : Tested P n (fun y => (g y : ℂ) * phase u y) B)
    (hpos : Tested P n (fun y => (g y : ℂ) * phase (u+2*a) y) B)
    (hneg : Tested P n (fun y => (g y : ℂ) * phase (u-2*a) y) B) :
    Tested P n (fun y => ((osc a d y * g y : ℝ) : ℂ) * phase u y) B := by
  obtain ⟨x,hx,hx'⟩ := h₀
  obtain ⟨z,hz,hz'⟩ := hpos
  obtain ⟨w,hw,hw'⟩ := hneg
  let t := (1/2:ℂ)*x
  let v := (1/4:ℂ)*(phase (-2*a) d * z)
  let s := (1/4:ℂ)*(phase (2*a) d * w)
  refine ⟨t-v-s, ?_, ?_⟩
  · apply (((hx.mul_left (1/2:ℂ)).sub
      ((hz.mul_left (phase (-2*a) d)).mul_left (1/4:ℂ))).sub
      ((hw.mul_left (phase (2*a) d)).mul_left (1/4:ℂ))).congr_fun
    intro m
    simp only [Complex.ofReal_mul]
    rw [mul_right_comm (osc a d _ : ℂ), osc_eq]
    ring
  · have hp (r : ℝ) : ‖phase r d‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    calc
      _ ≤ ‖t-v‖ + ‖s‖ := norm_sub_le _ _
      _ ≤ ‖t‖ + ‖v‖ + ‖s‖ := by
        linarith only [norm_sub_le t v]
      _ ≤ B := by
        simp only [t,v,s,norm_mul,norm_div,norm_one,hp,one_mul]
        norm_num
        linarith

private lemma sieve_test (ha : 0 < a) (ht : Basic P n a B) (k r : ℕ)
    (hk : 10 ≤ k) (hk' : k ≤ 12) (S : Finset ℕ) (u : ℝ)
    (hu : |u| + ((k:ℝ) + 2*S.card)*a ≤ 9/10) :
    Tested P n (fun y => ((sieve a r S y * Real.sinc (a*y)^k : ℝ) : ℂ) * phase u y) B := by
  induction S using Finset.induction_on generalizing u with
  | empty =>
    simpa [sieve] using ht k hk hk' u (by simpa using hu)
  | @insert i S hi ih =>
    rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one] at hu
    simp only [sieve, Finset.prod_insert hi, mul_assoc]
    apply osc_test (a := a) ((r:ℝ)-i) (fun y => sieve a r S y * Real.sinc (a*y)^k)
    · exact ih _ (by linarith)
    · exact ih _ (by
        have h := abs_add_le u (2*a)
        rw [abs_of_pos (by positivity : 0 < 2*a)] at h
        linarith)
    · exact ih _ (by
        have h := abs_sub u (2*a)
        rw [abs_of_pos (by positivity : 0 < 2*a)] at h
        linarith)

lemma kernel_alt (ha : 0 < a) (y : ℝ) :
    kernel true a y =
    4 / a ^ 2 * (osc a 0 y * Real.sinc (a*y)^10) - Real.sinc (a*y)^12 := by
  have he : Real.sin (a*y) = (a*y) * Real.sinc (a*y) := by
    by_cases hz : a*y = 0
    · simp [hz]
    · rw [Real.sinc_of_ne_zero hz, mul_div_cancel₀ _ hz]
  simp only [kernel, ↓reduceIte, osc, sub_zero, he]
  field_simp

lemma kernel_test (ha : 0 < a) (hB : 0 ≤ B) (ht : Basic P n a B) (b : Bool) (r : ℕ)
    (S : Finset ℕ) (hs : (12 + 2*(S.card:ℝ))*a ≤ 9/10) :
    Tested P n (fun y => (((kernel b a y) * sieve a r S y : ℝ) : ℂ)) (cost a * B) := by
  have h := sieve_test ha ht 12 r (by decide) (by decide) S 0 (by simpa using hs)
  have hh : Tested P n (fun y => ((sieve a r S y * Real.sinc (a*y)^12 : ℝ) : ℂ)) B := by
    simpa [phase] using h
  obtain ⟨z,hz,hz'⟩ := hh
  cases b with
  | false =>
    refine ⟨z,hz.congr_fun (fun m => ?_),hz'.trans ?_⟩
    · simp [kernel,mul_comm]
    · unfold cost
      rw [add_mul, one_mul]
      exact le_add_of_nonneg_left (by positivity)
  | true =>
    let f := fun y => sieve a r S y * Real.sinc (a*y)^10
    have hv (u : ℝ) (hu : |u| ≤ 2*a) :
        Tested P n (fun y => (f y : ℂ)*phase u y) B :=
      sieve_test ha ht 10 r (by decide) (by decide) S u (by norm_num;linarith)
    have hw := osc_test (a:=a) (u:=0) 0 f (hv _ (by simp;positivity))
      (hv _ (by simp [abs_of_pos ha])) (hv _ (by simp [abs_of_pos ha]))
    have hw' : Tested P n (fun y => ((osc a 0 y * f y : ℝ) : ℂ)) B := by
      simpa [phase] using hw
    obtain ⟨w,hw,hw'⟩ := hw'
    refine ⟨((4/a^2:ℝ):ℂ)*w-z,?_,?_⟩
    · apply ((hw.mul_left ((4/a^2:ℝ):ℂ)).sub hz).congr_fun
      intro m
      simp only [kernel_alt ha, f, Complex.ofReal_sub, Complex.ofReal_mul]
      ring
    · refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 4/a^2),
          cost, add_mul, one_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hw' (by positivity)) hz'

end Detect
end WindowBN
end
