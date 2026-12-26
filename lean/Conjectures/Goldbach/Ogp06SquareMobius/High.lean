import Conjectures.Goldbach.Ogp06SquareMobius.Fourier

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.High.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

/-! Near infinity the first Fourier term dominates, uniformly in the real coordinate. -/
noncomputable section
open Filter Function UpperHalfPlane
open scoped Real Topology
namespace OGP
variable {N k : ℕ} {a : ℕ → ℂ}

lemma Wave.quotient (f : Wave N k a) :
    Tendsto (fun z : ℍ => waveFun a z / Periodic.qParam 1 z) atImInfty (𝓝 1) := by
  let b (m : ℕ) := a (m+1)
  have hb : b 0 = 1 := f.one
  rw [← hb]
  refine tendsto_atImInfty_of_hasSum_qExpansion one_pos ?_
  intro z
  have hs : HasSum (fun n => a (n+1) • Periodic.qParam 1 z ^ (n+1)) (waveFun a z) := by
    rw [hasSum_nat_add_iff (f := fun n => a n • Periodic.qParam 1 z ^ n)]
    simpa [f.zero] using f.fourier z
  have he (i : ℕ) : a (i+1) • Periodic.qParam 1 z ^ (i+1) / Periodic.qParam 1 z =
      b i • Periodic.qParam 1 z ^ i := by
    simp only [b, smul_eq_mul, pow_succ, ← mul_assoc,
      mul_div_cancel_right₀ _ (Periodic.qParam_ne_zero (h := 1) (z : ℂ))]
  simpa only [he] using hs.div_const (Periodic.qParam 1 z)

lemma Wave.high (f : Wave N k a) : ∃ R : ℝ, ∀ z : ℍ, R ≤ z.im →
    Real.exp (-2 * π * z.im) / 2 ≤ ‖waveFun a z‖ := by
  have h : ∀ᶠ z : ℍ in atImInfty, 1/2 < ‖waveFun a z / Periodic.qParam 1 z‖ :=
    f.quotient.norm.eventually (lt_mem_nhds (by norm_num))
  obtain ⟨R, hr⟩ := eventually_atTop.mp (eventually_comap.mp h)
  refine ⟨R, fun z hz => ?_⟩
  have hh := hr z.im hz z rfl
  rw [norm_div, Periodic.norm_qParam, coe_im, div_one, lt_div_iff₀ (Real.exp_pos _)] at hh
  linarith only [hh]

lemma Wave.band (f : Wave N k a) :
    ∃ B : ℝ, 1 ≤ B ∧ ∃ c : ℝ, 0 < c ∧ ∀ z : ℍ,
      B^2 / 2 ≤ z.im → z.im ≤ (8*B)^2 → c ≤ energy k a z := by
  obtain ⟨R,hr⟩ := f.high
  let B := max 2 (2*R)
  have hB : 2 ≤ B := le_max_left _ _
  have hBR : 2*R ≤ B := le_max_right _ _
  refine ⟨B,by linarith, (Real.exp (-2*π*(8*B)^2)/2)^2, by positivity, fun z h1 h2 => ?_⟩
  have hR : R ≤ z.im := by nlinarith
  have hz : 1 ≤ z.im := by nlinarith
  have hn : Real.exp (-2*π*(8*B)^2)/2 ≤ ‖waveFun a z‖ :=
    (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left h2 (by have := Real.pi_pos; linarith))) (by norm_num)).trans (hr _ hR)
  exact (pow_le_pow_left₀ (by positivity) hn 2).trans
    (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hz))

/-- The determinant identity computes the imaginary part without slash-action conventions. -/
lemma im_transform {u v w d : ℤ} (h : u*d-v*w = 1) (z : ℂ) :
    ((u*z+v)/(w*z+d) : ℂ).im = z.im / ‖w*z+d‖^2 := by
  have h' : (u:ℝ)*d-v*w = 1 := by exact_mod_cast h
  rw [Complex.div_im, ← sub_div, Complex.normSq_eq_norm_sq]
  congr 1
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im]
  linear_combination z.im * h'

lemma Wave.pull (f : Wave N k a) {u v w d : ℤ} (he : u*d-v*w=1) (hw : (N:ℤ) ∣ w)
    {z : ℂ} (hz : 0 < z.im) (hp : 0 < ‖w*z+d‖^2) :
    energy k a ⟨(u*z+v)/(w*z+d), by rw [im_transform he]; exact div_pos hz hp⟩ =
    ‖series a z‖ ^ 2 * z.im ^ k := by
  simp only [energy, waveFun, UpperHalfPlane.im, f.symm u v w d he hw z hz,
    norm_mul, norm_pow, im_transform he, mul_pow, div_pow]
  rw [← pow_mul, Nat.mul_comm k 2, pow_mul]
  field_simp

end OGP
