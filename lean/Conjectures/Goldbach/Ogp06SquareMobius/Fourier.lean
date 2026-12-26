import Conjectures.Goldbach.Ogp06SquareMobius.Basic

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Fourier.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

/-! Parseval's identity and holomorphy directly from the assumed convergent Fourier series. -/
noncomputable section
open Filter Function UpperHalfPlane Finset
open scoped Manifold Real Topology
namespace OGP

def waveFun (a : ℕ → ℂ) (z : ℍ) : ℂ := series a z
def line (y : ℝ) (hy : 0 < y) (x : ℝ) : ℍ :=
  ⟨x + y * UpperHalfPlane.I, by simpa using hy⟩

@[simp] lemma line_im (y : ℝ) (hy : 0 < y) (x : ℝ) : (line y hy x).im = y := by
  simp [line]

lemma line_continuous (y : ℝ) (hy : 0 < y) : Continuous (line y hy) := by
  rw [continuous_induced_rng (f := UpperHalfPlane.coe)]
  exact Complex.continuous_ofReal.add continuous_const

def energy (k : ℕ) (a : ℕ → ℂ) (z : ℍ) : ℝ := ‖waveFun a z‖ ^ 2 * z.im ^ k

def E (a : ℕ → ℂ) (y : ℝ) (hy : 0 < y) :=
  ∫ x in (0:ℝ)..1, ‖waveFun a (line y hy x)‖^2

lemma term_eq (a : ℕ → ℂ) (z : ℂ) (n : ℕ) :
    term a z n = a n • Periodic.qParam 1 z ^ n := by
  unfold term Periodic.qParam
  rw [smul_eq_mul, ← Complex.exp_nat_mul, Complex.ofReal_one, div_one]
  congr 2
  ring

lemma series_period (a : ℕ → ℂ) (z : ℂ) : series a (1+z) = series a z := by
  unfold series
  apply tsum_congr
  intro n
  rw [term_eq, term_eq]
  have hq : Periodic.qParam 1 (1+z) = Periodic.qParam 1 z := by
    simp only [Periodic.qParam, Complex.ofReal_one, div_one]
    rw [add_comm, mul_add, mul_one, Complex.exp_periodic]
  rw [hq]

variable {N k : ℕ} {a : ℕ → ℂ}

lemma periodic (a : ℕ → ℂ) :
    Function.Periodic (waveFun a ∘ ofComplex) ((1:ℝ):ℂ) := by
  apply periodic_comp_ofComplex
  intro z
  simp only [waveFun, coe_vadd, Complex.ofReal_one, series_period]

namespace Wave

lemma diff_series (f : Wave N k a) :
    DifferentiableOn ℂ (series a) {z | 0 < z.im} := by
  intro z hz
  change 0 < z.im at hz
  let y := z.im/2
  let w : ℂ := ↑y * Complex.I
  have hw : w.im = y := by simp [w]
  have hs := (f.summ w (by rw [hw]; unfold y; positivity)).norm
  have ho : IsOpen {t : ℂ | y < t.im} := isOpen_lt continuous_const Complex.continuous_im
  have hd : DifferentiableOn ℂ (series a) {t : ℂ | y < t.im} := by
    refine Complex.differentiableOn_tsum_of_summable_norm (F := fun n z => term a z n)
      hs (fun i => by unfold term; fun_prop) ho ?_
    intro i t ht
    change y < t.im at ht
    rw [term_eq, term_eq, smul_eq_mul, smul_eq_mul, norm_mul, norm_mul, norm_pow, norm_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ _) (norm_nonneg _)
    rw [Periodic.norm_qParam, Periodic.norm_qParam, hw, Real.exp_le_exp, div_one, div_one]
    nlinarith only [ht, Real.pi_pos]
  have hmem : z ∈ {t : ℂ | y < t.im} := show z.im/2 < z.im from half_lt_self hz
  exact (hd.differentiableAt (ho.mem_nhds hmem)).differentiableWithinAt

lemma holo (f : Wave N k a) : MDiff (waveFun a) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  refine f.diff_series.congr ?_
  intro z hz
  simp [waveFun, ofComplex_apply_of_im_pos (show 0 < z.im from hz)]

lemma cont (f : Wave N k a) : Continuous (waveFun a) := f.holo.continuous

lemma energy_cont (f : Wave N k a) : Continuous (energy k a) :=
  (f.cont.norm.pow 2).mul (continuous_im.pow _)

lemma fourier (f : Wave N k a) (z : ℍ) :
    HasSum (fun n => a n • Periodic.qParam 1 z ^ n) (waveFun a z) := by
  simpa only [term_eq] using (show HasSum (fun n => term a z n) (waveFun a z) from
    (f.summ _ z.im_pos).hasSum)

lemma bdd (f : Wave N k a) : IsBoundedAtImInfty (waveFun a) :=
  isBoundedAtImInfty_of_hasSum_qExpansion one_pos f.fourier

lemma coeff (f : Wave N k a) (n : ℕ) :
    a n = (qExpansion 1 (waveFun a)).coeff n :=
  @qExpansion_coeff_unique (ℍ → ℂ) ⟨id, Function.injective_id⟩ 1 (waveFun a) a one_pos
    (analyticAt_cuspFunction_zero (f := waveFun a) (h := 1) one_pos (periodic a) f.holo f.bdd) f.fourier n

lemma parseval (f : Wave N k a) (y : ℝ) (hy : 0 < y) :
    HasSum (fun n : ℕ => ‖a n‖ ^ 2 * Real.exp (-(4 * π * n * y))) (E a y hy) := by
  have h := hasSum_norm_sq_qExpansion_coeff_mul_exp one_pos (periodic a) f.holo f.bdd hy
  simp only [inv_one, one_mul, div_one, ← f.coeff] at h
  exact h

lemma bounded_energy (f : Wave N k a) : ∃ B : ℝ, 0 < B ∧ ∀ z : ℍ, energy k a z ≤ B := by
  obtain ⟨B, hc, h⟩ := f.bound
  refine ⟨B^2, by positivity, fun z => ?_⟩
  have he := pow_le_pow_left₀
    (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg z.im_pos.le _)) (h z z.im_pos) 2
  change (‖waveFun a z‖ * z.im ^ ((k : ℝ)/2))^2 ≤ B^2 at he
  rw [mul_pow, ← Real.rpow_mul_natCast z.im_pos.le, Nat.cast_ofNat,
    div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), Real.rpow_natCast] at he
  exact he

lemma int_upper (f : Wave N k a) : ∃ B : ℝ, 0 < B ∧ ∀ y : ℝ, ∀ hy : 0 < y,
    E a y hy ≤ B / y^k := by
  obtain ⟨B, hb, he⟩ := f.bounded_energy
  refine ⟨B,hb, fun y hy => ?_⟩
  have hf := ((f.cont.comp (line_continuous y hy)).norm).pow 2
  unfold E
  refine le_trans (b := ∫ _ in (0:ℝ)..1, B/y^k)
    (intervalIntegral.integral_mono_on zero_le_one (hf.intervalIntegrable _ _) intervalIntegrable_const ?_)
    (by simp)
  intro x _
  rw [le_div_iff₀ (by positivity)]
  simpa only [energy, line_im] using he (line y hy x)

end Wave
end OGP
