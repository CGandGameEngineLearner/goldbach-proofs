import Mathlib
import Conjectures.Bsd.ClosureExportErZeromacro

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2,
lean/OAI/NumberTheory/HeckeWeil/M/Gauss/Mills.lean.
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes by wswaq: reuse the exported three definitions, restrict to the
recursion for truncated moments and the four required inequalities.
-/

noncomputable section
namespace Conjectures.Bsd.ErZeroMacro.Gauss
open ProbabilityTheory MeasureTheory Real Filter Set
variable (t : ℝ) (n : ℕ)

lemma dens_eq : dens t = (√(2 * π))⁻¹ * exp (-t ^ 2 / 2) := by
  simp [dens, gaussianPDFReal_def]

lemma dens_pos : 0 < dens t := gaussianPDFReal_pos _ _ _ one_ne_zero

lemma dens_deriv : HasDerivAt dens (-t * dens t) t := by
  rw [show dens = _ from funext dens_eq]
  convert! ((((hasDerivAt_id' t).fun_pow 2).neg.div_const 2).exp.const_mul _) using 1
  push_cast
  simp only [Pi.neg_apply]
  ring

lemma moment_int : Integrable (fun x => (x - t) ^ n) (gaussianReal 0 1) := by
  have h : MemLp (fun x => x - t) n (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' _ (by simp)).sub (memLp_const _)
  apply h.integrable_norm_pow'.mono' (by fun_prop)
  filter_upwards with x using (norm_pow ..).le

def md (t : ℝ) (n : ℕ) (x : ℝ) := dens x * (x - t) ^ n

lemma md_int : Integrable (md t n) := by
  have h := moment_int t n
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF ..)
      (Eventually.of_forall (fun _ => gaussianPDF_lt_top))] at h
  simp only [toReal_gaussianPDF] at h
  exact h


lemma excess_nonneg : 0 ≤ excess t n :=
  setIntegral_nonneg measurableSet_Ici (fun _ hx => pow_nonneg (sub_nonneg.mpr hx) _)

lemma excess_zero : excess t 0 = tail t := by
  simp [excess, tail]

lemma excess_int_eq : excess t n = ∫ x in Ioi t, md t n x := by
  rw [excess, gaussianReal_of_var_ne_zero _ one_ne_zero,
    setIntegral_withDensity_eq_setIntegral_toReal_smul (measurable_gaussianPDF ..)
      (Eventually.of_forall (fun _ => gaussianPDF_lt_top)) _ measurableSet_Ici,
    integral_Ici_eq_integral_Ioi]
  simp only [toReal_gaussianPDF]
  rfl

lemma excess_rec : excess t (n + 1) + t * excess t n =
    n * excess t (n - 1) + dens t * 0 ^ n := by
  let df (x : ℝ) := n * md t (n - 1) x - (md t (n + 1) x + t * md t n x)
  have h (x : ℝ) : HasDerivAt (md t n) (df x) x := by
    convert! (dens_deriv x).mul (((hasDerivAt_id' x).sub_const t).fun_pow n) using 1
    unfold df md
    ring
  have h1 := ((md_int t (n - 1)).const_mul (n : ℝ)).integrableOn (s := Ioi t)
  have h2 := (md_int t (n + 1)).integrableOn (s := Ioi t)
  have h3 := ((md_int t n).const_mul t).integrableOn (s := Ioi t)
  have i : IntegrableOn df (Ioi t) := h1.sub (h2.add h3)
  have e := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => h x) i
    (tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (fun x _ => h x) i (md_int ..).integrableOn)
  unfold df at e
  have h23 : IntegrableOn (fun x => md t (n + 1) x + t * md t n x) (Ioi t) := h2.add h3
  rw [integral_sub h1 h23, integral_add h2 h3,
    integral_const_mul, integral_const_mul,
    show md t n t = dens t * 0 ^ n by simp [md]] at e
  simp_rw [excess_int_eq]
  linarith

lemma excess_rec0 : excess t 1 + t * tail t = dens t := by
  simpa [excess_zero] using excess_rec t 0

lemma excess_rec1 : excess t 2 + t * excess t 1 = tail t := by
  simpa [excess_zero] using excess_rec t 1

lemma excess_rec2 : excess t 3 + t * excess t 2 = 2 * excess t 1 := by
  simpa using excess_rec t 2

variable {t}

lemma tail_upper (ht : 0 < t) : tail t ≤ dens t / t := by
  rw [le_div_iff₀ ht]
  linarith [excess_rec0 t, excess_nonneg t 1]

lemma tail_lower (t : ℝ) : dens t * t / (t ^ 2 + 1) ≤ tail t := by
  rw [div_le_iff₀ (by positivity)]
  -- slack equals excess t 2
  linear_combination excess_nonneg t 2 - t * excess_rec0 t + excess_rec1 t

lemma excess_lower (t : ℝ) : dens t / (t ^ 2 + 3) ≤ excess t 1 := by
  rw [div_le_iff₀ (by positivity)]
  -- slack equals excess t 3
  linear_combination excess_nonneg t 3 - excess_rec0 t - t * excess_rec1 t + excess_rec2 t

lemma excess_upper (ht : 0 < t) : excess t 1 ≤ dens t / t ^ 2 := by
  have e : t * excess t 1 ≤ tail t := by linarith [excess_rec1 t, excess_nonneg t 2]
  rw [sq, ← div_div, le_div_iff₀ ht, mul_comm]
  exact e.trans (tail_upper ht)

lemma excess2_upper (ht : 0 < t) : excess t 2 ≤ 2 * dens t / t ^ 3 := by
  rw [pow_succ, ← div_div, le_div_iff₀ ht, mul_div_assoc]
  linarith [excess_rec2 t, excess_nonneg t 3, excess_upper ht]

end Conjectures.Bsd.ErZeroMacro.Gauss

open Conjectures.Bsd.ErZeroMacro.Gauss in
theorem Conjectures.Bsd.ClosureHwGaussMillsExcess : (
∀ t : ℝ, (Conjectures.Bsd.ErZeroMacro.Gauss.dens t * t / (t ^ 2 + 1) ≤ Conjectures.Bsd.ErZeroMacro.Gauss.tail t) ∧ (Conjectures.Bsd.ErZeroMacro.Gauss.dens t / (t ^ 2 + 3) ≤ Conjectures.Bsd.ErZeroMacro.Gauss.excess t 1) ∧ (0 < t → Conjectures.Bsd.ErZeroMacro.Gauss.excess t 1 ≤ Conjectures.Bsd.ErZeroMacro.Gauss.dens t / t ^ 2 ∧ Conjectures.Bsd.ErZeroMacro.Gauss.excess t 2 ≤ 2 * Conjectures.Bsd.ErZeroMacro.Gauss.dens t / t ^ 3)
) := by
  intro t
  exact ⟨tail_lower t, excess_lower t, fun ht => ⟨excess_upper ht, excess2_upper ht⟩⟩
