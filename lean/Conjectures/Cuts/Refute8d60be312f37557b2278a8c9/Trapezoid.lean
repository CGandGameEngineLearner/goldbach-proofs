import Mathlib
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Tariff
import Conjectures.Bsd.UpperFlatsBarrierOfEucV1.B02

/- Finite-alphabet realization using openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
Adapted to the verified BSD exports under Apache-2.0. -/

noncomputable section FromTrapezoid

noncomputable section

namespace Conjectures.Bsd.BookModel.Print.Trapezoid

open Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T (width)
open ErhDzBsd.NumberTheory.Transcendence.Tensor (Plane)
open ErhDzBsd.NumberTheory.Transcendence.TensorRate (W W_eq W_pair W_triangle)
open ErhDzBsd.NumberTheory.Transcendence.TensorRate.DiagonalPrice
open MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace

private lemma max_split {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x y : ℝ) :
    max 0 (max (a*x) (max y (b*x + y))) + max (a*x) y =
      max 0 (max (a*x) y) + max (a*x) (max y (b*x + y)) := by
  rcases le_total 0 x with hx | hx
  · have h := mul_nonneg ha hx
    rw [max_eq_right (h.trans (le_max_left _ (max y (b*x + y)))),
      max_eq_right (h.trans (le_max_left _ y)), add_comm]
  · have h : b*x + y ≤ y := add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos hb hx)
    rw [max_eq_left h]

private lemma add_widths {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s t u v : Finset E} (hs : s.Nonempty) (ht : t.Nonempty)
    (hu : u.Nonempty) (hv : v.Nonempty)
    (h : ∀ g, support s hs g + support t ht g = support u hu g + support v hv g) :
    W s + W t = W u + W v := by
  rw [W_eq hs, W_eq ht, W_eq hu, W_eq hv]
  unfold meanWidth
  rw [← mul_add, ← mul_add,
    ← integral_add (integrable_support s hs) (integrable_support t ht),
    ← integral_add (integrable_support u hu) (integrable_support v hv)]
  simp_rw [h]

private lemma width_parallel {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] (e v : E) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    width {0, a • e, v, b • e + v} =
      (‖v‖ + ‖a • e‖ + ‖b • e‖ + dist (a • e) (b • e + v)) / 2 := by
  borelize E
  have h : W {0, a • e, v, b • e + v} + W {a • e, v} =
      W {0, a • e, v} + W {a • e, v, b • e + v} := by
    refine add_widths (Finset.insert_nonempty ..) (Finset.insert_nonempty ..)
      (Finset.insert_nonempty ..) (Finset.insert_nonempty ..) ?_
    intro g
    simp only [support, Finset.sup'_insert (Finset.insert_nonempty _ _),
      Finset.sup'_insert (Finset.singleton_nonempty _), Finset.sup'_singleton,
      inner_zero_right, inner_add_right, real_inner_smul_right]
    exact max_split ha hb ⟪g, e⟫ ⟪g, v⟫
  have hv : dist v (b • e + v) = ‖b • e‖ := by
    rw [dist_comm, dist_eq_norm, add_sub_cancel_right]
  rw [W_pair, W_triangle, W_triangle, dist_zero_left, dist_zero_right, hv,
    dist_comm (b • e + v) (a • e)] at h
  change W {0, a • e, v, b • e + v} = _
  linarith only [h]

def e₀ : Plane := EuclideanSpace.single 0 1

def e₁ : Plane := EuclideanSpace.single 1 1

@[simp] lemma norm_e₀ : ‖e₀‖ = 1 := by simp [e₀]
@[simp] lemma norm_e₁ : ‖e₁‖ = 1 := by simp [e₁]
@[simp] lemma inner_e₀_e₁ : ⟪e₀, e₁⟫ = 0 := by
  simp [e₀, e₁, EuclideanSpace.inner_single_left]

private lemma slant (J a b : ℝ) :
    dist (a • e₀) (b • e₀ - J • e₁) = Real.sqrt (J^2 + (a-b)^2) := by
  rw [← sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity),
    dist_comm, dist_eq_norm, sub_right_comm, ← sub_smul, norm_sub_sq_real]
  simp only [norm_smul, Real.norm_eq_abs, norm_e₀, norm_e₁, mul_one, sq_abs,
    real_inner_smul_left, real_inner_smul_right, inner_e₀_e₁, mul_zero, sub_zero]
  ring

theorem width_eq {J a b : ℝ} (hJ : 0 < J) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    width {0, a • e₀, -(J • e₁), b • e₀ - J • e₁} =
      (J + a + b + Real.sqrt (J^2 + (a-b)^2)) / 2 := by
  simpa only [← sub_eq_add_neg, norm_neg, norm_smul, Real.norm_eq_abs,
    norm_e₀, norm_e₁, mul_one, abs_of_pos hJ, abs_of_nonneg ha, abs_of_nonneg hb,
    slant] using width_parallel e₀ (-(J • e₁)) ha hb

def offset (n : ℕ) (t : ℝ) : ℝ := Real.sqrt 2 * t / (n : ℝ)

lemma offset_nonneg (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ offset n t := by
  unfold offset
  positivity

lemma tendsto_offset (t : ℝ) : Tendsto (fun n => offset n t) atTop (𝓝 0) := by
  unfold offset
  exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

lemma tendsto_site (t : ℝ) :
    Tendsto (fun n => offset n t • e₀) atTop (𝓝 0) := by
  simpa only [zero_smul] using (tendsto_offset t).smul (tendsto_const_nhds (x := e₀))

theorem scaled_width_eq {J t u : ℝ} (hJ : 0 < J) (ht : 0 ≤ t) (hu : 0 ≤ u)
    {n : ℕ} (hn : 0 < n) :
    (n : ℝ)^2 * (width {0, offset n t • e₀, -(J • e₁), offset n u • e₀ - J • e₁} -
      J - (offset n t + offset n u) / 2) =
    (t-u)^2 / (Real.sqrt (J^2 + (offset n t - offset n u)^2) + J) := by
  have hm (r : ℝ) : (n : ℝ) * offset n r = Real.sqrt 2 * r :=
    mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)
  have hd : (n : ℝ)^2 * (offset n t - offset n u)^2 = 2 * (t-u)^2 := by
    rw [← mul_pow, mul_sub, hm, hm, ← mul_sub, mul_pow, Real.sq_sqrt (by norm_num)]
  rw [width_eq hJ (offset_nonneg n ht) (offset_nonneg n hu)]
  have hden : Real.sqrt (J^2 + (offset n t - offset n u)^2) + J ≠ 0 :=
    (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hJ).ne'
  apply (eq_div_iff hden).mpr
  calc
    _ = (n : ℝ)^2 * ((Real.sqrt (J^2 + (offset n t - offset n u)^2))^2 - J^2) / 2 := by
      ring
    _ = _ := by
      rw [Real.sq_sqrt (by positivity), add_sub_cancel_left, hd]
      ring

theorem tendsto_scaled_width {J t u : ℝ} (hJ : 0 < J) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    Tendsto (fun n : ℕ =>
      (n : ℝ)^2 * (width {0, offset n t • e₀, -(J • e₁), offset n u • e₀ - J • e₁} -
        J - (offset n t + offset n u) / 2)) atTop (𝓝 ((t-u)^2 / (2*J))) := by
  have hd := (tendsto_offset t).sub (tendsto_offset u)
  have hden : Tendsto (fun n => Real.sqrt (J^2 + (offset n t - offset n u)^2) + J)
      atTop (𝓝 (2*J)) := by
    have h := ((hd.pow 2).const_add (J^2)).sqrt.add_const J
    rw [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, Real.sqrt_sq hJ.le, ← two_mul] at h
    exact h
  refine ((tendsto_const_nhds (x := (t-u)^2)).div hden (by positivity)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact (scaled_width_eq hJ ht hu hn).symm

end Conjectures.Bsd.BookModel.Print.Trapezoid

end
end FromTrapezoid
