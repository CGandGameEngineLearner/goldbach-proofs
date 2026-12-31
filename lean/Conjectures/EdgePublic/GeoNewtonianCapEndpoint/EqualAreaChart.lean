import Mathlib

noncomputable section

open Set Function Metric MeasureTheory Real Filter
open scoped Topology Pointwise ENNReal NNReal BigOperators ContDiff

namespace Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaChart

abbrev Amb (d : ℕ) := EuclideanSpace ℝ (Fin (d + 1))
abbrev Ed (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Standard isometric embedding and coordinate helpers -/

/-- Standard isometric embedding of `Ed d` into `Amb d` sending `u` to `(0, u_0, ..., u_{d-1})`. -/
def stdEmbed (d : ℕ) : Ed d →ₗᵢ[ℝ] Amb d where
  toLinearMap :=
    { toFun := fun u => WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) (0 : ℝ) fun i : Fin d => u.ofLp i)
      map_add' := fun u v => by
        ext j
        refine Fin.cases ?_ ?_ j
        · simp
        · intro i; simp
      map_smul' := fun c u => by
        ext j
        refine Fin.cases ?_ ?_ j
        · simp
        · intro i; simp }
  norm_map' := fun u => by
    change ‖WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) (0 : ℝ) fun i : Fin d => u.ofLp i)‖ = ‖u‖
    have hsq : ‖WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) (0 : ℝ) fun i : Fin d => u.ofLp i)‖ ^ 2 =
        ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
      simp
    nlinarith [norm_nonneg (WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) (0 : ℝ) fun i : Fin d => u.ofLp i)),
      norm_nonneg u]

lemma stdEmbed_apply_zero (d : ℕ) (u : Ed d) : (stdEmbed d u).ofLp 0 = 0 := by
  simp [stdEmbed]

lemma stdEmbed_apply_succ (d : ℕ) (u : Ed d) (i : Fin d) :
    (stdEmbed d u).ofLp i.succ = u.ofLp i := by
  simp [stdEmbed]

lemma stdEmbed_apply_of_ne_zero (d : ℕ) (u : Ed d) (j : Fin (d + 1)) (hj : j.1 ≠ 0) :
    (stdEmbed d u).ofLp j = u.ofLp ⟨j.1 - 1, by omega⟩ := by
  cases j using Fin.cases with
  | zero => exact False.elim (hj rfl)
  | succ i =>
    rw [stdEmbed_apply_succ]
    exact congrArg (fun k : Fin d => u.ofLp k) (Fin.ext (by simp))

/-- Sum of squares of the first `d - 1` coordinates of `u : Ed d`. -/
def rSq (d : ℕ) (hd : 2 ≤ d) (u : Ed d) : ℝ :=
  ∑ i : Fin (d - 1), (u.ofLp ⟨i.1, by omega⟩) ^ 2

/-- Last coordinate of `u : Ed d`. -/
def eaTheta (d : ℕ) (hd : 2 ≤ d) (u : Ed d) : ℝ :=
  u.ofLp ⟨d - 1, by omega⟩

lemma norm_sq_ed_eq_rSq_add_sq (d : ℕ) (hd : 2 ≤ d) (u : Ed d) :
    ‖u‖ ^ 2 = rSq d hd u + (u.ofLp ⟨d - 1, by omega⟩) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hcast : ∀ (n : ℕ) (hn : d = n + 1) (f : Fin d → ℝ),
      ∑ j : Fin d, f j = (∑ i : Fin n, f ⟨i.1, by omega⟩) + f ⟨n, by omega⟩ := by
    intro n hn f
    subst hn
    rw [Fin.sum_univ_castSucc]
    rfl
  have hd_eq : d = (d - 1) + 1 := by omega
  rw [hcast (d - 1) hd_eq (fun j => ‖u.ofLp j‖ ^ 2)]
  simp only [Real.norm_eq_abs, sq_abs, rSq]

lemma rSq_nonneg (d : ℕ) (hd : 2 ≤ d) (u : Ed d) : 0 ≤ rSq d hd u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma rSq_le_norm_sq (d : ℕ) (hd : 2 ≤ d) (u : Ed d) : rSq d hd u ≤ ‖u‖ ^ 2 := by
  linarith [norm_sq_ed_eq_rSq_add_sq d hd u, sq_nonneg (u.ofLp ⟨d - 1, by omega⟩)]

lemma abs_last_le_norm (d : ℕ) (hd : 2 ≤ d) (u : Ed d) :
    |u.ofLp ⟨d - 1, by omega⟩| ≤ ‖u‖ := by
  have hsq : (u.ofLp ⟨d - 1, by omega⟩) ^ 2 ≤ ‖u‖ ^ 2 := by
    linarith [norm_sq_ed_eq_rSq_add_sq d hd u, rSq_nonneg d hd u]
  rw [← sq_abs] at hsq
  nlinarith [abs_nonneg (u.ofLp ⟨d - 1, by omega⟩), norm_nonneg u]

lemma norm_sq_amb_eq (d : ℕ) (hd : 2 ≤ d) (x : Amb d) :
    ‖x‖ ^ 2 = (x.ofLp 0) ^ 2 + (∑ i : Fin (d - 1), (x.ofLp ⟨i.1 + 1, by omega⟩) ^ 2) +
      (x.ofLp ⟨d, by omega⟩) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp only [Real.norm_eq_abs, sq_abs]
  have hcast : ∀ (n : ℕ) (hn : d = n + 1) (f : Fin d → ℝ),
      ∑ j : Fin d, f j = (∑ i : Fin n, f ⟨i.1, by omega⟩) + f ⟨n, by omega⟩ := by
    intro n hn f
    subst hn
    rw [Fin.sum_univ_castSucc]
    rfl
  have hd_eq : d = (d - 1) + 1 := by omega
  rw [hcast (d - 1) hd_eq (fun j : Fin d => (x.ofLp j.succ) ^ 2)]
  have hlast : (⟨d - 1, by omega⟩ : Fin d).succ = (⟨d, by omega⟩ : Fin (d + 1)) := by
    ext; simp; omega
  rw [hlast]
  have hmid : (∑ i : Fin (d - 1), (x.ofLp (⟨i.1, by omega⟩ : Fin d).succ) ^ 2) =
      ∑ i : Fin (d - 1), (x.ofLp ⟨i.1 + 1, by omega⟩) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rfl
  rw [hmid]
  ring

/-! ### Elementary Equal-Area Chart on `S^d` (`2 ≤ d`) -/

/-- Closed-form elementary equal-area chart on the hemisphere `{x_0 > 0}` of `S^d` (`2 ≤ d`). -/
def eaChart0 (d : ℕ) (hd : 2 ≤ d) (u : Ed d) : Amb d :=
  WithLp.toLp 2 fun j : Fin (d + 1) =>
    if h0 : j.1 = 0 then
      Real.sqrt (1 - rSq d hd u) * Real.cos (u.ofLp ⟨d - 1, by omega⟩)
    else if hd' : j.1 = d then
      Real.sqrt (1 - rSq d hd u) * Real.sin (u.ofLp ⟨d - 1, by omega⟩)
    else
      u.ofLp ⟨j.1 - 1, by omega⟩

/-- Explicit inverse of `eaChart0` on `{x : Amb d | 0 < x.ofLp 0}`. -/
def eaChart0Inv (d : ℕ) (_hd : 2 ≤ d) (x : Amb d) : Ed d :=
  WithLp.toLp 2 fun i : Fin d =>
    if hi : i.1 < d - 1 then
      x.ofLp ⟨i.1 + 1, by omega⟩
    else
      Real.arctan (x.ofLp ⟨d, by omega⟩ / x.ofLp 0)

lemma eaChart0_coord_zero (d : ℕ) (hd : 2 ≤ d) (u : Ed d) :
    (eaChart0 d hd u).ofLp 0 =
      Real.sqrt (1 - rSq d hd u) * Real.cos (u.ofLp ⟨d - 1, by omega⟩) := by
  simp [eaChart0]

lemma eaChart0_coord_last (d : ℕ) (hd : 2 ≤ d) (u : Ed d) :
    (eaChart0 d hd u).ofLp ⟨d, by omega⟩ =
      Real.sqrt (1 - rSq d hd u) * Real.sin (u.ofLp ⟨d - 1, by omega⟩) := by
  have hd0 : d ≠ 0 := by omega
  simp [eaChart0, hd0]

lemma eaChart0_coord_mid (d : ℕ) (hd : 2 ≤ d) (u : Ed d) (i : Fin (d - 1)) :
    (eaChart0 d hd u).ofLp ⟨i.1 + 1, by omega⟩ = u.ofLp ⟨i.1, by omega⟩ := by
  have h2 : i.1 + 1 ≠ d := by omega
  simp [eaChart0, h2]

lemma eaChart0Inv_coord_mid (d : ℕ) (hd : 2 ≤ d) (x : Amb d) (i : Fin (d - 1)) :
    (eaChart0Inv d hd x).ofLp ⟨i.1, by omega⟩ = x.ofLp ⟨i.1 + 1, by omega⟩ := by
  simp [eaChart0Inv, i.2]

lemma eaChart0Inv_coord_last (d : ℕ) (hd : 2 ≤ d) (x : Amb d) :
    (eaChart0Inv d hd x).ofLp ⟨d - 1, by omega⟩ =
      Real.arctan (x.ofLp ⟨d, by omega⟩ / x.ofLp 0) := by
  simp [eaChart0Inv]

lemma eaChart0_norm_of_rSq_le_one (d : ℕ) (hd : 2 ≤ d) {u : Ed d} (hr : rSq d hd u ≤ 1) :
    ‖eaChart0 d hd u‖ = 1 := by
  have hsq : ‖eaChart0 d hd u‖ ^ 2 = 1 := by
    rw [norm_sq_amb_eq d hd, eaChart0_coord_zero, eaChart0_coord_last]
    have hmid : (∑ i : Fin (d - 1), ((eaChart0 d hd u).ofLp ⟨i.1 + 1, by omega⟩) ^ 2) =
        rSq d hd u := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [eaChart0_coord_mid]
    rw [hmid]
    have h1 : 0 ≤ 1 - rSq d hd u := by linarith
    have htrig : (Real.sqrt (1 - rSq d hd u) * Real.cos (u.ofLp ⟨d - 1, by omega⟩)) ^ 2 +
        (Real.sqrt (1 - rSq d hd u) * Real.sin (u.ofLp ⟨d - 1, by omega⟩)) ^ 2 =
        1 - rSq d hd u := by
      calc
        _ = (Real.sqrt (1 - rSq d hd u)) ^ 2 *
            (Real.cos (u.ofLp ⟨d - 1, by omega⟩) ^ 2 + Real.sin (u.ofLp ⟨d - 1, by omega⟩) ^ 2) := by
          ring
        _ = (1 - rSq d hd u) * 1 := by
          rw [Real.sq_sqrt h1, Real.cos_sq_add_sin_sq]
        _ = 1 - rSq d hd u := mul_one _
    linarith
  nlinarith [norm_nonneg (eaChart0 d hd u)]

theorem eaChart0_norm (d : ℕ) (hd : 2 ≤ d) {u : Ed d} (hu : ‖u‖ ≤ 1 / 2) :
    ‖eaChart0 d hd u‖ = 1 := by
  apply eaChart0_norm_of_rSq_le_one d hd
  have h1 : rSq d hd u ≤ ‖u‖ ^ 2 := rSq_le_norm_sq d hd u
  nlinarith [norm_nonneg u]

theorem eaChart0_zero (d : ℕ) (hd : 2 ≤ d) :
    eaChart0 d hd 0 = EuclideanSpace.single 0 1 := by
  ext j
  by_cases h0 : j.1 = 0
  · have hj0 : j = 0 := Fin.ext h0
    subst hj0
    simp [eaChart0, rSq]
  · have hj0 : j ≠ 0 := fun h => h0 (congrArg Fin.val h)
    by_cases hd' : j.1 = d
    · simp [eaChart0, hj0, EuclideanSpace.single]
    · simp [eaChart0, hj0, EuclideanSpace.single]

theorem eaChart0Inv_eaChart0 (d : ℕ) (hd : 2 ≤ d) {u : Ed d} (hu : ‖u‖ ≤ 1 / 2) :
    eaChart0Inv d hd (eaChart0 d hd u) = u := by
  ext i
  by_cases hi : i.1 < d - 1
  · let i' : Fin (d - 1) := ⟨i.1, hi⟩
    have hi_eq : i = ⟨i'.1, by omega⟩ := Fin.ext rfl
    rw [hi_eq, eaChart0Inv_coord_mid, eaChart0_coord_mid]
  · have hi_eq : i = ⟨d - 1, by omega⟩ := by ext; dsimp; omega
    rw [hi_eq, eaChart0Inv_coord_last, eaChart0_coord_last, eaChart0_coord_zero]
    have hr : rSq d hd u < 1 := by
      have h1 : rSq d hd u ≤ ‖u‖ ^ 2 := rSq_le_norm_sq d hd u
      nlinarith [norm_nonneg u]
    have hs_pos : 0 < Real.sqrt (1 - rSq d hd u) := Real.sqrt_pos.mpr (by linarith)
    rw [mul_div_mul_left _ _ hs_pos.ne', ← Real.tan_eq_sin_div_cos]
    have hθ : |u.ofLp ⟨d - 1, by omega⟩| ≤ 1 / 2 := (abs_last_le_norm d hd u).trans hu
    have hpi : (1 : ℝ) / 2 < Real.pi / 2 := by linarith [Real.pi_gt_three]
    rw [abs_le] at hθ
    exact Real.arctan_tan (by linarith) (by linarith)

lemma eaChart0_eaChart0Inv_of_pos (d : ℕ) (hd : 2 ≤ d) {x : Amb d}
    (hx1 : ‖x‖ = 1) (hx0 : 0 < x.ofLp 0) :
    eaChart0 d hd (eaChart0Inv d hd x) = x := by
  have hrSq : rSq d hd (eaChart0Inv d hd x) =
      ∑ i : Fin (d - 1), (x.ofLp ⟨i.1 + 1, by omega⟩) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eaChart0Inv_coord_mid]
  have h1r : 1 - rSq d hd (eaChart0Inv d hd x) =
      (x.ofLp 0) ^ 2 + (x.ofLp ⟨d, by omega⟩) ^ 2 := by
    have hnorm := norm_sq_amb_eq d hd x
    rw [hx1, one_pow] at hnorm
    linarith
  have hpos_sum : 0 < (x.ofLp 0) ^ 2 + (x.ofLp ⟨d, by omega⟩) ^ 2 := by
    nlinarith [sq_nonneg (x.ofLp ⟨d, by omega⟩)]
  have hsqrt_rel : Real.sqrt (1 + (x.ofLp ⟨d, by omega⟩ / x.ofLp 0) ^ 2) =
      Real.sqrt ((x.ofLp 0) ^ 2 + (x.ofLp ⟨d, by omega⟩) ^ 2) / x.ofLp 0 := by
    have hrew : 1 + (x.ofLp ⟨d, by omega⟩ / x.ofLp 0) ^ 2 =
        ((x.ofLp 0) ^ 2 + (x.ofLp ⟨d, by omega⟩) ^ 2) / (x.ofLp 0) ^ 2 := by
      field_simp [hx0.ne']
    rw [hrew, Real.sqrt_div (by positivity), Real.sqrt_sq hx0.le]
  ext j
  by_cases h0 : j.1 = 0
  · have hj0 : j = 0 := Fin.ext h0
    rw [hj0, eaChart0_coord_zero, eaChart0Inv_coord_last, h1r, Real.cos_arctan, hsqrt_rel]
    have hsq_ne : Real.sqrt ((x.ofLp 0) ^ 2 + (x.ofLp ⟨d, by omega⟩) ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr hpos_sum).ne'
    field_simp [hx0.ne', hsq_ne]
  · by_cases hd' : j.1 = d
    · have hjd : j = ⟨d, by omega⟩ := Fin.ext hd'
      rw [hjd, eaChart0_coord_last, eaChart0Inv_coord_last, h1r, Real.sin_arctan, hsqrt_rel]
      have hsq_ne : Real.sqrt ((x.ofLp 0) ^ 2 + (x.ofLp ⟨d, by omega⟩) ^ 2) ≠ 0 :=
        (Real.sqrt_pos.mpr hpos_sum).ne'
      field_simp [hx0.ne', hsq_ne]
    · let i : Fin (d - 1) := ⟨j.1 - 1, by omega⟩
      have hj_eq : j = ⟨i.1 + 1, by omega⟩ := by
        ext; simp only [i]; omega
      rw [hj_eq, eaChart0_coord_mid, eaChart0Inv_coord_mid]

lemma abs_arctan_le_abs (t : ℝ) : |Real.arctan t| ≤ |t| := by
  have hbound : ∀ x : ℝ, ‖(1 + x ^ 2)⁻¹‖ ≤ (1 : ℝ) := by
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x])
  have hlip := Convex.norm_image_sub_le_of_norm_deriv_le (f := Real.arctan)
    (fun x _ => (Real.hasDerivAt_arctan x).differentiableAt)
    (fun x _ => by simpa [Real.deriv_arctan] using hbound x) convex_univ (mem_univ 0) (mem_univ t)
  simpa [Real.arctan_zero, Real.norm_eq_abs] using hlip

theorem eaChart0_eaChart0Inv (d : ℕ) (hd : 2 ≤ d) {x : Amb d}
    (hx1 : ‖x‖ = 1) (hx_close : ‖x - EuclideanSpace.single 0 1‖ ≤ 1 / 4) :
    eaChart0 d hd (eaChart0Inv d hd x) = x ∧ ‖eaChart0Inv d hd x‖ ≤ 1 / 2 := by
  have hdiff_sq : ‖x - EuclideanSpace.single 0 1‖ ^ 2 =
      (x.ofLp 0 - 1) ^ 2 + (∑ i : Fin (d - 1), (x.ofLp ⟨i.1 + 1, by omega⟩) ^ 2) +
        (x.ofLp ⟨d, by omega⟩) ^ 2 := by
    have h := norm_sq_amb_eq d hd (x - EuclideanSpace.single 0 1)
    have h0 : (x - EuclideanSpace.single 0 1).ofLp 0 = x.ofLp 0 - 1 := by
      simp [EuclideanSpace.single]
    have hd_ne : (⟨d, by omega⟩ : Fin (d + 1)) ≠ 0 := by
      intro hEq
      have := congrArg Fin.val hEq
      simp at this
      omega
    have hlast : (x - EuclideanSpace.single 0 1).ofLp ⟨d, by omega⟩ = x.ofLp ⟨d, by omega⟩ := by
      simp [EuclideanSpace.single, hd_ne]
    have hmid : (∑ i : Fin (d - 1), ((x - EuclideanSpace.single 0 1).ofLp ⟨i.1 + 1, by omega⟩) ^ 2) =
        ∑ i : Fin (d - 1), (x.ofLp ⟨i.1 + 1, by omega⟩) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hne : (⟨i.1 + 1, by omega⟩ : Fin (d + 1)) ≠ 0 := by
        intro hEq
        have := congrArg Fin.val hEq
        simp at this
      simp [EuclideanSpace.single, hne]
    rw [h, h0, hlast, hmid]
  have hdsq_le : ‖x - EuclideanSpace.single 0 1‖ ^ 2 ≤ 1 / 16 := by
    nlinarith [norm_nonneg (x - EuclideanSpace.single 0 1)]
  have hsum_nonneg : 0 ≤ ∑ i : Fin (d - 1), (x.ofLp ⟨i.1 + 1, by omega⟩) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hx0_sq : (x.ofLp 0 - 1) ^ 2 ≤ 1 / 16 := by
    linarith [sq_nonneg (x.ofLp ⟨d, by omega⟩)]
  have hx0_ge : 3 / 4 ≤ x.ofLp 0 := by nlinarith
  have hx0_pos : 0 < x.ofLp 0 := by linarith
  refine ⟨eaChart0_eaChart0Inv_of_pos d hd hx1 hx0_pos, ?_⟩
  have hinv_sq : ‖eaChart0Inv d hd x‖ ^ 2 ≤ 1 / 4 := by
    rw [norm_sq_ed_eq_rSq_add_sq d hd, eaChart0Inv_coord_last]
    have hrSq : rSq d hd (eaChart0Inv d hd x) =
        ∑ i : Fin (d - 1), (x.ofLp ⟨i.1 + 1, by omega⟩) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [eaChart0Inv_coord_mid]
    rw [hrSq]
    have harctan : (Real.arctan (x.ofLp ⟨d, by omega⟩ / x.ofLp 0)) ^ 2 ≤
        (x.ofLp ⟨d, by omega⟩ / x.ofLp 0) ^ 2 := by
      have hab := abs_arctan_le_abs (x.ofLp ⟨d, by omega⟩ / x.ofLp 0)
      rw [← sq_abs (Real.arctan _), ← sq_abs (_ / _)]
      nlinarith [abs_nonneg (Real.arctan (x.ofLp ⟨d, by omega⟩ / x.ofLp 0)),
        abs_nonneg (x.ofLp ⟨d, by omega⟩ / x.ofLp 0)]
    have hdiv : (x.ofLp ⟨d, by omega⟩ / x.ofLp 0) ^ 2 ≤ (16 / 9) * (x.ofLp ⟨d, by omega⟩) ^ 2 := by
      rw [div_pow]
      have hx0_sq_ge : 9 / 16 ≤ (x.ofLp 0) ^ 2 := by nlinarith
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (x.ofLp ⟨d, by omega⟩)]
    have htail : (∑ i : Fin (d - 1), (x.ofLp ⟨i.1 + 1, by omega⟩) ^ 2) +
        (x.ofLp ⟨d, by omega⟩) ^ 2 ≤ 1 / 16 := by
      linarith [sq_nonneg (x.ofLp 0 - 1)]
    nlinarith
  nlinarith [norm_nonneg (eaChart0Inv d hd x)]

/-! ### Smoothness, derivative bounds, tangency, and bi-Lipschitz estimates -/

private def edProj (d : ℕ) (i : Fin d) : Ed d →L[ℝ] ℝ :=
  EuclideanSpace.proj i

private def ambProj (d : ℕ) (j : Fin (d + 1)) : Amb d →L[ℝ] ℝ :=
  EuclideanSpace.proj j

private lemma edProj_apply (d : ℕ) (i : Fin d) (u : Ed d) : edProj d i u = u.ofLp i := rfl

private lemma ambProj_apply (d : ℕ) (j : Fin (d + 1)) (x : Amb d) : ambProj d j x = x.ofLp j := rfl

private lemma contDiff_ed_coord (d : ℕ) (i : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞) (fun u : Ed d => u.ofLp i) :=
  (edProj d i).contDiff

private lemma contDiff_amb_coord (d : ℕ) (j : Fin (d + 1)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Amb d => x.ofLp j) :=
  (ambProj d j).contDiff

private lemma contDiff_rSq (d : ℕ) (hd : 2 ≤ d) :
    ContDiff ℝ (⊤ : ℕ∞) (rSq d hd) := by
  unfold rSq
  refine ContDiff.sum fun i _ => ?_
  exact (contDiff_ed_coord d ⟨i.1, by omega⟩).pow 2

private lemma contDiffOn_toAmb_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} {f : E → Amb d} {s : Set E} {n : WithTop ℕ∞} :
    ContDiffOn ℝ n f s ↔ ∀ j : Fin (d + 1), ContDiffOn ℝ n (fun u => (f u).ofLp j) s := by
  constructor
  · intro hf j
    exact (ambProj d j).contDiff.comp_contDiffOn hf
  · intro hcoord
    have heq : f = (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm ∘ (fun u j => (f u).ofLp j) := by
      ext u j; rfl
    rw [heq]
    exact (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm.toContinuousLinearMap.contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr hcoord)

private lemma contDiffOn_toEd_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} {f : E → Ed d} {s : Set E} {n : WithTop ℕ∞} :
    ContDiffOn ℝ n f s ↔ ∀ i : Fin d, ContDiffOn ℝ n (fun u => (f u).ofLp i) s := by
  constructor
  · intro hf i
    exact (edProj d i).contDiff.comp_contDiffOn hf
  · intro hcoord
    have heq : f = (EuclideanSpace.equiv (Fin d) ℝ).symm ∘ (fun u i => (f u).ofLp i) := by
      ext u i; rfl
    rw [heq]
    exact (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr hcoord)

theorem eaChart0_contDiffOn (d : ℕ) (hd : 2 ≤ d) :
    ContDiffOn ℝ (⊤ : ℕ∞) (eaChart0 d hd) (Metric.ball 0 (3 / 4)) := by
  rw [contDiffOn_toAmb_iff]
  have hsqrt : ContDiffOn ℝ (⊤ : ℕ∞) (fun u : Ed d => Real.sqrt (1 - rSq d hd u))
      (Metric.ball 0 (3 / 4)) := by
    refine (contDiff_const.sub (contDiff_rSq d hd)).contDiffOn.sqrt fun u hu => ?_
    rw [Metric.mem_ball, dist_zero_right] at hu
    have h1 : rSq d hd u ≤ ‖u‖ ^ 2 := rSq_le_norm_sq d hd u
    have hpos : 0 < 1 - rSq d hd u := by nlinarith [norm_nonneg u]
    exact hpos.ne'
  have hθ : ContDiffOn ℝ (⊤ : ℕ∞) (fun u : Ed d => u.ofLp ⟨d - 1, by omega⟩)
      (Metric.ball 0 (3 / 4)) :=
    (contDiff_ed_coord d ⟨d - 1, by omega⟩).contDiffOn
  intro j
  by_cases h0 : j.1 = 0
  · have hj0 : j = 0 := Fin.ext h0
    rw [hj0]
    have hcos : ContDiffOn ℝ (⊤ : ℕ∞) (fun u : Ed d => Real.cos (u.ofLp ⟨d - 1, by omega⟩))
        (Metric.ball 0 (3 / 4)) :=
      Real.contDiff_cos.comp_contDiffOn hθ
    have hmul := hsqrt.mul hcos
    exact hmul.congr fun u _ => eaChart0_coord_zero d hd u
  · by_cases hd' : j.1 = d
    · have hjd : j = ⟨d, by omega⟩ := Fin.ext hd'
      rw [hjd]
      have hsin : ContDiffOn ℝ (⊤ : ℕ∞) (fun u : Ed d => Real.sin (u.ofLp ⟨d - 1, by omega⟩))
          (Metric.ball 0 (3 / 4)) :=
        Real.contDiff_sin.comp_contDiffOn hθ
      have hmul := hsqrt.mul hsin
      exact hmul.congr fun u _ => eaChart0_coord_last d hd u
    · let i : Fin (d - 1) := ⟨j.1 - 1, by omega⟩
      have hj_eq : j = ⟨i.1 + 1, by omega⟩ := by ext; simp only [i]; omega
      rw [hj_eq]
      exact (contDiff_ed_coord d ⟨i.1, by omega⟩).contDiffOn.congr fun u _ =>
        eaChart0_coord_mid d hd u i

theorem eaChart0Inv_contDiffOn (d : ℕ) (hd : 2 ≤ d) :
    ContDiffOn ℝ (⊤ : ℕ∞) (eaChart0Inv d hd) {x : Amb d | 0 < x.ofLp 0} := by
  rw [contDiffOn_toEd_iff]
  intro i
  by_cases hi : i.1 < d - 1
  · let i' : Fin (d - 1) := ⟨i.1, hi⟩
    have hi_eq : i = ⟨i'.1, by omega⟩ := Fin.ext rfl
    rw [hi_eq]
    exact (contDiff_amb_coord d ⟨i'.1 + 1, by omega⟩).contDiffOn.congr fun x _ =>
      eaChart0Inv_coord_mid d hd x i'
  · have hi_eq : i = ⟨d - 1, by omega⟩ := by ext; dsimp; omega
    rw [hi_eq]
    have hdiv : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Amb d => x.ofLp ⟨d, by omega⟩ / x.ofLp 0)
        {x : Amb d | 0 < x.ofLp 0} :=
      (contDiff_amb_coord d ⟨d, by omega⟩).contDiffOn.div
        (contDiff_amb_coord d 0).contDiffOn (fun x hx => ne_of_gt hx)
    exact hdiv.arctan.congr fun x _ => eaChart0Inv_coord_last d hd x

theorem eaChart0_iteratedFDeriv_bound (d : ℕ) (hd : 2 ≤ d) :
    ∀ k : ℕ, ∃ C > 0, ∀ u ∈ Metric.closedBall 0 (1 / 2),
      ‖iteratedFDeriv ℝ k (eaChart0 d hd) u‖ ≤ C := by
  intro k
  have hsub : Metric.closedBall (0 : Ed d) (1 / 2) ⊆ Metric.ball (0 : Ed d) (3 / 4) :=
    Metric.closedBall_subset_ball (by norm_num)
  have hcont_within : ContinuousOn (iteratedFDerivWithin ℝ k (eaChart0 d hd) (Metric.ball 0 (3 / 4)))
      (Metric.ball 0 (3 / 4)) :=
    (eaChart0_contDiffOn d hd).continuousOn_iteratedFDerivWithin (by simp)
      Metric.isOpen_ball.uniqueDiffOn
  have hcont : ContinuousOn (iteratedFDeriv ℝ k (eaChart0 d hd)) (Metric.closedBall 0 (1 / 2)) := by
    refine (hcont_within.mono hsub).congr fun u hu => ?_
    exact (iteratedFDerivWithin_of_isOpen k Metric.isOpen_ball (hsub hu)).symm
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Ed d) (1 / 2)).exists_bound_of_continuousOn hcont
  refine ⟨max C 1, by positivity, fun u hu => (hC u hu).trans (le_max_left _ _)⟩

theorem eaChart0Inv_iteratedFDeriv_bound (d : ℕ) (hd : 2 ≤ d) :
    ∀ k : ℕ, ∃ C > 0, ∀ x ∈ Metric.closedBall (EuclideanSpace.single 0 1) (1 / 4),
      ‖iteratedFDeriv ℝ k (eaChart0Inv d hd) x‖ ≤ C := by
  intro k
  let U : Set (Amb d) := {x : Amb d | 0 < x.ofLp 0}
  have hU_open : IsOpen U := isOpen_lt continuous_const (ambProj d 0).continuous
  have hsub : Metric.closedBall (EuclideanSpace.single 0 (1 : ℝ)) (1 / 4) ⊆ U := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    have hcoord : |x.ofLp 0 - 1| ≤ ‖x - EuclideanSpace.single 0 1‖ := by
      have h1 := PiLp.norm_apply_le (x - EuclideanSpace.single 0 (1 : ℝ)) (0 : Fin (d + 1))
      simpa [EuclideanSpace.single, PiLp.single_apply, Real.norm_eq_abs] using h1
    have hle : |x.ofLp 0 - 1| ≤ 1 / 4 := hcoord.trans hx
    rw [abs_le] at hle
    change 0 < x.ofLp 0
    linarith
  have hcont_within : ContinuousOn (iteratedFDerivWithin ℝ k (eaChart0Inv d hd) U) U :=
    (eaChart0Inv_contDiffOn d hd).continuousOn_iteratedFDerivWithin (by simp) hU_open.uniqueDiffOn
  have hcont : ContinuousOn (iteratedFDeriv ℝ k (eaChart0Inv d hd))
      (Metric.closedBall (EuclideanSpace.single 0 1) (1 / 4)) := by
    refine (hcont_within.mono hsub).congr fun x hx => ?_
    exact (iteratedFDerivWithin_of_isOpen k hU_open (hsub hx)).symm
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (EuclideanSpace.single 0 (1 : ℝ) : Amb d) (1 / 4)).exists_bound_of_continuousOn hcont
  refine ⟨max C 1, by positivity, fun x hx => (hC x hx).trans (le_max_left _ _)⟩

private lemma hasFDerivAt_rSq_zero (d : ℕ) (hd : 2 ≤ d) :
    HasFDerivAt (rSq d hd) (0 : Ed d →L[ℝ] ℝ) 0 := by
  unfold rSq
  have hsum : HasFDerivAt (fun u : Ed d => ∑ i : Fin (d - 1), (u.ofLp ⟨i.1, by omega⟩) ^ 2)
      (∑ _i : Fin (d - 1), (0 : Ed d →L[ℝ] ℝ)) 0 := by
    refine HasFDerivAt.fun_sum fun i _ => ?_
    have hcoord : HasFDerivAt (fun u : Ed d => u.ofLp ⟨i.1, by omega⟩)
        (edProj d ⟨i.1, by omega⟩) 0 :=
      (edProj d ⟨i.1, by omega⟩).hasFDerivAt
    have hsq := hcoord.pow 2
    simpa [edProj_apply] using hsq
  simpa using hsum

private lemma hasFDerivAt_eaChart0_zero (d : ℕ) (hd : 2 ≤ d) :
    HasFDerivAt (eaChart0 d hd) (stdEmbed d).toContinuousLinearMap 0 := by
  have heq : eaChart0 d hd = (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm ∘
      (fun u j => (eaChart0 d hd u).ofLp j) := by
    ext u j; rfl
  have hL : (stdEmbed d).toContinuousLinearMap =
      (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun j =>
          (ambProj d j).comp (stdEmbed d).toContinuousLinearMap) := by
    ext u j; rfl
  rw [heq, hL]
  refine (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp 0 ?_
  rw [hasFDerivAt_pi]
  have hsqrt0 : HasFDerivAt (fun u : Ed d => Real.sqrt (1 - rSq d hd u))
      (0 : Ed d →L[ℝ] ℝ) 0 := by
    have h1 : HasFDerivAt (fun u : Ed d => 1 - rSq d hd u) (0 : Ed d →L[ℝ] ℝ) 0 := by
      have hsub := (hasFDerivAt_const (1 : ℝ) (0 : Ed d)).fun_sub (hasFDerivAt_rSq_zero d hd)
      simpa using hsub
    have hval : 1 - rSq d hd 0 = 1 := by simp [rSq]
    have h2 := (Real.hasDerivAt_sqrt (by rw [hval]; norm_num)).comp_hasFDerivAt 0 h1
    simpa [Function.comp_def] using h2
  have hθ0 : HasFDerivAt (fun u : Ed d => u.ofLp ⟨d - 1, by omega⟩)
      (edProj d ⟨d - 1, by omega⟩) 0 :=
    (edProj d ⟨d - 1, by omega⟩).hasFDerivAt
  intro j
  by_cases h0 : j.1 = 0
  · have hj0 : j = 0 := Fin.ext h0
    rw [hj0]
    have hcos : HasFDerivAt (fun u : Ed d => Real.cos (u.ofLp ⟨d - 1, by omega⟩))
        (0 : Ed d →L[ℝ] ℝ) 0 := by
      have h := (Real.hasDerivAt_cos (0 : ℝ)).comp_hasFDerivAt (0 : Ed d) hθ0
      simpa [Function.comp_def] using h
    have hmul := hsqrt0.fun_mul hcos
    convert hmul using 1
    · ext u; exact eaChart0_coord_zero d hd u
    · ext v; simp [ambProj_apply, stdEmbed_apply_zero]
  · by_cases hd' : j.1 = d
    · have hjd : j = ⟨d, by omega⟩ := Fin.ext hd'
      rw [hjd]
      have hsin : HasFDerivAt (fun u : Ed d => Real.sin (u.ofLp ⟨d - 1, by omega⟩))
          (edProj d ⟨d - 1, by omega⟩) 0 := by
        have h := (Real.hasDerivAt_sin (0 : ℝ)).comp_hasFDerivAt (0 : Ed d) hθ0
        simpa [Function.comp_def] using h
      have hmul := hsqrt0.fun_mul hsin
      convert hmul using 1
      · ext u; exact eaChart0_coord_last d hd u
      · ext v
        have hne : (⟨d, by omega⟩ : Fin (d + 1)).1 ≠ 0 := by simp; omega
        simp [rSq, ambProj_apply, edProj_apply, stdEmbed_apply_of_ne_zero d v ⟨d, by omega⟩ hne]
    · let i : Fin (d - 1) := ⟨j.1 - 1, by omega⟩
      have hj_eq : j = ⟨i.1 + 1, by omega⟩ := by ext; simp only [i]; omega
      rw [hj_eq]
      have hproj : HasFDerivAt (fun u : Ed d => u.ofLp ⟨i.1, by omega⟩)
          (edProj d ⟨i.1, by omega⟩) 0 :=
        (edProj d ⟨i.1, by omega⟩).hasFDerivAt
      convert hproj using 1
      · ext u; exact eaChart0_coord_mid d hd u i
      · ext v
        have hne : (⟨i.1 + 1, by omega⟩ : Fin (d + 1)).1 ≠ 0 := by simp
        simp [ambProj_apply, edProj_apply, stdEmbed_apply_of_ne_zero d v ⟨i.1 + 1, by omega⟩ hne]

theorem eaChart0_fderiv_near_isometry (d : ℕ) (hd : 2 ≤ d) :
    ∃ C > 0, ∀ u ∈ Metric.closedBall 0 (1 / 2),
      ‖fderiv ℝ (eaChart0 d hd) u - (stdEmbed d).toContinuousLinearMap‖ ≤ C * ‖u‖ := by
  have hsub : Metric.closedBall (0 : Ed d) (1 / 2) ⊆ Metric.ball (0 : Ed d) (3 / 4) :=
    Metric.closedBall_subset_ball (by norm_num)
  have hf'_diff : ContDiffOn ℝ 1 (fderiv ℝ (eaChart0 d hd)) (Metric.ball 0 (3 / 4)) :=
    (eaChart0_contDiffOn d hd).fderiv_of_isOpen Metric.isOpen_ball (by simp)
  have hf''_cont : ContinuousOn (fun u => ‖fderiv ℝ (fderiv ℝ (eaChart0 d hd)) u‖)
      (Metric.closedBall 0 (1 / 2)) :=
    ((hf'_diff.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl).norm).mono hsub
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Ed d) (1 / 2)).exists_bound_of_continuousOn hf''_cont
  refine ⟨max C 1, by positivity, fun u hu => ?_⟩
  have h0 : fderiv ℝ (eaChart0 d hd) 0 = (stdEmbed d).toContinuousLinearMap :=
    (hasFDerivAt_eaChart0_zero d hd).fderiv
  rw [← h0]
  have hdiff_on : ∀ w ∈ Metric.closedBall (0 : Ed d) (1 / 2),
      DifferentiableAt ℝ (fderiv ℝ (eaChart0 d hd)) w :=
    fun w hw => (hf'_diff.differentiableOn one_ne_zero w (hsub hw)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (hsub hw))
  have hbound : ∀ w ∈ Metric.closedBall (0 : Ed d) (1 / 2),
      ‖fderiv ℝ (fderiv ℝ (eaChart0 d hd)) w‖ ≤ max C 1 := by
    intro w hw
    have h1 := hC w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (fderiv ℝ (fderiv ℝ (eaChart0 d hd)) w))] at h1
    exact h1.trans (le_max_left _ _)
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff_on hbound
    (convex_closedBall (0 : Ed d) (1 / 2)) (Metric.mem_closedBall_self (by norm_num)) hu
  simpa using hmvt

theorem eaChart0_fderiv_tangent (d : ℕ) (hd : 2 ≤ d) :
    ∀ u ∈ Metric.ball 0 (3 / 4), ∀ v : Ed d,
      inner ℝ (fderiv ℝ (eaChart0 d hd) u v) (eaChart0 d hd u) = 0 := by
  intro u hu v
  have hda : DifferentiableAt ℝ (eaChart0 d hd) u :=
    ((eaChart0_contDiffOn d hd).differentiableOn (by simp) u hu).differentiableAt
      (Metric.isOpen_ball.mem_nhds hu)
  have hconst : ∀ᶠ w in 𝓝 u, inner ℝ (eaChart0 d hd w) (eaChart0 d hd w) = (1 : ℝ) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hu] with w hw
    rw [real_inner_self_eq_norm_sq]
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hr : rSq d hd w ≤ 1 := by
      have h1 := rSq_le_norm_sq d hd w
      nlinarith [norm_nonneg w]
    rw [eaChart0_norm_of_rSq_le_one d hd hr, one_pow]
  have hderiv_zero : HasFDerivAt (fun w => inner ℝ (eaChart0 d hd w) (eaChart0 d hd w))
      (0 : Ed d →L[ℝ] ℝ) u :=
    (hasFDerivAt_const (1 : ℝ) u).congr_of_eventuallyEq hconst
  have hderiv_inner : HasFDerivAt (fun w => inner ℝ (eaChart0 d hd w) (eaChart0 d hd w))
      (innerSL ℝ (eaChart0 d hd u) ∘L fderiv ℝ (eaChart0 d hd) u +
        (innerSL ℝ (eaChart0 d hd u) ∘L fderiv ℝ (eaChart0 d hd) u)) u := by
    have h := hda.hasFDerivAt.inner ℝ hda.hasFDerivAt
    convert h using 1
    ext w
    simp [real_inner_comm]
  have heq := hderiv_inner.unique hderiv_zero
  have hv := congrArg (fun L : Ed d →L[ℝ] ℝ => L v) heq
  simp only [add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, zero_apply] at hv
  rw [real_inner_comm]
  linarith

private lemma abs_sin_ge_three_fourths_of_abs_le_half {t : ℝ} (ht : |t| ≤ 1 / 2) :
    (3 / 4) * |t| ≤ |Real.sin t| := by
  have haux : ∀ s : ℝ, 0 ≤ s → s ≤ 1 / 2 → (3 / 4) * s ≤ Real.sin s := by
    intro s hs0 hs1
    have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) s,
        HasDerivAt (fun y => Real.sin y - (3 / 4) * y) (Real.cos x - 3 / 4) x := by
      intro x _
      have h1 : HasDerivAt (fun y : ℝ => (3 / 4) * y) ((3 / 4) * 1) x :=
        (hasDerivAt_id x).const_mul (3 / 4)
      have h2 := (Real.hasDerivAt_sin x).fun_sub h1
      simpa using h2
    have hnonneg : ∀ x ∈ Set.Icc (0 : ℝ) s, 0 ≤ Real.cos x - 3 / 4 := by
      intro x hx
      have hcos := Real.one_sub_sq_div_two_le_cos (x := x)
      nlinarith [hx.1, hx.2]
    have hmono : MonotoneOn (fun y => Real.sin y - (3 / 4) * y) (Set.Icc 0 s) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
        (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [(hderiv x (interior_subset hx)).deriv]
          exact hnonneg x (interior_subset hx))
    have hle := hmono (left_mem_Icc.mpr hs0) (right_mem_Icc.mpr hs0) hs0
    simp only [Real.sin_zero, mul_zero, sub_zero] at hle
    linarith
  rcases le_total 0 t with ht0 | ht0
  · rw [abs_of_nonneg ht0] at ht ⊢
    have h := haux t ht0 ht
    rw [abs_of_nonneg (by linarith)]
    exact h
  · have hneg0 : 0 ≤ -t := by linarith
    have hneg1 : -t ≤ 1 / 2 := by rw [abs_of_nonpos ht0] at ht; exact ht
    have h := haux (-t) hneg0 hneg1
    rw [Real.sin_neg] at h
    rw [abs_of_nonpos ht0, abs_of_nonpos (by linarith)]
    exact h

theorem eaChart0_bilipschitz (d : ℕ) (hd : 2 ≤ d) :
    ∀ u ∈ Metric.closedBall 0 (1 / 2), ∀ v ∈ Metric.closedBall 0 (1 / 2),
      (1 / 2) * ‖u - v‖ ≤ ‖eaChart0 d hd u - eaChart0 d hd v‖ ∧
        ‖eaChart0 d hd u - eaChart0 d hd v‖ ≤ 2 * ‖u - v‖ := by
  intro u hu v hv
  rw [Metric.mem_closedBall, dist_zero_right] at hu hv
  set su := Real.sqrt (1 - rSq d hd u)
  set sv := Real.sqrt (1 - rSq d hd v)
  set θu := u.ofLp ⟨d - 1, by omega⟩
  set θv := v.ofLp ⟨d - 1, by omega⟩
  set D' := ∑ i : Fin (d - 1), (u.ofLp ⟨i.1, by omega⟩ - v.ofLp ⟨i.1, by omega⟩) ^ 2
  have hD'_nonneg : 0 ≤ D' := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hru : rSq d hd u ≤ 1 / 4 := by nlinarith [rSq_le_norm_sq d hd u, norm_nonneg u]
  have hrv : rSq d hd v ≤ 1 / 4 := by nlinarith [rSq_le_norm_sq d hd v, norm_nonneg v]
  have hsu_sq : su ^ 2 = 1 - rSq d hd u := Real.sq_sqrt (by linarith)
  have hsv_sq : sv ^ 2 = 1 - rSq d hd v := Real.sq_sqrt (by linarith)
  have hsu_lo : Real.sqrt (3 / 4) ≤ su := Real.sqrt_le_sqrt (by linarith)
  have hsv_lo : Real.sqrt (3 / 4) ≤ sv := Real.sqrt_le_sqrt (by linarith)
  have hsu_hi : su ≤ 1 := by
    calc su ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith [rSq_nonneg d hd u])
      _ = 1 := Real.sqrt_one
  have hsv_hi : sv ≤ 1 := by
    calc sv ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith [rSq_nonneg d hd v])
      _ = 1 := Real.sqrt_one
  have hsu_pos : 0 < su := lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) hsu_lo
  have hsv_pos : 0 < sv := lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) hsv_lo
  have hsusv_lo : 3 / 4 ≤ su * sv := by
    calc (3 : ℝ) / 4 = Real.sqrt (3 / 4) * Real.sqrt (3 / 4) :=
          (Real.mul_self_sqrt (by norm_num)).symm
      _ ≤ su * sv := mul_le_mul hsu_lo hsv_lo (Real.sqrt_nonneg _) hsu_pos.le
  have hsusv_hi : su * sv ≤ 1 := by
    calc su * sv ≤ 1 * 1 := mul_le_mul hsu_hi hsv_hi hsv_pos.le zero_le_one
      _ = 1 := mul_one 1
  have huv_sq : ‖u - v‖ ^ 2 = D' + (θu - θv) ^ 2 := by
    have h := norm_sq_ed_eq_rSq_add_sq d hd (u - v)
    simpa only [PiLp.sub_apply, rSq, D', θu, θv] using h
  have hchart_sq : ‖eaChart0 d hd u - eaChart0 d hd v‖ ^ 2 =
      D' + (su - sv) ^ 2 + 4 * (su * sv) * Real.sin ((θu - θv) / 2) ^ 2 := by
    have h := norm_sq_amb_eq d hd (eaChart0 d hd u - eaChart0 d hd v)
    have hmid : (∑ i : Fin (d - 1),
        ((eaChart0 d hd u - eaChart0 d hd v).ofLp ⟨i.1 + 1, by omega⟩) ^ 2) = D' := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [eaChart0_coord_mid]
    rw [h, hmid]
    simp only [PiLp.sub_apply, eaChart0_coord_zero, eaChart0_coord_last]
    have hcos_sub : Real.cos θu * Real.cos θv + Real.sin θu * Real.sin θv =
        1 - 2 * Real.sin ((θu - θv) / 2) ^ 2 := by
      rw [← Real.cos_sub]
      have h2 := Real.cos_two_mul' ((θu - θv) / 2)
      have hhalf : 2 * ((θu - θv) / 2) = θu - θv := by ring
      rw [hhalf] at h2
      have hcs := Real.cos_sq_add_sin_sq ((θu - θv) / 2)
      linarith
    have hcs_u := Real.cos_sq_add_sin_sq θu
    have hcs_v := Real.cos_sq_add_sin_sq θv
    calc
      (su * Real.cos θu - sv * Real.cos θv) ^ 2 + D' + (su * Real.sin θu - sv * Real.sin θv) ^ 2
        = D' + su ^ 2 * (Real.cos θu ^ 2 + Real.sin θu ^ 2) +
            sv ^ 2 * (Real.cos θv ^ 2 + Real.sin θv ^ 2) -
            2 * su * sv * (Real.cos θu * Real.cos θv + Real.sin θu * Real.sin θv) := by ring
      _ = D' + su ^ 2 * 1 + sv ^ 2 * 1 -
            2 * su * sv * (1 - 2 * Real.sin ((θu - θv) / 2) ^ 2) := by
          rw [hcs_u, hcs_v, hcos_sub]
      _ = D' + (su - sv) ^ 2 + 4 * (su * sv) * Real.sin ((θu - θv) / 2) ^ 2 := by ring
  constructor
  · have hθ_half : |(θu - θv) / 2| ≤ 1 / 2 := by
      have hθu : |θu| ≤ 1 / 2 := (abs_last_le_norm d hd u).trans hu
      have hθv : |θv| ≤ 1 / 2 := (abs_last_le_norm d hd v).trans hv
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have htri := abs_sub θu θv
      linarith
    have hsin_lo : (3 / 4) * |(θu - θv) / 2| ≤ |Real.sin ((θu - θv) / 2)| :=
      abs_sin_ge_three_fourths_of_abs_le_half hθ_half
    have hsin_sq : (9 / 64) * (θu - θv) ^ 2 ≤ Real.sin ((θu - θv) / 2) ^ 2 := by
      have h1 : ((3 / 4) * |(θu - θv) / 2|) ^ 2 ≤ |Real.sin ((θu - θv) / 2)| ^ 2 :=
        pow_le_pow_left₀ (by positivity) hsin_lo 2
      rw [sq_abs, mul_pow, sq_abs] at h1
      linarith
    have hterm : (1 / 4) * (θu - θv) ^ 2 ≤ 4 * (su * sv) * Real.sin ((θu - θv) / 2) ^ 2 := by
      calc (1 / 4) * (θu - θv) ^ 2
          ≤ 4 * (3 / 4) * ((9 / 64) * (θu - θv) ^ 2) := by nlinarith [sq_nonneg (θu - θv)]
        _ ≤ 4 * (su * sv) * Real.sin ((θu - θv) / 2) ^ 2 := by
            exact mul_le_mul (by linarith) hsin_sq (by positivity) (by positivity)
    have hsq_le : ((1 / 2) * ‖u - v‖) ^ 2 ≤ ‖eaChart0 d hd u - eaChart0 d hd v‖ ^ 2 := by
      rw [mul_pow, huv_sq, hchart_sq]
      linarith [sq_nonneg (su - sv)]
    exact le_of_sq_le_sq (by simpa [abs_of_nonneg (norm_nonneg _)] using hsq_le) (norm_nonneg _)
  · have hsin_hi : Real.sin ((θu - θv) / 2) ^ 2 ≤ ((θu - θv) / 2) ^ 2 := by
      have h1 := Real.abs_sin_le_abs (x := (θu - θv) / 2)
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rwa [sq_abs, sq_abs] at h2
    have hterm_hi : 4 * (su * sv) * Real.sin ((θu - θv) / 2) ^ 2 ≤ (θu - θv) ^ 2 := by
      calc 4 * (su * sv) * Real.sin ((θu - θv) / 2) ^ 2
          ≤ 4 * 1 * ((θu - θv) / 2) ^ 2 :=
            mul_le_mul (by linarith) hsin_hi (sq_nonneg _) (by norm_num)
        _ = (θu - θv) ^ 2 := by ring
    have hsu_diff : (su - sv) ^ 2 ≤ D' := by
      have hsum_ge : 1 ≤ su + sv := by
        have h34 : (1 : ℝ) / 2 ≤ Real.sqrt (3 / 4) := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          exact Real.sqrt_le_sqrt (by norm_num)
        linarith
      have hdiff_id : (su - sv) * (su + sv) = rSq d hd v - rSq d hd u := by
        linarith [hsu_sq, hsv_sq]
      have hcs : (rSq d hd v - rSq d hd u) ^ 2 ≤ D' := by
        have hrew : rSq d hd v - rSq d hd u =
            ∑ i : Fin (d - 1),
              (v.ofLp ⟨i.1, by omega⟩ - u.ofLp ⟨i.1, by omega⟩) *
                (v.ofLp ⟨i.1, by omega⟩ + u.ofLp ⟨i.1, by omega⟩) := by
          unfold rSq
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hrew]
        have hcs1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (d - 1)))
          (fun i => v.ofLp ⟨i.1, by omega⟩ - u.ofLp ⟨i.1, by omega⟩)
          (fun i => v.ofLp ⟨i.1, by omega⟩ + u.ofLp ⟨i.1, by omega⟩)
        have hleft : (∑ i : Fin (d - 1), (v.ofLp ⟨i.1, by omega⟩ - u.ofLp ⟨i.1, by omega⟩) ^ 2) = D' := by
          refine Finset.sum_congr rfl fun i _ => by ring
        have hright : (∑ i : Fin (d - 1), (v.ofLp ⟨i.1, by omega⟩ + u.ofLp ⟨i.1, by omega⟩) ^ 2) ≤ 1 := by
          have hpt : ∀ i : Fin (d - 1),
              (v.ofLp ⟨i.1, by omega⟩ + u.ofLp ⟨i.1, by omega⟩) ^ 2 ≤
                2 * (v.ofLp ⟨i.1, by omega⟩) ^ 2 + 2 * (u.ofLp ⟨i.1, by omega⟩) ^ 2 := by
            intro i
            have : 0 ≤ (v.ofLp ⟨i.1, by omega⟩ - u.ofLp ⟨i.1, by omega⟩) ^ 2 := sq_nonneg _
            linarith
          calc
            _ ≤ ∑ i : Fin (d - 1),
                (2 * (v.ofLp ⟨i.1, by omega⟩) ^ 2 + 2 * (u.ofLp ⟨i.1, by omega⟩) ^ 2) :=
              Finset.sum_le_sum fun i _ => hpt i
            _ = 2 * rSq d hd v + 2 * rSq d hd u := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
              rfl
            _ ≤ 1 := by linarith
        rw [hleft] at hcs1
        calc _ ≤ D' * (∑ i : Fin (d - 1), (v.ofLp ⟨i.1, by omega⟩ + u.ofLp ⟨i.1, by omega⟩) ^ 2) := hcs1
          _ ≤ D' * 1 := mul_le_mul_of_nonneg_left hright hD'_nonneg
          _ = D' := mul_one D'
      have hsq_ge : (su - sv) ^ 2 ≤ ((su - sv) * (su + sv)) ^ 2 := by
        rw [mul_pow]
        have h1 : 1 ≤ (su + sv) ^ 2 := one_le_pow₀ hsum_ge
        calc (su - sv) ^ 2 = (su - sv) ^ 2 * 1 := (mul_one _).symm
          _ ≤ (su - sv) ^ 2 * (su + sv) ^ 2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      rw [hdiff_id] at hsq_ge
      exact hsq_ge.trans hcs
    have hsq_le : ‖eaChart0 d hd u - eaChart0 d hd v‖ ^ 2 ≤ (2 * ‖u - v‖) ^ 2 := by
      rw [mul_pow, huv_sq, hchart_sq]
      linarith [sq_nonneg (θu - θv)]
    exact le_of_sq_le_sq hsq_le (by positivity)

/-! ### Exact Area Preservation of `eaChart0` -/

lemma eaChart0_continuous (d : ℕ) (hd : 2 ≤ d) : Continuous (eaChart0 d hd) := by
  have heq : eaChart0 d hd = (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm ∘
      (fun u j => (eaChart0 d hd u).ofLp j) := by ext u j; rfl
  rw [heq]
  refine (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm.continuous.comp (continuous_pi fun j => ?_)
  have hsqrt : Continuous (fun u : Ed d => Real.sqrt (1 - rSq d hd u)) :=
    Real.continuous_sqrt.comp (continuous_const.sub (contDiff_rSq d hd).continuous)
  have hθ : Continuous (fun u : Ed d => u.ofLp ⟨d - 1, by omega⟩) :=
    (edProj d ⟨d - 1, by omega⟩).continuous
  by_cases h0 : j.1 = 0
  · have hj0 : j = 0 := Fin.ext h0
    rw [hj0]
    exact (hsqrt.mul (Real.continuous_cos.comp hθ)).congr fun u => (eaChart0_coord_zero d hd u).symm
  · by_cases hd' : j.1 = d
    · rw [show j = ⟨d, by omega⟩ from Fin.ext hd']
      exact (hsqrt.mul (Real.continuous_sin.comp hθ)).congr fun u => (eaChart0_coord_last d hd u).symm
    · let i : Fin (d - 1) := ⟨j.1 - 1, by omega⟩
      rw [show j = ⟨i.1 + 1, by omega⟩ by ext; simp only [i]; omega]
      exact (edProj d ⟨i.1, by omega⟩).continuous.congr fun u => (eaChart0_coord_mid d hd u i).symm

lemma eaChart0Inv_measurable (d : ℕ) (hd : 2 ≤ d) : Measurable (eaChart0Inv d hd) := by
  have heq : eaChart0Inv d hd = (EuclideanSpace.equiv (Fin d) ℝ).symm ∘
      (fun x i => (eaChart0Inv d hd x).ofLp i) := by ext x i; rfl
  rw [heq]
  refine (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable.comp
    (measurable_pi_iff.mpr fun i => ?_)
  by_cases hi : i.1 < d - 1
  · let i' : Fin (d - 1) := ⟨i.1, hi⟩
    rw [show i = ⟨i'.1, by omega⟩ from Fin.ext rfl]
    have hfun : (fun x : Amb d => (eaChart0Inv d hd x).ofLp ⟨i'.1, by omega⟩) =
        ambProj d ⟨i'.1 + 1, by omega⟩ := funext fun x => eaChart0Inv_coord_mid d hd x i'
    rw [hfun]
    exact (ambProj d ⟨i'.1 + 1, by omega⟩).continuous.measurable
  · rw [show i = ⟨d - 1, by omega⟩ by ext; dsimp; omega]
    have hfun : (fun x : Amb d => (eaChart0Inv d hd x).ofLp ⟨d - 1, by omega⟩) =
        fun x => Real.arctan (ambProj d ⟨d, by omega⟩ x / ambProj d 0 x) :=
      funext fun x => eaChart0Inv_coord_last d hd x
    rw [hfun]
    exact Real.continuous_arctan.measurable.comp
      (((ambProj d ⟨d, by omega⟩).continuous.measurable).div (ambProj d 0).continuous.measurable)

lemma eaChart0_image_eq (d : ℕ) (hd : 2 ≤ d) {S : Set (Ed d)}
    (hS : S ⊆ Metric.ball 0 (1 / 2)) :
    eaChart0 d hd '' S = {x : Amb d | ‖x‖ = 1 ∧ 0 < x.ofLp 0} ∩ eaChart0Inv d hd ⁻¹' S := by
  ext x; constructor
  · rintro ⟨u, huS, rfl⟩
    have hu : ‖u‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hS huS
    have hsqrt_pos : 0 < Real.sqrt (1 - rSq d hd u) :=
      Real.sqrt_pos.mpr (by nlinarith [rSq_le_norm_sq d hd u, norm_nonneg u])
    have hθ : |u.ofLp ⟨d - 1, by omega⟩| < 1 / 2 := lt_of_le_of_lt (abs_last_le_norm d hd u) hu
    have hpi : (1 : ℝ) / 2 < Real.pi / 2 := by linarith [Real.pi_gt_three]
    rw [abs_lt] at hθ
    have hx0 : 0 < (eaChart0 d hd u).ofLp 0 := by
      rw [eaChart0_coord_zero]
      exact mul_pos hsqrt_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
    exact ⟨⟨eaChart0_norm d hd hu.le, hx0⟩, by simpa [eaChart0Inv_eaChart0 d hd hu.le] using huS⟩
  · rintro ⟨⟨hx1, hx0⟩, hxS⟩
    exact ⟨eaChart0Inv d hd x, hxS, eaChart0_eaChart0Inv_of_pos d hd hx1 hx0⟩

theorem eaChart0_image_measurableSet (d : ℕ) (hd : 2 ≤ d) {S : Set (Ed d)}
    (hSm : MeasurableSet S) (hS : S ⊆ Metric.ball 0 (1 / 2)) :
    MeasurableSet (eaChart0 d hd '' S) := by
  rw [eaChart0_image_eq d hd hS]
  have h1 : MeasurableSet {x : Amb d | ‖x‖ = 1} :=
    (isClosed_eq continuous_norm continuous_const).measurableSet
  have h2 : MeasurableSet {x : Amb d | 0 < x.ofLp 0} :=
    (isOpen_lt continuous_const (ambProj d 0).continuous).measurableSet
  exact (h1.inter h2).inter (hSm.preimage (eaChart0Inv_measurable d hd))

theorem eaChart0_sphere_preimage_measurableSet (d : ℕ) (hd : 2 ≤ d) {S : Set (Ed d)}
    (hSm : MeasurableSet S) (hS : S ⊆ Metric.ball 0 (1 / 2)) :
    MeasurableSet ((Subtype.val : Metric.sphere (0 : Amb d) 1 → Amb d) ⁻¹' (eaChart0 d hd '' S)) :=
  (eaChart0_image_measurableSet d hd hSm hS).preimage measurable_subtype_coe

private def joinEd (d : ℕ) (_hd : 2 ≤ d) (p : Ed (d - 1) × ℝ) : Ed d :=
  WithLp.toLp 2 fun i : Fin d => if hi : i.1 < d - 1 then p.1.ofLp ⟨i.1, hi⟩ else p.2

private def splitEd (d : ℕ) (_hd : 2 ≤ d) (u : Ed d) : Ed (d - 1) × ℝ :=
  (WithLp.toLp 2 fun i : Fin (d - 1) => u.ofLp ⟨i.1, by omega⟩, u.ofLp ⟨d - 1, by omega⟩)

private def joinAmb (d : ℕ) (_hd : 2 ≤ d) (p : Ed (d - 1) × (ℝ × ℝ)) : Amb d :=
  WithLp.toLp 2 fun j : Fin (d + 1) =>
    if h0 : j.1 = 0 then p.2.1 else if hd' : j.1 = d then p.2.2 else p.1.ofLp ⟨j.1 - 1, by omega⟩

private def splitAmb (d : ℕ) (_hd : 2 ≤ d) (x : Amb d) : Ed (d - 1) × (ℝ × ℝ) :=
  (WithLp.toLp 2 fun i : Fin (d - 1) => x.ofLp ⟨i.1 + 1, by omega⟩,
    (x.ofLp 0, x.ofLp ⟨d, by omega⟩))

private lemma joinEd_splitEd (d : ℕ) (hd : 2 ≤ d) (u : Ed d) : joinEd d hd (splitEd d hd u) = u := by
  ext i
  by_cases hi : i.1 < d - 1
  · simp [joinEd, splitEd, hi]
  · have hi_eq : i = ⟨d - 1, by omega⟩ := by ext; dsimp; omega
    simp [joinEd, splitEd, hi_eq]

private lemma splitEd_joinEd (d : ℕ) (hd : 2 ≤ d) (p : Ed (d - 1) × ℝ) :
    splitEd d hd (joinEd d hd p) = p := by
  rcases p with ⟨u', θ⟩
  ext i
  · simp [splitEd, joinEd]
  · simp [splitEd, joinEd]

private lemma joinAmb_splitAmb (d : ℕ) (hd : 2 ≤ d) (x : Amb d) :
    joinAmb d hd (splitAmb d hd x) = x := by
  have hd0 : d ≠ 0 := by omega
  ext j
  by_cases h0 : j.1 = 0
  · have hj0 : j = 0 := Fin.ext h0
    simp [joinAmb, splitAmb, hj0]
  · have hj0 : j ≠ 0 := fun h => h0 (congrArg Fin.val h)
    by_cases hd' : j.1 = d
    · have hjd : j = ⟨d, by omega⟩ := Fin.ext hd'
      simp [joinAmb, splitAmb, hd0, hjd]
    · have hsub : j.1 - 1 < d - 1 := by omega
      have hback : (⟨(⟨j.1 - 1, hsub⟩ : Fin (d - 1)).1 + 1, by omega⟩ : Fin (d + 1)) = j := by
        ext; dsimp; omega
      simp [joinAmb, splitAmb, hj0, hd', hback]

private lemma splitAmb_joinAmb (d : ℕ) (hd : 2 ≤ d) (p : Ed (d - 1) × (ℝ × ℝ)) :
    splitAmb d hd (joinAmb d hd p) = p := by
  rcases p with ⟨x', x0, xd⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext i
    have h2 : i.1 + 1 ≠ d := by omega
    simp [splitAmb, joinAmb, h2]
  · simp [splitAmb, joinAmb]
  · have hd0 : d ≠ 0 := by omega
    simp [splitAmb, joinAmb, hd0]

private lemma rSq_joinEd (d : ℕ) (hd : 2 ≤ d) (u' : Ed (d - 1)) (θ : ℝ) :
    rSq d hd (joinEd d hd (u', θ)) = ‖u'‖ ^ 2 := by
  rw [rSq, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ => by simp [joinEd, i.2, Real.norm_eq_abs, sq_abs]

private lemma norm_sq_joinAmb (d : ℕ) (hd : 2 ≤ d) (x' : Ed (d - 1)) (x0 xd : ℝ) :
    ‖joinAmb d hd (x', (x0, xd))‖ ^ 2 = ‖x'‖ ^ 2 + x0 ^ 2 + xd ^ 2 := by
  have hd0 : d ≠ 0 := by omega
  rw [norm_sq_amb_eq d hd]
  have h0 : (joinAmb d hd (x', (x0, xd))).ofLp 0 = x0 := by simp [joinAmb]
  have hlast : (joinAmb d hd (x', (x0, xd))).ofLp ⟨d, by omega⟩ = xd := by simp [joinAmb, hd0]
  have hmid : (∑ i : Fin (d - 1), ((joinAmb d hd (x', (x0, xd))).ofLp ⟨i.1 + 1, by omega⟩) ^ 2) =
      ‖x'‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => by
      have h2 : i.1 + 1 ≠ d := by omega
      simp [joinAmb, h2, Real.norm_eq_abs, sq_abs]
  rw [h0, hlast, hmid]; ring

private lemma volume_preserving_splitEd (d : ℕ) (hd : 2 ≤ d) :
    MeasurePreserving (splitEd d hd) volume volume := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have hcomp := (((PiLp.volume_preserving_toLp (Fin m)).prod
    (MeasurePreserving.id (volume : Measure ℝ))).comp
    (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
      (ν := (volume : Measure (Fin m → ℝ))))).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (Fin.last m)).comp
      (PiLp.volume_preserving_ofLp (Fin (m + 1))))
  have heq : (Prod.map (WithLp.toLp 2 : (Fin m → ℝ) → Ed m) (id : ℝ → ℝ) ∘ Prod.swap ∘
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (Fin.last m)) ∘
      (@WithLp.ofLp 2 (Fin (m + 1) → ℝ))) = splitEd (m + 1) hd := by
    funext u
    refine Prod.ext ?_ ?_
    · ext i
      simp [splitEd, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv]
      rfl
    · simp [splitEd, MeasurableEquiv.piFinSuccAbove_apply, Fin.last]
  rw [← Measure.volume_eq_prod] at hcomp
  simpa only [Function.comp_assoc, heq] using hcomp

private lemma measurable_joinEd (d : ℕ) (hd : 2 ≤ d) : Measurable (joinEd d hd) := by
  have heq : joinEd d hd = (EuclideanSpace.equiv (Fin d) ℝ).symm ∘
      (fun p i => (joinEd d hd p).ofLp i) := by ext p i; rfl
  rw [heq]
  refine (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable.comp
    (measurable_pi_iff.mpr fun i => ?_)
  by_cases hi : i.1 < d - 1
  · have hfun : (fun p : Ed (d - 1) × ℝ => (joinEd d hd p).ofLp i) =
        fun p => edProj (d - 1) ⟨i.1, hi⟩ p.1 := funext fun p => by simp [joinEd, hi, edProj_apply]
    rw [hfun]
    exact (edProj (d - 1) ⟨i.1, hi⟩).continuous.measurable.comp measurable_fst
  · have hfun : (fun p : Ed (d - 1) × ℝ => (joinEd d hd p).ofLp i) = Prod.snd :=
      funext fun p => by simp [joinEd, hi]
    rw [hfun]
    exact measurable_snd

private lemma volume_preserving_joinEd (d : ℕ) (hd : 2 ≤ d) :
    MeasurePreserving (joinEd d hd) volume volume :=
  (volume_preserving_splitEd d hd).symm
    { toFun := splitEd d hd
      invFun := joinEd d hd
      left_inv := joinEd_splitEd d hd
      right_inv := splitEd_joinEd d hd
      measurable_toFun := (volume_preserving_splitEd d hd).measurable
      measurable_invFun := measurable_joinEd d hd }

private lemma volume_preserving_splitAmb (d : ℕ) (hd : 2 ≤ d) :
    MeasurePreserving (splitAmb d hd) volume volume := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have hmp1 := PiLp.volume_preserving_ofLp (Fin (m + 2))
  have hmp2 := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) 0
  have hmp3 := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (Fin.last m))
  have hmp4 := (volume_preserving_prodAssoc (α₁ := ℝ) (β₁ := ℝ) (γ₁ := Fin m → ℝ)).symm
    MeasurableEquiv.prodAssoc
  have hmp5 := Measure.measurePreserving_swap (μ := (volume : Measure (ℝ × ℝ)))
    (ν := (volume : Measure (Fin m → ℝ)))
  have hmp6 := (PiLp.volume_preserving_toLp (Fin m)).prod
    (MeasurePreserving.id (volume : Measure (ℝ × ℝ)))
  simp only [← Measure.volume_eq_prod] at hmp3 hmp6
  have hmp5' : MeasurePreserving (Prod.swap : (ℝ × ℝ) × (Fin m → ℝ) → (Fin m → ℝ) × (ℝ × ℝ))
      volume volume := by simpa [Measure.volume_eq_prod] using hmp5
  have hcomp := ((((hmp6.comp hmp5').comp hmp4).comp hmp3).comp hmp2).comp hmp1
  have heq : (Prod.map (WithLp.toLp 2 : (Fin m → ℝ) → Ed m) (id : ℝ × ℝ → ℝ × ℝ) ∘
      Prod.swap ∘ (MeasurableEquiv.prodAssoc.symm) ∘
      Prod.map (id : ℝ → ℝ) (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (Fin.last m)) ∘
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) 0) ∘
      (@WithLp.ofLp 2 (Fin (m + 2) → ℝ))) = splitAmb (m + 1) hd := by
    funext x
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext i
      simp [splitAmb, MeasurableEquiv.piFinSuccAbove_apply, MeasurableEquiv.prodAssoc,
        Equiv.prodAssoc, Fin.insertNthEquiv]
      rfl
    · simp [splitAmb, MeasurableEquiv.piFinSuccAbove_apply, MeasurableEquiv.prodAssoc,
        Equiv.prodAssoc]
    · simp [splitAmb, MeasurableEquiv.piFinSuccAbove_apply, MeasurableEquiv.prodAssoc,
        Equiv.prodAssoc, Fin.insertNthEquiv, Fin.last]
      rfl
  simpa only [Function.comp_assoc, heq] using hcomp

private lemma measurable_joinAmb (d : ℕ) (hd : 2 ≤ d) : Measurable (joinAmb d hd) := by
  have heq : joinAmb d hd = (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm ∘
      (fun p j => (joinAmb d hd p).ofLp j) := by ext p j; rfl
  rw [heq]
  refine (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm.continuous.measurable.comp
    (measurable_pi_iff.mpr fun j => ?_)
  by_cases h0 : j.1 = 0
  · have hj0 : j = 0 := Fin.ext h0
    have hfun : (fun p : Ed (d - 1) × (ℝ × ℝ) => (joinAmb d hd p).ofLp j) =
        fun p => p.2.1 := funext fun p => by simp [joinAmb, hj0]
    rw [hfun]
    exact measurable_fst.comp measurable_snd
  · have hj0 : j ≠ 0 := fun h => h0 (congrArg Fin.val h)
    by_cases hd' : j.1 = d
    · have hfun : (fun p : Ed (d - 1) × (ℝ × ℝ) => (joinAmb d hd p).ofLp j) =
          fun p => p.2.2 := funext fun p => by simp [joinAmb, hj0, hd']
      rw [hfun]
      exact measurable_snd.comp measurable_snd
    · have hfun : (fun p : Ed (d - 1) × (ℝ × ℝ) => (joinAmb d hd p).ofLp j) =
          fun p => edProj (d - 1) ⟨j.1 - 1, by omega⟩ p.1 :=
        funext fun p => by simp [joinAmb, hj0, hd', edProj_apply]
      rw [hfun]
      exact (edProj (d - 1) ⟨j.1 - 1, by omega⟩).continuous.measurable.comp measurable_fst

private lemma volume_preserving_joinAmb (d : ℕ) (hd : 2 ≤ d) :
    MeasurePreserving (joinAmb d hd) volume volume :=
  (volume_preserving_splitAmb d hd).symm
    { toFun := splitAmb d hd
      invFun := joinAmb d hd
      left_inv := joinAmb_splitAmb d hd
      right_inv := splitAmb_joinAmb d hd
      measurable_toFun := (volume_preserving_splitAmb d hd).measurable
      measurable_invFun := measurable_joinAmb d hd }

private lemma lintegral_comp_smul_ed {m : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (F : Ed m → ℝ≥0∞) (hFm : Measurable F) :
    ∫⁻ x : Ed m, F x ∂volume = ENNReal.ofReal (ρ ^ m) * ∫⁻ u : Ed m, F (ρ • u) ∂volume := by
  have hmap : Measure.map (ρ • ·) (volume : Measure (Ed m)) =
      ENNReal.ofReal (|(ρ ^ m)⁻¹|) • (volume : Measure (Ed m)) := by
    simpa [finrank_euclideanSpace_fin] using
      Measure.map_addHaar_smul (volume : Measure (Ed m)) hρ.ne'
  have hlint : ∫⁻ u : Ed m, F (ρ • u) ∂volume =
      ENNReal.ofReal ((ρ ^ m)⁻¹) * ∫⁻ x : Ed m, F x ∂volume := by
    rw [← lintegral_map hFm (measurable_const_smul ρ), hmap, lintegral_smul_measure, smul_eq_mul,
      abs_of_pos (inv_pos.mpr (pow_pos hρ m))]
  rw [hlint, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hρ.le m),
    mul_inv_cancel₀ (pow_pos hρ m).ne', ENNReal.ofReal_one, one_mul]

private lemma mem_Ioo_neg_pi_div_two_of_cos_pos {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) (hcos : 0 < Real.cos θ) :
    -(Real.pi / 2) < θ ∧ θ < Real.pi / 2 := by
  constructor
  · by_contra hle
    push Not at hle
    have h := Real.cos_nonpos_of_pi_div_two_le_of_le (x := -θ) (by linarith) (by linarith [hθ.1])
    rw [Real.cos_neg] at h; linarith
  · by_contra hle
    push Not at hle
    have h := Real.cos_nonpos_of_pi_div_two_le_of_le hle (by linarith [hθ.2])
    linarith

private lemma lintegral_cone_eq_toSphere (d : ℕ) (hd : 2 ≤ d)
    {S : Set (Ed d)} (hSm : MeasurableSet S) (hS : S ⊆ Metric.ball 0 (1 / 2))
    {f : Amb d → ℝ≥0∞} (hf : Measurable f) :
    let S_img := eaChart0 d hd '' S
    let C_cone := ({x : Amb d | 0 < ‖x‖} ∩ {x : Amb d | ‖x‖ < 1}) ∩
      (fun x : Amb d => ‖x‖⁻¹ • x) ⁻¹' S_img
    ∫⁻ x : Amb d, C_cone.indicator (fun x => f (‖x‖⁻¹ • x)) x ∂volume =
      (∫⁻ y in ((Subtype.val : Metric.sphere (0 : Amb d) 1 → Amb d) ⁻¹' S_img),
        f y.1 ∂((volume : Measure (Amb d)).toSphere)) * ENNReal.ofReal (1 / ((d : ℝ) + 1)) := by
  intro S_img C_cone
  let S_sph : Set (Metric.sphere (0 : Amb d) 1) := Subtype.val ⁻¹' S_img
  have hS_img_m : MeasurableSet S_img := eaChart0_image_measurableSet d hd hSm hS
  have hS_sph_m : MeasurableSet S_sph := eaChart0_sphere_preimage_measurableSet d hd hSm hS
  have hC_cone_m : MeasurableSet C_cone :=
    ((isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet).inter
      (hS_img_m.preimage ((continuous_norm.measurable.inv).smul measurable_id))
  let g : Amb d → ℝ≥0∞ := C_cone.indicator (fun x => f (‖x‖⁻¹ • x))
  have hg_m : Measurable g :=
    (hf.comp ((continuous_norm.measurable.inv).smul measurable_id)).indicator hC_cone_m
  have hcompl : ∫⁻ x : Amb d, g x ∂volume =
      ∫⁻ x : ({(0 : Amb d)}ᶜ : Set (Amb d)), g x.1 ∂((volume : Measure (Amb d)).comap Subtype.val) := by
    have h0 : (volume : Measure (Amb d)) {0} = 0 := measure_singleton 0
    have hae : ({(0 : Amb d)}ᶜ : Set (Amb d)) =ᵐ[volume] univ :=
      ae_eq_univ.mpr (by simp [compl_compl, h0])
    rw [← setLIntegral_univ, ← setLIntegral_congr hae,
      lintegral_subtype_comap (measurableSet_singleton 0).compl]
  rw [hcompl]
  have hmp := (volume : Measure (Amb d)).measurePreserving_homeomorphUnitSphereProd
  have hfin : Module.finrank ℝ (Amb d) - 1 = d := by simp
  have hmp_symm := hmp.symm (homeomorphUnitSphereProd (Amb d)).toMeasurableEquiv
  have hprod_eq : ∫⁻ x : ({(0 : Amb d)}ᶜ : Set (Amb d)), g x.1
      ∂((volume : Measure (Amb d)).comap Subtype.val) =
      ∫⁻ p : Metric.sphere (0 : Amb d) 1 × Set.Ioi (0 : ℝ), g (p.2.1 • p.1.1)
        ∂(((volume : Measure (Amb d)).toSphere).prod (Measure.volumeIoiPow (Module.finrank ℝ (Amb d) - 1))) := by
    have hcomp := hmp_symm.lintegral_comp (f := fun x : ({(0 : Amb d)}ᶜ : Set (Amb d)) => g x.1)
      (hg_m.comp measurable_subtype_coe)
    simpa [homeomorphUnitSphereProd_symm_apply_coe] using hcomp.symm
  rw [hprod_eq, hfin]
  have hfactor : ∀ p : Metric.sphere (0 : Amb d) 1 × Set.Ioi (0 : ℝ),
      g (p.2.1 • p.1.1) =
        S_sph.indicator (f ∘ Subtype.val) p.1 *
          (Set.Iio (⟨1, Set.mem_Ioi.mpr one_pos⟩ : Set.Ioi (0 : ℝ))).indicator (fun _ => (1 : ℝ≥0∞)) p.2 := by
    rintro ⟨y, r⟩
    have hy1 : ‖y.1‖ = 1 := by simp
    have hr0 : 0 < r.1 := r.2
    have hnorm : ‖r.1 • y.1‖ = r.1 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0, hy1, mul_one]
    have hunit : ‖r.1 • y.1‖⁻¹ • (r.1 • y.1) = y.1 := by
      rw [hnorm, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]
    by_cases hyS : y ∈ S_sph
    · by_cases hr1 : r.1 < 1
      · have hmem : r.1 • y.1 ∈ C_cone :=
          ⟨⟨by change 0 < ‖r.1 • y.1‖; rw [hnorm]; exact hr0,
            by change ‖r.1 • y.1‖ < 1; rw [hnorm]; exact hr1⟩,
           by change ‖r.1 • y.1‖⁻¹ • (r.1 • y.1) ∈ S_img; rw [hunit]; exact hyS⟩
        have hrm : r ∈ Set.Iio (⟨1, Set.mem_Ioi.mpr one_pos⟩ : Set.Ioi (0 : ℝ)) := hr1
        simp [g, hmem, hunit, hyS, hrm]
      · have hmem : r.1 • y.1 ∉ C_cone := fun h => hr1 (by simpa [hnorm] using h.1.2)
        have hrm : r ∉ Set.Iio (⟨1, Set.mem_Ioi.mpr one_pos⟩ : Set.Ioi (0 : ℝ)) := hr1
        simp [g, hmem, hrm]
    · have hmem : r.1 • y.1 ∉ C_cone := fun h => hyS (by
        have h2 : ‖r.1 • y.1‖⁻¹ • (r.1 • y.1) ∈ S_img := h.2
        rwa [hunit] at h2)
      simp [g, hmem, hyS]
  simp_rw [hfactor]
  rw [lintegral_prod_mul
    ((hf.comp measurable_subtype_coe).indicator hS_sph_m).aemeasurable
    (measurable_const.indicator measurableSet_Iio).aemeasurable,
    lintegral_indicator hS_sph_m, lintegral_indicator measurableSet_Iio,
    setLIntegral_one, Measure.volumeIoiPow_apply_Iio]
  simp [one_pow, S_sph]

private lemma lintegral_radial_subst (d : ℕ) (hd : 2 ≤ d)
    {C_cone : Set (Amb d)} (hC_sub : ∀ x ∈ C_cone, ‖x‖ < 1)
    (g : Amb d → ℝ≥0∞) (hg_out : ∀ x, x ∉ C_cone → g x = 0)
    (x' : Ed (d - 1)) (θ : ℝ) :
    ∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal r * g (joinAmb d hd (x', (r * Real.cos θ, r * Real.sin θ))) ∂volume =
      ∫⁻ ρ in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal ρ *
          (Metric.ball (0 : Ed (d - 1)) ρ).indicator
            (fun y' => g (joinAmb d hd (y',
              (Real.sqrt (ρ ^ 2 - ‖y'‖ ^ 2) * Real.cos θ,
               Real.sqrt (ρ ^ 2 - ‖y'‖ ^ 2) * Real.sin θ)))) x' ∂volume := by
  let φ : ℝ → ℝ := fun r => Real.sqrt (r ^ 2 + ‖x'‖ ^ 2)
  have hφ_img : φ '' Set.Ioi (0 : ℝ) = Set.Ioi ‖x'‖ := by
    ext ρ; constructor
    · rintro ⟨r, hr, rfl⟩
      rw [Set.mem_Ioi] at hr ⊢
      calc ‖x'‖ = Real.sqrt (‖x'‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x')).symm
        _ < Real.sqrt (r ^ 2 + ‖x'‖ ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
    · intro hρ; rw [Set.mem_Ioi] at hρ
      have hpos : 0 < ρ ^ 2 - ‖x'‖ ^ 2 := by nlinarith [norm_nonneg x']
      refine ⟨Real.sqrt (ρ ^ 2 - ‖x'‖ ^ 2), Real.sqrt_pos.mpr hpos, ?_⟩
      simp only [φ, Real.sq_sqrt hpos.le, sub_add_cancel,
        Real.sqrt_sq (le_trans (norm_nonneg x') hρ.le)]
  have hφ_inj : Set.InjOn φ (Set.Ioi (0 : ℝ)) := by
    intro r₁ hr₁ r₂ hr₂ heq
    rw [Set.mem_Ioi] at hr₁ hr₂
    have hsq := congrArg (fun t => t ^ 2) heq
    simp only [φ, Real.sq_sqrt (by positivity : 0 ≤ r₁ ^ 2 + ‖x'‖ ^ 2),
      Real.sq_sqrt (by positivity : 0 ≤ r₂ ^ 2 + ‖x'‖ ^ 2)] at hsq
    nlinarith
  have hφ_deriv : ∀ r ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt φ (r / Real.sqrt (r ^ 2 + ‖x'‖ ^ 2)) (Set.Ioi 0) r := by
    intro r hr; rw [Set.mem_Ioi] at hr
    have hpos : r ^ 2 + ‖x'‖ ^ 2 ≠ 0 := by positivity
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + ‖x'‖ ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).add_const (‖x'‖ ^ 2)
    have h2 : HasDerivAt φ (1 / (2 * Real.sqrt (r ^ 2 + ‖x'‖ ^ 2)) * (2 * r)) r :=
      (Real.hasDerivAt_sqrt hpos).comp r h1
    have hdiv : 1 / (2 * Real.sqrt (r ^ 2 + ‖x'‖ ^ 2)) * (2 * r) =
        r / Real.sqrt (r ^ 2 + ‖x'‖ ^ 2) := by field_simp
    rw [hdiv] at h2
    exact h2.hasDerivWithinAt
  let H : ℝ → ℝ≥0∞ := fun ρ =>
    ENNReal.ofReal ρ * g (joinAmb d hd (x',
      (Real.sqrt (ρ ^ 2 - ‖x'‖ ^ 2) * Real.cos θ, Real.sqrt (ρ ^ 2 - ‖x'‖ ^ 2) * Real.sin θ)))
  have hcov := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hφ_deriv hφ_inj H
  rw [hφ_img] at hcov
  have hcov_lhs : ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal |r / Real.sqrt (r ^ 2 + ‖x'‖ ^ 2)| * H (φ r) ∂volume =
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal r * g (joinAmb d hd (x', (r * Real.cos θ, r * Real.sin θ))) ∂volume := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    rw [Set.mem_Ioi] at hr
    have hsq_pos : 0 < Real.sqrt (r ^ 2 + ‖x'‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hsub_sq : (φ r) ^ 2 - ‖x'‖ ^ 2 = r ^ 2 := by
      simp only [φ, Real.sq_sqrt (by positivity : 0 ≤ r ^ 2 + ‖x'‖ ^ 2)]; ring
    simp only [H, hsub_sq, Real.sqrt_sq hr.le, ← mul_assoc]
    congr 1
    rw [abs_of_pos (div_pos hr hsq_pos), ← ENNReal.ofReal_mul (div_nonneg hr.le hsq_pos.le)]
    congr 1
    exact div_mul_cancel₀ r hsq_pos.ne'
  rw [← hcov_lhs, ← hcov, ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun ρ => ?_
  by_cases h1 : ‖x'‖ < ρ
  · by_cases h2 : ρ < 1
    · have hIoo : ρ ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt (norm_nonneg x') h1, h2⟩
      have hIoi : ρ ∈ Set.Ioi ‖x'‖ := h1
      have hball : x' ∈ Metric.ball (0 : Ed (d - 1)) ρ := by
        simpa [Metric.mem_ball, dist_zero_right] using h1
      simp [hIoo, hIoi, hball, H]
    · have hIoo : ρ ∉ Set.Ioo (0 : ℝ) 1 := fun h => h2 h.2
      have hIoi : ρ ∈ Set.Ioi ‖x'‖ := h1
      have hpos : 0 ≤ ρ ^ 2 - ‖x'‖ ^ 2 := by nlinarith [norm_nonneg x']
      have hnsq : ‖joinAmb d hd (x', (Real.sqrt (ρ ^ 2 - ‖x'‖ ^ 2) * Real.cos θ,
          Real.sqrt (ρ ^ 2 - ‖x'‖ ^ 2) * Real.sin θ))‖ ^ 2 = ρ ^ 2 := by
        rw [norm_sq_joinAmb]
        have hcs := Real.cos_sq_add_sin_sq θ
        have hsq := Real.sq_sqrt hpos
        nlinarith [sq_nonneg (Real.sqrt (ρ ^ 2 - ‖x'‖ ^ 2))]
      have hnorm : ‖joinAmb d hd (x', (Real.sqrt (ρ ^ 2 - ‖x'‖ ^ 2) * Real.cos θ,
          Real.sqrt (ρ ^ 2 - ‖x'‖ ^ 2) * Real.sin θ))‖ = ρ :=
        by nlinarith [norm_nonneg (joinAmb d hd (x', (Real.sqrt (ρ ^ 2 - ‖x'‖ ^ 2) * Real.cos θ,
          Real.sqrt (ρ ^ 2 - ‖x'‖ ^ 2) * Real.sin θ))), norm_nonneg x']
      have hnot : joinAmb d hd (x', (Real.sqrt (ρ ^ 2 - ‖x'‖ ^ 2) * Real.cos θ,
          Real.sqrt (ρ ^ 2 - ‖x'‖ ^ 2) * Real.sin θ)) ∉ C_cone := fun hc => by
        have := hC_sub _ hc; rw [hnorm] at this; linarith
      simp [hIoo, hIoi, H, hg_out _ hnot]
  · have hIoi : ρ ∉ Set.Ioi ‖x'‖ := h1
    have hball : x' ∉ Metric.ball (0 : Ed (d - 1)) ρ := by
      simpa [Metric.mem_ball, dist_zero_right] using h1
    by_cases hIoo : ρ ∈ Set.Ioo (0 : ℝ) 1 <;> simp [hIoi, hIoo, hball]

private lemma cone_indicator_scaled_eq (d : ℕ) (hd : 2 ≤ d)
    {S : Set (Ed d)} (hS : S ⊆ Metric.ball 0 (1 / 2)) (f : Amb d → ℝ≥0∞)
    {ρ θ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi)
    (u' : Ed (d - 1)) :
    let S_img := eaChart0 d hd '' S
    let C_cone := ({x : Amb d | 0 < ‖x‖} ∩ {x : Amb d | ‖x‖ < 1}) ∩
      (fun x : Amb d => ‖x‖⁻¹ • x) ⁻¹' S_img
    (Metric.ball (0 : Ed (d - 1)) ρ).indicator
      (fun y' => C_cone.indicator (fun x => f (‖x‖⁻¹ • x))
        (joinAmb d hd (y', (Real.sqrt (ρ ^ 2 - ‖y'‖ ^ 2) * Real.cos θ,
          Real.sqrt (ρ ^ 2 - ‖y'‖ ^ 2) * Real.sin θ)))) (ρ • u') =
      S.indicator (fun u => f (eaChart0 d hd u)) (joinEd d hd (u', θ)) := by
  intro S_img C_cone
  have hρ0 : 0 < ρ := hρ.1
  have hρ1 : ρ < 1 := hρ.2
  by_cases hu' : ‖u'‖ < 1
  · have hball : ρ • u' ∈ Metric.ball (0 : Ed (d - 1)) ρ := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hρ0]; nlinarith
    rw [Set.indicator_of_mem hball]
    have hrad : Real.sqrt (ρ ^ 2 - ‖ρ • u'‖ ^ 2) = ρ * Real.sqrt (1 - ‖u'‖ ^ 2) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ0]
      have hfac : ρ ^ 2 - (ρ * ‖u'‖) ^ 2 = ρ ^ 2 * (1 - ‖u'‖ ^ 2) := by ring
      rw [hfac, Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq hρ0.le]
    have hjoin_eq : joinAmb d hd (ρ • u',
        (Real.sqrt (ρ ^ 2 - ‖ρ • u'‖ ^ 2) * Real.cos θ,
         Real.sqrt (ρ ^ 2 - ‖ρ • u'‖ ^ 2) * Real.sin θ)) =
        ρ • eaChart0 d hd (joinEd d hd (u', θ)) := by
      rw [hrad]
      ext j
      by_cases h0 : j.1 = 0
      · have hj0 : j = 0 := Fin.ext h0
        rw [hj0, PiLp.smul_apply, eaChart0_coord_zero, rSq_joinEd]
        simp [joinAmb, joinEd, mul_assoc]
      · by_cases hd' : j.1 = d
        · rw [show j = ⟨d, by omega⟩ from Fin.ext hd', PiLp.smul_apply, eaChart0_coord_last, rSq_joinEd]
          have hd0 : d ≠ 0 := by omega
          simp [joinAmb, hd0, joinEd, mul_assoc]
        · let i : Fin (d - 1) := ⟨j.1 - 1, by omega⟩
          rw [show j = ⟨i.1 + 1, by omega⟩ by ext; simp only [i]; omega]
          have h2 : i.1 + 1 ≠ d := by omega
          simp [joinAmb, h2, eaChart0_coord_mid, joinEd, i.2]
    rw [hjoin_eq]
    have hnorm_ea : ‖eaChart0 d hd (joinEd d hd (u', θ))‖ = 1 :=
      eaChart0_norm_of_rSq_le_one d hd (by rw [rSq_joinEd]; nlinarith [norm_nonneg u'])
    have hnorm_smul : ‖ρ • eaChart0 d hd (joinEd d hd (u', θ))‖ = ρ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ0, hnorm_ea, mul_one]
    have hunit_smul : ‖ρ • eaChart0 d hd (joinEd d hd (u', θ))‖⁻¹ •
        (ρ • eaChart0 d hd (joinEd d hd (u', θ))) = eaChart0 d hd (joinEd d hd (u', θ)) := by
      rw [hnorm_smul, smul_smul, inv_mul_cancel₀ hρ0.ne', one_smul]
    by_cases hmemS : joinEd d hd (u', θ) ∈ S
    · have hmemC : ρ • eaChart0 d hd (joinEd d hd (u', θ)) ∈ C_cone :=
        ⟨⟨by change 0 < ‖ρ • eaChart0 d hd (joinEd d hd (u', θ))‖; rw [hnorm_smul]; exact hρ0,
          by change ‖ρ • eaChart0 d hd (joinEd d hd (u', θ))‖ < 1; rw [hnorm_smul]; exact hρ1⟩,
         by change ‖ρ • eaChart0 d hd (joinEd d hd (u', θ))‖⁻¹ • (ρ • eaChart0 d hd (joinEd d hd (u', θ))) ∈ S_img
            rw [hunit_smul]; exact ⟨joinEd d hd (u', θ), hmemS, rfl⟩⟩
      simp [hmemC, hunit_smul, hmemS]
    · have hnotC : ρ • eaChart0 d hd (joinEd d hd (u', θ)) ∉ C_cone := by
        intro hmemC
        have h2 : ‖ρ • eaChart0 d hd (joinEd d hd (u', θ))‖⁻¹ •
            (ρ • eaChart0 d hd (joinEd d hd (u', θ))) ∈ S_img := hmemC.2
        rw [hunit_smul] at h2
        rcases h2 with ⟨v, hvS, hveq⟩
        have hv_norm : ‖v‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hS hvS
        have hv_rSq : rSq d hd v < 1 := by nlinarith [rSq_le_norm_sq d hd v, norm_nonneg v]
        have hcoord_mid : ∀ i : Fin (d - 1), u'.ofLp i = v.ofLp ⟨i.1, by omega⟩ := fun i => by
          have hc := congrArg (fun x : Amb d => x.ofLp ⟨i.1 + 1, by omega⟩) hveq
          rw [eaChart0_coord_mid, eaChart0_coord_mid] at hc
          simpa [joinEd, i.2] using hc.symm
        have hrSq_eq : rSq d hd (joinEd d hd (u', θ)) = rSq d hd v := by
          rw [rSq_joinEd, rSq, EuclideanSpace.norm_sq_eq]
          exact Finset.sum_congr rfl fun i _ => by simp [hcoord_mid i, Real.norm_eq_abs, sq_abs]
        have hsqrt_pos : 0 < Real.sqrt (1 - rSq d hd v) := Real.sqrt_pos.mpr (by linarith)
        have hcos_eq : Real.cos θ = Real.cos (v.ofLp ⟨d - 1, by omega⟩) := by
          have hc := congrArg (fun x : Amb d => x.ofLp 0) hveq
          rw [eaChart0_coord_zero, eaChart0_coord_zero, hrSq_eq] at hc
          simp only [joinEd, lt_irrefl, ↓reduceDIte] at hc
          exact mul_left_cancel₀ hsqrt_pos.ne' hc.symm
        have hsin_eq : Real.sin θ = Real.sin (v.ofLp ⟨d - 1, by omega⟩) := by
          have hc := congrArg (fun x : Amb d => x.ofLp ⟨d, by omega⟩) hveq
          rw [eaChart0_coord_last, eaChart0_coord_last, hrSq_eq] at hc
          simp only [joinEd, lt_irrefl, ↓reduceDIte] at hc
          exact mul_left_cancel₀ hsqrt_pos.ne' hc.symm
        have hvθ_abs : |v.ofLp ⟨d - 1, by omega⟩| < 1 / 2 :=
          lt_of_le_of_lt (abs_last_le_norm d hd v) hv_norm
        have hpi2 : (1 : ℝ) / 2 < Real.pi / 2 := by linarith [Real.pi_gt_three]
        rw [abs_lt] at hvθ_abs
        have hcos_pos : 0 < Real.cos θ := by
          rw [hcos_eq]; exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
        have hθ_small := mem_Ioo_neg_pi_div_two_of_cos_pos hθ hcos_pos
        have hθ_eq : θ = v.ofLp ⟨d - 1, by omega⟩ := by
          have htan : Real.tan θ = Real.tan (v.ofLp ⟨d - 1, by omega⟩) := by
            rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, hsin_eq, hcos_eq]
          have h1 := congrArg Real.arctan htan
          rwa [Real.arctan_tan hθ_small.1 hθ_small.2, Real.arctan_tan (by linarith) (by linarith)] at h1
        have huv_eq : joinEd d hd (u', θ) = v := by
          ext i
          by_cases hi : i.1 < d - 1
          · simpa [joinEd, hi] using hcoord_mid ⟨i.1, hi⟩
          · rw [show i = ⟨d - 1, by omega⟩ by ext; dsimp; omega]; simpa [joinEd] using hθ_eq
        exact hmemS (huv_eq ▸ hvS)
      simp [hnotC, hmemS]
  · have hnotball : ρ • u' ∉ Metric.ball (0 : Ed (d - 1)) ρ := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hρ0]
      push Not at hu' ⊢; nlinarith
    have hnotS : joinEd d hd (u', θ) ∉ S := fun hmemS => by
      have hnorm : ‖joinEd d hd (u', θ)‖ < 1 / 2 := by
        simpa [Metric.mem_ball, dist_zero_right] using hS hmemS
      have hr := rSq_le_norm_sq d hd (joinEd d hd (u', θ))
      rw [rSq_joinEd] at hr; nlinarith [norm_nonneg u', norm_nonneg (joinEd d hd (u', θ))]
    simp [hnotball, hnotS]

private def coneK (d : ℕ) (hd : 2 ≤ d) (S : Set (Ed d)) (f : Amb d → ℝ≥0∞)
    (x' : Ed (d - 1)) (θ ρ : ℝ) : ℝ≥0∞ :=
  let C_cone := ({x : Amb d | 0 < ‖x‖} ∩ {x : Amb d | ‖x‖ < 1}) ∩
    (fun x : Amb d => ‖x‖⁻¹ • x) ⁻¹' (eaChart0 d hd '' S)
  ENNReal.ofReal ρ * (Metric.ball (0 : Ed (d - 1)) ρ).indicator
    (fun y' => C_cone.indicator (fun x => f (‖x‖⁻¹ • x))
      (joinAmb d hd (y', (Real.sqrt (ρ ^ 2 - ‖y'‖ ^ 2) * Real.cos θ,
        Real.sqrt (ρ ^ 2 - ‖y'‖ ^ 2) * Real.sin θ)))) x'

private lemma lintegral_cone_slice_rho (d : ℕ) (hd : 2 ≤ d)
    {S : Set (Ed d)} (hSm : MeasurableSet S) (hS : S ⊆ Metric.ball 0 (1 / 2))
    {f : Amb d → ℝ≥0∞} (hf : Measurable f)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    {K : Ed (d - 1) → ℝ → ℝ≥0∞}
    (hm_xt : Measurable (Function.uncurry K))
    (hK_scale : ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi, ∀ u' : Ed (d - 1),
      K (ρ • u') θ = ENNReal.ofReal ρ * S.indicator (fun u => f (eaChart0 d hd u)) (joinEd d hd (u', θ))) :
    ∫⁻ x' : Ed (d - 1), ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, K x' θ ∂volume ∂volume =
      ENNReal.ofReal (ρ ^ d) * ∫⁻ u in S, f (eaChart0 d hd u) ∂volume := by
  have hfea : Measurable (S.indicator (fun u => f (eaChart0 d hd u))) :=
    (hf.comp (eaChart0_continuous d hd).measurable).indicator hSm
  rw [lintegral_lintegral_swap (f := K) hm_xt.aemeasurable]
  have hscale : ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi,
      ∫⁻ x' : Ed (d - 1), K x' θ ∂volume =
        ENNReal.ofReal (ρ ^ d) *
          ∫⁻ u' : Ed (d - 1), S.indicator (fun u => f (eaChart0 d hd u)) (joinEd d hd (u', θ)) ∂volume := by
    intro θ hθ
    have hpair : Measurable (fun x' : Ed (d - 1) => (x', θ)) :=
      measurable_id.prodMk measurable_const
    have hm_x : Measurable (fun x' : Ed (d - 1) => K x' θ) :=
      hm_xt.comp hpair
    rw [lintegral_comp_smul_ed hρ.1 (fun x' => K x' θ) hm_x]
    simp_rw [hK_scale θ hθ]
    rw [lintegral_const_mul' (ENNReal.ofReal ρ) _ ENNReal.ofReal_ne_top,
      ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hρ.1.le (d - 1))]
    congr 2
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
  rw [setLIntegral_congr_fun measurableSet_Ioo hscale,
    lintegral_const_mul' (ENNReal.ofReal (ρ ^ d)) _ ENNReal.ofReal_ne_top]
  congr 1
  have hdrop : ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
        ∫⁻ u' : Ed (d - 1), S.indicator (fun u => f (eaChart0 d hd u)) (joinEd d hd (u', θ)) ∂volume ∂volume =
      ∫⁻ θ : ℝ,
        ∫⁻ u' : Ed (d - 1), S.indicator (fun u => f (eaChart0 d hd u)) (joinEd d hd (u', θ)) ∂volume ∂volume := by
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun θ => ?_
    by_cases hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi
    · simp [hθ]
    · rw [Set.indicator_of_notMem hθ]
      symm
      have hpair' : Measurable (fun u' : Ed (d - 1) => (u', θ)) :=
        measurable_id.prodMk measurable_const
      refine (lintegral_eq_zero_iff'
        ((hfea.comp ((measurable_joinEd d hd).comp hpair')).aemeasurable)).mpr
        (Filter.Eventually.of_forall fun u' => ?_)
      have hnotS : joinEd d hd (u', θ) ∉ S := fun hmemS => by
        have hnorm : ‖joinEd d hd (u', θ)‖ < 1 / 2 := by
          simpa [Metric.mem_ball, dist_zero_right] using hS hmemS
        have hlast := abs_last_le_norm d hd (joinEd d hd (u', θ))
        simp only [joinEd, lt_irrefl, ↓reduceDIte] at hlast
        have hθ_abs : |θ| < 1 / 2 := lt_of_le_of_lt hlast hnorm
        rw [abs_lt] at hθ_abs
        exact hθ ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
      simp [hnotS]
  rw [hdrop]
  have hm_pair : Measurable (fun p : Ed (d - 1) × ℝ =>
      S.indicator (fun u => f (eaChart0 d hd u)) (joinEd d hd p)) :=
    hfea.comp (measurable_joinEd d hd)
  have hm_swap : Measurable (Function.uncurry fun (θ : ℝ) (u' : Ed (d - 1)) =>
      S.indicator (fun u => f (eaChart0 d hd u)) (joinEd d hd (u', θ))) :=
    hm_pair.comp measurable_swap
  rw [lintegral_lintegral_swap (f := fun (θ : ℝ) (u' : Ed (d - 1)) =>
      S.indicator (fun u => f (eaChart0 d hd u)) (joinEd d hd (u', θ))) hm_swap.aemeasurable,
    ← lintegral_prod _ hm_pair.aemeasurable, ← Measure.volume_eq_prod,
    (volume_preserving_joinEd d hd).lintegral_comp hfea, lintegral_indicator hSm]

private lemma lintegral_cone_eq_chart (d : ℕ) (hd : 2 ≤ d)
    {S : Set (Ed d)} (hSm : MeasurableSet S) (hS : S ⊆ Metric.ball 0 (1 / 2))
    {f : Amb d → ℝ≥0∞} (hf : Measurable f) :
    let S_img := eaChart0 d hd '' S
    let C_cone := ({x : Amb d | 0 < ‖x‖} ∩ {x : Amb d | ‖x‖ < 1}) ∩
      (fun x : Amb d => ‖x‖⁻¹ • x) ⁻¹' S_img
    ∫⁻ x : Amb d, C_cone.indicator (fun x => f (‖x‖⁻¹ • x)) x ∂volume =
      (∫⁻ u in S, f (eaChart0 d hd u) ∂volume) * ENNReal.ofReal (1 / ((d : ℝ) + 1)) := by
  intro S_img C_cone
  have hS_img_m : MeasurableSet S_img := eaChart0_image_measurableSet d hd hSm hS
  have hC_cone_m : MeasurableSet C_cone :=
    ((isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet).inter
      (hS_img_m.preimage ((continuous_norm.measurable.inv).smul measurable_id))
  let g : Amb d → ℝ≥0∞ := C_cone.indicator (fun x => f (‖x‖⁻¹ • x))
  have hg_m : Measurable g :=
    (hf.comp ((continuous_norm.measurable.inv).smul measurable_id)).indicator hC_cone_m
  have hjoin_m : Measurable (joinAmb d hd) := measurable_joinAmb d hd
  rw [← (volume_preserving_joinAmb d hd).lintegral_comp hg_m, Measure.volume_eq_prod,
    lintegral_prod (fun p => g (joinAmb d hd p)) (hg_m.comp hjoin_m).aemeasurable]
  have hpolar : ∀ x' : Ed (d - 1),
      ∫⁻ q : ℝ × ℝ, g (joinAmb d hd (x', q)) ∂volume =
        ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, ∫⁻ r in Set.Ioi (0 : ℝ),
          ENNReal.ofReal r * g (joinAmb d hd (x', (r * Real.cos θ, r * Real.sin θ))) ∂volume ∂volume := by
    intro x'
    rw [← lintegral_comp_polarCoord_symm (fun q => g (joinAmb d hd (x', q)))]
    simp only [polarCoord_target, polarCoord_symm_apply, smul_eq_mul]
    have hm_in : Measurable (fun p : ℝ × ℝ =>
        ENNReal.ofReal p.1 * g (joinAmb d hd (x', (p.1 * Real.cos p.2, p.1 * Real.sin p.2)))) :=
      (ENNReal.measurable_ofReal.comp measurable_fst).mul (hg_m.comp (hjoin_m.comp
        (measurable_const.prodMk ((measurable_fst.mul (Real.continuous_cos.measurable.comp measurable_snd)).prodMk
          (measurable_fst.mul (Real.continuous_sin.measurable.comp measurable_snd))))))
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod _ hm_in.aemeasurable, lintegral_lintegral_swap hm_in.aemeasurable]
  simp_rw [hpolar, lintegral_radial_subst d hd (C_cone := C_cone) (fun _ h => h.1.2) g
    (fun _ h => Set.indicator_of_notMem h _)]
  have hK_m : Measurable (fun p : (Ed (d - 1) × ℝ) × ℝ => coneK d hd S f p.1.1 p.1.2 p.2) := by
    have hset : MeasurableSet {p : (Ed (d - 1) × ℝ) × ℝ | ‖p.1.1‖ < p.2} :=
      (isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_fst)) continuous_snd).measurableSet
    have hind : (fun p : (Ed (d - 1) × ℝ) × ℝ => coneK d hd S f p.1.1 p.1.2 p.2) =
        {p : (Ed (d - 1) × ℝ) × ℝ | ‖p.1.1‖ < p.2}.indicator (fun p =>
          ENNReal.ofReal p.2 * g (joinAmb d hd (p.1.1,
            (Real.sqrt (p.2 ^ 2 - ‖p.1.1‖ ^ 2) * Real.cos p.1.2,
             Real.sqrt (p.2 ^ 2 - ‖p.1.1‖ ^ 2) * Real.sin p.1.2)))) := by
      funext p
      by_cases h : ‖p.1.1‖ < p.2
      · have hb : p.1.1 ∈ Metric.ball (0 : Ed (d - 1)) p.2 := by
          simpa [Metric.mem_ball, dist_zero_right] using h
        simp [coneK, g, C_cone, S_img, h, hb]
      · have hb : p.1.1 ∉ Metric.ball (0 : Ed (d - 1)) p.2 := by
          simpa [Metric.mem_ball, dist_zero_right] using h
        simp [coneK, g, C_cone, S_img, h, hb]
    rw [hind]
    have hrad : Measurable (fun p : (Ed (d - 1) × ℝ) × ℝ => Real.sqrt (p.2 ^ 2 - ‖p.1.1‖ ^ 2)) :=
      Real.continuous_sqrt.measurable.comp ((measurable_snd.pow_const 2).sub
        ((continuous_norm.measurable.comp (measurable_fst.comp measurable_fst)).pow_const 2))
    exact ((ENNReal.measurable_ofReal.comp measurable_snd).mul
      (hg_m.comp (hjoin_m.comp ((measurable_fst.comp measurable_fst).prodMk
        ((hrad.mul (Real.continuous_cos.measurable.comp (measurable_snd.comp measurable_fst))).prodMk
          (hrad.mul (Real.continuous_sin.measurable.comp (measurable_snd.comp measurable_fst)))))))).indicator hset
  change ∫⁻ x' : Ed (d - 1), ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
      ∫⁻ ρ in Set.Ioo (0 : ℝ) 1, coneK d hd S f x' θ ρ ∂volume ∂volume ∂volume = _
  have hswap1 : ∀ x' : Ed (d - 1),
      ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, ∫⁻ ρ in Set.Ioo (0 : ℝ) 1, coneK d hd S f x' θ ρ ∂volume ∂volume =
        ∫⁻ ρ in Set.Ioo (0 : ℝ) 1, ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, coneK d hd S f x' θ ρ ∂volume ∂volume := by
    intro x'
    have hm1 : Measurable (fun q : ℝ × ℝ => ((x', q.1), q.2)) :=
      (measurable_const.prodMk measurable_fst).prodMk measurable_snd
    exact lintegral_lintegral_swap (f := fun θ ρ => coneK d hd S f x' θ ρ) (hK_m.comp hm1).aemeasurable
  simp_rw [hswap1]
  have hm2 : Measurable (fun q : (Ed (d - 1) × ℝ) × ℝ => ((q.1.1, q.2), q.1.2)) :=
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_snd.comp measurable_fst)
  have hK_m2 : Measurable (fun p : Ed (d - 1) × ℝ =>
      ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, coneK d hd S f p.1 θ p.2 ∂volume) :=
    (hK_m.comp hm2).lintegral_prod_right'
  rw [lintegral_lintegral_swap (f := fun x' ρ => ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, coneK d hd S f x' θ ρ ∂volume)
    hK_m2.aemeasurable]
  have hinner_rho : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1,
      ∫⁻ x' : Ed (d - 1), ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, coneK d hd S f x' θ ρ ∂volume ∂volume =
        ENNReal.ofReal (ρ ^ d) * ∫⁻ u in S, f (eaChart0 d hd u) ∂volume := by
    intro ρ hρ
    have hm3 : Measurable (fun p : Ed (d - 1) × ℝ => (p, ρ)) :=
      measurable_id.prodMk measurable_const
    exact lintegral_cone_slice_rho d hd hSm hS hf hρ
      (K := fun x' θ => coneK d hd S f x' θ ρ)
      (hK_m.comp hm3)
      (fun θ hθ u' => by
        dsimp only [coneK]
        congr 1
        exact cone_indicator_scaled_eq d hd hS f hρ hθ u')
  have hpow_m : Measurable (fun x : ℝ => ENNReal.ofReal (x ^ d)) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const d)
  rw [setLIntegral_congr_fun measurableSet_Ioo hinner_rho, lintegral_mul_const _ hpow_m, mul_comm]
  congr 1
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal ((continuous_pow d).intervalIntegrable (μ := volume) 0 1).1
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy; exact pow_nonneg hy.1.le _),
    ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  simp

theorem lintegral_eaChart0_eq_toSphere (d : ℕ) (hd : 2 ≤ d)
    {S : Set (Ed d)} (hSm : MeasurableSet S) (hS : S ⊆ Metric.ball 0 (1 / 2))
    {f : Amb d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ u in S, f (eaChart0 d hd u) ∂volume =
      ∫⁻ y in ((Subtype.val : Metric.sphere (0 : Amb d) 1 → Amb d) ⁻¹' (eaChart0 d hd '' S)),
        f y.1 ∂((volume : Measure (Amb d)).toSphere) := by
  have ha := lintegral_cone_eq_toSphere d hd hSm hS hf
  have hb := lintegral_cone_eq_chart d hd hSm hS hf
  have hne0 : ENNReal.ofReal (1 / ((d : ℝ) + 1)) ≠ 0 := by
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  exact (ENNReal.mul_left_inj hne0 ENNReal.ofReal_ne_top).mp (hb.symm.trans ha)

def eaChart0Sphere (d : ℕ) (hd : 2 ≤ d) (u : Ed d) : Metric.sphere (0 : Amb d) 1 :=
  if h : ‖u‖ ≤ 1 / 2 then
    ⟨eaChart0 d hd u, by simpa [Metric.mem_sphere] using eaChart0_norm d hd h⟩
  else
    ⟨EuclideanSpace.single 0 1, by simp [EuclideanSpace.single, PiLp.norm_single]⟩

lemma eaChart0Sphere_val_of_le (d : ℕ) (hd : 2 ≤ d) {u : Ed d} (hu : ‖u‖ ≤ 1 / 2) :
    (eaChart0Sphere d hd u).1 = eaChart0 d hd u := by
  unfold eaChart0Sphere; exact congrArg Subtype.val (dite_eq_left hu)

lemma eaChart0Sphere_measurable (d : ℕ) (hd : 2 ≤ d) :
    Measurable (eaChart0Sphere d hd) := by
  have hset : MeasurableSet {u : Ed d | ‖u‖ ≤ 1 / 2} :=
    (isClosed_le continuous_norm continuous_const).measurableSet
  have hval : Measurable (fun u => (eaChart0Sphere d hd u).1) := by
    have heq : (fun u => (eaChart0Sphere d hd u).1) =
        Set.piecewise {u : Ed d | ‖u‖ ≤ 1 / 2} (eaChart0 d hd) (fun _ => EuclideanSpace.single 0 1) := by
      funext u
      by_cases h : ‖u‖ ≤ 1 / 2
      · rw [eaChart0Sphere_val_of_le d hd h, Set.piecewise_eq_of_mem _ _ _ h]
      · unfold eaChart0Sphere
        rw [dite_eq_right h, Set.piecewise_eq_of_notMem _ _ _ h]
    rw [heq]
    exact Measurable.piecewise hset (eaChart0_continuous d hd).measurable measurable_const
  exact hval.subtype_mk

theorem map_eaChart0Sphere_restrict (d : ℕ) (hd : 2 ≤ d)
    {S : Set (Ed d)} (hSm : MeasurableSet S) (hS : S ⊆ Metric.ball 0 (1 / 2)) :
    Measure.map (eaChart0Sphere d hd) ((volume : Measure (Ed d)).restrict S) =
      ((volume : Measure (Amb d)).toSphere).restrict
        ((Subtype.val : Metric.sphere (0 : Amb d) 1 → Amb d) ⁻¹' (eaChart0 d hd '' S)) := by
  ext A hAm
  rw [Measure.map_apply (eaChart0Sphere_measurable d hd) hAm,
    Measure.restrict_apply (hAm.preimage (eaChart0Sphere_measurable d hd)),
    Measure.restrict_apply hAm]
  have hval_img_m : MeasurableSet ((Subtype.val : Metric.sphere (0 : Amb d) 1 → Amb d) '' A) :=
    (MeasurableEmbedding.subtype_coe Metric.isClosed_sphere.measurableSet).measurableSet_image.mpr hAm
  let f : Amb d → ℝ≥0∞ :=
    ((Subtype.val : Metric.sphere (0 : Amb d) 1 → Amb d) '' A).indicator (fun _ => (1 : ℝ≥0∞))
  have hlint := lintegral_eaChart0_eq_toSphere d hd hSm hS (f := f)
    (measurable_const.indicator hval_img_m)
  have hlhs : ∫⁻ u in S, f (eaChart0 d hd u) ∂volume = volume (eaChart0Sphere d hd ⁻¹' A ∩ S) := by
    rw [← setLIntegral_one,
      ← lintegral_indicator ((hAm.preimage (eaChart0Sphere_measurable d hd)).inter hSm),
      ← lintegral_indicator hSm]
    refine lintegral_congr fun u => ?_
    by_cases huS : u ∈ S
    · have hu_le : ‖u‖ ≤ 1 / 2 := (by simpa [Metric.mem_ball, dist_zero_right] using hS huS : ‖u‖ < 1 / 2).le
      have hsph := eaChart0Sphere_val_of_le d hd hu_le
      have hmem : eaChart0 d hd u ∈ (Subtype.val : Metric.sphere (0 : Amb d) 1 → Amb d) '' A ↔
          eaChart0Sphere d hd u ∈ A := by
        rw [← hsph]
        exact ⟨fun ⟨y, hyA, hy⟩ => Subtype.ext hy ▸ hyA, fun h => ⟨eaChart0Sphere d hd u, h, rfl⟩⟩
      by_cases hA : eaChart0Sphere d hd u ∈ A
      · simp [f, huS, hA, hmem.mpr hA]
      · simp [f, huS, hA, mt hmem.mp hA]
    · simp [huS]
  have hrhs : ∫⁻ y in ((Subtype.val : Metric.sphere (0 : Amb d) 1 → Amb d) ⁻¹' (eaChart0 d hd '' S)),
        f y.1 ∂((volume : Measure (Amb d)).toSphere) =
      (volume : Measure (Amb d)).toSphere
        (A ∩ (Subtype.val : Metric.sphere (0 : Amb d) 1 → Amb d) ⁻¹' (eaChart0 d hd '' S)) := by
    rw [← setLIntegral_one,
      ← lintegral_indicator (hAm.inter (eaChart0_sphere_preimage_measurableSet d hd hSm hS)),
      ← lintegral_indicator (eaChart0_sphere_preimage_measurableSet d hd hSm hS)]
    refine lintegral_congr fun y => ?_
    by_cases hyS : y ∈ (Subtype.val : Metric.sphere (0 : Amb d) 1 → Amb d) ⁻¹' (eaChart0 d hd '' S)
    · have hmem : y.1 ∈ (Subtype.val : Metric.sphere (0 : Amb d) 1 → Amb d) '' A ↔ y ∈ A :=
        ⟨fun ⟨z, hzA, hz⟩ => Subtype.ext hz ▸ hzA, fun h => ⟨y, h, rfl⟩⟩
      by_cases hyA : y ∈ A
      · simp [f, hyS, hyA, hmem.mpr hyA]
      · simp [f, hyS, hyA, mt hmem.mp hyA]
    · simp [hyS]
  rw [← hlhs, ← hrhs]
  exact hlint

theorem integral_eaChart0_eq_toSphere (d : ℕ) (hd : 2 ≤ d)
    {S : Set (Ed d)} (hSm : MeasurableSet S) (hS : S ⊆ Metric.ball 0 (1 / 2))
    {f : Amb d → ℝ}
    (hf : AEStronglyMeasurable (fun y : Metric.sphere (0 : Amb d) 1 => f y.1)
      (((volume : Measure (Amb d)).toSphere).restrict
        ((Subtype.val : Metric.sphere (0 : Amb d) 1 → Amb d) ⁻¹' (eaChart0 d hd '' S)))) :
    ∫ u in S, f (eaChart0 d hd u) ∂volume =
      ∫ y in ((Subtype.val : Metric.sphere (0 : Amb d) 1 → Amb d) ⁻¹' (eaChart0 d hd '' S)),
        f y.1 ∂((volume : Measure (Amb d)).toSphere) := by
  rw [← map_eaChart0Sphere_restrict d hd hSm hS] at hf ⊢
  rw [integral_map (eaChart0Sphere_measurable d hd).aemeasurable hf]
  refine setIntegral_congr_fun hSm fun u hu => ?_
  have hu_le : ‖u‖ ≤ 1 / 2 := (by simpa [Metric.mem_ball, dist_zero_right] using hS hu : ‖u‖ < 1 / 2).le
  rw [eaChart0Sphere_val_of_le d hd hu_le]

theorem integrableOn_eaChart0_iff (d : ℕ) (hd : 2 ≤ d)
    {S : Set (Ed d)} (hSm : MeasurableSet S) (hS : S ⊆ Metric.ball 0 (1 / 2))
    {f : Amb d → ℝ}
    (hf : AEStronglyMeasurable (fun y : Metric.sphere (0 : Amb d) 1 => f y.1)
      (((volume : Measure (Amb d)).toSphere).restrict
        ((Subtype.val : Metric.sphere (0 : Amb d) 1 → Amb d) ⁻¹' (eaChart0 d hd '' S)))) :
    IntegrableOn (fun u => f (eaChart0 d hd u)) S volume ↔
      IntegrableOn (fun y : Metric.sphere (0 : Amb d) 1 => f y.1)
        ((Subtype.val : Metric.sphere (0 : Amb d) 1 → Amb d) ⁻¹' (eaChart0 d hd '' S))
        ((volume : Measure (Amb d)).toSphere) := by
  unfold IntegrableOn
  rw [← map_eaChart0Sphere_restrict d hd hSm hS] at hf ⊢
  rw [integrable_map_measure hf (eaChart0Sphere_measurable d hd).aemeasurable]
  refine integrable_congr ?_
  filter_upwards [ae_restrict_mem hSm] with u hu
  have hu_le : ‖u‖ ≤ 1 / 2 := (by simpa [Metric.mem_ball, dist_zero_right] using hS hu : ‖u‖ < 1 / 2).le
  change f (eaChart0 d hd u) = f (eaChart0Sphere d hd u).1
  rw [eaChart0Sphere_val_of_le d hd hu_le]

end Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaChart
