import Conjectures.TriangleLogSaving.Bh03.SerZeta

noncomputable section
namespace BH26
open Metric

/- Move the center right until the extra horizontal distance pays for the
vertical span of the fixed rectangle, without moving its left side. -/
private lemma geo_rect {L α d r : ℝ} (hL : 3 ≤ L)
    (hr : 0 < r) (hcover : (L-α/2+d)^2 + 64 ≤ r^2)
    (t : ℝ) (w : ℂ) (hl : -d ≤ w.re) (hu : w.re ≤ 3-α/2) (hi : |w.im| ≤ 8) :
    ((α/2:ℝ):ℂ) + (t:ℂ)*Complex.I + w ∈ closedBall ((L:ℂ) + (t:ℂ)*Complex.I) r := by
  have hre : |α/2+w.re-L| ≤ L-α/2+d := by
    rw [abs_le]
    constructor <;> linarith only [hL,hl,hu]
  have hre2 : (α/2+w.re-L)^2 ≤ (L-α/2+d)^2 :=
    sq_le_sq.mpr (hre.trans (le_abs_self _))
  have him2 : w.im^2 ≤ (8:ℝ)^2 := sq_le_sq.mpr (hi.trans (le_abs_self _))
  rw [mem_closedBall, dist_eq_norm]
  apply le_of_sq_le_sq _ hr.le
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
    Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, neg_zero, add_zero,
    zero_add, add_sub_cancel_left]
  nlinarith only [hre2, him2, hcover]

private lemma geo_center_re (L t : ℝ) : ((L:ℂ) + (t:ℂ)*Complex.I).re = L := by
  simp

private lemma geo_left (L R t : ℝ) {z : ℂ}
    (hz : z ∈ closedBall ((L:ℂ) + (t:ℂ)*Complex.I) R) :
    L - R ≤ z.re := by
  rw [mem_closedBall, dist_eq_norm] at hz
  have h := (abs_le.mp ((Complex.abs_re_le_norm _).trans hz)).1
  rw [Complex.sub_re, geo_center_re] at h
  linarith only [h]

private lemma geo_scaled {L R u t : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hu : 0 ≤ u) (ht : 0 ≤ t) (htu : t ≤ 2*T u)
    {z : ℂ} (hz : z ∈ closedBall ((L:ℂ) + (t:ℂ)*Complex.I) R) :
    1 + ‖z‖ ≤ (L+R+3)*T u := by
  have ht1 : 1 ≤ T u := Real.one_le_exp (by positivity)
  have hc : ‖(L:ℂ) + (t:ℂ)*Complex.I‖ ≤ L + t := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hL,
      Real.norm_of_nonneg ht, Complex.norm_I, mul_one]
  rw [mem_closedBall, dist_eq_norm] at hz
  have hz' : ‖z‖ ≤ R + (L+t) :=
    (norm_le_norm_sub_add z _).trans (add_le_add hz hc)
  nlinarith only [hz', htu, mul_le_mul_of_nonneg_left ht1 (by positivity : 0 ≤ L+R+1)]

private lemma geo_log {D u : ℝ} (hD : 1 ≤ D) (hu : 0 ≤ u) :
    1 ≤ D * (T u)^2 ∧ 1 + Real.log (D * (T u)^2) ≤ (D+33)*(1+u) := by
  have hD' := zero_lt_one.trans_le hD
  have ht1 : 1 ≤ T u := Real.one_le_exp (by positivity)
  have ht := zero_lt_one.trans_le ht1
  constructor
  · exact one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ ht1)
  · rw [Real.log_mul hD'.ne' (pow_ne_zero _ ht.ne'), Real.log_pow, T, Real.log_exp]
    norm_num
    nlinarith only [Real.log_le_self hD'.le, mul_nonneg hD'.le hu, hu]

theorem high_geo {P : ℕ → Bool} {θ C α : ℝ}
    (hθ : θ < 1/4) (hr : Regular P θ C) (edge : Edge P α) (hα : 2*θ < α) :
    ∃ d H L r q R A : ℝ, 0 < d ∧ d < 1 ∧ 0 < H ∧
      (3-α/2) + (1/8:ℝ)*(3-α/2)^2 < (1/8:ℝ)*H^2 ∧
      0 < r ∧ r < q ∧ q < R ∧ 1 ≤ q ∧ 0 < A ∧
      ∀ u t : ℝ, 0 ≤ u → 0 ≤ t → t ≤ 2*T u →
        let c := (L:ℂ) + (t:ℂ)*Complex.I
        let z₀ := ((α/2:ℝ):ℂ) + (t:ℂ)*Complex.I
        (1 ≤ ‖F P c‖ ∧ 1 ≤ ‖Z c‖) ∧
        (∀ z ∈ closedBall c R, θ < z.re) ∧
        (∀ w : ℂ, -d ≤ w.re → w.re ≤ 3-α/2 → |w.im| ≤ H →
          z₀ + w ∈ closedBall c r) ∧
        ∃ M : ℝ, 1 ≤ M ∧ 1 + Real.log M ≤ A*(1+u) ∧
          ∀ z ∈ closedBall c R, ‖F P z‖ ≤ M ∧ ‖Z z‖ ≤ M := by
  let d := (α/2-θ)/4
  have hd : 0 < d := by unfold d; linarith only [hα]
  have hd1 : d < 1 := by unfold d; linarith only [hr.1,edge.le_one]
  have hd' : α/2 = θ + 4*d := by unfold d; ring
  have hH : (3-α/2) + (1/8:ℝ)*(3-α/2)^2 < (1/8:ℝ)*8^2 := by
    nlinarith only [edge.nonneg, edge.le_one]
  obtain ⟨L₀,hlower⟩ := FZ_lower hθ hr
  obtain ⟨L,hlarge⟩ := exists_gt (max L₀ (3+64/d))
  have hl₀ := (le_max_left _ _).trans hlarge.le
  have hl' := (le_max_right _ _).trans hlarge.le
  have hL : 3 ≤ L := by linarith only [hl',show 0 ≤ 64/d by positivity]
  let r := L-θ-2*d
  let q := L-θ-d
  let R := L-θ-d/2
  have hr1 : 1 ≤ r := by unfold r; linarith only [hd',edge.le_one,hL,hd]
  have hr0 := zero_lt_one.trans_le hr1
  have hrq : r < q := by unfold r q; linarith only [hd]
  have hqR : q < R := by unfold q R; linarith only [hd]
  have hR := hr0.trans (hrq.trans hqR)
  have hcover : (L-α/2+d)^2 + 64 ≤ r^2 := by
    have hp : 64 ≤ (L-α/2+d)*d := (div_le_iff₀ hd).mp
      (by linarith only [hl',edge.le_one,hd])
    have hr' : r = (L-α/2+d) + d := by unfold r; linarith only [hd']
    rw [hr']
    nlinarith only [hp, sq_nonneg d]
  have hθ' : θ < L-R := by unfold R; linarith only [hd]
  obtain ⟨K,hK,hKg⟩ := FZ_growth hθ hr hθ'
  let D := 1 + K*(L+R+3)^2
  have hD : 1 ≤ D := le_add_of_nonneg_right (by positivity)
  refine ⟨d, 8, L, r, q, R, D+33, hd, hd1, by norm_num, hH, hr0, hrq, hqR,
    hr1.trans hrq.le, by linarith only [hD], ?_⟩
  intro u t hu ht htu
  refine ⟨hlower _ (by rw [geo_center_re]; exact hl₀),
    fun z hz => hθ'.trans_le (geo_left _ _ _ hz),
    geo_rect hL hr0 hcover t, D * (T u)^2, (geo_log hD hu).1, (geo_log hD hu).2, ?_⟩
  intro z hz
  obtain ⟨hf,hz'⟩ := hKg z (geo_left _ _ _ hz)
  have hb := geo_scaled (by linarith only [hL] : 0 ≤ L) hR.le hu ht htu hz
  have h : K*(1+‖z‖)^2 ≤ D * (T u)^2 := by
    calc
      _ ≤ K*((L+R+3)*T u)^2 := by gcongr
      _ = K*(L+R+3)^2 * (T u)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (sq_nonneg _)
  exact ⟨hf.trans h, hz'.trans h⟩

end BH26
end
