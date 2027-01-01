import Mathlib

private theorem ae_small_Z {r z : ℝ} (hr : 4/5 ≤ r) (hr₁ : r < 1)
    (hz : 2*z ≤ 1+r) (hp : 0 < 3*(1+r)+6*z-14*r*z*(2-z)) :
    z ≤ 1/2 ∧ (19/20 ≤ r → z ≤ 3/8) ∧ (99/100 ≤ r → z ≤ 9/25) := by
  have hz₁ : z ≤ 1 := by linarith
  have bound (a : ℝ) (ha : a ≤ r) (hb : 9/25 ≤ z) :
      0 < 3*(1+a)+6*z-14*a*z*(2-z) := by
    have ht : 0 ≤ 14*z*(2-z)-3 := by
      linarith only [hb, mul_nonneg (by linarith : 0 ≤ z) (sub_nonneg.mpr hz₁)]
    linarith only [hp, mul_nonneg (sub_nonneg.mpr ha) ht]
  have hz₂ : z ≤ 1/2 := by
    by_contra! h
    have hru : 22/25 ≤ r*(2-z) := by
      linarith only [mul_nonneg (by linarith : 0 ≤ r) (sub_nonneg.mpr hz),
        mul_nonneg (sub_nonneg.mpr hr) (by linarith : 0 ≤ 11/5-r)]
    have hzu : z ≤ 27/28 := by
      linarith only [hp, hr₁, mul_nonneg (by linarith : 0 ≤ z) (sub_nonneg.mpr hru)]
    linarith only [bound _ hr (by linarith),
      mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr hzu)]
  refine ⟨hz₂, ?_, ?_⟩
  · intro he
    by_contra! h
    linarith only [bound _ he (by linarith), h,
      mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr hz₂)]
  · intro he
    by_contra! h
    linarith only [bound _ he h.le, h,
      mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr hz₂)]

private theorem ae_limit {r z h : ℝ} (hr : 99/100 ≤ r) (hz : z ≤ 9/25)
    (hh : h ≤ 1) (hc : r*(2-z) < h+6/7)
    (hu : z ≤ (1+(1/h^2-2)*r^2)/2) : False := by
  have hbase : 99/100*(2-z) < h+6/7 := by
    linarith only [hc, mul_nonneg (sub_nonneg.mpr hr) (by linarith : 0 ≤ 2-z)]
  have ha : 383/500 ≤ h := by linarith
  have ha₂ : (383/500 : ℝ)^2 ≤ h^2 := by nlinarith only [ha]
  have hrec : 1/h^2 ≤ 29/8-5/2*h := by
    rw [div_le_iff₀ (by nlinarith only [ha₂] : 0 < h^2)]
    linarith only [ha, sq_nonneg (h-383/500),
      mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr ha₂)]
  have hr₂ : (99/100 : ℝ)^2 ≤ r^2 := by nlinarith only [hr]
  have hneg : 0 ≤ 2-(29/8-5/2*h) := by linarith
  linarith only [hu, hbase, ha, mul_nonneg (sub_nonneg.mpr hrec) (sq_nonneg r),
    mul_nonneg (sub_nonneg.mpr hr₂) hneg]

private theorem ae_quad {r y z l b u : ℝ}
    (hn : 0 ≤ 1-r^2) (hy : 0 < y) (hd : 0 < z-r*y) (hu : z ≤ u)
    (hl : l ≤ 7*(1-r)^2+2*r) (hb : b*r ≤ 3*(1-r^2))
    (hq : ∀ t : ℝ, (7*t-l)*(u-t) ≤ b*t) :
    0 ≤ 7*(1-r)^2+2*r-7*r*y+3*((1-r^2)*y/(z-r*y)) := by
  have ht : (7*(r*y)-l)*(z-r*y) ≤ b*(r*y) ∨ 7*(r*y) ≤ l := by
    rcases le_total (7*(r*y)) l with he | he
    · exact Or.inr he
    · exact Or.inl (le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hu _)
        (sub_nonneg.mpr he)) (hq _))
  have hc : 7*r*y-l ≤ 3*((1-r^2)*y/(z-r*y)) := by
    rw [← mul_div_assoc, le_div_iff₀ hd]
    rcases ht with ht | ht
    · linarith only [ht, mul_le_mul_of_nonneg_right hb hy.le]
    · linarith only [mul_nonneg hn hy.le,
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hd.le]
  linarith only [hc, hl]

private theorem ae_penalty {r y z : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    (hy : 0 < y) (hd : 0 < z-r*y) (hz : 2*z ≤ 1+r)
    (hp : 0 < 3*(1+r)+6*z-14*r*z*(2-z)) (hr₂ : r < 99/100) :
    0 ≤ 7*(1-r)^2+2*r-7*r*y+3*((1-r^2)*y/(z-r*y)) := by
  have hn : 0 ≤ 1-r^2 := by nlinarith only [hr, hr₁]
  have hl : 13/7 ≤ 7*(1-r)^2+2*r := by linarith only [sq_nonneg (r-6/7)]
  rcases le_total r (4/5) with h | h
  · refine ae_quad (b := 27/20) (u := 9/10) hn hy hd (by linarith) hl ?_ ?_
    · nlinarith only [h, hr]
    · intro t
      linarith only [sq_nonneg (t-(7*(9/10)+13/7-27/20)/14)]
  obtain ⟨hz₁,hz₂,_⟩ := ae_small_Z h hr₁ hz hp
  rcases le_total r (19/20) with he | he
  · refine ae_quad (b := 3/10) hn hy hd hz₁ hl ?_ ?_
    · nlinarith only [he, hr]
    · intro t
      linarith only [sq_nonneg (t-(7*(1/2)+13/7-3/10)/14)]
  · refine ae_quad (b := 3/50) (l := 19/10) hn hy hd (hz₂ he) ?_ ?_ ?_
    · linarith only [he, sq_nonneg (1-r)]
    · nlinarith only [hr₂, hr]
    · intro t
      linarith only [sq_nonneg (t-(7*(3/8)+19/10-3/50)/14)]

set_option maxHeartbeats 600000 in
theorem Conjectures.EdgePublic.TypeiiRadialBoxEnvelope : (by
  classical
  exact (∀ R H J Y : ℝ, 0 < R → R < 1 → 0 < H → 0 < J → J ≤ 3/7 → H + J/3 ≤ 1 →
  let Z := min (3*(1+R)/(2*(3+7*H))) ((1+(1/H^2-2)*R^2)/2)
  let A := 1-R^2
  let C := 2*J+H
  0 < Y → Y ≤ Z →
    min (C*A/(2*R)) (R*(1-H-J/3)-J*A*Y/(Z-R*Y)) ≤ 1-(R-Y)^2-C*Y)) := by
  intro R H J Y hr hr₁ hh hj hj₁ hj₂ Z A C hy hyz
  have hz := hy.trans_le hyz
  have hz₁ : Z*(2*(3+7*H)) ≤ 3*(1+R) :=
    (le_div_iff₀ (by positivity : 0 < 2*(3+7*H))).mp (min_le_left _ _)
  have hz₂ : Z ≤ (1+(1/H^2-2)*R^2)/2 := min_le_right _ _
  have hz₃ : 2*Z ≤ 1+R := by linarith only [hz₁, mul_pos hz hh]
  have hd : 0 < Z-R*Y := by linarith only [hyz, mul_lt_mul_of_pos_right hr₁ hy]
  dsimp only [A, C]
  by_cases hc : H+2*J ≤ R*(2-Y)
  · apply min_le_of_left_le
    rw [div_le_iff₀ (by positivity : 0 < 2*R)]
    have ha : 2*Y ≤ 1-R^2+2*R*Y := by
      linarith only [mul_nonneg (sub_nonneg.mpr hr₁.le) (by linarith : 0 ≤ 1+R-2*Y)]
    linarith only [mul_nonneg (sub_nonneg.mpr hc) (by linarith : 0 ≤ 1-R^2+2*R*Y),
      mul_nonneg (mul_pos hr hy).le (sub_nonneg.mpr ha)]
  apply min_le_of_right_le
  have hcy := lt_of_not_ge hc
  have hcz : R*(2-Z) < H+6/7 := by
    linarith only [hcy, hj₁, mul_le_mul_of_nonneg_left hyz hr.le]
  have hp : 0 < 3*(1+R)+6*Z-14*R*Z*(2-Z) := by
    linarith only [hz₁, mul_lt_mul_of_pos_left hcz hz]
  have hr₂ : R < 99/100 := by
    by_contra! he
    have hu := (ae_small_Z (by linarith : 4/5 ≤ R) hr₁ hz₃ hp).2.2 he
    exact ae_limit he hu (by linarith) hcz hz₂
  let T := (1-R^2)*Y/(Z-R*Y)
  rw [mul_assoc J (1-R^2) Y, mul_div_assoc]
  change R*(1-H-J/3)-J*T ≤ _
  rcases le_total Y R with he | he
  · have hq : 0 ≤ 7*(1-R)^2+2*R-7*R*Y+3*T :=
      ae_penalty hr hr₁ hy hd hz₃ hp hr₂
    have flow : 0 ≤ (1-R)+R*(R-Y)+J*(T-5*R/3) := by
      rcases le_total T (5*R/3) with ht | ht
      · linarith only [hq, mul_nonneg (sub_nonneg.mpr hj₁) (sub_nonneg.mpr ht)]
      · exact add_nonneg (add_nonneg (sub_nonneg.mpr hr₁.le)
          (mul_nonneg hr.le (sub_nonneg.mpr he))) (mul_nonneg hj.le (sub_nonneg.mpr ht))
    linarith only [flow, mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hcy.le),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hr₁.le) hy.le) (sub_nonneg.mpr he)]
  · have hsmall : R ≤ 4/5 := by
      by_contra! h
      linarith only [he, hyz, h, (ae_small_Z h.le hr₁ hz₃ hp).1]
    have ht : 4/3*Y ≤ T := by
      apply (le_div_iff₀ hd).mpr
      have hi : 4*(Z-R*Y) ≤ 3*(1-R^2) := by
        linarith only [hz₃, sq_nonneg (1-R), mul_le_mul_of_nonneg_left he hr.le]
      linarith only [mul_le_mul_of_nonneg_right hi hy.le]
    have hsq : (R-Y)^2 ≤ (1-R)^2/4 := by
      linarith only [mul_nonneg (by linarith : 0 ≤ 1-R-2*(Y-R))
        (by linarith : 0 ≤ 1-R+2*(Y-R))]
    have hhy : H*(Y-R) ≤ 3*(1-R)/14 := by
      linarith only [hz₁, hyz, he, mul_pos hh hr, mul_le_mul_of_nonneg_left hyz hh.le]
    have hjy : J*(2*Y-R) ≤ 3/7 := by
      linarith only [hj₁, mul_le_mul_of_nonneg_left (by linarith : 2*Y-R ≤ 1) hj.le]
    linarith only [hsq, hhy, hjy, mul_le_mul_of_nonneg_left ht hj.le,
      mul_nonneg hr.le (sub_nonneg.mpr hsmall), hsmall]
