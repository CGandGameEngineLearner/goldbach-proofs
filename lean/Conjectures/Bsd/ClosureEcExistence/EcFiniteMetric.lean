import Conjectures.Bsd.ClosureEcExistence.EcMetricAt

-- Adapted from OpenAI math, Apache-2.0, commit 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- EC/FiniteMetric blob 4bf9ba13e4beb9f46385dd6cb9b3b95c5df4de0f.
-- Elementary finite absolute value and exponential bounds; PC verification pending.
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Model

variable (E : Model) (w : World)


section

variable [Mist.Ultra (World.v w)]

private lemma fm_add_le (x y : ℂ) : w.v (x+y) ≤ max (w.v x) (w.v y) := by
  simpa only [World.loss_ultra w 2,one_mul] using w.v_add x y

private lemma fm_sub_le (x y : ℂ) : w.v (x-y) ≤ max (w.v x) (w.v y) := by
  simpa only [World.loss_ultra w 2,one_mul] using w.v_sub x y

private lemma fm_scale (r : ℝ) (hr : 0 < r) (k : ℕ) (a : ℝ)
    (e : r^k * max 1 a = 1) : max 1 a = r⁻¹^k := by
  rw [inv_pow,inv_eq_one_div]
  exact (eq_div_iff (pow_ne_zero k hr.ne')).mpr (by simpa only [mul_comm] using e)

private lemma fm_xmax {P} (hp : P ≠ 0) :
    max 1 (w.v (E.T.x P)) = (E.rho w P)⁻¹^2 :=
  fm_scale (E.rho w P) (E.rho_pos w hp) 2 _ (E.rho_x w hp)

private lemma fm_ymax {P} (hp : P ≠ 0) :
    max 1 (w.v (E.T.y P)) = (E.rho w P)⁻¹^3 :=
  fm_scale (E.rho w P) (E.rho_pos w hp) 3 _ (E.rho_y w hp)

private lemma fm_mul_max_le (a b c e : ℝ) (hab : a*b ≤ e) (hac : a*c ≤ e) :
    a * max b c ≤ e := by
  rcases le_total b c with h|h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

private lemma fm_inv_cancel_le (a r e : ℝ) (hr : 0 < r)
    (h : a * r⁻¹ ≤ e) : a ≤ e * r :=
  (div_le_iff₀ hr).mp (by simpa only [div_eq_mul_inv] using h)

private lemma fm_pow_cancel (r : ℝ) (hr : r ≠ 0) (k : ℕ) :
    r^k * r⁻¹^k = 1 := by
  rw [←mul_pow,mul_inv_cancel₀ hr,one_pow]

lemma slope_norm {P Q} (hp : P ≠ 0) (hq : Q ≠ 0) (hn : P+Q ≠ 0) (eq : E.rho w P = E.rho w Q) :
    (E.rho w (P+Q))⁻¹ = max (E.rho w P)⁻¹ (w.v (E.T.slope P Q)) := by
  have r := E.rho_pos w hp
  have s := E.rho_pos w hn
  have hsr : E.rho w (P+Q) ≤ E.rho w P := by simpa only [←eq,max_self] using E.rho_ultra w P Q
  have hri : (E.rho w P)⁻¹ ≤ (E.rho w (P+Q))⁻¹ := inv_anti₀ s hsr
  have hri2 := pow_le_pow_left₀ (inv_nonneg.mpr r.le) hri 2
  have xp : w.v (E.T.x P) ≤ (E.rho w P)⁻¹^2 := (le_max_right _ _).trans_eq (E.fm_xmax w hp)
  have xq : w.v (E.T.x Q) ≤ (E.rho w P)⁻¹^2 := (le_max_right _ _).trans_eq ((E.fm_xmax w hq).trans (by rw [eq]))
  have xs : w.v (E.T.x (P+Q)) ≤ (E.rho w (P+Q))⁻¹^2 := (le_max_right _ _).trans_eq (E.fm_xmax w hn)
  have one : 1 ≤ (E.rho w P)⁻¹^2 := (le_max_left _ _).trans_eq (E.fm_xmax w hp)
  have em : E.T.slope P Q ^2 = E.T.x (P+Q) + E.T.x P + E.T.x Q := by
    linear_combination -(E.chord hp hq hn).sum
  have hm : w.v (E.T.slope P Q)^2 ≤ (E.rho w (P+Q))⁻¹^2 := by
    rw [←map_pow,em]
    exact (fm_add_le w _ _).trans (max_le
      ((fm_add_le w _ _).trans (max_le xs (xp.trans hri2))) (xq.trans hri2))
  have hslope : w.v (E.T.slope P Q) ≤ (E.rho w (P+Q))⁻¹ := by
    by_contra! h
    exact (not_lt_of_ge hm) (pow_lt_pow_left₀ h (inv_nonneg.mpr s.le) (by decide : 2 ≠ 0))
  have hh : w.v (E.T.x (P+Q)) ≤ max ((E.rho w P)⁻¹^2) (w.v (E.T.slope P Q)^2) := by
    rw [(E.chord hp hq hn).sum]
    exact (fm_sub_le w _ _).trans (max_le
      ((fm_sub_le w _ _).trans (max_le
        (by rw [map_pow]; exact le_max_right _ _) (xp.trans (le_max_left _ _))))
      (xq.trans (le_max_left _ _)))
  have H : (E.rho w (P+Q))⁻¹^2 ≤ max ((E.rho w P)⁻¹^2) (w.v (E.T.slope P Q)^2) := by
    rw [←E.fm_xmax w hn]
    exact max_le (one.trans (le_max_left _ _)) hh
  apply le_antisymm ?_ (max_le hri hslope)
  by_contra! h
  have h1 : (E.rho w P)⁻¹ < (E.rho w (P+Q))⁻¹ := (le_max_left _ _).trans_lt h
  have h2 : w.v (E.T.slope P Q) < (E.rho w (P+Q))⁻¹ := (le_max_right _ _).trans_lt h
  exact (not_lt_of_ge H) (max_lt
    (pow_lt_pow_left₀ h1 (inv_nonneg.mpr r.le) (by decide : 2 ≠ 0))
    (pow_lt_pow_left₀ h2 (w.v.nonneg _) (by decide : 2 ≠ 0)))

lemma dx_mul {P Q} (hp : P ≠ 0) (hq : Q ≠ 0) (hn : P+Q ≠ 0) (eq : E.rho w P = E.rho w Q) :
    w.v (E.T.x P - E.T.x Q) * E.rho w P ^ 3 ≤ E.rho w (P+Q) ∧
    w.v (E.T.y P + E.T.y Q) * E.rho w P ^ 4 ≤ E.rho w (P+Q) := by
  let r := E.rho w P
  let m := w.v (E.T.slope P Q)
  have hr : 0 < r := E.rho_pos w hp
  have hs := E.rho_pos w hn
  have xp : w.v (E.T.x P) ≤ r⁻¹^2 := (le_max_right _ _).trans_eq (E.fm_xmax w hp)
  have xq : w.v (E.T.x Q) ≤ r⁻¹^2 := (le_max_right _ _).trans_eq ((E.fm_xmax w hq).trans (by rw [← eq]))
  have yp : w.v (E.T.y P) ≤ r⁻¹^3 := (le_max_right _ _).trans_eq (E.fm_ymax w hp)
  have yq : w.v (E.T.y Q) ≤ r⁻¹^3 := (le_max_right _ _).trans_eq ((E.fm_ymax w hq).trans (by rw [← eq]))
  have rone : 1 ≤ r⁻¹ := by
    exact (one_le_inv₀ hr).mpr (E.rho_le_one w P)
  have one4 : 1 ≤ r⁻¹^4 := by
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one rone 4
  have hx : w.v (E.T.x P - E.T.x Q) ≤ r⁻¹^2 := (fm_sub_le w _ _).trans (max_le xp xq)
  have hy : w.v (E.T.y P + E.T.y Q) ≤ r⁻¹^3 := (fm_add_le w _ _).trans (max_le yp yq)
  have c := E.chord hp hq hn
  have es : m * w.v (E.T.x P - E.T.x Q) = w.v (E.T.y P - E.T.y Q) := by
    simpa only [m,map_mul] using congrArg w.v c.slope
  have ed : m * w.v (E.T.y P + E.T.y Q) = w.v (E.T.x P^2 + E.T.x P*E.T.x Q + E.T.x Q^2 + E.a) := by
    simpa only [m,map_mul] using congrArg w.v c.dual
  have hys : m * w.v (E.T.x P - E.T.x Q) ≤ r⁻¹^3 := es.le.trans
    ((fm_sub_le w _ _).trans (max_le yp yq))
  have h4 (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
      (ha' : a ≤ r⁻¹^2) (hb' : b ≤ r⁻¹^2) : a*b ≤ r⁻¹^4 := by
    calc
      a*b ≤ r⁻¹^2 * r⁻¹^2 := mul_le_mul ha' hb' hb (by positivity)
      _ = _ := by ring
  have ha : w.v (E.a:ℂ) ≤ 1 := Mist.Ultra.int w.v _
  have hxd : m * w.v (E.T.y P + E.T.y Q) ≤ r⁻¹^4 := by
    rw [ed]
    exact (fm_add_le w _ _).trans (max_le
      ((fm_add_le w _ _).trans (max_le
        ((fm_add_le w _ _).trans (max_le
          (by rw [map_pow,sq]; exact h4 _ _ (w.v.nonneg _) (w.v.nonneg _) xp xp)
          (by rw [map_mul]; exact h4 _ _ (w.v.nonneg _) (w.v.nonneg _) xp xq)))
        (by rw [map_pow,sq]; exact h4 _ _ (w.v.nonneg _) (w.v.nonneg _) xq xq)))
      (ha.trans one4))
  have mx : (E.rho w (P+Q))⁻¹ = max r⁻¹ m := E.slope_norm w hp hq hn eq
  have pair (a : ℝ) (k : ℕ) (h : a ≤ r⁻¹^k) (hm : m*a ≤ r⁻¹^(k+1)) :
      a*r^(k+1) ≤ E.rho w (P+Q) := by
    rw [← one_mul (E.rho w (P+Q))]; apply fm_inv_cancel_le _ _ _ hs
    rw [mx]
    apply fm_mul_max_le
    · calc
        a*r^(k+1)*r⁻¹ = a*r^k := by rw [pow_succ]; field_simp [hr.ne']
        _ ≤ r⁻¹^k * r^k := mul_le_mul_of_nonneg_right h (by positivity)
        _ = 1 := by rw [mul_comm,fm_pow_cancel r hr.ne' k]
    · calc
        a*r^(k+1)*m = (m*a)*r^(k+1) := by ring
        _ ≤ r⁻¹^(k+1)*r^(k+1) := mul_le_mul_of_nonneg_right hm (by positivity)
        _ = 1 := by rw [mul_comm,fm_pow_cancel r hr.ne' (k+1)]
  exact ⟨pair _ 2 hx hys,pair _ 3 hy hxd⟩

private lemma fm_rho_add_right {P Q : Pt} (h : E.rho w P < E.rho w Q) : E.rho w (P+Q) = E.rho w Q := by
  have upper := E.rho_ultra w P Q
  rw [max_eq_right h.le] at upper
  have lower := E.rho_ultra w (-P) (P+Q)
  rw [neg_add_cancel_left,rho_neg] at lower
  exact le_antisymm upper (by
    rcases le_total (E.rho w P) (E.rho w (P+Q)) with hh|hh
    · simpa only [max_eq_right hh] using lower
    · rw [max_eq_left hh] at lower
      exact (not_lt_of_ge lower h).elim)

lemma chordal_upper {P Q} (hp : P ≠ 0) (hq : Q ≠ 0) (h1 : P+Q ≠ 0) (h2 : P-Q ≠ 0) :
    w.v (E.T.x P - E.T.x Q) * E.rho w P ^ 2 * E.rho w Q ^ 2 ≤ E.rho w (P+Q) * E.rho w (P-Q) := by
  have ltcase (P Q : Pt) (hp : P ≠ 0) (hq : Q ≠ 0) (h : E.rho w P < E.rho w Q) :
      w.v (E.T.x P - E.T.x Q) * E.rho w P ^ 2 * E.rho w Q ^ 2 ≤ E.rho w (P+Q) * E.rho w (P-Q) := by
    have hn : E.rho w (P-Q) = E.rho w Q := by
      simpa [←sub_eq_add_neg] using E.fm_rho_add_right w (P := P) (Q := -Q)
        (by simpa using h)
    rw [E.fm_rho_add_right w h,hn]
    have hi := inv_anti₀ (E.rho_pos w hp) h.le
    have hi2 := pow_le_pow_left₀ (inv_nonneg.mpr (E.rho_nonneg w Q)) hi 2
    have hx : w.v (E.T.x P - E.T.x Q) ≤ (E.rho w P)⁻¹^2 := (fm_sub_le w _ _).trans
      (max_le ((le_max_right _ _).trans_eq (E.fm_xmax w hp))
        (((le_max_right _ _).trans_eq (E.fm_xmax w hq)).trans hi2))
    calc
      _ ≤ ((E.rho w P)⁻¹^2 * E.rho w P^2) * E.rho w Q^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx (by positivity)) (by positivity)
      _ = _ := by rw [mul_comm ((E.rho w P)⁻¹^2),fm_pow_cancel (E.rho w P) (E.rho_pos w hp).ne' 2,one_mul]; ring
  rcases lt_trichotomy (E.rho w P) (E.rho w Q) with h|eq|h
  · exact ltcase P Q hp hq h
  · let r := E.rho w P
    have hr : 0 < r := E.rho_pos w hp
    have hs := E.rho_pos w h1
    have h2' : P + -Q ≠ 0 := by rwa [←sub_eq_add_neg]
    obtain ⟨dx,dy⟩ := E.dx_mul w hp (neg_ne_zero.mpr hq) h2' (by simpa)
    rw [Theta.x_neg,←sub_eq_add_neg] at dx
    rw [Theta.y_neg,←sub_eq_add_neg,←sub_eq_add_neg] at dy
    have es : w.v (E.T.slope P Q)*w.v (E.T.x P-E.T.x Q) = w.v (E.T.y P-E.T.y Q) := by
      simpa only [map_mul] using congrArg w.v (E.chord hp hq h1).slope
    have hA : (w.v (E.T.x P-E.T.x Q)*r^4) * (E.rho w (P+Q))⁻¹ ≤ E.rho w (P-Q) := by
      rw [E.slope_norm w hp hq h1 eq]
      apply fm_mul_max_le
      · calc
          _ = w.v (E.T.x P-E.T.x Q)*r^3 := by change _ * r⁻¹ = _; field_simp [hr.ne']
          _ ≤ _ := dx
      · calc
          _ = (w.v (E.T.slope P Q)*w.v (E.T.x P-E.T.x Q))*r^4 := by ring
          _ ≤ _ := by rw [es]; exact dy
    calc
      _ = w.v (E.T.x P-E.T.x Q)*r^4 := by
        change w.v (E.T.x P-E.T.x Q)*E.rho w P^2*E.rho w Q^2 = w.v (E.T.x P-E.T.x Q)*E.rho w P^4
        rw [←eq]; ring
      _ ≤ _ := by simpa only [mul_comm] using fm_inv_cancel_le _ _ _ hs hA
  · have hh := ltcase Q P hq hp h
    rw [←neg_sub (E.T.x P),w.v.map_neg,add_comm Q P,E.rho_sub_swap w Q P] at hh
    calc
      _ = w.v (E.T.x P-E.T.x Q)*E.rho w Q^2*E.rho w P^2 := by ring
      _ ≤ _ := hh

/-- The normalized Jacobian, which gives the doubling correction. -/
def correction (P) :=
  max (w.v (3*E.T.x P^2+E.a) * E.rho w P ^ 4) (w.v (2 * E.T.y P) * E.rho w P ^ 3)

private lemma fm_v_three (P : Pt) (hp : P ≠ 0) :
    w.v (3*E.T.x P^2+E.a) ≤ (E.rho w P)⁻¹^4 := by
  let r := E.rho w P
  have hr : 0 < r := E.rho_pos w hp
  have xp : w.v (E.T.x P) ≤ r⁻¹^2 := (le_max_right _ _).trans_eq (E.fm_xmax w hp)
  have rone : 1 ≤ r⁻¹ := (one_le_inv₀ hr).mpr (E.rho_le_one w P)
  have one4 : 1 ≤ r⁻¹^4 := by
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one rone 4
  have h3 : w.v (3:ℂ) ≤ 1 := Mist.Ultra.num w.v 3
  have ha : w.v (E.a:ℂ) ≤ 1 := Mist.Ultra.int w.v _
  have hx : w.v (3*E.T.x P^2) ≤ r⁻¹^4 := by
    rw [map_mul,map_pow]
    calc
      _ ≤ 1 * (r⁻¹^2)^2 := mul_le_mul h3
        (pow_le_pow_left₀ (w.v.nonneg _) xp 2) (by positivity) zero_le_one
      _ = _ := by ring
  exact (fm_add_le w _ _).trans (max_le hx (ha.trans one4))

private lemma fm_v_two (P : Pt) (hp : P ≠ 0) :
    w.v (2*E.T.y P) ≤ (E.rho w P)⁻¹^3 := by
  have h2 : w.v (2:ℂ) ≤ 1 := Mist.Ultra.num w.v 2
  rw [map_mul]
  calc
    _ ≤ 1 * ((E.rho w P)⁻¹^3) := mul_le_mul h2
      ((le_max_right _ _).trans_eq (E.fm_ymax w hp)) (w.v.nonneg _) zero_le_one
    _ = _ := one_mul _

lemma correction_upper {P} (hp : P ≠ 0) : E.correction w P ≤ 1 := by
  unfold correction
  refine max_le ?_ ?_
  · calc
      _ ≤ (E.rho w P)⁻¹^4 * E.rho w P^4 := mul_le_mul_of_nonneg_right (E.fm_v_three w P hp) (by positivity)
      _ = 1 := by rw [mul_comm,fm_pow_cancel _ (E.rho_pos w hp).ne' 4]
  · calc
      _ ≤ (E.rho w P)⁻¹^3 * E.rho w P^3 := mul_le_mul_of_nonneg_right (E.fm_v_two w P hp) (pow_nonneg (E.rho_nonneg w P) 3)
      _ = 1 := by rw [mul_comm,fm_pow_cancel _ (E.rho_pos w hp).ne' 3]

private lemma fm_add_eq_left {x y : ℂ} (h : w.v y < w.v x) :
    w.v (x+y) = w.v x := by
  have u := fm_add_le w x y
  rw [max_eq_left h.le] at u
  have l := fm_sub_le w (x+y) y
  rw [add_sub_cancel_right] at l
  exact le_antisymm u (by
    rcases le_total (w.v y) (w.v (x+y)) with hh|hh
    · simpa only [max_eq_left hh] using l
    · rw [max_eq_right hh] at l
      exact (not_lt_of_ge l h).elim)

lemma correction_exact {P} (hp : P ≠ 0) (small : E.rho w P < 1) : E.correction w P = 1 := by
  have hr := E.rho_pos w hp
  have ri : 1 < (E.rho w P)⁻¹ := (one_lt_inv₀ hr).mpr small
  have one2 : 1 < (E.rho w P)⁻¹^2 := by
    simpa only [one_pow] using pow_lt_pow_left₀ ri zero_le_one (by decide : 2 ≠ 0)
  have one3 : 1 < (E.rho w P)⁻¹^3 := by
    simpa only [one_pow] using pow_lt_pow_left₀ ri zero_le_one (by decide : 3 ≠ 0)
  have one4 : 1 < (E.rho w P)⁻¹^4 := by
    simpa only [one_pow] using pow_lt_pow_left₀ ri zero_le_one (by decide : 4 ≠ 0)
  have hx : w.v (E.T.x P) = (E.rho w P)⁻¹^2 := by
    have e := E.fm_xmax w hp
    rcases le_total 1 (w.v (E.T.x P)) with h|h
    · rwa [max_eq_right h] at e
    · rw [max_eq_left h] at e
      exact (ne_of_lt one2 e).elim
  have hy : w.v (E.T.y P) = (E.rho w P)⁻¹^3 := by
    have e := E.fm_ymax w hp
    rcases le_total 1 (w.v (E.T.y P)) with h|h
    · rwa [max_eq_right h] at e
    · rw [max_eq_left h] at e
      exact (ne_of_lt one3 e).elim
  have h2 : w.v (2:ℂ) ≤ 1 := Mist.Ultra.num w.v 2
  have h3 : w.v (3:ℂ) ≤ 1 := Mist.Ultra.num w.v 3
  apply le_antisymm (E.correction_upper w hp)
  unfold correction
  rcases eq_or_lt_of_le h2 with h2|h2
  · have hh : w.v (2*E.T.y P)*E.rho w P^3 = 1 := by
      rw [map_mul,h2,one_mul,hy,mul_comm,fm_pow_cancel _ hr.ne' 3]
    exact hh.ge.trans (le_max_right _ _)
  · have he := fm_sub_le w (3:ℂ) 2
    rw [show (3:ℂ)-2=1 by norm_num,map_one] at he
    have h3' : w.v (3:ℂ) = 1 := le_antisymm h3 (by
      rcases le_total (w.v (2:ℂ)) (w.v (3:ℂ)) with h|h
      · simpa only [max_eq_left h] using he
      · rw [max_eq_right h] at he
        exact (not_lt_of_ge he h2).elim)
    have hvx : w.v (3*E.T.x P^2) = (E.rho w P)⁻¹^4 := by rw [map_mul,map_pow,h3',one_mul,hx]; ring
    have ha : w.v (E.a:ℂ) ≤ 1 := Mist.Ultra.int w.v _
    have hv : w.v (E.a:ℂ) < w.v (3*E.T.x P^2) := by rw [hvx]; exact ha.trans_lt one4
    have h := fm_add_eq_left w hv
    have hh : w.v (3*E.T.x P^2+E.a) * E.rho w P^4 = 1 := by
      rw [h,hvx,mul_comm,fm_pow_cancel _ hr.ne' 4]
    exact hh.ge.trans (le_max_left _ _)

lemma correction_lower {P} (hp : P ≠ 0) : w.v ((discriminant E.a E.b):ℂ) ≤ E.correction w P := by
  rcases lt_or_eq_of_le (E.rho_le_one w P) with small|big
  · rw [E.correction_exact w hp small]
    exact Mist.Ultra.int w.v _
  · have hc := E.correction_upper w hp
    have hnon : 0 ≤ E.correction w P := by
      unfold correction
      exact (mul_nonneg (w.v.nonneg _) (pow_nonneg (E.rho_nonneg w P) 4)).trans (le_max_left _ _)
    have hj := E.jac w big
    have he : E.correction w P =
        max (w.v (3*E.T.x P^2+E.a)) (w.v (2*E.T.y P)) := by simp only [correction,big,one_pow,mul_one]
    rw [←he] at hj
    exact hj.trans (by nlinarith [mul_nonneg hnon (sub_nonneg.mpr hc)])

lemma correction_of_ne {P} (hp : P ≠ 0) (hn : P+P ≠ 0) :
    E.correction w P * E.rho w (P+P) = w.v (2 * E.T.y P) * E.rho w P ^ 4 := by
  have dual : E.T.slope P P * (2 * E.T.y P) = 3*E.T.x P^2 + E.a := by
    linear_combination (E.chord hp hp hn).dual
  have ed := congrArg w.v dual
  rw [map_mul] at ed
  let a := w.v (2*E.T.y P)*E.rho w P^4
  let r := E.rho w P
  have hr : 0 < r := E.rho_pos w hp
  have ha : 0 ≤ a := mul_nonneg (w.v.nonneg _) (pow_nonneg hr.le 4)
  have hs := E.rho_pos w hn
  have eq : E.correction w P = a * max r⁻¹ (w.v (E.T.slope P P)) := by
    unfold correction
    rw [←ed]
    have ex : w.v (E.T.slope P P)*w.v (2*E.T.y P)*E.rho w P^4 = a*w.v (E.T.slope P P) := by unfold a; ring
    have ey : w.v (2*E.T.y P)*E.rho w P^3 = a*r⁻¹ := by unfold a r; field_simp [hr.ne']
    rw [ex,ey,←mul_max_of_nonneg _ _ ha,max_comm]
  rw [eq,←E.slope_norm w hp hp hn rfl,mul_assoc,inv_mul_cancel₀ hs.ne',mul_one]

end

def raw (P : Pt) := Real.log (w.v (E.T.sigma P.up) / E.rho w P)

@[simp] lemma raw_zero : E.raw w 0 = 0 := by simp [raw]

@[simp] lemma raw_neg (P) : E.raw w (-P) = E.raw w P := by
  rw [raw,E.v_sigma_congr w (show pr (-P).up = pr (-P.up) by simp),Theta.sigma_neg]
  simp [raw]

lemma sigma_raw {P : Pt} {z} (hz : pr z = P) :
    w.v (E.T.sigma z) = E.rho w P * Real.exp (E.raw w P) := by
  rw [raw, E.v_sigma_congr w ((pr_up P).trans hz.symm)]
  rcases eq_or_ne P 0 with rfl|hp
  · rw [(E.T.sigma_eq_zero _).mpr hz,map_zero,rho_zero,zero_mul]
  · have hn : E.T.sigma z ≠ 0 := by rw [Ne,Theta.sigma_eq_zero,hz]; exact hp
    have hpos : 0 < w.v (E.T.sigma z) :=
      lt_of_le_of_ne (w.v.nonneg _) (Ne.symm (fun h ↦ hn ((w.v.eq_zero).mp h)))
    rw [Real.exp_log (div_pos hpos (E.rho_pos w hp))]
    field_simp [(E.rho_pos w hp).ne']


section

variable [Mist.Ultra (World.v w)]

lemma raw_double {P} (hp : P ≠ 0) :
    Real.exp (E.raw w (P+P) - 4*E.raw w P) = E.correction w P := by
  have s := E.sigma_raw w (pr_up P)
  have hz : pr (P.up+P.up) = P+P := by simp
  rw [Real.exp_sub,show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.exp_nat_mul]
  apply (div_eq_iff (pow_ne_zero 4 (Real.exp_pos _).ne')).mpr
  rcases ne_or_eq (P+P) 0 with hn|h
  · have q := E.sigma_raw w hz
    rw [Theta.sigma_double,pr_up,map_mul,show (-2:ℂ)*E.T.y P = -(2*E.T.y P) by ring,
      w.v.map_neg,map_pow,s] at q
    have hc := E.correction_of_ne w hp hn
    apply mul_left_cancel₀ (E.rho_pos w hn).ne'
    calc
      _ = w.v (2*E.T.y P)*(E.rho w P*Real.exp (E.raw w P))^4 := q.symm
      _ = (w.v (2*E.T.y P)*E.rho w P^4)*Real.exp (E.raw w P)^4 := by ring
      _ = _ := by rw [←hc]; ring
  · have q := w.v_eps (hz.trans h)
    rw [E.T.eps_double (by simpa) (by simpa),pr_up,E.fits.A,map_mul,w.v.map_neg,map_pow,s] at q
    rw [h,raw_zero,Real.exp_zero,correction,(E.T.y_eq_zero _).mpr h,mul_zero,map_zero,zero_mul]
    have hc : 0 ≤ w.v (3*E.T.x P^2+E.a)*E.rho w P^4 :=
      mul_nonneg (w.v.nonneg _) (pow_nonneg (E.rho_nonneg w P) 4)
    rw [max_eq_left hc]
    calc
      _ = w.v (3*E.T.x P^2+E.a)*(E.rho w P*Real.exp (E.raw w P))^4 := q.symm
      _ = _ := by ring

lemma raw_le_double (P) : E.raw w (P+P) ≤ 4*E.raw w P := by
  rcases eq_or_ne P 0 with rfl|ne
  · simp
  have h : Real.exp (E.raw w (P+P)-4*E.raw w P) ≤ Real.exp 0 := by
    rw [E.raw_double w ne,Real.exp_zero]
    exact E.correction_upper w ne
  have hh := Real.exp_le_exp.mp h
  linarith

lemma raw_add (P Q) : E.raw w (P+Q) + E.raw w (P-Q) ≤ 2*(E.raw w P + E.raw w Q) := by
  rcases eq_or_ne P 0 with rfl|hp
  · simp; linarith
  rcases eq_or_ne Q 0 with rfl|hq
  · simp; linarith
  rcases eq_or_ne (P+Q) 0 with h|h1
  · rw [h, eq_neg_of_add_eq_zero_right h, sub_neg_eq_add, raw_zero, raw_neg]
    linarith [E.raw_le_double w P]
  rcases eq_or_ne (P-Q) 0 with h|h2
  · rw [h, sub_eq_zero.mp h,raw_zero]
    linarith [E.raw_le_double w Q]
  have a := congrArg w.v (E.T.add_sigma' (u := P.up) (v := Q.up) (by simpa) (by simpa))
  rw [map_mul, map_mul w.v _ (_-_),map_mul w.v (_^_), map_pow, map_pow,
    E.sigma_raw w (pr_up P),E.sigma_raw w (pr_up Q),
    E.sigma_raw w (show pr (P.up+Q.up) = P+Q by simp),
    E.sigma_raw w (show pr (P.up-Q.up) = P-Q by simp),
    pr_up,pr_up,←neg_sub (E.T.x P),AbsoluteValue.map_neg] at a
  have ch := E.chordal_upper w hp hq h1 h2
  have hh : E.rho w (P+Q) * E.rho w (P-Q) * (Real.exp (E.raw w (P+Q))*Real.exp (E.raw w (P-Q))) ≤
      E.rho w (P+Q) * E.rho w (P-Q) * (Real.exp (E.raw w P)^2 * Real.exp (E.raw w Q)^2) := by
    calc
      _ = (E.rho w (P+Q) * Real.exp (E.raw w (P+Q))) * (E.rho w (P-Q) * Real.exp (E.raw w (P-Q))) := by ring
      _ = (E.rho w P * Real.exp (E.raw w P))^2 * (E.rho w Q * Real.exp (E.raw w Q))^2 * w.v (E.T.x P-E.T.x Q) := a
      _ = (w.v (E.T.x P-E.T.x Q) * E.rho w P^2 * E.rho w Q^2) *
          (Real.exp (E.raw w P)^2 * Real.exp (E.raw w Q)^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ch (by positivity)
  have he := le_of_mul_le_mul_left hh (mul_pos (E.rho_pos w h1) (E.rho_pos w h2))
  have e : Real.exp (E.raw w (P+Q)+E.raw w (P-Q)) ≤ Real.exp (2*(E.raw w P+E.raw w Q)) := by
    rw [Real.exp_add,show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_add,mul_pow]
    exact he
  exact Real.exp_le_exp.mp e

omit [Mist.Ultra w.v] in
lemma exact_or (P) (hex : E.ExactAt w P) : E.rho w P < 1 ∨ w.v ((discriminant E.a E.b):ℂ) = 1 := by
  cases w with
  | inf => exact hex.elim
  | fin => exact hex.elim (fun h ↦ .inr (Good.unit h _)) Or.inl

lemma finite_metric : ∃ q D, E.MetricAt w (|((discriminant E.a E.b):ℝ)|^2) q D := by
  let safe (P) := E.rho w P < 1 ∨ w.v ((discriminant E.a E.b):ℂ) = 1
  obtain ⟨one,low,-⟩ := w.v_int_both _ E.disc_ne
  have stable (P) : safe P → safe (P+P) := by
    intro h
    rcases h with h|h
    · left
      have e := E.rho_ultra w P P
      rw [max_self] at e
      exact e.trans_lt h
    · exact Or.inr h
  have sharp (P) (hs : safe P) : E.raw w (P+P) = 4*E.raw w P := by
    rcases eq_or_ne P 0 with rfl|hp
    · simp
    have corr : E.correction w P = 1 := hs.elim (E.correction_exact w hp)
      (fun h ↦ le_antisymm (E.correction_upper w hp) (h.ge.trans (E.correction_lower w hp)))
    have he := E.raw_double w hp
    rw [corr,←Real.exp_zero] at he
    have e := Real.exp_injective he
    linarith
  have blog : 0 ≤ Real.log |((discriminant E.a E.b):ℝ)| := Real.log_nonneg one
  have lo (P) : 4*E.raw w P - Real.log |((discriminant E.a E.b):ℝ)| ≤ E.raw w (P+P) := by
    rcases eq_or_ne P 0 with rfl|hp
    · simp only [zero_add,raw_zero,mul_zero]; linarith
    have ha : 0 < |((discriminant E.a E.b):ℝ)| := zero_lt_one.trans_le one
    have h : Real.exp (- Real.log |((discriminant E.a E.b):ℝ)|) ≤ Real.exp (E.raw w (P+P)-4*E.raw w P) := by
      rw [Real.exp_neg,Real.exp_log ha,E.raw_double w hp]
      exact low.trans (E.correction_lower w hp)
    have he := Real.exp_le_exp.mp h
    linarith
  obtain ⟨q,quad,b,ex⟩ := Quadratic.exists_of_upper (E.raw_zero w) (E.raw_add w)
    safe stable sharp _ lo
  have ha : 0 < |((discriminant E.a E.b):ℝ)| := zero_lt_one.trans_le one
  have hs : 1 ≤ |((discriminant E.a E.b):ℝ)|^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr one) (abs_nonneg ((discriminant E.a E.b):ℝ))]
  have loexp (P : Pt) : 1 ≤ Real.exp (E.raw w P-q P) := by
    rw [←Real.exp_zero]
    exact Real.exp_le_exp.mpr (sub_nonneg.mpr (b P).2)
  have hiexp (P : Pt) : Real.exp (E.raw w P-q P) ≤ |((discriminant E.a E.b):ℝ)| := by
    rw [←Real.exp_log ha]
    exact Real.exp_le_exp.mpr (by linarith [(b P).1])
  refine ⟨q,fun P ↦ E.rho w P * Real.exp (E.raw w P-q P),hs,quad,?_,?_,?_,?_,?_⟩
  · intro z
    rw [E.sigma_raw w (z := z) rfl,mul_assoc,←Real.exp_add,sub_add_cancel]
  · intro P
    have hd := E.rho_nonneg w P
    calc
      _ = 1*E.rho w P := by ring
      _ ≤ |((discriminant E.a E.b):ℝ)|^2 * (E.rho w P * Real.exp (E.raw w P-q P)) := by
        apply mul_le_mul hs _ hd (zero_le_one.trans hs)
        rw [mul_comm]
        exact le_mul_of_one_le_left hd (loexp P)
  · intro P
    calc
      _ ≤ E.rho w P * |((discriminant E.a E.b):ℝ)| := mul_le_mul_of_nonneg_left (hiexp P) (E.rho_nonneg w P)
      _ ≤ _ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg (sub_nonneg.mpr one) (abs_nonneg ((discriminant E.a E.b):ℝ))])
          (E.rho_nonneg w P)
  · intro P hp
    rw [Set.mem_Icc]
    have e : (E.rho w P * Real.exp (E.raw w P-q P))^2 * max 1 (w.v (E.T.x P)) =
        Real.exp (E.raw w P-q P)^2 := by
      rw [mul_pow,mul_right_comm,E.rho_x w hp,one_mul]
    rw [e]
    constructor
    · exact ((div_le_one (show 0 < |((discriminant E.a E.b):ℝ)|^2 by positivity)).mpr hs).trans
        (by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one (loexp P) 2)
    · exact pow_le_pow_left₀ (Real.exp_pos _).le (hiexp P) 2
  · intro P hex
    rw [ex P (E.exact_or w P hex),sub_self,Real.exp_zero,mul_one]

end

end OAI.NumberTheory.RankCircuits.EC.Model
