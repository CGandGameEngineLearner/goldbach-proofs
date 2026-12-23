import Conjectures.Bsd.ClosureEcExistence.EcMetricCore

-- Adapted from OpenAI math, Apache-2.0, commit 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- EC/Metric blob 309ae748336ed28237599d75fed2160166a5556a.
-- Elementary coordinate estimates and exponential cancellation; PC verification pending.
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Geo

variable (E : Geo) (w : World)

lemma chordal {P Q} (hp : P ≠ 0) (hq : Q ≠ 0) :
    E.delta w P ^ 2 * E.delta w Q ^ 2 * w.v (E.T.x P - E.T.x Q) =
    E.delta w (P+Q) * E.delta w (P-Q) := by
  obtain ⟨z,rfl⟩ := pr_surjective P
  obtain ⟨u,rfl⟩ := pr_surjective Q
  have e := congrArg w.v (E.T.add_sigma' hp hq)
  rw [map_mul,map_mul,map_mul,map_pow,map_pow,metric,metric,metric,metric,map_add,map_sub,
    ←neg_sub (E.T.x (pr z)),w.v.map_neg] at e
  have he : Real.exp (E.logN w (pr z+pr u)) * Real.exp (E.logN w (pr z-pr u)) =
      Real.exp (E.logN w (pr z))^2 * Real.exp (E.logN w (pr u))^2 := by
    rw [←Real.exp_add,E.quadratic w (pr z) (pr u),two_mul,Real.exp_add,Real.exp_add]
    ring
  apply mul_right_cancel₀ (show Real.exp (E.logN w (pr z))^2 *
      Real.exp (E.logN w (pr u))^2 ≠ 0 by positivity)
  calc
    _ = (E.delta w (pr z) * Real.exp (E.logN w (pr z)))^2 *
        (E.delta w (pr u) * Real.exp (E.logN w (pr u)))^2 *
        w.v (E.T.x (pr z) - E.T.x (pr u)) := by ring
    _ = (E.delta w (pr z+pr u) * Real.exp (E.logN w (pr z+pr u))) *
        (E.delta w (pr z-pr u) * Real.exp (E.logN w (pr z-pr u))) := e.symm
    _ = E.delta w (pr z+pr u) * E.delta w (pr z-pr u) *
        (Real.exp (E.logN w (pr z+pr u)) * Real.exp (E.logN w (pr z-pr u))) := by ring
    _ = _ := by rw [he]

lemma v_psi (z u) : w.v (E.T.psi z u) =
    E.delta w (pr u + pr z) * Real.exp (E.logN w (pr u + pr z)) := by
  rw [Theta.psi,map_mul,World.v_phase,mul_one,metric,map_add]

lemma v_coeff :
    w.v (E.a:ℂ) ≤ E.slack w ∧ w.v (E.b:ℂ) ≤ E.slack w := by
  cases w with
  | fin e =>
    simp only [World.v_int_fin]
    exact ⟨(IsUltrametricDist.norm_intCast_le_one _ E.a).trans (E.one_le_slack (.fin e)),
      (IsUltrametricDist.norm_intCast_le_one _ E.b).trans (E.one_le_slack (.fin e))⟩
  | inf g =>
    rw [slack_inf,World.inf_int,World.inf_int]
    have h : |(E.a:ℝ)|+|(E.b:ℝ)| ≤ E.Cgeo := by
      simpa using Nat.cast_le (α := ℝ) |>.mpr E.coeff
    exact ⟨(show |(E.a:ℝ)| ≤ E.Cgeo by linarith [abs_nonneg (E.b:ℝ)]).trans
      (le_max_right _ _),
      (show |(E.b:ℝ)| ≤ E.Cgeo by linarith [abs_nonneg (E.a:ℝ)]).trans
      (le_max_right _ _)⟩

private lemma v_add_three (x y z : ℂ) :
    w.v (x+y+z) ≤ E.slack w ^ 2 * max (max (w.v x) (w.v y)) (w.v z) := by
  let s := E.slack w
  let M := max (max (w.v x) (w.v y)) (w.v z)
  have hs : 1 ≤ s := E.one_le_slack w
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  have m0 : 0 ≤ M :=
    (w.v.nonneg x).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hl : w.loss 2 ≤ s := (E.slack_basic w).2
  have hab : w.v (x+y) ≤ s*M :=
    (w.v_add x y).trans (mul_le_mul hl (le_max_left _ _)
      ((w.v.nonneg x).trans (le_max_left _ _)) hs0)
  have hc : w.v z ≤ s*M :=
    (show w.v z ≤ M from le_max_right _ _).trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr hs) m0])
  calc
    _ ≤ w.loss 2 * max (w.v (x+y)) (w.v z) := w.v_add (x+y) z
    _ ≤ s*(s*M) := mul_le_mul hl (max_le hab hc)
      ((w.v.nonneg (x+y)).trans (le_max_left _ _)) hs0
    _ = _ := by dsimp [s,M]; ring

lemma delta_xy (P) :
    E.delta w P ^ 2 * w.v (E.T.x P) ≤ E.slack w ∧
    E.delta w P ^ 3 * w.v (E.T.y P) ≤ E.slack w ^ 5 := by
  rcases eq_or_ne P 0 with rfl|hp
  · simp only [E.delta_zero,zero_pow (by decide : 2 ≠ 0),zero_pow (by decide : 3 ≠ 0),zero_mul]
    exact ⟨zero_le_one.trans (E.one_le_slack w),pow_nonneg (zero_le_one.trans (E.one_le_slack w)) _⟩
  let d := E.delta w P
  let s := E.slack w
  let x := w.v (E.T.x P)
  let y := w.v (E.T.y P)
  let a := w.v (E.a:ℂ)
  let b := w.v (E.b:ℂ)
  have hd0 : 0 ≤ d := E.delta_nonneg w P
  have hdpos : 0 < d := E.delta_pos w hp
  have hs : 1 ≤ s := E.one_le_slack w
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  have hx0 : 0 ≤ x := w.v.nonneg _
  have hy0 : 0 ≤ y := w.v.nonneg _
  have ha0 : 0 ≤ a := w.v.nonneg _
  have hd : d ≤ s := E.delta_le w P
  have hdx : d^2*x ≤ s :=
    (mul_le_mul_of_nonneg_left (le_max_right 1 x) (sq_nonneg d)).trans (E.delta_x w hp).1
  have hva : a ≤ s := (E.v_coeff w).1
  have hvb : b ≤ s := (E.v_coeff w).2
  let M := max (max (x^3) (a*x)) b
  have he : y^2 = w.v (E.T.x P ^ 3 + (E.a:ℂ)*E.T.x P + (E.b:ℂ)) := by
    change w.v (E.T.y P)^2 = _
    rw [←map_pow]
    exact congrArg w.v (show _ = _ from E.on hp)
  have hy : y^2 ≤ s^2*M := he.le.trans (by
    have h3 := v_add_three E w (E.T.x P ^ 3) ((E.a:ℂ)*E.T.x P) (E.b:ℂ)
    rw [map_pow, map_mul] at h3
    exact h3)
  have hM : d^6*M ≤ s^7 := by
    rw [mul_comm]
    apply (le_div_iff₀ (pow_pos hdpos 6)).mp
    refine max_le (max_le ?_ ?_) ?_
    · apply (le_div_iff₀ (pow_pos hdpos 6)).mpr
      calc
        x^3*d^6 = (d^2*x)^3 := by ring
        _ ≤ s^3 := pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) hx0) hdx _
        _ ≤ s^7 := pow_le_pow_right₀ hs (by decide)
    · apply (le_div_iff₀ (pow_pos hdpos 6)).mpr
      have h1 : d^4*a ≤ s^4*s :=
        mul_le_mul (pow_le_pow_left₀ hd0 hd _) hva ha0 (pow_nonneg hs0 _)
      calc
        (a*x)*d^6 = (d^4*a)*(d^2*x) := by ring
        _ ≤ (s^4*s)*s := mul_le_mul h1 hdx
          (mul_nonneg (sq_nonneg _) hx0) (mul_nonneg (pow_nonneg hs0 _) hs0)
        _ = s^6 := by ring
        _ ≤ s^7 := pow_le_pow_right₀ hs (by decide)
    · apply (le_div_iff₀ (pow_pos hdpos 6)).mpr
      calc
        b*d^6 ≤ s*s^6 :=
          mul_le_mul hvb (pow_le_pow_left₀ hd0 hd _) (pow_nonneg hd0 _) hs0
        _ = s^7 := by ring
  have hsq : (d^3*y)^2 ≤ (s^5)^2 := calc
    _ = d^6*y^2 := by ring
    _ ≤ d^6*(s^2*M) := mul_le_mul_of_nonneg_left hy (pow_nonneg hd0 _)
    _ = s^2*(d^6*M) := by ring
    _ ≤ s^2*s^7 := mul_le_mul_of_nonneg_left hM (sq_nonneg _)
    _ = s^9 := by ring
    _ ≤ s^10 := pow_le_pow_right₀ hs (by decide)
    _ = _ := by ring
  exact ⟨hdx,le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (pow_nonneg hs0 5) hsq⟩

lemma slope_three {P Q} (hp : P ≠ 0) (hq : Q ≠ 0) (hne : P+Q ≠ 0)
    {r} (p : 0 ≤ r) (a : r ≤ E.delta w P) (b : r ≤ E.delta w Q)
    (c : r ≤ E.delta w (P+Q)) :
    w.v (E.T.slope P Q) * r ≤ E.slack w ^ 2 := by
  let s := E.slack w
  have hs : 1 ≤ s := E.one_le_slack w
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  rcases eq_or_ne r 0 with rfl|hr
  · rw [mul_zero]
    exact pow_nonneg hs0 _
  have rpos : 0 < r := lt_of_le_of_ne p (Ne.symm hr)
  have e : E.T.slope P Q ^ 2 = E.T.x (P+Q) + E.T.x P + E.T.x Q := by
    rw [(E.chord hp hq hne).sum]; ring
  let m := w.v (E.T.slope P Q)
  let x := w.v (E.T.x (P+Q))
  let y := w.v (E.T.x P)
  let z := w.v (E.T.x Q)
  let M := max (max x y) z
  have hV : m^2 ≤ s^2*M := by
    change w.v (E.T.slope P Q)^2 ≤ _
    rw [←map_pow,e]
    exact v_add_three E w _ _ _
  have hU (U : Pt) (h : r ≤ E.delta w U) : r^2 * w.v (E.T.x U) ≤ s :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p h 2) (w.v.nonneg _)).trans (E.delta_xy w U).1
  have hM : r^2*M ≤ s := by
    rw [mul_comm]
    apply (le_div_iff₀ (pow_pos rpos 2)).mp
    refine max_le (max_le ?_ ?_) ?_
    · exact (le_div_iff₀ (pow_pos rpos 2)).mpr (by simpa only [mul_comm] using hU (P+Q) c)
    · exact (le_div_iff₀ (pow_pos rpos 2)).mpr (by simpa only [mul_comm] using hU P a)
    · exact (le_div_iff₀ (pow_pos rpos 2)).mpr (by simpa only [mul_comm] using hU Q b)
  have hsq : (m*r)^2 ≤ (s^2)^2 := calc
    _ = r^2*m^2 := by ring
    _ ≤ r^2*(s^2*M) := mul_le_mul_of_nonneg_left hV (sq_nonneg _)
    _ = s^2*(r^2*M) := by ring
    _ ≤ s^2*s := mul_le_mul_of_nonneg_left hM (sq_nonneg _)
    _ = s^3 := by ring
    _ ≤ s^4 := pow_le_pow_right₀ hs (by decide)
    _ = _ := by ring
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (sq_nonneg s) hsq

lemma X_bounds (z) :
    let H := Real.exp (2 * E.logN w (pr z))
    let F := max (w.v (E.T.sigma z) ^ 2) (w.v (E.T.X z))
    H ≤ E.slack w * F ∧ F ≤ E.slack w * H := by
  dsimp only
  rw [metric]
  rcases eq_or_ne (pr z) 0 with h|h
  · simp [E.T.X_period h,h,E.one_le_slack w]
  rw [E.T.X_of_ne h,map_mul,map_pow,metric]
  let d := E.delta w (pr z)
  let x := w.v (E.T.x (pr z))
  let q := E.logN w (pr z)
  let H := Real.exp (2*q)
  have he : max ((d*Real.exp q)^2) ((d*Real.exp q)^2*x) =
      (d^2*max 1 x)*H := by
    dsimp only [H]
    rcases le_total x 1 with hx|hx
    · have hh : (d*Real.exp q)^2*x ≤ (d*Real.exp q)^2 := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hx (sq_nonneg (d*Real.exp q))
      rw [max_eq_left hh,max_eq_left hx,two_mul,Real.exp_add]
      ring
    · have hh : (d*Real.exp q)^2 ≤ (d*Real.exp q)^2*x := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hx (sq_nonneg (d*Real.exp q))
      rw [max_eq_right hh,max_eq_right hx,two_mul,Real.exp_add]
      ring
  change H ≤ E.slack w * max ((d*Real.exp q)^2) ((d*Real.exp q)^2*x) ∧
    max ((d*Real.exp q)^2) ((d*Real.exp q)^2*x) ≤ E.slack w*H
  rw [he]
  have hH : 0 ≤ H := (Real.exp_pos _).le
  have hx := E.delta_x w h
  exact ⟨by
    calc
      H = 1*H := by ring
      _ ≤ (E.slack w*(d^2*max 1 x))*H := mul_le_mul_of_nonneg_right hx.2 hH
      _ = _ := by ring,
    mul_le_mul_of_nonneg_right hx.1 hH⟩

lemma Y_bound (z) : w.v (E.T.Y z) ≤ E.slack w ^ 5 * Real.exp (3 * E.logN w (pr z)) := by
  rcases eq_or_ne (pr z) 0 with h|h
  · rw [E.T.Y_period h,w.v.map_neg,w.v_eps h,h,logN_zero,mul_zero,Real.exp_zero,mul_one]
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one (E.one_le_slack w) 5
  rw [E.T.Y_of_ne h,map_mul,map_pow,metric]
  have he : Real.exp (3*E.logN w (pr z)) = Real.exp (E.logN w (pr z))^3 := by
    rw [show 3*E.logN w (pr z) =
      E.logN w (pr z)+E.logN w (pr z)+E.logN w (pr z) by ring,Real.exp_add,Real.exp_add]
    ring
  calc
    _ = (E.delta w (pr z)^3*w.v (E.T.y (pr z)))*
        Real.exp (3*E.logN w (pr z)) := by rw [he]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (E.delta_xy w (pr z)).2 (Real.exp_pos _).le

end OAI.NumberTheory.RankCircuits.EC.Geo
