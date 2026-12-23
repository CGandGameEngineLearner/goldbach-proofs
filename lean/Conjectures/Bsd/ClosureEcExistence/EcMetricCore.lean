import Conjectures.Bsd.ClosureEcExistence.EcMetricAt

-- Adapted from OpenAI math, Apache-2.0, commit 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- EC/Metric blob 309ae748336ed28237599d75fed2160166a5556a.
-- Elementary metric comparisons, first dependency layer; PC verification pending.
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Geo

variable (E : Geo) (w : World)

lemma quad : Quadratic (E.logN w) := E.quadratic w

@[simp] lemma logN_zero : E.logN w 0 = 0 := (E.quad w).zero
@[simp] lemma logN_neg (P) : E.logN w (-P) = E.logN w P := (E.quad w).neg P

lemma logN_nsmul (n : ℕ) (P) : E.logN w (n • P) = n^2 * E.logN w P := (E.quad w).nsmul ..
lemma logN_tors {P} (hp : IsOfFinAddOrder P) : E.logN w P = 0 := (E.quad w).tors hp
lemma logN_add_tors (P) {Q} (hq : IsOfFinAddOrder Q) : E.logN w (P+Q) = E.logN w P :=
  (E.quad w).add_tors P hq

lemma delta_nonneg (P) : 0 ≤ E.delta w P := by
  obtain ⟨z,rfl⟩ := pr_surjective P
  have h := w.v.nonneg (E.T.sigma z)
  rw [E.metric w z] at h
  by_contra! hn
  exact (not_lt_of_ge h) (mul_neg_of_neg_of_pos hn (Real.exp_pos _))

@[simp] lemma delta_eq_zero (P) : E.delta w P = 0 ↔ P = 0 := by
  obtain ⟨z,rfl⟩ := pr_surjective P
  have h : w.v (E.T.sigma z) = 0 ↔ pr z = 0 :=
    w.v.eq_zero.trans (E.T.sigma_eq_zero z)
  rw [E.metric w z,mul_eq_zero] at h
  simpa only [Real.exp_ne_zero,or_false] using h

lemma delta_pos {P} (hp : P ≠ 0) : 0 < E.delta w P :=
  lt_of_le_of_ne (E.delta_nonneg ..) (Ne.symm ((E.delta_eq_zero ..).not.mpr hp))

@[simp] lemma delta_zero : E.delta w 0 = 0 := (E.delta_eq_zero ..).mpr rfl

@[simp] lemma delta_neg (P) : E.delta w (-P) = E.delta w P := by
  obtain ⟨z,rfl⟩ := pr_surjective P
  have a := E.metric w (-z)
  rw [map_neg,logN_neg,Theta.sigma_neg,w.v.map_neg,E.metric w z] at a
  exact (mul_right_cancel₀ (Real.exp_ne_zero _) a).symm

def StandardAt : World → Prop
  | .inf _ => False
  | @World.fin p _ => E.Good p

open Classical in
def slack : ℝ :=
  if E.StandardAt w then 1 else max 2 (E.Cgeo : ℝ)

open Classical in
lemma slack_fin {p : Nat.Primes} (e : ℂ ≃+* Cp p) :
    E.slack (.fin e) = if E.Good p then 1 else max 2 (E.Cgeo : ℝ) := rfl

lemma slack_good {p : Nat.Primes} (e : ℂ ≃+* Cp p) (h : E.Good p) :
    E.slack (.fin e) = 1 := ite_eq_left h

@[simp] lemma slack_inf (g) : E.slack (.inf g) = max 2 (E.Cgeo : ℝ) :=
  ite_eq_right (fun h ↦ h)

lemma slack_basic :
    1 ≤ E.slack w ∧ w.loss 2 ≤ E.slack w := by
  cases w with
  | inf g =>
    rw [slack_inf,World.loss_inf]
    exact ⟨(by norm_num : (1:ℝ) ≤ 2).trans (le_max_left _ _),le_max_left _ _⟩
  | fin e =>
    rw [World.loss_fin,slack_fin]
    split
    · exact ⟨le_rfl,le_rfl⟩
    · have h : (1:ℝ) ≤ max 2 (E.Cgeo : ℝ) :=
        (by norm_num : (1:ℝ) ≤ 2).trans (le_max_left _ _)
      exact ⟨h,h⟩

lemma one_le_slack : 1 ≤ E.slack w := (E.slack_basic w).1

lemma slack_max : E.slack w ≤ max 2 (E.Cgeo : ℝ) := by
  unfold slack
  split
  · exact (by norm_num : (1:ℝ) ≤ 2).trans (le_max_left _ _)
  · exact le_rfl

lemma Cgeo_ge : (1:ℝ) ≤ E.Cgeo := by exact_mod_cast E.Cgeo_pos

lemma delta_x {P} (hp : P ≠ 0) :
    let z := E.delta w P ^ 2 * max 1 (w.v (E.T.x P))
    z ≤ E.slack w ∧ 1 ≤ E.slack w * z := by
  dsimp only
  by_cases h : E.StandardAt w
  · cases w with
    | inf => exact h.elim
    | fin e =>
      rw [World.v_fin,E.x_exact e P hp (.inl h),E.slack_good e h]
      norm_num
  · obtain ⟨l,r⟩ := E.x_metric w P hp
    rw [slack,ite_eq_right h]
    have c0 : (0:ℝ) < E.Cgeo := zero_lt_one.trans_le E.Cgeo_ge
    have z0 : 0 ≤ E.delta w P ^ 2 * max 1 (w.v (E.T.x P)) :=
      mul_nonneg (sq_nonneg _) (zero_le_one.trans (le_max_left _ _))
    have h1 : 1 ≤ (E.Cgeo:ℝ) * (E.delta w P ^ 2 * max 1 (w.v (E.T.x P))) := by
      simpa only [mul_comm] using (div_le_iff₀ c0).mp l
    exact ⟨r.trans (le_max_right _ _),h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) z0)⟩

private lemma metric_compare_squares {d r s X : ℝ}
    (hd : 0 ≤ d) (hr : 0 ≤ r) (hs : 1 ≤ s) (hX : 0 < X)
    (hu : d^2*X ≤ s) (hl : 1 ≤ s*(d^2*X)) (he : r^2*X = 1) :
    d ≤ s*r ∧ r ≤ s*d := by
  have s0 : 0 ≤ s := zero_le_one.trans hs
  have s2 : s ≤ s^2 := by
    nlinarith only [mul_nonneg s0 (sub_nonneg.mpr hs)]
  have h1 : d^2*X ≤ (s*r)^2*X := calc
    _ ≤ s := hu
    _ ≤ s^2 := s2
    _ = _ := by rw [mul_pow,mul_assoc,he,mul_one]
  have h2 : r^2*X ≤ (s*d)^2*X := calc
    _ = 1 := he
    _ ≤ s*(d^2*X) := hl
    _ ≤ s^2*(d^2*X) :=
      mul_le_mul_of_nonneg_right s2 (mul_nonneg (sq_nonneg _) hX.le)
    _ = _ := by ring
  exact ⟨le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (mul_nonneg s0 hr)
      (le_of_mul_le_mul_right h1 hX),
    le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (mul_nonneg s0 hd)
      (le_of_mul_le_mul_right h2 hX)⟩

lemma delta_compare (P) :
    E.delta w P ≤ E.slack w * E.rho w P ∧
    E.rho w P ≤ E.slack w * E.delta w P := by
  rcases eq_or_ne P 0 with rfl|hp
  · simp
  cases w with
  | fin e =>
    exact metric_compare_squares (E.delta_nonneg (.fin e) P) (E.rho_nonneg (.fin e) P)
      (E.one_le_slack (.fin e)) (zero_lt_one.trans_le (le_max_left _ _))
      (E.delta_x (.fin e) hp).1 (E.delta_x (.fin e) hp).2 (E.rho_x (.fin e) hp)
  | inf g =>
    rw [Model.rho_inf,slack_inf]
    exact ⟨(E.arch_upper g P).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)),
      (E.arch_lower g P).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (E.delta_nonneg (.inf g) P))⟩

lemma delta_le (P) : E.delta w P ≤ E.slack w := by
  exact (E.delta_compare w P).1.trans (by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (E.rho_le_one w P) (zero_le_one.trans (E.one_le_slack w)))

lemma delta_good {p : Nat.Primes} (e : ℂ ≃+* Cp p) (h : E.Good p) (P) :
    E.delta (.fin e) P = E.rho (.fin e) P := by
  have a := E.delta_compare (.fin e) P
  simp only [E.slack_good e h,one_mul] at a
  exact le_antisymm a.1 a.2

lemma delta_small [Mist.Ultra w.v] {P} (h : E.rho w P < 1) :
    E.delta w P = E.rho w P := by
  cases w with
  | inf g => exact (World.not_ultra g inferInstance).elim
  | fin e =>
    rcases eq_or_ne P 0 with rfl|hp
    · simp
    have x := E.rho_x (.fin e) hp
    have lt : 1 < (World.fin e).v (E.T.x P) := by
      by_contra! hh
      rw [max_eq_left hh,mul_one] at x
      have rr := E.rho_nonneg (.fin e) P
      nlinarith only [x,h,mul_nonneg rr (sub_nonneg.mpr h.le)]
    have y := E.x_exact e P hp (.inr (by simpa only [World.v_fin] using lt))
    rw [←World.v_fin] at y
    have mpos : 0 < max 1 ((World.fin e).v (E.T.x P)) :=
      zero_lt_one.trans_le (le_max_left _ _)
    have sq := mul_right_cancel₀ mpos.ne' (y.trans x.symm)
    exact le_antisymm
      (le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (E.rho_nonneg (.fin e) P) sq.le)
      (le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (E.delta_nonneg (.fin e) P) sq.symm.le)

end OAI.NumberTheory.RankCircuits.EC.Geo
