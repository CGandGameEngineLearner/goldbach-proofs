import Conjectures.Bsd.ClosureEcExistence.EcJobBase
import Conjectures.Bsd.ClosureEcExistence.EcMetric
import Conjectures.Bsd.ClosureEcExistence.EcParameter
import Conjectures.Bsd.ClosureEcExistence.EcRelief

/-!
# Grid prices
-/
-- Adapted from OpenAI math, Apache-2.0, commit 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- EC/Coin source blob aa40022b4c5071ab8f9b10b5c50666686f74d139.
-- Ordinary ordered-field calculations preserve the original statements.
-- Parameter dependency follows the original source interface; PC verification pending.

noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Job

variable {E : Env} (J : Job E) (w : World)

lemma d_exp : (J.d:ℝ) ≤ Real.exp ((J.k:ℝ)^2) := by
  rw [d,Nat.cast_pow,sq,Real.exp_nat_mul]
  gcongr
  exact (show (E.ℓ:ℝ) ≤ (J.k:ℝ) by exact_mod_cast J.ell_le_k).trans
    (by linarith [Real.add_one_le_exp (J.k:ℝ)])

lemma full_exp : (J.fullN:ℝ) ≤ Real.exp ((J.k:ℝ)^3) := by
  rw [fullN]
  push_cast
  norm_num
  have hd : (32:ℝ) ≤ J.d := by
    exact_mod_cast (show 32 ≤ J.d from (by decide : 32 ≤ 100).trans J.d_large)
  have hk : (33:ℝ) ≤ J.k := by
    exact_mod_cast (show 33 ≤ J.k from (by decide : 33 ≤ 100).trans J.k_large)
  calc
    32 * (J.d:ℝ)^32 ≤ (J.d:ℝ) * (J.d:ℝ)^32 :=
      mul_le_mul_of_nonneg_right hd (by positivity)
    _ = (J.d:ℝ)^33 := by ring
    _ ≤ (Real.exp ((J.k:ℝ)^2))^33 :=
      pow_le_pow_left₀ (by positivity) J.d_exp 33
    _ = Real.exp (33 * (J.k:ℝ)^2) := by rw [←Real.exp_nat_mul] <;> norm_num
    _ ≤ _ := Real.exp_le_exp.mpr (by
      nlinarith only [mul_nonneg (sq_nonneg (J.k:ℝ)) (sub_nonneg.mpr hk)])

lemma clean_unit {p : Nat.Primes} (e : ℂ ≃+* Cp p) (hp : p ∉ E.bad) :
    (World.fin e).v (J.fullN:ℂ) = 1 :=
  (World.v_nat_unit ..).mpr (p.prop.coprime_iff_not_dvd.mp (J.full_coprime hp))

def coin : ℝ := E.allow w ((J.k:ℝ)^3)

lemma coin_pow : J.coin w ^ 100 ≤ E.allow w ((J.k:ℝ)^4) := by
  have hk : (100:ℝ) ≤ J.k := by exact_mod_cast J.k_large
  have h3 : 0 ≤ (J.k:ℝ)^3 := by positivity
  have he : 100*(J.k:ℝ)^3 ≤ (J.k:ℝ)^4 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hk) h3]
  have hr : 0 ≤ E.relief w := by
    rcases E.relief_cases w with h | ⟨h,_⟩ <;> simp [h]
  unfold coin Base.allow
  rw [←Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  calc
    _ = E.relief w * (100 * (J.k:ℝ)^3) := by push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he hr

lemma one_le_coin : 1 ≤ J.coin w :=
  E.one_le_allow w (by positivity)

lemma coin_big (h : E.relief w = 1) : (J.fullN:ℝ) ≤ J.coin w := by
  simpa [coin,Base.allow,h] using J.full_exp

lemma d_le_full : J.d ≤ J.fullN :=
  Nat.le_of_dvd (NeZero.pos _) (J.d_dvd.trans J.main_dvd)

lemma slack_le : E.slack w ≤ J.coin w := by
  by_cases h : E.relief w = 1
  · have h2 : 2 ≤ J.fullN :=
      ((by decide : 2 ≤ 100).trans J.d_large).trans J.d_le_full
    have hC : E.Cgeo ≤ J.fullN :=
      E.Cgeo_le_C.trans (J.large.trans (J.k_lt_d.le.trans J.d_le_full))
    have h2R : (2:ℝ) ≤ J.fullN := by exact_mod_cast h2
    have hCR : (E.Cgeo:ℝ) ≤ J.fullN := by exact_mod_cast hC
    exact (E.slack_max w).trans ((max_le h2R hCR).trans (J.coin_big w h))
  · cases w with
    | inf => exact (h rfl).elim
    | @fin p e =>
      rw [E.relief_fin] at h
      have clean : p ∉ E.bad := mt (fun hb ↦ ite_eq_left hb) h
      rw [E.slack_good _ (E.clean_good p clean)]
      exact J.one_le_coin _

lemma loss_full : w.loss J.fullN ≤ J.coin w :=
  E.loss_le_allow w (by positivity) J.full_exp

lemma loss_d : w.loss J.d ≤ J.coin w := by
  cases w with
  | inf g =>
    rw [World.loss_inf]
    have h := J.loss_full (.inf g)
    rw [World.loss_inf] at h
    exact (show (J.d:ℝ) ≤ J.fullN by exact_mod_cast J.d_le_full).trans h
  | fin e =>
    rw [World.loss_fin]
    exact J.one_le_coin _

lemma coin_slack :
    E.slack w ≤ J.coin w ∧ 1 ≤ J.coin w :=
  ⟨J.slack_le w, J.one_le_coin w⟩

lemma two_v_full :
    w.v (J.fullN:ℂ) ≤ J.coin w ∧ 1 ≤ w.v (J.fullN:ℂ) * J.coin w := by
  by_cases h : E.relief w = 1
  · obtain ⟨hn1,hlo,hhi⟩ := w.v_nat_both J.fullN (NeZero.ne J.fullN)
    have hp : 0 < (J.fullN:ℝ) := zero_lt_one.trans_le hn1
    have hl : 1 ≤ w.v (J.fullN:ℂ) * (J.fullN:ℝ) :=
      (div_le_iff₀ hp).mp (by simpa only [one_div] using hlo)
    exact ⟨hhi.trans (J.coin_big w h),hl.trans
      (mul_le_mul_of_nonneg_left (J.coin_big w h) (w.v.nonneg _))⟩
  · cases w with
    | inf => exact (h rfl).elim
    | @fin p e =>
      have clean : p ∉ E.bad := fun hb => h (by rw [E.relief_fin,ite_eq_left hb])
      rw [J.clean_unit _ clean,one_mul]
      exact ⟨J.one_le_coin _,J.one_le_coin _⟩

variable {P Q : Pt}

lemma rho_grid (hp : P ∈ grid J.fullN) (hne : P ≠ 0) : 1 ≤ E.rho w P * J.coin w := by
  by_cases h : E.relief w = 1
  · simpa only [mul_comm] using
      (E.rho_grid w (NeZero.pos _) hp hne).trans
        (mul_le_mul_of_nonneg_right (J.coin_big w h) (E.rho_nonneg w P))
  · cases w with
    | inf => exact (h rfl).elim
    | @fin p e =>
      have clean : p ∉ E.bad := fun hb => h (by rw [E.relief_fin,ite_eq_left hb])
      rw [E.rho_grid_unit _ (J.clean_unit _ clean) hp hne,one_mul]
      exact J.one_le_coin _

lemma delta_grid (hp : P ∈ grid J.fullN) (hne : P ≠ 0) :
    1 ≤ E.delta w P * J.coin w ^ 2 := by
  have hc0 : 0 ≤ J.coin w := zero_le_one.trans (J.one_le_coin w)
  calc
    1 ≤ E.rho w P * J.coin w := J.rho_grid w hp hne
    _ ≤ (E.slack w * E.delta w P) * J.coin w :=
      mul_le_mul_of_nonneg_right (E.delta_compare w P).2 hc0
    _ ≤ (J.coin w * E.delta w P) * J.coin w :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (J.slack_le w) (E.delta_nonneg w P)) hc0
    _ = _ := by ring

lemma slope_grid (hp : P ∈ grid J.fullN) (hq : Q ∈ grid J.fullN) :
    w.v (E.T.slope P Q) ≤ J.coin w ^ 4 := by
  have hc0 : 0 ≤ J.coin w := zero_le_one.trans (J.one_le_coin w)
  rcases eq_or_ne P 0 with rfl|np
  · rw [Theta.slope_zero_left,map_zero]
    exact pow_nonneg hc0 _
  rcases eq_or_ne Q 0 with rfl|nq
  · rw [Theta.slope_zero,map_zero]
    exact pow_nonneg hc0 _
  rcases eq_or_ne (P+Q) 0 with e|ne
  · rw [E.T.slope_of_sum e,map_zero]
    exact pow_nonneg hc0 _
  have hcpos := zero_lt_one.trans_le (J.one_le_coin w)
  have hc2 := pow_pos hcpos 2
  have low {R} (hr : R ∈ grid J.fullN) (nr : R ≠ 0) :
      (J.coin w ^ 2)⁻¹ ≤ E.delta w R := by
    rw [inv_eq_one_div]
    exact (div_le_iff₀ hc2).mpr (J.delta_grid w hr nr)
  have h := E.slope_three w np nq ne (inv_nonneg.mpr hc2.le)
      (low hp np) (low hq nq) (low ((grid _).add_mem hp hq) ne)
  rw [←div_eq_mul_inv] at h
  calc
    _ ≤ E.slack w^2 * J.coin w^2 := (div_le_iff₀ hc2).mp h
    _ ≤ J.coin w^2 * J.coin w^2 := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (zero_le_one.trans (E.one_le_slack w)) (J.slack_le w) 2)
      (sq_nonneg _)
    _ = _ := by ring

lemma zeta_grid (hp : P ∈ grid J.fullN) : w.v (E.T.zeta P) ≤ J.coin w ^ 6 := by
  have e (n : ℕ) :
      ∑ i ∈ Finset.range n, E.T.slope (i • P) P = E.T.zeta (n • P) - n*E.T.zeta P := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,ih,Nat.cast_succ,succ_nsmul,Theta.slope]; ring
  have bound := w.v_sum (Finset.range J.fullN) (fun i ↦ E.T.slope (i • P) P)
    (by positivity) (fun i _ ↦ J.slope_grid w ((grid _).nsmul_mem hp i) hp)
  rw [e,mem_grid.mp hp,Theta.zeta_zero,Finset.card_range,zero_sub,w.v.map_neg,map_mul] at bound
  have hc0 : 0 ≤ J.coin w := zero_le_one.trans (J.one_le_coin w)
  calc
    _ = 1 * w.v (E.T.zeta P) := by rw [one_mul]
    _ ≤ (w.v (J.fullN:ℂ) * J.coin w) * w.v (E.T.zeta P) :=
      mul_le_mul_of_nonneg_right (J.two_v_full w).2 (w.v.nonneg _)
    _ = J.coin w * (w.v (J.fullN:ℂ) * w.v (E.T.zeta P)) := by ring
    _ ≤ J.coin w * (w.loss J.fullN * J.coin w^4) :=
      mul_le_mul_of_nonneg_left bound hc0
    _ ≤ J.coin w * (J.coin w * J.coin w^4) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (J.loss_full w) (pow_nonneg hc0 _)) hc0
    _ = _ := by ring

lemma xy_grid (hp : P ∈ grid J.fullN) :
    w.v (E.T.x P) ≤ J.coin w ^ 5 ∧ w.v (E.T.y P) ≤ J.coin w ^ 11 := by
  have hc0 : 0 ≤ J.coin w := zero_le_one.trans (J.one_le_coin w)
  rcases eq_or_ne P 0 with rfl|ne
  · rw [Theta.x_zero,Theta.y_zero,map_zero]
    exact ⟨pow_nonneg hc0 _,pow_nonneg hc0 _⟩
  let d := E.delta w P
  let c := J.coin w
  let s := E.slack w
  let x := w.v (E.T.x P)
  let y := w.v (E.T.y P)
  have hd : 1 ≤ d*c^2 := J.delta_grid w hp ne
  have h2 : 1 ≤ (d*c^2)^2 := by
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hd 2
  have h3 : 1 ≤ (d*c^2)^3 := by
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hd 3
  have hs0 : 0 ≤ s := zero_le_one.trans (E.one_le_slack w)
  have hcs : s ≤ c := J.slack_le w
  have hxy : d^2*x ≤ s ∧ d^3*y ≤ s^5 := E.delta_xy w P
  change x ≤ c^5 ∧ y ≤ c^11
  constructor
  · calc
      x = 1*x := by rw [one_mul]
      _ ≤ (d*c^2)^2*x := mul_le_mul_of_nonneg_right h2 (w.v.nonneg _)
      _ = c^4*(d^2*x) := by ring
      _ ≤ c^4*s := mul_le_mul_of_nonneg_left hxy.1 (pow_nonneg hc0 _)
      _ ≤ c^4*c := mul_le_mul_of_nonneg_left hcs (pow_nonneg hc0 _)
      _ = c^5 := by ring
  · calc
      y = 1*y := by rw [one_mul]
      _ ≤ (d*c^2)^3*y := mul_le_mul_of_nonneg_right h3 (w.v.nonneg _)
      _ = c^6*(d^3*y) := by ring
      _ ≤ c^6*s^5 := mul_le_mul_of_nonneg_left hxy.2 (pow_nonneg hc0 _)
      _ ≤ c^6*c^5 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hs0 hcs 5) (pow_nonneg hc0 _)
      _ = c^11 := by ring

lemma psi_grid {z u} (hp : pr u + pr z ∈ grid J.fullN) :
    w.v (E.T.psi z u) ≤ J.coin w := by
  rw [E.v_psi,E.logN_tors w (torsion_of_grid hp),Real.exp_zero,mul_one]
  exact (E.delta_le w _).trans (J.slack_le w)

lemma psi_lower {z u} (hp : pr u + pr z ∈ grid J.fullN) (ne : pr u + pr z ≠ 0) :
    1 ≤ w.v (E.T.psi z u) * J.coin w ^ 2 := by
  rw [E.v_psi,E.logN_tors w (torsion_of_grid hp)]
  simpa using J.delta_grid w hp ne

lemma zeta_clear (hp : P ∈ grid J.fullN) :
    E.Clear ((J.k:ℝ)^4) (E.T.zeta P) := by
  intro w
  exact (J.zeta_grid w hp).trans ((pow_le_pow_right₀
    (J.one_le_coin w) (by decide : 6 ≤ 100)).trans (J.coin_pow w))

lemma psi_clear {z u} (hp : pr u + pr z ∈ grid J.fullN) :
    E.Clear ((J.k:ℝ)^4) (E.T.psi z u) := by
  intro w
  have h : J.coin w ≤ J.coin w^100 := by
    simpa only [pow_one] using pow_le_pow_right₀
      (J.one_le_coin w) (by decide : 1 ≤ 100)
  exact (J.psi_grid w hp).trans (h.trans (J.coin_pow w))

lemma psi_twoWay {z u} (hp : pr u + pr z ∈ grid J.fullN) (ne : pr u + pr z ≠ 0) :
    E.TwoWay ((J.k:ℝ)^4) (E.T.psi z u) := by
  have hne : E.T.psi z u ≠ 0 := (E.T.psi_eq_zero ..).not.mpr ne
  refine ⟨hne,J.psi_clear hp,?_⟩
  intro w
  rw [map_inv₀]
  have hv := w.v.pos hne
  have hlow : (w.v (E.T.psi z u))⁻¹ ≤ J.coin w^2 := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ hv).mpr
    simpa only [mul_comm] using J.psi_lower w hp ne
  exact hlow.trans ((pow_le_pow_right₀
    (J.one_le_coin w) (by decide : 2 ≤ 100)).trans (J.coin_pow w))

lemma sigma_twoWay {z} (hp : pr z ∈ grid J.fullN) (ne : pr z ≠ 0) :
    E.TwoWay ((J.k:ℝ)^4) (E.T.sigma z) := by
  simpa using J.psi_twoWay (u := z) (z := 0) (by simpa) (by simpa)

end OAI.NumberTheory.RankCircuits.EC.Job
