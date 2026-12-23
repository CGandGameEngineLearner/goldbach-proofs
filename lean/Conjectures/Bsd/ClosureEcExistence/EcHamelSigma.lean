import Conjectures.Bsd.ClosureEcExistence.EcHamelTransfer

-- Private proof draft: exact gauge and absolute-value transfer.
-- Uses OpenAI math, Apache-2.0, commit 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- EC/Phase blob b7bec3272a2b05c2760620de6afde61794e1c63a.
-- Original and frozen Hamel choices remain distinct; PC verification pending.
noncomputable section

namespace Conjectures.Bsd.SeedEc.Transfer

lemma q_diag (T : OAI.NumberTheory.RankCircuits.EC.Theta) (z : Z) :
    (theta T).q z z = T.q z z * turn (-Z.area (deltaBar z) (oldBar z)) := by
  change Complex.exp (((Z.v z : ℂ) * T.coord z - (Z.area (bar z) z : ℂ)) * (Real.pi * Complex.I)) *
      (T.gauge (pr z) (pr z) * turn (Z.area (factor deltaBar (fun _ h => delta_period h) (pr z))
        (factor kerBar (fun _ h => ker_period h) (pr z)))) =
    (Complex.exp (((Z.v z : ℂ) * T.coord z - (Z.area (oldBar z) z : ℂ)) * (Real.pi * Complex.I)) *
      T.gauge (pr z) (pr z)) * turn (-Z.area (deltaBar z) (oldBar z))
  rw [factor_on_cover,factor_on_cover]
  have e : (((Z.v z : ℂ) * T.coord z - (Z.area (bar z) z : ℂ)) * (Real.pi * Complex.I)) +
      (Z.area (deltaBar z) (kerBar z) : ℂ) * (Real.pi * Complex.I) =
    (((Z.v z : ℂ) * T.coord z - (Z.area (oldBar z) z : ℂ)) * (Real.pi * Complex.I)) +
      ((-Z.area (deltaBar z) (oldBar z) : ℝ) : ℂ) * (Real.pi * Complex.I) := by
    change (((Z.v z : ℂ) * T.coord z - (Z.area (bar z) z : ℂ)) * (Real.pi * Complex.I)) +
        (Z.area (bar z - oldBar z) (z - oldBar z) : ℂ) * (Real.pi * Complex.I) =
      (((Z.v z : ℂ) * T.coord z - (Z.area (oldBar z) z : ℂ)) * (Real.pi * Complex.I)) +
        ((-Z.area (bar z - oldBar z) (oldBar z) : ℝ) : ℂ) * (Real.pi * Complex.I)
    simp only [Z.area,map_sub]
    push_cast
    ring
  have h := congrArg Complex.exp e
  simp only [Complex.exp_add] at h
  simp only [turn,AddChar.coe_mk]
  linear_combination T.gauge (pr z) (pr z) * h

lemma sigma_transfer (T : OAI.NumberTheory.RankCircuits.EC.Theta) (z : Z) :
    (theta T).sigma z = T.sigma z * turn (-Z.area (deltaBar z) (oldBar z)) := by
  change T.s * Conjectures.Bsd.SeedEc.theta T.tau (T.coord z) * (theta T).q z z =
    (T.s * Conjectures.Bsd.SeedEc.theta T.tau (T.coord z) * T.q z z) *
      turn (-Z.area (deltaBar z) (oldBar z))
  rw [q_diag]
  ring

lemma x_transfer (T : OAI.NumberTheory.RankCircuits.EC.Theta) (P : Pt) :
    (theta T).x P = T.x P := rfl

lemma y_transfer (T : OAI.NumberTheory.RankCircuits.EC.Theta) (P : Pt) :
    (theta T).y P = T.y P := rfl

lemma phase_transfer (z w : Z) :
    phase z w = OAI.NumberTheory.RankCircuits.EC.phase z w *
      turn (Z.area (bar z) (bar w) - Z.area (oldBar z) (oldBar w)) := by
  change turn (Z.area (bar z) (bar w)) =
    turn (Z.area (oldBar z) (oldBar w)) *
      turn (Z.area (bar z) (bar w) - Z.area (oldBar z) (oldBar w))
  rw [← AddChar.map_add_eq_mul]
  congr 1
  ring

lemma old_tors (z : Z) : ∃ n : ℕ, 0 < n ∧ pr (n • oldBar z) = 0 :=
  OAI.NumberTheory.RankCircuits.EC.bar_tors z

lemma new_tors (z : Z) : ∃ n : ℕ, 0 < n ∧ pr (n • bar z) = 0 :=
  hamel_exists.some.tors z

lemma kill_multiple {z : Z} {a b : ℕ} (h : pr (a • z) = 0) (hab : a ∣ b) :
    pr (b • z) = 0 := by
  obtain ⟨k,rfl⟩ := hab
  rw [Nat.mul_comm a k,mul_smul,map_nsmul,h,nsmul_zero]

lemma sigma_correction_pow {z : Z} {n : ℕ}
    (hn : pr (n • bar z) = 0) (ho : pr (n • oldBar z) = 0) :
    turn (-Z.area (deltaBar z) (oldBar z)) ^ (n^2*2) = 1 := by
  have hd : pr (n • deltaBar z) = 0 := by
    change pr (n • (bar z - oldBar z)) = 0
    rw [smul_sub,map_sub,hn,ho,sub_self]
  rw [AddChar.map_neg_eq_inv,inv_pow,turn_area_power hd ho,inv_one]

lemma phase_correction_pow {z w : Z} {n : ℕ}
    (hnz : pr (n • bar z) = 0) (hnw : pr (n • bar w) = 0)
    (hoz : pr (n • oldBar z) = 0) (how : pr (n • oldBar w) = 0) :
    turn (Z.area (bar z) (bar w) - Z.area (oldBar z) (oldBar w)) ^ (n^2*2) = 1 := by
  rw [AddChar.map_sub_eq_div,div_pow,turn_area_power hnz hnw,turn_area_power hoz how,div_one]

lemma abs_root_one (v : AbsoluteValue ℂ ℝ) {u : ℂ} {n : ℕ} (hn : 0 < n)
    (hu : u^n = 1) : v u = 1 := by
  apply (pow_left_inj₀ (v.nonneg u) zero_le_one hn.ne').mp
  rw [← map_pow,hu,map_one,one_pow]

lemma sigma_abs_transfer (T : OAI.NumberTheory.RankCircuits.EC.Theta)
    (v : AbsoluteValue ℂ ℝ) (z : Z) :
    v ((theta T).sigma z) = v (T.sigma z) := by
  obtain ⟨a,ha,hn⟩ := new_tors z
  obtain ⟨b,hb,ho⟩ := old_tors z
  have hn' := kill_multiple hn (dvd_mul_right a b)
  have ho' := kill_multiple ho (dvd_mul_left b a)
  have h := abs_root_one v (show 0 < (a*b)^2*2 by positivity) (sigma_correction_pow hn' ho')
  rw [sigma_transfer,map_mul,h,mul_one]

end Conjectures.Bsd.SeedEc.Transfer
