import Conjectures.Bsd.ClosureEcExistence.EcHamelTransfer

-- Adapted from OAI.NumberTheory.RankCircuits.Freeze.Label at
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2, source 6c2144f2.
-- Apache-2.0. Standard finite arithmetic slice, without nonstandard objects.
noncomputable section

namespace Conjectures.Bsd.SeedEc.HwSeedLabels

variable {E : Env}

abbrev Ray (E : Env) := EuclideanSpace ℝ (Fin E.r)

def resolution (J : Job E) (c : ℕ) (y : Z) : Z :=
  (J.d / c) • y

private theorem exists_lift (J : Job E) (v : Ray E) :
    ∃ y, pr y ∈ E.level J.d ∧
      dist (E.vec (J.d • pr y)) v ≤ (E.C : ℝ) := by
  obtain ⟨P,hP,hv⟩ := E.dense v
  let z : Z := OAI.NumberTheory.RankCircuits.EC.Z.frac J.d P.up
  have hz : J.d • z = P.up :=
    OAI.NumberTheory.RankCircuits.EC.Z.nsmul_frac J.d P.up
  have hpz : J.d • pr z = P := by
    rw [← map_nsmul, hz, Transfer.up_pr]
  refine ⟨z, ?_, ?_⟩
  · change J.d • pr z ∈ E.seed
    rwa [hpz]
  · rwa [hpz]

private def roundLift (J : Job E) (v : Ray E) : Z := (exists_lift J v).choose

private theorem round_spec (J : Job E) (v : Ray E) :
    pr (roundLift J v) ∈ E.level J.d ∧
      dist (E.vec (J.d • pr (roundLift J v))) v ≤ (E.C : ℝ) :=
  (exists_lift J v).choose_spec

def seedLabel (J : Job E) (s : ℝ) (i : Fin E.r) : Z :=
  roundLift J (EuclideanSpace.single i s)

theorem seedLabel_mem (J : Job E) (s : ℝ) (i : Fin E.r) :
    pr (seedLabel J s i) ∈ E.level J.d := (round_spec J _).1

def burst (E : Env) (v : Fin E.r → ℤ) (y : Fin E.r → Z) : Z := ∑ i, v i • y i

def shots (E : Env) (v : Fin E.r → ℤ) : ℝ := ∑ i, (v i : ℝ)^2

theorem seedLabel_burst_mem (J : Job E) (s : ℝ) (v : Fin E.r → ℤ) :
    pr (burst E v (seedLabel J s)) ∈ E.level J.d := by
  classical
  rw [burst, map_sum]
  exact (E.level J.d).sum_mem fun i _ => by
    rw [map_zsmul]
    exact (E.level J.d).zsmul_mem (seedLabel_mem J s i) _

theorem seedLabel_dist (J : Job E) (s : ℝ) (v : Fin E.r → ℤ) :
    let y := burst E v (seedLabel J s)
    let x : Ray E := WithLp.toLp 2 (fun i => (v i : ℝ))
    dist (E.vec (J.d • pr y)) (s • x) ≤ E.r * E.C * ‖x‖ := by
  intro y x
  have e : s • x = ∑ i, (v i : ℝ) • EuclideanSpace.single i s := by
    ext i
    simp [x, Pi.single_apply, mul_comm]
  simp only [e, y, burst, map_sum, Finset.smul_sum]
  rw [show E.r * E.C * ‖x‖ = ∑ _i : Fin E.r, ‖x‖ * E.C by simp; ring]
  apply (dist_sum_sum_le ..).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rw [map_zsmul, smul_comm, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, dist_smul₀]
  exact mul_le_mul (PiLp.norm_apply_le x i) (round_spec J _).2 dist_nonneg (norm_nonneg _)

theorem seedLabel_height (J : Job E) {s : ℝ} (hs : E.r * (E.C : ℝ) ≤ s)
    (v : Fin E.r → ℤ) :
    let y := burst E v (seedLabel J s)
    |E.height (J.d • pr y) - shots E v * s^2| ≤ 3 * (E.r * (E.C : ℝ)) * s * shots E v := by
  intro y
  let x : Ray E := WithLp.toLp 2 (fun i => (v i : ℝ))
  have e : shots E v = ‖x‖^2 := by simp [shots, EuclideanSpace.norm_sq_eq, x]
  let a := ‖E.vec (J.d • pr y)‖
  have s0 : 0 ≤ s := le_trans (by positivity) hs
  have h : |a - s * ‖x‖| ≤ E.r * (E.C : ℝ) * ‖x‖ := by
    rw [show s * ‖x‖ = ‖s • x‖ by simp [norm_smul, abs_of_nonneg s0]]
    apply (abs_norm_sub_norm_le ..).trans
    rw [← dist_eq_norm]
    exact seedLabel_dist J s v
  have ha : a + s * ‖x‖ ≤ 3 * s * ‖x‖ := by
    linarith [(abs_le.mp h).2, mul_le_mul_of_nonneg_right hs (norm_nonneg x)]
  rw [e, mul_comm _ (s^2), ← mul_pow, Base.height, sq_sub_sq, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ a + s * ‖x‖)]
  exact (mul_le_mul ha h (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem height_resolution (J : Job E) {c : ℕ} (hc : c ∣ J.d) (y : Z) :
    E.height (pr (resolution J c y)) = E.height (J.d • pr y) / c^2 := by
  have cp : 0 < (c : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_dvd_of_pos hc J.d_pos)
  rw [eq_div_iff (pow_ne_zero _ cp.ne')]
  have e : J.d • pr y = c • pr (resolution J c y) := by
    rw [resolution, map_nsmul, ← mul_smul, Nat.mul_div_cancel' hc]
  rw [e, Base.height, Base.height, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul,
    Real.norm_eq_abs, abs_of_pos cp]
  ring

end Conjectures.Bsd.SeedEc.HwSeedLabels
