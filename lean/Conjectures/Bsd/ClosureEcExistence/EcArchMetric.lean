import Conjectures.Bsd.ClosureEcExistence.EcMetricAt

/-!
# Archimedean metric
-/

-- Adapted from OpenAI math, Apache-2.0, commit 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- EC/ArchMetric blob 68c30e92ebc102f39a95acaafb06fea776fd2e6e.
-- Explicit compactness and exponential bounds; PC verification pending.
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Model

open OAI.NumberTheory.Transcendence.MixedTate.Elliptic

variable (E : Model)

def archQ (P) := Real.log ‖E.T.gauge P P‖

lemma exp_archQ (P) : Real.exp (E.archQ P) = ‖E.T.gauge P P‖ :=
  Real.exp_log (norm_pos_iff.mpr (E.T.gauge.ne_zero _ _))

lemma archQuad : Quadratic E.archQ := by
  intro P Q
  rw [←Real.exp_eq_exp,Real.exp_add,show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,
    Real.exp_nat_mul,Real.exp_add]
  simp only [exp_archQ, ← norm_mul, ← norm_pow]
  congr 1
  simp only [Bichar.add_left,Bichar.add_right,Bichar.sub_left,Bichar.sub_right]
  field_simp [E.T.gauge.ne_zero] <;> ring

def archD (P : Pt) := ‖E.T.sigma P.up‖ / Real.exp (E.archQ P)

lemma archMetric (z) : ‖E.T.sigma z‖ = E.archD (pr z) * Real.exp (E.archQ (pr z)) := by
  rw [archD,div_mul_cancel₀ _ (Real.exp_pos _).ne']
  exact E.v_sigma_congr (.inf 1) (pr_up _).symm

lemma archD_nonneg (P) : 0 ≤ E.archD P := by unfold archD; positivity

lemma archD_eq_zero (P) : E.archD P = 0 ↔ P = 0 := by simp [archD,pr_up]

lemma archFactor : ∃ f : Z → ℝ, Continuous f ∧ f 0 = 1 ∧ (∀ z, 0 ≤ f z) ∧
    ∀ z, E.archD (pr z) = ‖E.T.chart z‖ * f z := by
  have hs : Continuous (dslope (theta E.T.tau) 0) := by
    rw [←continuousOn_univ, continuousOn_dslope Filter.univ_mem]
    exact ⟨fun x _ ↦ (joint_theta _ _).slice.continuousAt.continuousWithinAt,
      (deriv_theta_zero _).differentiableAt⟩
  refine ⟨fun z ↦ ‖dslope (theta E.T.tau) 0 (E.T.coord z)‖ *
    Real.exp (-(Z.v z * (E.T.coord z).im) * Real.pi), ?_,?_,fun z ↦ by positivity, ?_⟩
  · have hc := E.T.coord.continuous_of_finiteDimensional
    exact ((hs.comp hc).norm).mul (by fun_prop)
  · simp [(deriv_theta_zero _).deriv]
  intro z
  apply mul_right_cancel₀ (Real.exp_pos _).ne'
  rw [←E.archMetric z, Theta.sigma, E.exp_archQ, Theta.chart_def]
  have e : E.T.coord z * dslope (theta E.T.tau) 0 (E.T.coord z) = theta E.T.tau (E.T.coord z) := by
    simpa [theta_zero] using sub_smul_dslope (theta E.T.tau) 0 (E.T.coord z)
  rw [←e]
  change ‖_ * (Complex.exp _ * E.T.gauge _ _)‖ = _
  simp [Complex.norm_exp]
  ring

lemma archContinuous : Continuous E.archD := by
  obtain ⟨f,c,-,-,e⟩ := E.archFactor
  rw [isQuotientMap_pr.continuous_iff]
  exact (E.T.chart.continuous.norm.mul c).congr (fun z ↦ (e z).symm)

private lemma bound_pos {α : Type*} [TopologicalSpace α] {s : Set α}
    {f : α → ℝ} (c : IsCompact s) (hf : Continuous f) (pos : ∀ x ∈ s, 0 < f x) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ s, f x ∈ Set.Icc (1 / C) C := by
  obtain ⟨A,a⟩ := c.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨B,b⟩ := c.exists_bound_of_continuousOn
    (hf.continuousOn.inv₀ (fun x hx ↦ (pos x hx).ne'))
  simp only [Real.norm_eq_abs,Pi.inv_apply] at a b
  let C := max 1 (max A B)
  have c1 : 1 ≤ C := le_max_left _ _
  have cp : 0 < C := zero_lt_one.trans_le c1
  refine ⟨C,c1,fun x hx ↦ ?_⟩
  rw [Set.mem_Icc]
  have p := pos x hx
  have ha : f x ≤ A := by simpa only [abs_of_pos p] using a x hx
  have hb : (f x)⁻¹ ≤ B := by simpa only [abs_of_pos (inv_pos.mpr p)] using b x hx
  have aC : A ≤ C := (le_max_left A B).trans (le_max_right 1 _)
  have bC : B ≤ C := (le_max_right A B).trans (le_max_right 1 _)
  have hbf : 1 ≤ C * f x := by
    have t := (div_le_iff₀ p).mp (show 1 / f x ≤ C from by
      simpa only [one_div] using hb.trans bC)
    simpa only [mul_comm] using t
  exact ⟨(div_le_iff₀ cp).mpr (by simpa only [mul_comm] using hbf),ha.trans aC⟩

lemma arch_compare : ∃ A : ℝ, 1 ≤ A ∧ ∀ P,
    E.archD P ≤ A * ‖P‖ ∧ ‖P‖ ≤ A * E.archD P := by
  obtain ⟨f,c,z0,nn,e⟩ := E.archFactor
  obtain ⟨C,one,h⟩ := bound_pos (isCompact_closedBall (0 : Z) (1/2)) c (by
    intro z hz
    apply (nn z).lt_of_ne
    intro eq
    have p := (E.archD_eq_zero _).mp (by rw [e z, ←eq,mul_zero])
    have n := norm_pr (z := z) (by simpa using hz)
    rw [p,norm_zero,eq_comm,norm_eq_zero] at n
    exact zero_ne_one (eq.trans (by simp [n,z0])))
  let A := ‖E.T.chart.toContinuousLinearMap‖
  let B := ‖E.T.chart.symm.toContinuousLinearMap‖
  let D := max 1 (max A B)
  have d1 : 1 ≤ D := le_max_left _ _
  have d0 : 0 ≤ D := zero_le_one.trans d1
  have c0 : 0 < C := zero_lt_one.trans_le one
  have hCD : 1 ≤ C*D := by
    simpa only [one_mul] using mul_le_mul one d1 zero_le_one c0.le
  refine ⟨C*D,hCD,fun P ↦ ?_⟩
  obtain ⟨l,r⟩ := h P.up (by simpa [Pt.norm_up] using P.norm_le)
  have s := e P.up; rw [pr_up] at s

  have a : ‖E.T.chart P.up‖ ≤ A * ‖P.up‖ :=
    E.T.chart.toContinuousLinearMap.le_opNorm _
  have b : ‖E.T.chart.symm (E.T.chart P.up)‖ ≤ B * ‖E.T.chart P.up‖ :=
    E.T.chart.symm.toContinuousLinearMap.le_opNorm _
  rw [ContinuousLinearEquiv.symm_apply_apply] at b
  rw [P.norm_up] at a b
  have aD : A ≤ D := (le_max_left A B).trans (le_max_right 1 _)
  have bD : B ≤ D := (le_max_right A B).trans (le_max_right 1 _)
  have af : ‖E.T.chart P.up‖ ≤ D * ‖P‖ :=
    a.trans (mul_le_mul_of_nonneg_right aD (norm_nonneg _))
  have bf : ‖P‖ ≤ D * ‖E.T.chart P.up‖ :=
    b.trans (mul_le_mul_of_nonneg_right bD (norm_nonneg _))
  have hcf : 1 ≤ C * f P.up := by
    simpa only [mul_comm] using (div_le_iff₀ c0).mp l
  constructor
  · calc
      _ = ‖E.T.chart P.up‖ * f P.up := s
      _ ≤ (D*‖P‖)*C := mul_le_mul af r (nn _) (mul_nonneg d0 (norm_nonneg _))
      _ = _ := by ring
  · have hc : ‖E.T.chart P.up‖ ≤ C * E.archD P := by
      rw [s]
      calc
        _ = ‖E.T.chart P.up‖ * 1 := by ring
        _ ≤ ‖E.T.chart P.up‖ * (C*f P.up) :=
          mul_le_mul_of_nonneg_left hcf (norm_nonneg _)
        _ = _ := by ring
    calc
      _ ≤ D*‖E.T.chart P.up‖ := bf
      _ ≤ D*(C*E.archD P) := mul_le_mul_of_nonneg_left hc d0
      _ = _ := by ring

lemma arch_chord {P Q} (hp : P ≠ 0) (hq : Q ≠ 0) :
    E.archD (P+Q) * E.archD (P-Q) =
      E.archD P ^ 2 * E.archD Q ^ 2 * ‖E.T.x Q - E.T.x P‖ := by
  have a := congrArg (fun x ↦ ‖x‖) (E.T.add_sigma' (u := P.up) (v := Q.up)
    (by simpa) (by simpa))
  simp only [norm_mul,norm_pow,E.archMetric,map_add,map_sub,pr_up] at a
  have he : Real.exp (E.archQ (P+Q)) * Real.exp (E.archQ (P-Q)) =
      Real.exp (E.archQ P)^2 * Real.exp (E.archQ Q)^2 := by
    rw [←Real.exp_add,E.archQuad P Q,two_mul,Real.exp_add,Real.exp_add]
    ring
  apply mul_right_cancel₀ (show Real.exp (E.archQ P)^2 *
      Real.exp (E.archQ Q)^2 ≠ 0 by positivity)
  calc
    _ = (E.archD (P+Q)*Real.exp (E.archQ (P+Q))) *
        (E.archD (P-Q)*Real.exp (E.archQ (P-Q))) := by rw [←he]; ring
    _ = (E.archD P*Real.exp (E.archQ P))^2 *
        (E.archD Q*Real.exp (E.archQ Q))^2 * ‖E.T.x Q - E.T.x P‖ := a
    _ = _ := by ring

lemma arch_x : ∃ C : ℝ, 1 ≤ C ∧ ∀ P, P ≠ 0 →
    E.archD P ^ 2 * max 1 ‖E.T.x P‖ ∈ Set.Icc (1/C) C := by
  obtain ⟨Q,nq,x⟩ := E.T.x_surj 0
  let f P := max (E.archD P ^ 2) (E.archD (P+Q) * E.archD (P-Q) / E.archD Q ^ 2)
  have c : Continuous f := (E.archContinuous.pow _).max
    (((E.archContinuous.comp' (by fun_prop)).mul
      (E.archContinuous.comp' (by fun_prop))).div_const _)

  have pos {P} (ne : P ≠ 0) : 0 < E.archD P :=
    lt_of_le_of_ne (E.archD_nonneg P) (Ne.symm ((E.archD_eq_zero _).not.mpr ne))
  obtain ⟨C,one,h⟩ := bound_pos isCompact_univ c (by
    intro P _
    rcases ne_or_eq P 0 with ne|rfl
    · exact (pow_pos (pos ne) 2).trans_le (le_max_left _ _)
    · unfold f; rw [zero_add,zero_sub]
      exact (div_pos (mul_pos (pos nq) (pos (neg_ne_zero.mpr nq))) (pow_pos (pos nq) 2)).trans_le
        (le_max_right _ _))
  refine ⟨C,one,fun P np ↦ ?_⟩
  have chord := E.arch_chord np nq
  rw [x,zero_sub,norm_neg] at chord
  have hd : E.archD (P+Q)*E.archD (P-Q)/E.archD Q^2 =
      E.archD P^2*‖E.T.x P‖ := by
    rw [chord]
    field_simp [(pos nq).ne'] <;> ring
  have he : E.archD P^2 * max 1 ‖E.T.x P‖ = f P := by
    change _ = max _ (E.archD (P+Q)*E.archD (P-Q)/E.archD Q^2)
    rw [hd]
    rcases le_total ‖E.T.x P‖ 1 with hx|hx
    · have hh : E.archD P^2 * ‖E.T.x P‖ ≤ E.archD P^2 := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hx (sq_nonneg (E.archD P))
      rw [max_eq_left hx,max_eq_left hh,mul_one]
    · have hh : E.archD P^2 ≤ E.archD P^2 * ‖E.T.x P‖ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hx (sq_nonneg (E.archD P))
      rw [max_eq_right hx,max_eq_right hh]
  rw [he]
  exact h P (Set.mem_univ _)

lemma arch_transport (g : ℂ ≃+* ℂ) : ∃ q : Pt → ℝ, Quadratic q ∧ ∀ z,
    (World.inf g).v (E.T.sigma z) = E.archD (E.auto g (pr z)) * Real.exp (q (pr z)) := by
  let d P := E.archD (E.auto g P)
  have nz P : d P = 0 ↔ P = 0 := by simp [d,archD_eq_zero]
  let v := (World.inf g).v
  let q (P : Pt) := Real.log (v (E.T.sigma P.up) / d P)
  have q0 : q 0 = 0 := by simp [q]
  have eq (z) : v (E.T.sigma z) = d (pr z) * Real.exp (q (pr z)) := by
    unfold q v; rw [E.v_sigma_congr _ (pr_up _)]
    by_cases h : pr z = 0
    · rw [(E.T.sigma_eq_zero z).mpr h,(nz _).mpr h,map_zero,zero_mul]
    · have dn : 0 < d (pr z) :=
        lt_of_le_of_ne (E.archD_nonneg (E.auto g (pr z))) (Ne.symm ((nz _).not.mpr h))
      have vn : 0 < (World.inf g).v (E.T.sigma z) :=
        (World.inf g).v.pos ((E.T.sigma_eq_zero z).not.mpr h)
      rw [Real.exp_log (div_pos vn dn),mul_div_cancel₀ _ dn.ne']

  have matchQ (x : E.Match g) :
      Real.exp (q (E.point x)) = ‖E.ratio x‖ * Real.exp (E.archQ (E.auto g (E.point x))) := by
    by_cases h : E.point x = 0
    · rw [h,q0,map_zero,E.archQuad.zero]
      have a := congrArg (fun z ↦ ‖z‖) (E.ratio_sq h)
      simp only [norm_pow,norm_one] at a
      have h1 : ‖E.ratio x‖ = 1 :=
        (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide : 2 ≠ 0)).mp a
      rw [h1,Real.exp_zero,one_mul]
    · have a := eq (E.first x)
      unfold v at a
      rw [World.v_inf,E.sigma_ratio,norm_mul,E.archMetric,E.pr_second,E.pr_first] at a
      apply mul_left_cancel₀ ((nz _).not.mpr h)
      calc
        _ = ‖E.ratio x‖ * (E.archD (E.auto g (E.point x)) *
            Real.exp (E.archQ (E.auto g (E.point x)))) := a.symm
        _ = _ := by dsimp [d]; ring
  have quad (x y : E.Match g) :
      q (E.point x + E.point y) + q (E.point x - E.point y) =
        2*(q (E.point x) + q (E.point y)) := by
    have a := congrArg (fun z ↦ ‖z‖) (E.ratio_parallelogram x y)
    simp only [norm_mul,norm_pow] at a
    have plus := matchQ (x+y)
    rw [map_add,map_add] at plus
    have minus := matchQ (x-y)
    rw [map_sub,map_sub] at minus
    have he : Real.exp (E.archQ (E.auto g (E.point x)+E.auto g (E.point y))) *
        Real.exp (E.archQ (E.auto g (E.point x)-E.auto g (E.point y))) =
        Real.exp (E.archQ (E.auto g (E.point x)))^2 *
          Real.exp (E.archQ (E.auto g (E.point y)))^2 := by
      rw [←Real.exp_add,E.archQuad (E.auto g (E.point x)) (E.auto g (E.point y)),
        two_mul,Real.exp_add,Real.exp_add]
      ring
    apply Real.exp_injective
    rw [Real.exp_add,show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_add,
      plus,minus,matchQ x,matchQ y]
    calc
      _ = (‖E.ratio (x+y)‖ * ‖E.ratio (x-y)‖) *
          (Real.exp (E.archQ (E.auto g (E.point x)+E.auto g (E.point y))) *
           Real.exp (E.archQ (E.auto g (E.point x)-E.auto g (E.point y)))) := by ring
      _ = _ := by rw [a,he]; ring

  refine ⟨q,fun P Q ↦ ?_,eq⟩
  simpa only [←pr_first,first_transport,pr_up] using
    quad (E.transport g P.up) (E.transport g Q.up)

lemma arch_metric : ∃ C : ℝ, ∀ g, ∃ q d, E.MetricAt (.inf g) C q d := by
  obtain ⟨A,a,c⟩ := E.arch_compare
  obtain ⟨B,b,x⟩ := E.arch_x
  refine ⟨max A B, fun g ↦ ?_⟩
  obtain ⟨q,quad,m⟩ := E.arch_transport g
  refine ⟨q,fun P ↦ E.archD (E.auto g P), a.trans (le_max_left ..),quad,m,?_,?_,?_,
    fun _ h ↦ h.elim⟩
  · exact fun P ↦ (c _).2.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (E.archD_nonneg _))
  · exact fun P ↦ (c _).1.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))
  · intro P np
    obtain ⟨l,r⟩ := x (E.auto g P) (by simpa)
    rw [World.v_inf,←E.auto_x,Set.mem_Icc]
    exact ⟨(one_div_le_one_div_of_le (zero_lt_one.trans_le b) (le_max_right _ _)).trans l,
      r.trans (le_max_right _ _)⟩

end OAI.NumberTheory.RankCircuits.EC.Model
