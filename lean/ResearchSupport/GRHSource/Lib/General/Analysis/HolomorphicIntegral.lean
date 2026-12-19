import ResearchSupport.GRHSource.Lib.General.Analysis.OstrowskiTaussky

/-! General lemmas of real and complex analysis (textbook or folklore).

This file: Holomorphic implies analytic in several variables; analyticity of parameter integrals.
Cauchy estimate, holomorphy of parametric integrals, Mellin integrals on a strip. -/

open MeasureTheory Metric ContinuousMap Module Real Finset AbstractMeasure Complex Set
variable {E F K} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {p : E}
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace K] [CompactSpace K] {f : E → K → ℂ}
  {_ : MeasurableSpace K} [BorelSpace K] (μ : Measure K) [IsFiniteMeasure μ]

lemma strongIntegral_eval (f : C(K, ℂ)) : strongIntegral μ (evalCLM ℂ) f = ∫ k, f k ∂μ :=
  strongIntegral_apply _ _ (·.memLp μ ℂ |>.integrable le_rfl) f

/-- f : E → K → ℂ agrees near a with a map from E to the Banach space C(K, ℂ) that is analytic
at a. -/
def IsAnalyticFamily (f : E → K → ℂ) a := ∃ g : _ → C(K, ℂ), AnalyticAt ℂ g a ∧ ∀ᶠ x in nhds a,
  g x = f x

omit [FiniteDimensional ℂ E] in
lemma IsAnalyticFamily.analyticAt_integral : IsAnalyticFamily f p → AnalyticAt ℂ (∫ k,
  f · k ∂μ) p := fun ⟨_, a, b⟩ ↦ (((strongIntegral μ (evalCLM ℂ)).analyticAt _).comp a).congr
  (b.mono (by grind [strongIntegral_eval]))

variable [R1Space K]
/-- The inverse of a unit of the ring of continuous complex functions is its pointwise inverse. -/
lemma ringInverse_apply_of_isUnit {X : Type*} [TopologicalSpace X] {g : C(X, ℂ)} (hg : IsUnit g)
    (x : X) : Ring.inverse g x = (g x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← ContinuousMap.mul_apply, Ring.inverse_mul_cancel g hg, ContinuousMap.one_apply]

set_option maxHeartbeats 4000000 in
/-- Cauchy's integral formula with the circle parametrised by the angle: for g differentiable on
the closed disc of radius r about c and |w - c| < r, the average over θ ∈ [0, 2π] of
(ζ - w)⁻¹ (ζ - c) g(ζ), where ζ = c + r exp(iθ), is g(w). -/
lemma integral_cauchyKernel_circleMap {g : ℂ → ℂ} {c w : ℂ} {r : ℝ} (hw : w ∈ ball c r)
    (hg : DifferentiableOn ℂ g (closedBall c r)) :
    ∫ θ : ℝ in Set.Icc 0 (2 * π),
      (circleMap c r θ - w)⁻¹ * ((circleMap c r θ - c) * g (circleMap c r θ) / π / 2) = g w := by
  have h_cauchy : (∮ ζ in C(c, r), (ζ - w)⁻¹ • g ζ) = (2 * π * Complex.I) • g w :=
    hg.circleIntegral_sub_inv_smul hw
  have h_integrand (θ : ℝ) :
      deriv (circleMap c r) θ • (circleMap c r θ - w)⁻¹ • g (circleMap c r θ) = 2 * π * Complex.I *
        ((circleMap c r θ - w)⁻¹ * ((circleMap c r θ - c) * g (circleMap c r θ) / π / 2)) := by
    simp only [deriv_circleMap, circleMap_sub_center, smul_eq_mul]
    field
  simp_rw [circleIntegral_def_Icc, h_integrand, integral_const_mul] at h_cauchy
  exact mul_left_cancel₀ Complex.two_pi_I_ne_zero h_cauchy
set_option maxHeartbeats 12000000 in
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxHeartbeats 200000 in
/-- Let K be compact and R1, E finite-dimensional. If, for all x near p and all k, f is jointly
continuous at (x, k) and f(·, k) is complex differentiable at x, then f is analytic at p as a map to
C(K, ℂ). -/
lemma isAnalyticFamily_of_differentiable (hf : ∀ᶠ x in nhds p, ∀ k, ContinuousAt f.uncurry (x, k) ∧
    DifferentiableAt ℂ (f · k) x) : IsAnalyticFamily f p := by
  induction hdim : finrank ℂ E generalizing E K with
  | zero =>
    have : Subsingleton E := finrank_zero_iff.1 hdim
    have h_cont : Continuous (f p) := continuous_iff_continuousAt.2 fun k ↦
      (hf.self_of_nhds k).1.comp (f := fun k : K ↦ (p, k)) (by fun_prop)
    refine ⟨fun _ ↦ ⟨f p, h_cont⟩, analyticAt_const, .of_forall fun x ↦ ?_⟩
    rw [Subsingleton.elim x p]
    rfl
  | succ n ih =>
    have e : E ≃L[ℂ] ℂ × (ULift (Fin n) → ℂ) := .ofFinrankEq (by simp [hdim, add_comm])
    obtain ⟨r₀, hr₀, h_ball₀⟩ : ∃ r₀ > 0, closedBall p r₀ ⊆
        {x | ∀ k : K, ContinuousAt f.uncurry (x, k) ∧ DifferentiableAt ℂ (f · k) x} :=
      nhds_basis_closedBall.mem_iff.1 hf
    have h_mem : ⇑e.symm ⁻¹' closedBall p r₀ ∈ nhds (e p) :=
      e.symm.continuousAt.preimage_mem_nhds (by simpa using closedBall_mem_nhds p hr₀)
    obtain ⟨r, hr, h_ball⟩ : ∃ r > 0, closedBall (e p) r ⊆ ⇑e.symm ⁻¹' closedBall p r₀ :=
      nhds_basis_closedBall.mem_iff.1 h_mem
    have h_ball' : ∀ y ∈ closedBall (e p) r,
        (∀ k : K, ContinuousAt f.uncurry (e.symm y, k)) ∧
          ∀ k : K, DifferentiableAt ℂ (f · k) (e.symm y) := fun y hy =>
      ⟨fun k => (h_ball₀ (h_ball hy) k).1, fun k => (h_ball₀ (h_ball hy) k).2⟩
    have h_cont_at : ∀ y ∈ closedBall (e p) r, ∀ k : K, ContinuousAt f.uncurry (e.symm y, k) :=
      fun y hy => (h_ball' y hy).1
    have h_diff_at : ∀ y ∈ closedBall (e p) r, ∀ k : K,
        DifferentiableAt ℂ (f · k) (e.symm y) := fun y hy => (h_ball' y hy).2
    let u (w : ℂ) : C(K × sphere (e p).1 r, ℂ) := .mk (fun q ↦ (q.2 : ℂ)) - w • 1
    have h_unit (w : ℂ) (hw : dist w (e p).1 < r) : IsUnit (u w) :=
      (isUnit_iff_forall_ne_zero (u w)).2 fun q ↦ by
        simpa [u, sub_eq_zero] using ne_of_mem_of_not_mem q.2.prop hw.ne
    let G (x : ULift (Fin n) → ℂ) (q : K × sphere (e p).1 r) : ℂ :=
      u (e p).1 q * f (e.symm ((q.2 : ℂ), x)) q.1 / π / 2
    have hG : ∀ᶠ x : ULift (Fin n) → ℂ in nhds (e p).2, ∀ q : K × sphere (e p).1 r,
        ContinuousAt G.uncurry (x, q) ∧ DifferentiableAt ℂ (fun z ↦ G z q) x := by
      filter_upwards [closedBall_mem_nhds (e p).2 hr] with x hx q
      have hy : ((q.2 : ℂ), x) ∈ closedBall (e p) r := max_le q.2.prop.le hx
      have h_cont : ContinuousAt f.uncurry (e.symm ((q.2 : ℂ), x), q.1) := h_cont_at _ hy q.1
      have h_diff : DifferentiableAt ℂ (fun z : E ↦ f z q.1) _ := h_diff_at _ hy q.1
      exact ⟨by fun_prop, by fun_prop⟩
    obtain ⟨H, hH_an, hH_eq⟩ : IsAnalyticFamily G (e p).2 := ih (f := G) hG (by simp)
    have h_inv : AnalyticAt ℂ (fun w : ℂ ↦ Ring.inverse (u w)) (e p).1 :=
      (analyticOnNhd_inverse (u (e p).1) (h_unit (e p).1 (by simpa))).comp (by fun_prop)
    have h_integrand : AnalyticAt ℂ (fun y : E ↦ Ring.inverse (u (e y).1) * H (e y).2) p :=
      ((h_inv.comp analyticAt_fst).mul (hH_an.comp analyticAt_snd)).comp (e.analyticAt p)
    let param (θ : ℝ) : sphere (e p).1 r :=
      ⟨circleMap (e p).1 r θ, circleMap_mem_sphere (e p).1 hr.le θ⟩
    let ν : Measure (sphere (e p).1 r) := (volume.restrict (.Icc 0 (2 * π))).map param
    let avg : C(K × sphere (e p).1 r, ℂ) →L[ℂ] C(K, ℂ) :=
      contractSndCLM (strongIntegral ν (evalCLM ℂ))
    refine ⟨fun y : E ↦ avg (Ring.inverse (u (e y).1) * H (e y).2),
      (avg.analyticAt _).comp h_integrand, ?_⟩
    filter_upwards [e.continuousAt
      (prod_mem_nhds (ball_mem_nhds (e p).1 hr) (hH_eq.and (closedBall_mem_nhds (e p).2 hr)))] with
      y ⟨hw, hH, hx⟩
    ext k
    change strongIntegral ν (evalCLM ℂ) ((Ring.inverse (u (e y).1) * H (e y).2).curry k) = f y k
    rw [strongIntegral_eval, integral_map (by fun_prop) (by fun_prop)]
    have h_diff : DifferentiableOn ℂ (fun z : ℂ ↦ f (e.symm ((z, (e y).2))) k)
        (closedBall (e p).1 r) :=
      fun z hz ↦ (h_diff_at (z, (e y).2) (max_le hz hx) k).comp_differentiableWithinAt z
        (f := fun z ↦ e.symm ((z, (e y).2))) (by fun_prop)
    simpa [hH, G, ringInverse_apply_of_isUnit (h_unit (e y).1 hw), u, param] using
      integral_cauchyKernel_circleMap hw h_diff
/-- If ι: K → F is continuous, K compact and R1, and Θ is analytic at (p, ι k) for every k,
then x ↦ Θ(x, ι ·) is analytic at p as a map to C(K, ℂ). -/
lemma IsAnalyticFamily.of_analyticAt {ι : K → F} (c : Continuous ι) Θ (h : ∀ k,
  AnalyticAt ℂ Θ (p, ι k)) : IsAnalyticFamily (Θ ⟨·, ι ·⟩) p :=
  isAnalyticFamily_of_differentiable ((isCompact_univ.eventually_forall_mem (·, ι ·) _
  fun k _ ↦ (h k).eventually_analyticAt).mono (by simp; refine fun _ _ _ ↦ ⟨?_, ?_⟩ <;> fun_prop))

/-- A map between finite-dimensional complex normed spaces that is complex differentiable at
every point near p is analytic at p. -/
lemma analyticAt_of_eventually_differentiable [FiniteDimensional ℂ F] {f : E → F} (h : ∀ᶠ z in nhds
  p, DifferentiableAt ℂ f z) : AnalyticAt ℂ f p := let e := (finBasis ℂ F).equivFunL; by simpa using
    ((e.symm.analyticAt _).fun_comp (.pi fun i ↦
    (isAnalyticFamily_of_differentiable (f := fun y _ ↦ e (f y) i) (h.mono fun _ h _ ↦
    fun _ ↦ by use ?_ <;> fun_prop h.continuousAt)).analyticAt_integral (.dirac ())))

/-- A complex polynomial P in finitely many variables is differentiable at every x, with
derivative v ↦ ∑ᵢ (∂P/∂Xᵢ)(x)·vᵢ, given by the formal partial derivatives. -/
@[fun_prop] lemma hasFDerivAt_mvPolynomial_eval {ι} [Fintype ι] (P : MvPolynomial ι ℂ) x :
  HasFDerivAt (𝕜 := ℂ) (P.eval ·) (∑ i, (P.pderiv i).eval x • .proj i) x := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    convert hasFDerivAt_const (𝕜 := ℂ) a x using 1 <;> ext y <;> simp
  | add P Q hP hQ =>
    convert hP.fun_add hQ using 1
    · ext v
      simp [map_add, Finset.sum_add_distrib, add_mul]
    · ext v
      simp
      simp [map_add, Finset.sum_add_distrib, add_mul]
  | mul_X P n hP =>
    convert hP.fun_mul (hasFDerivAt_apply (𝕜 := ℂ) n x) using 1
    · ext v
      simp [map_mul]
    · classical
      ext v
      simp
      have hite : ∀ i : ι, (MvPolynomial.eval x) (if n = i then P else 0) =
          if n = i then (MvPolynomial.eval x) P else 0 := by
        intro i
        split_ifs <;> simp
      rw [show (∑ i, (((MvPolynomial.eval x) (if n = i then P else 0) +
            x n * (MvPolynomial.eval x) ((MvPolynomial.pderiv i) P)) * v i)) =
          (∑ i, (if n = i then (MvPolynomial.eval x) P * v i else 0)) +
            ∑ i, x n * ((MvPolynomial.eval x) ((MvPolynomial.pderiv i) P) * v i) from by
        have h1 : ∀ i : ι, ((MvPolynomial.eval x) (if n = i then P else 0) +
              x n * (MvPolynomial.eval x) ((MvPolynomial.pderiv i) P)) * v i =
            (if n = i then (MvPolynomial.eval x) P * v i else 0) +
              x n * ((MvPolynomial.eval x) ((MvPolynomial.pderiv i) P) * v i) := by
          intro i
          rw [hite i, add_mul, ite_mul, zero_mul, mul_assoc]
        rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib]]
      rw [Finset.sum_ite_eq, ← Finset.mul_sum]
      simp

variable {E F : _} {X} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace
  ℂ F] [MeasurableSpace X] {μ : Measure X}

/-- A map P between complex normed spaces that is complex differentiable at 0 and satisfies
P(2w) = 2P(w) for all w equals its derivative at 0, so is ℂ-linear. -/
lemma eq_fderiv_of_double (P : E → F) (hP : DifferentiableAt ℂ P 0) (h : ∀ w, P (w + w) = P w +
    P w) w : P w = fderiv ℂ P 0 w := tendsto_const_nhds_iff.1 ((hP.hasFDerivAt.lim w (c := (2 ^ ·))
    (l := .atTop) (by simp [tendsto_pow_atTop_atTop_of_one_lt])).congr (Nat.rec
    (by simpa using h 0) (by norm_num [← h, pow_add, mul_smul, smul_sub, two_smul, ← add_smul])))

/-- Schwarz lemma in Lipschitz form: if f is complex differentiable and of norm at most B on the
open ball of radius r about c, then ‖f(z) − f(c)‖ ≤ (2B/r)·‖z − c‖ for z in that ball. -/
lemma norm_sub_le_of_holomorphic_bdd {f : E → F} {c r B} (h : ∀ w ∈ ball c r, DifferentiableAt ℂ f
  w ∧ ‖f w‖ ≤ B) z (hz : z ∈ ball c r) : ‖f z - f c‖ ≤ (B + B) / r * ‖z - c‖ := by
  simpa [dist_eq_norm] using dist_le_div_mul_dist_of_mapsTo_ball (h · · |>.1.differentiableWithinAt)
    (by simp_all [MapsTo, dist_eq_norm, norm_sub_le_of_le, pos_of_mem_ball hz]) hz

/-- Complex differentiation under the integral sign: if each f(w, ·) is a.e. strongly measurable
and, for w near z and all x, f(·, x) is differentiable at w with ‖f(w, x)‖ ≤ g(x), g
integrable, then ∫ f(w, x) dμ is differentiable at z. -/
lemma eventually_differentiableAt_integral {f : E → X → F} {z g} [FiniteDimensional ℂ E] (i :
  Integrable g μ) (m : ∀ w, AEStronglyMeasurable (f w) μ) (h : ∀ᶠ w in nhds z, ∀ x,
  DifferentiableAt ℂ (f · x) w ∧ ‖f w x‖ ≤ g x) : ∀ᶠ w in nhds z, DifferentiableAt ℂ (∫ x,
  f · x ∂μ) w := h.eventually_nhds.mono fun z k ↦ have ⟨_, o, h⟩ := eventually_nhds_iff_ball.1 k
  have d := .of_forall (k.self_of_nhds · |>.1.hasFDerivAt)
  ⟨_, (hasFDerivAt_integral_of_dominated_loc_of_lip' (ball_mem_nhds z o) (by tauto) (by simp_all
    [i.mono']) ((((finBasis ℂ E).equivFunL.arrowCongr 1).trans (.piRing _)).isHomeomorph.isEmbedding
  |>.aestronglyMeasurable_comp_iff.1 (.of_eval fun _ ↦ memLp_zero_iff_aestronglyMeasurable.2
  (aestronglyMeasurable_of_tendsto_ae _ (by
  fun_prop) (d.mono fun _ d ↦ (d.hasLineDerivAt _).tendsto_slope_zero)) : MemLp _ 0
    _).aestronglyMeasurable
  )
  (.of_forall fun x ↦ norm_sub_le_of_holomorphic_bdd (h · · x)) (by fun_prop) d).2⟩

set_option maxHeartbeats 12000000 in
set_option maxSynthPendingDepth 3 in
/-- Let N > 0 be measurable, T·N^t integrable and the integral of |T|·N^s finite. Then ∫ T·N^z dμ
converges absolutely and is continuous for real z in [s, t], and is real-analytic on (s, t). -/
lemma mellin_analytic_on_strip {T : X → ℂ} {N} {s t : ℝ} (p : ∀ a, 0 < N a) (n : Measurable N) :
    let F z a := T a * (N a ^ z : ℝ); HasFiniteIntegral (F s) μ → Integrable (F t) μ →
    (∀ z ∈ Set.Icc s t, Integrable (F z) μ) ∧ ContinuousOn (∫ a, F · a ∂μ) (Set.Icc s t) ∧
    AnalyticOnNhd ℝ (∫ a, F · a ∂μ) (Set.Ioo s t) := by
  push_cast [Real.rpow_def_of_pos, p]; intro h k
  have m := by simpa [← Complex.exp_add, mul_assoc, mul_sub] using fun z ↦
    k.1.fun_mul (n.log.complex_ofReal.mul_const (z - t)).cexp.aestronglyMeasurable
  have I := (k.prodMk ⟨m s, h⟩).norm
  exact (fun b ↦ have J z h := .of_forall (b z h · |>.2)
    ⟨(I.mono' (m _) <| J · ·), continuousOn_of_dominated (by tauto) J I (.of_forall (by fun_prop)),
    fun z h ↦ (analyticAt_of_eventually_differentiable (eventually_differentiableAt_integral I m
      (.mono (continuous_re.tendsto _ (by simpa)) b))).restrictScalars.comp (ofRealCLM.analyticAt
      z)⟩) fun _ _ a ↦ ⟨by fun_prop, by simp_all [← Real.rpow_def_of_pos]; bound [le_total 1 (N a)]⟩
