import Mathlib
import Conjectures.EdgePublic.GeoSmoothSampleFieldSecondTerm.TransportGeom

open MeasureTheory Filter Topology

namespace GeoSampleMI1

open GeoFreeBdy GeoFreeBdy.IntReg GeoMovingDisc

/-!
# Module 4b: Parametric Smoothness and Explicit Bogovskii Transport Field `(MT4)`

Provides:
1. `param_setIntegral_smooth`: `C^∞` smoothness and differentiation under the integral sign
   for `x ↦ ∫ y in K, F x y` over compact `K ⊆ U` (`U` open, `volume K ≠ ⊤`).
2. `C3BoundAt`: clean coordinate-derivative bound predicate up to order 3 with affine chain rule,
   coordinate-factor Leibniz rules, product Leibniz rule, and parametric integral preservation.
3. Explicit Bogovskii transport vector field `W₀ = W_lo + W_hi` split at `t_* = d / (2 R_far)`,
   with exact divergence `dx W01 + dy W02 = (2 π m / h)(ξ - p)` via 1D FTC and linear substitution.
4. Stream-function zeroing `W = W₀ - ∇^⊥(χ_d ψ)` vanishing identically on `ball z (d / 4)` and
   outside the convex hull `hullSet z d z_far r_far`, exported via `exists_transport_field`.
-/

/-- Helper: any `ℝ`-linear map `ℂ →L[ℝ] ℝ` is determined by its values on `1` and `I`. -/
lemma clm_complex_real_eq (L : ℂ →L[ℝ] ℝ) :
    L = (L 1) • Complex.reCLM + (L Complex.I) • Complex.imCLM := by
  ext v
  have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
    rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, add_apply, smul_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul, mul_comm]

/-- Helper: continuous function on a compact measurable set of finite volume is `IntegrableOn`. -/
private lemma continuousOn_integrableOn_of_fin {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [BorelSpace E] [SecondCountableTopology E] [NormedAddCommGroup F]
    {K : Set E} (hK : IsCompact K) (hK_meas : MeasurableSet K) (hK_fin : volume K ≠ ⊤)
    {g : E → F} (hg : ContinuousOn g K) : IntegrableOn g K := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg
  exact (integrableOn_const hK_fin (C := C)).mono' (hg.aestronglyMeasurable hK_meas)
    (ae_restrict_of_forall_mem hK_meas hC)

/-- Helper: `dx` in the first variable preserves `ContDiffOn ℝ smTop` on `Set.univ ×ˢ U`. -/
lemma contDiffOn_dx_param {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {G : ℂ → E → ℝ}
    (hG : ContDiffOn ℝ smTop (fun p : ℂ × E => G p.1 p.2) (Set.univ ×ˢ U)) :
    ContDiffOn ℝ smTop (fun p : ℂ × E => dx (fun u => G u p.2) p.1) (Set.univ ×ˢ U) := by
  have hsm : smTop + 1 = smTop := by
    change WithTop.some (⊤ : WithTop ℕ) + 1 = WithTop.some (⊤ : WithTop ℕ); rfl
  have hopen : IsOpen (Set.univ ×ˢ U : Set (ℂ × E)) := isOpen_univ.prod hU
  have hDG : ContDiffOn ℝ smTop (fderiv ℝ (fun p : ℂ × E => G p.1 p.2)) (Set.univ ×ˢ U) :=
    hG.fderiv_of_isOpen hopen (by rw [hsm])
  refine (hDG.clm_apply (contDiffOn_const (c := ((1 : ℂ), (0 : E))))).congr fun p hp => ?_
  have hfd := ((hG.contDiffAt (hopen.mem_nhds hp)).differentiableAt smTop_ne_zero).hasFDerivAt
  have hpair : HasFDerivAt (fun u : ℂ => (u, p.2)) (ContinuousLinearMap.inl ℝ ℂ E) p.1 :=
    (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
  have hcomp := hfd.comp p.1 hpair
  change dx ((fun q : ℂ × E => G q.1 q.2) ∘ fun u : ℂ => (u, p.2)) p.1 = _
  rw [dx_eq_fderiv hcomp.differentiableAt, hcomp.fderiv]
  simp [ContinuousLinearMap.inl_apply]

/-- Helper: `dy` in the first variable preserves `ContDiffOn ℝ smTop` on `Set.univ ×ˢ U`. -/
lemma contDiffOn_dy_param {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {G : ℂ → E → ℝ}
    (hG : ContDiffOn ℝ smTop (fun p : ℂ × E => G p.1 p.2) (Set.univ ×ˢ U)) :
    ContDiffOn ℝ smTop (fun p : ℂ × E => dy (fun u => G u p.2) p.1) (Set.univ ×ˢ U) := by
  have hsm : smTop + 1 = smTop := by
    change WithTop.some (⊤ : WithTop ℕ) + 1 = WithTop.some (⊤ : WithTop ℕ); rfl
  have hopen : IsOpen (Set.univ ×ˢ U : Set (ℂ × E)) := isOpen_univ.prod hU
  have hDG : ContDiffOn ℝ smTop (fderiv ℝ (fun p : ℂ × E => G p.1 p.2)) (Set.univ ×ˢ U) :=
    hG.fderiv_of_isOpen hopen (by rw [hsm])
  refine (hDG.clm_apply (contDiffOn_const (c := (Complex.I, (0 : E))))).congr fun p hp => ?_
  have hfd := ((hG.contDiffAt (hopen.mem_nhds hp)).differentiableAt smTop_ne_zero).hasFDerivAt
  have hpair : HasFDerivAt (fun u : ℂ => (u, p.2)) (ContinuousLinearMap.inl ℝ ℂ E) p.1 :=
    (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
  have hcomp := hfd.comp p.1 hpair
  change dy ((fun q : ℂ × E => G q.1 q.2) ∘ fun u : ℂ => (u, p.2)) p.1 = _
  rw [dy_eq_fderiv hcomp.differentiableAt, hcomp.fderiv]
  simp [ContinuousLinearMap.inl_apply]

/-- Parametric `HasFDerivAt` under a set integral over a compact set `K ⊆ U`. -/
private lemma param_setIntegral_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [BorelSpace E] [SecondCountableTopology E]
    {K U : Set E} (hK : IsCompact K) (hK_meas : MeasurableSet K) (hK_fin : volume K ≠ ⊤)
    (hU : IsOpen U) (hKU : K ⊆ U)
    {F : ℂ → E → ℝ} (hF : ContDiffOn ℝ smTop (fun p : ℂ × E => F p.1 p.2) (Set.univ ×ˢ U))
    (x₀ : ℂ) :
    HasFDerivAt (fun x : ℂ => ∫ y in K, F x y)
      ((∫ y in K, dx (fun u => F u y) x₀) • Complex.reCLM +
       (∫ y in K, dy (fun u => F u y) x₀) • Complex.imCLM) x₀ := by
  have hopen : IsOpen (Set.univ ×ˢ U : Set (ℂ × E)) := isOpen_univ.prod hU
  have hFx_cd := contDiffOn_dx_param hU hF
  have hFy_cd := contDiffOn_dy_param hU hF
  let Fx : ℂ → E → ℝ := fun x y => dx (fun u => F u y) x
  let Fy : ℂ → E → ℝ := fun x y => dy (fun u => F u y) x
  let F' : ℂ → E → (ℂ →L[ℝ] ℝ) := fun x y => Fx x y • Complex.reCLM + Fy x y • Complex.imCLM
  have hF'_cont : ContinuousOn (fun p : ℂ × E => F' p.1 p.2) (Set.univ ×ˢ U) :=
    (hFx_cd.continuousOn.smul continuousOn_const).add (hFy_cd.continuousOn.smul continuousOn_const)
  have hbox_sub : Metric.closedBall x₀ 1 ×ˢ K ⊆ Set.univ ×ˢ U :=
    fun p hp => ⟨Set.mem_univ _, hKU hp.2⟩
  obtain ⟨M, hM⟩ := ((isCompact_closedBall x₀ 1).prod hK).exists_bound_of_continuousOn
    (hF'_cont.mono hbox_sub)
  have hdiff : ∀ y ∈ K, ∀ x : ℂ, HasFDerivAt (fun u => F u y) (F' x y) x := fun y hy x => by
    have hmem : (x, y) ∈ (Set.univ ×ˢ U : Set (ℂ × E)) := ⟨Set.mem_univ _, hKU hy⟩
    have hfd := ((hF.contDiffAt (hopen.mem_nhds hmem)).differentiableAt smTop_ne_zero).hasFDerivAt
    have hpair : HasFDerivAt (fun u : ℂ => (u, y)) (ContinuousLinearMap.inl ℝ ℂ E) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)
    have hcomp := hfd.comp x hpair
    have hda : DifferentiableAt ℝ (fun u => F u y) x := hcomp.differentiableAt
    have hL : fderiv ℝ (fun u => F u y) x = F' x y := by
      rw [clm_complex_real_eq (fderiv ℝ (fun u => F u y) x)]
      rw [← dx_eq_fderiv hda, ← dy_eq_fderiv hda]
    rw [← hL]; exact hda.hasFDerivAt
  have hpair_cont : ∀ x : ℂ, ContinuousOn (fun y : E => (x, y)) K := fun x =>
    continuousOn_const.prodMk continuousOn_id
  have hF_cont_y : ∀ x : ℂ, ContinuousOn (F x) K := fun x =>
    hF.continuousOn.comp (hpair_cont x) fun y hy => ⟨Set.mem_univ _, hKU hy⟩
  have hFx_cont_y : ContinuousOn (Fx x₀) K :=
    (hFx_cd.continuousOn.comp (hpair_cont x₀) fun y hy => ⟨Set.mem_univ _, hKU hy⟩).congr fun _ _ => rfl
  have hFy_cont_y : ContinuousOn (Fy x₀) K :=
    (hFy_cd.continuousOn.comp (hpair_cont x₀) fun y hy => ⟨Set.mem_univ _, hKU hy⟩).congr fun _ _ => rfl
  have hF'_cont_y : ContinuousOn (F' x₀) K :=
    (hFx_cont_y.smul continuousOn_const).add (hFy_cont_y.smul continuousOn_const)
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (𝕜 := ℝ) (μ := volume.restrict K) (F := F) (F' := F') (bound := fun _ => M)
    (Metric.ball_mem_nhds x₀ one_pos)
    (Eventually.of_forall fun x => (hF_cont_y x).aestronglyMeasurable hK_meas)
    (continuousOn_integrableOn_of_fin hK hK_meas hK_fin (hF_cont_y x₀))
    (hF'_cont_y.aestronglyMeasurable hK_meas)
    (ae_restrict_of_forall_mem hK_meas fun y hy x hx =>
      hM (x, y) ⟨Metric.ball_subset_closedBall hx, hy⟩)
    (integrableOn_const hK_fin)
    (ae_restrict_of_forall_mem hK_meas fun y hy x _ => hdiff y hy x)
  have hFx_int : IntegrableOn (Fx x₀) K :=
    continuousOn_integrableOn_of_fin hK hK_meas hK_fin hFx_cont_y
  have hFy_int : IntegrableOn (Fy x₀) K :=
    continuousOn_integrableOn_of_fin hK hK_meas hK_fin hFy_cont_y
  have hL_eq : (∫ y in K, F' x₀ y) =
      (∫ y in K, Fx x₀ y) • Complex.reCLM + (∫ y in K, Fy x₀ y) • Complex.imCLM := by
    dsimp only [F']
    rw [integral_add (hFx_int.smul_const Complex.reCLM) (hFy_int.smul_const Complex.imCLM),
        integral_smul_const, integral_smul_const]
  rwa [hL_eq] at hmain

/-- `C^∞` smoothness and differentiation under the integral sign over a compact set `K ⊆ U`. -/
lemma param_setIntegral_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [BorelSpace E] [SecondCountableTopology E]
    {K U : Set E} (hK : IsCompact K) (hK_meas : MeasurableSet K) (hK_fin : volume K ≠ ⊤)
    (hU : IsOpen U) (hKU : K ⊆ U)
    {F : ℂ → E → ℝ} (hF : ContDiffOn ℝ smTop (fun p : ℂ × E => F p.1 p.2) (Set.univ ×ˢ U)) :
    ContDiff ℝ smTop (fun x : ℂ => ∫ y in K, F x y) ∧
    (∀ x : ℂ, dx (fun u => ∫ y in K, F u y) x = ∫ y in K, dx (fun u => F u y) x) ∧
    (∀ x : ℂ, dy (fun u => ∫ y in K, F u y) x = ∫ y in K, dy (fun u => F u y) x) := by
  have hnat : ∀ n : ℕ, ∀ G : ℂ → E → ℝ,
      ContDiffOn ℝ smTop (fun p : ℂ × E => G p.1 p.2) (Set.univ ×ˢ U) →
      ContDiff ℝ n (fun x : ℂ => ∫ y in K, G x y) := by
    intro n; induction n with
    | zero =>
      intro G hG
      exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x =>
        (param_setIntegral_hasFDerivAt hK hK_meas hK_fin hU hKU hG x).continuousAt)
    | succ k ih =>
      intro G hG
      rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
      refine ⟨fun x => (param_setIntegral_hasFDerivAt hK hK_meas hK_fin hU hKU hG x).differentiableAt, ?_, ?_⟩
      · simp
      · have hfd_eq : fderiv ℝ (fun x : ℂ => ∫ y in K, G x y) = fun x =>
            (∫ y in K, dx (fun u => G u y) x) • Complex.reCLM +
            (∫ y in K, dy (fun u => G u y) x) • Complex.imCLM :=
          funext fun x => (param_setIntegral_hasFDerivAt hK hK_meas hK_fin hU hKU hG x).fderiv
        rw [hfd_eq]
        exact ((ih _ (contDiffOn_dx_param hU hG)).smul contDiff_const).add
          ((ih _ (contDiffOn_dy_param hU hG)).smul contDiff_const)
  refine ⟨contDiff_infty.mpr fun n => hnat n F hF, fun x => ?_, fun x => ?_⟩
  · have hfd := param_setIntegral_hasFDerivAt hK hK_meas hK_fin hU hKU hF x
    rw [dx_eq_fderiv hfd.differentiableAt, hfd.fderiv]; simp
  · have hfd := param_setIntegral_hasFDerivAt hK hK_meas hK_fin hU hKU hF x
    rw [dy_eq_fderiv hfd.differentiableAt, hfd.fderiv]; simp

/-! ### Part 2: `C^3` Pointwise Coordinate-Derivative Bound Calculus -/

/-- Pointwise bounds on `f` and all coordinate derivatives up to order 3 at `x`. -/
def C3BoundAt (f : ℂ → ℝ) (x : ℂ) (B0 B1 B2 B3 : ℝ) : Prop :=
  |f x| ≤ B0 ∧
  |dx f x| ≤ B1 ∧ |dy f x| ≤ B1 ∧
  |dx (dx f) x| ≤ B2 ∧ |dx (dy f) x| ≤ B2 ∧ |dy (dx f) x| ≤ B2 ∧ |dy (dy f) x| ≤ B2 ∧
  |dx (dx (dx f)) x| ≤ B3 ∧ |dx (dx (dy f)) x| ≤ B3 ∧ |dx (dy (dx f)) x| ≤ B3 ∧ |dx (dy (dy f)) x| ≤ B3 ∧
  |dy (dx (dx f)) x| ≤ B3 ∧ |dy (dx (dy f)) x| ≤ B3 ∧ |dy (dy (dx f)) x| ≤ B3 ∧ |dy (dy (dy f)) x| ≤ B3

lemma dx_const_mul_eq (c : ℝ) {f : ℂ → ℝ} (hf : ContDiff ℝ smTop f) :
    dx (fun u => c * f u) = fun u => c * dx f u := funext fun u => by
  have hd := ((hasDerivAt_x_comp (hf.differentiable smTop_ne_zero u)).congr_deriv
    (dx_eq_fderiv (hf.differentiable smTop_ne_zero u)).symm).const_mul c
  exact hd.deriv

lemma dy_const_mul_eq (c : ℝ) {f : ℂ → ℝ} (hf : ContDiff ℝ smTop f) :
    dy (fun u => c * f u) = fun u => c * dy f u := funext fun u => by
  have hd := ((hasDerivAt_y_comp (hf.differentiable smTop_ne_zero u)).congr_deriv
    (dy_eq_fderiv (hf.differentiable smTop_ne_zero u)).symm).const_mul c
  exact hd.deriv

lemma dx_add_eq {f g : ℂ → ℝ} (hf : ContDiff ℝ smTop f) (hg : ContDiff ℝ smTop g) :
    dx (fun u => f u + g u) = fun u => dx f u + dx g u := funext fun u => by
  have h1 := (hasDerivAt_x_comp (hf.differentiable smTop_ne_zero u)).congr_deriv
    (dx_eq_fderiv (hf.differentiable smTop_ne_zero u)).symm
  have h2 := (hasDerivAt_x_comp (hg.differentiable smTop_ne_zero u)).congr_deriv
    (dx_eq_fderiv (hg.differentiable smTop_ne_zero u)).symm
  exact (h1.add h2).deriv

lemma dy_add_eq {f g : ℂ → ℝ} (hf : ContDiff ℝ smTop f) (hg : ContDiff ℝ smTop g) :
    dy (fun u => f u + g u) = fun u => dy f u + dy g u := funext fun u => by
  have h1 := (hasDerivAt_y_comp (hf.differentiable smTop_ne_zero u)).congr_deriv
    (dy_eq_fderiv (hf.differentiable smTop_ne_zero u)).symm
  have h2 := (hasDerivAt_y_comp (hg.differentiable smTop_ne_zero u)).congr_deriv
    (dy_eq_fderiv (hg.differentiable smTop_ne_zero u)).symm
  exact (h1.add h2).deriv

lemma dx_mul_eq {f g : ℂ → ℝ} (hf : ContDiff ℝ smTop f) (hg : ContDiff ℝ smTop g) :
    dx (fun u => f u * g u) = fun u => dx f u * g u + f u * dx g u := funext fun u => by
  have h1 := (hasDerivAt_x_comp (hf.differentiable smTop_ne_zero u)).congr_deriv
    (dx_eq_fderiv (hf.differentiable smTop_ne_zero u)).symm
  have h2 := (hasDerivAt_x_comp (hg.differentiable smTop_ne_zero u)).congr_deriv
    (dx_eq_fderiv (hg.differentiable smTop_ne_zero u)).symm
  have hfn : (fun t : ℝ => f (u + (t : ℂ)) * g (u + (t : ℂ))) =
      (fun t : ℝ => f (u + (t : ℂ))) * (fun t : ℝ => g (u + (t : ℂ))) := rfl
  change deriv (fun t : ℝ => f (u + (t : ℂ)) * g (u + (t : ℂ))) 0 = _
  rw [hfn]; exact (h1.mul h2).deriv.trans (by simp only [Complex.ofReal_zero, add_zero])

lemma dy_mul_eq {f g : ℂ → ℝ} (hf : ContDiff ℝ smTop f) (hg : ContDiff ℝ smTop g) :
    dy (fun u => f u * g u) = fun u => dy f u * g u + f u * dy g u := funext fun u => by
  have h1 := (hasDerivAt_y_comp (hf.differentiable smTop_ne_zero u)).congr_deriv
    (dy_eq_fderiv (hf.differentiable smTop_ne_zero u)).symm
  have h2 := (hasDerivAt_y_comp (hg.differentiable smTop_ne_zero u)).congr_deriv
    (dy_eq_fderiv (hg.differentiable smTop_ne_zero u)).symm
  have hfn : (fun t : ℝ => f (u + Complex.I * (t : ℂ)) * g (u + Complex.I * (t : ℂ))) =
      (fun t : ℝ => f (u + Complex.I * (t : ℂ))) * (fun t : ℝ => g (u + Complex.I * (t : ℂ))) := rfl
  change deriv (fun t : ℝ => f (u + Complex.I * (t : ℂ)) * g (u + Complex.I * (t : ℂ))) 0 = _
  rw [hfn]; exact (h1.mul h2).deriv.trans (by simp only [Complex.ofReal_zero, mul_zero, add_zero])

lemma dx_affine_eq {φ : ℂ → ℝ} (hφ : ContDiff ℝ smTop φ) (a : ℝ) (c : ℂ) :
    dx (fun u => φ (a • u + c)) = fun u => a * dx φ (a • u + c) := funext fun u => by
  have hlin : HasDerivAt (fun t : ℝ => a • (u + (t : ℂ)) + c) (a : ℂ) 0 := by
    have h1 : (fun t : ℝ => a • (u + (t : ℂ)) + c) = fun t : ℝ => (a • u + c) + (a : ℂ) * (t : ℂ) :=
      funext fun t => by rw [Complex.real_smul, Complex.real_smul]; ring
    rw [h1]
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul (a : ℂ)).const_add (a • u + c)
  have h0 : a • (u + ((0 : ℝ) : ℂ)) + c = a • u + c := by simp
  have hfd : HasFDerivAt φ (fderiv ℝ φ (a • u + c)) (a • (u + ((0 : ℝ) : ℂ)) + c) := by
    rw [h0]; exact (hφ.differentiable smTop_ne_zero _).hasFDerivAt
  have hcomp := hfd.comp_hasDerivAt (0 : ℝ) hlin
  change deriv (φ ∘ fun t : ℝ => a • (u + (t : ℂ)) + c) 0 = _
  rw [hcomp.deriv, dx_eq_fderiv (hφ.differentiable smTop_ne_zero _)]
  have ha : (a : ℂ) = a • (1 : ℂ) := by rw [Complex.real_smul, mul_one]
  rw [ha, map_smul, smul_eq_mul]

lemma dy_affine_eq {φ : ℂ → ℝ} (hφ : ContDiff ℝ smTop φ) (a : ℝ) (c : ℂ) :
    dy (fun u => φ (a • u + c)) = fun u => a * dy φ (a • u + c) := funext fun u => by
  have hlin : HasDerivAt (fun t : ℝ => a • (u + Complex.I * (t : ℂ)) + c) ((a : ℂ) * Complex.I) 0 := by
    have h1 : (fun t : ℝ => a • (u + Complex.I * (t : ℂ)) + c) =
        fun t : ℝ => (a • u + c) + ((a : ℂ) * Complex.I) * (t : ℂ) :=
      funext fun t => by rw [Complex.real_smul, Complex.real_smul]; ring
    rw [h1]
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul ((a : ℂ) * Complex.I)).const_add (a • u + c)
  have h0 : a • (u + Complex.I * ((0 : ℝ) : ℂ)) + c = a • u + c := by simp
  have hfd : HasFDerivAt φ (fderiv ℝ φ (a • u + c)) (a • (u + Complex.I * ((0 : ℝ) : ℂ)) + c) := by
    rw [h0]; exact (hφ.differentiable smTop_ne_zero _).hasFDerivAt
  have hcomp := hfd.comp_hasDerivAt (0 : ℝ) hlin
  change deriv (φ ∘ fun t : ℝ => a • (u + Complex.I * (t : ℂ)) + c) 0 = _
  rw [hcomp.deriv, dy_eq_fderiv (hφ.differentiable smTop_ne_zero _)]
  have ha : (a : ℂ) * Complex.I = a • Complex.I := by rw [Complex.real_smul]
  rw [ha, map_smul, smul_eq_mul]

lemma c3Bound_const_mul {f : ℂ → ℝ} (hf : ContDiff ℝ smTop f) (c : ℝ) {x : ℂ} {B0 B1 B2 B3 : ℝ}
    (hb : C3BoundAt f x B0 B1 B2 B3) :
    C3BoundAt (fun u => c * f u) x (|c| * B0) (|c| * B1) (|c| * B2) (|c| * B3) := by
  have hfx := contDiff_dx hf; have hfy := contDiff_dy hf
  have hxx := contDiff_dx hfx; have hxy := contDiff_dx hfy
  have hyx := contDiff_dy hfx; have hyy := contDiff_dy hfy
  rcases hb with ⟨h0, hx, hy, h2xx, h2xy, h2yx, h2yy, h3xxx, h3xxy, h3xyx, h3xyy, h3yxx, h3yxy, h3yyx, h3yyy⟩
  have hm : ∀ v B : ℝ, |v| ≤ B → |c * v| ≤ |c| * B := fun v B h => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left h (abs_nonneg c)
  dsimp only [C3BoundAt]
  rw [dx_const_mul_eq c hf, dy_const_mul_eq c hf,
      dx_const_mul_eq c hfx, dx_const_mul_eq c hfy, dy_const_mul_eq c hfx, dy_const_mul_eq c hfy,
      dx_const_mul_eq c hxx, dx_const_mul_eq c hxy, dx_const_mul_eq c hyx, dx_const_mul_eq c hyy,
      dy_const_mul_eq c hxx, dy_const_mul_eq c hxy, dy_const_mul_eq c hyx, dy_const_mul_eq c hyy]
  exact ⟨hm _ _ h0, hm _ _ hx, hm _ _ hy,
    hm _ _ h2xx, hm _ _ h2xy, hm _ _ h2yx, hm _ _ h2yy,
    hm _ _ h3xxx, hm _ _ h3xxy, hm _ _ h3xyx, hm _ _ h3xyy,
    hm _ _ h3yxx, hm _ _ h3yxy, hm _ _ h3yyx, hm _ _ h3yyy⟩

lemma c3Bound_add {f g : ℂ → ℝ} (hf : ContDiff ℝ smTop f) (hg : ContDiff ℝ smTop g)
    {x : ℂ} {A0 A1 A2 A3 B0 B1 B2 B3 : ℝ}
    (ha : C3BoundAt f x A0 A1 A2 A3) (hb : C3BoundAt g x B0 B1 B2 B3) :
    C3BoundAt (fun u => f u + g u) x (A0 + B0) (A1 + B1) (A2 + B2) (A3 + B3) := by
  have hfx := contDiff_dx hf; have hfy := contDiff_dy hf
  have hgx := contDiff_dx hg; have hgy := contDiff_dy hg
  have hfxx := contDiff_dx hfx; have hfxy := contDiff_dx hfy
  have hfyx := contDiff_dy hfx; have hfyy := contDiff_dy hfy
  have hgxx := contDiff_dx hgx; have hgxy := contDiff_dx hgy
  have hgyx := contDiff_dy hgx; have hgyy := contDiff_dy hgy
  rcases ha with ⟨a0, ax, ay, a2xx, a2xy, a2yx, a2yy, a3xxx, a3xxy, a3xyx, a3xyy, a3yxx, a3yxy, a3yyx, a3yyy⟩
  rcases hb with ⟨b0, bx, by_, b2xx, b2xy, b2yx, b2yy, b3xxx, b3xxy, b3xyx, b3xyy, b3yxx, b3yxy, b3yyx, b3yyy⟩
  have hadd : ∀ u v A B : ℝ, |u| ≤ A → |v| ≤ B → |u + v| ≤ A + B := fun u v A B hu hv =>
    (abs_add_le u v).trans (add_le_add hu hv)
  dsimp only [C3BoundAt]
  rw [dx_add_eq hf hg, dy_add_eq hf hg,
      dx_add_eq hfx hgx, dx_add_eq hfy hgy, dy_add_eq hfx hgx, dy_add_eq hfy hgy,
      dx_add_eq hfxx hgxx, dx_add_eq hfxy hgxy, dx_add_eq hfyx hgyx, dx_add_eq hfyy hgyy,
      dy_add_eq hfxx hgxx, dy_add_eq hfxy hgxy, dy_add_eq hfyx hgyx, dy_add_eq hfyy hgyy]
  exact ⟨hadd _ _ _ _ a0 b0, hadd _ _ _ _ ax bx, hadd _ _ _ _ ay by_,
    hadd _ _ _ _ a2xx b2xx, hadd _ _ _ _ a2xy b2xy, hadd _ _ _ _ a2yx b2yx, hadd _ _ _ _ a2yy b2yy,
    hadd _ _ _ _ a3xxx b3xxx, hadd _ _ _ _ a3xxy b3xxy, hadd _ _ _ _ a3xyx b3xyx, hadd _ _ _ _ a3xyy b3xyy,
    hadd _ _ _ _ a3yxx b3yxx, hadd _ _ _ _ a3yxy b3yxy, hadd _ _ _ _ a3yyx b3yyx, hadd _ _ _ _ a3yyy b3yyy⟩

lemma c3Bound_affine_comp {φ : ℂ → ℝ} (hφ : ContDiff ℝ smTop φ) {a : ℝ} (ha : 0 ≤ a) (c x : ℂ)
    {M : ℝ} (hb : C3BoundAt φ (a • x + c) M M M M) :
    C3BoundAt (fun u => φ (a • u + c)) x M (a * M) (a ^ 2 * M) (a ^ 3 * M) := by
  have h1 : ContDiff ℝ smTop (fun u : ℂ => a • u + c) :=
    ((contDiff_const (c := a)).smul contDiff_id).add contDiff_const
  have hφx := contDiff_dx hφ; have hφy := contDiff_dy hφ
  have hφxx := contDiff_dx hφx; have hφxy := contDiff_dx hφy
  have hφyx := contDiff_dy hφx; have hφyy := contDiff_dy hφy
  have hgx : ContDiff ℝ smTop (fun u => dx φ (a • u + c)) := hφx.comp h1
  have hgy : ContDiff ℝ smTop (fun u => dy φ (a • u + c)) := hφy.comp h1
  have hgxx : ContDiff ℝ smTop (fun u => dx (dx φ) (a • u + c)) := hφxx.comp h1
  have hgxy : ContDiff ℝ smTop (fun u => dx (dy φ) (a • u + c)) := hφxy.comp h1
  have hgyx : ContDiff ℝ smTop (fun u => dy (dx φ) (a • u + c)) := hφyx.comp h1
  have hgyy : ContDiff ℝ smTop (fun u => dy (dy φ) (a • u + c)) := hφyy.comp h1
  rcases hb with ⟨h0, hx, hy, h2xx, h2xy, h2yx, h2yy, h3xxx, h3xxy, h3xyx, h3xyy, h3yxx, h3yxy, h3yyx, h3yyy⟩
  have hm1 : ∀ v : ℝ, |v| ≤ M → |a * v| ≤ a * M := fun v hv => by
    rw [abs_mul, abs_of_nonneg ha]; exact mul_le_mul_of_nonneg_left hv ha
  have hm2 : ∀ v : ℝ, |v| ≤ M → |a * (a * v)| ≤ a ^ 2 * M := fun v hv => by
    rw [show a * (a * v) = a ^ 2 * v by ring, abs_mul, abs_of_nonneg (sq_nonneg a)]
    exact mul_le_mul_of_nonneg_left hv (sq_nonneg a)
  have hm3 : ∀ v : ℝ, |v| ≤ M → |a * (a * (a * v))| ≤ a ^ 3 * M := fun v hv => by
    rw [show a * (a * (a * v)) = a ^ 3 * v by ring, abs_mul, abs_of_nonneg (pow_nonneg ha 3)]
    exact mul_le_mul_of_nonneg_left hv (pow_nonneg ha 3)
  dsimp only [C3BoundAt]
  rw [dx_affine_eq hφ a c, dy_affine_eq hφ a c,
      dx_const_mul_eq a hgx, dx_affine_eq hφx a c,
      dx_const_mul_eq a hgy, dx_affine_eq hφy a c,
      dy_const_mul_eq a hgx, dy_affine_eq hφx a c,
      dy_const_mul_eq a hgy, dy_affine_eq hφy a c,
      dx_const_mul_eq a (contDiff_const.mul hgxx), dx_const_mul_eq a hgxx, dx_affine_eq hφxx a c,
      dx_const_mul_eq a (contDiff_const.mul hgxy), dx_const_mul_eq a hgxy, dx_affine_eq hφxy a c,
      dx_const_mul_eq a (contDiff_const.mul hgyx), dx_const_mul_eq a hgyx, dx_affine_eq hφyx a c,
      dx_const_mul_eq a (contDiff_const.mul hgyy), dx_const_mul_eq a hgyy, dx_affine_eq hφyy a c,
      dy_const_mul_eq a (contDiff_const.mul hgxx), dy_const_mul_eq a hgxx, dy_affine_eq hφxx a c,
      dy_const_mul_eq a (contDiff_const.mul hgxy), dy_const_mul_eq a hgxy, dy_affine_eq hφxy a c,
      dy_const_mul_eq a (contDiff_const.mul hgyx), dy_const_mul_eq a hgyx, dy_affine_eq hφyx a c,
      dy_const_mul_eq a (contDiff_const.mul hgyy), dy_const_mul_eq a hgyy, dy_affine_eq hφyy a c]
  exact ⟨h0, hm1 _ hx, hm1 _ hy,
    hm2 _ h2xx, hm2 _ h2xy, hm2 _ h2yx, hm2 _ h2yy,
    hm3 _ h3xxx, hm3 _ h3xxy, hm3 _ h3xyx, hm3 _ h3xyy,
    hm3 _ h3yxx, hm3 _ h3yxy, hm3 _ h3yyx, hm3 _ h3yyy⟩

lemma c3Bound_mul_prod {f g : ℂ → ℝ} (hf : ContDiff ℝ smTop f) (hg : ContDiff ℝ smTop g)
    {x : ℂ} {A0 A1 A2 A3 B0 B1 B2 B3 : ℝ}
    (hA0 : 0 ≤ A0) (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2) (_hA3 : 0 ≤ A3)
    (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1) (hB2 : 0 ≤ B2) (_hB3 : 0 ≤ B3)
    (ha : C3BoundAt f x A0 A1 A2 A3) (hb : C3BoundAt g x B0 B1 B2 B3) :
    C3BoundAt (fun u => f u * g u) x
      (A0 * B0)
      (A1 * B0 + A0 * B1)
      (A2 * B0 + 2 * A1 * B1 + A0 * B2)
      (A3 * B0 + 3 * A2 * B1 + 3 * A1 * B2 + A0 * B3) := by
  have hfx := contDiff_dx hf; have hfy := contDiff_dy hf
  have hgx := contDiff_dx hg; have hgy := contDiff_dy hg
  have hfxx := contDiff_dx hfx; have hfxy := contDiff_dx hfy
  have hfyx := contDiff_dy hfx; have hfyy := contDiff_dy hfy
  have hgxx := contDiff_dx hgx; have hgxy := contDiff_dx hgy
  have hgyx := contDiff_dy hgx; have hgyy := contDiff_dy hgy
  rcases ha with ⟨a0, ax, ay, a2xx, a2xy, a2yx, a2yy, a3xxx, a3xxy, a3xyx, a3xyy, a3yxx, a3yxy, a3yyx, a3yyy⟩
  rcases hb with ⟨b0, bx, by_, b2xx, b2xy, b2yx, b2yy, b3xxx, b3xxy, b3xyx, b3xyy, b3yxx, b3yxy, b3yyx, b3yyy⟩
  have h1 : ∀ u v U V : ℝ, 0 ≤ U → 0 ≤ V → |u| ≤ U → |v| ≤ V → |u * v| ≤ U * V :=
    fun u v U V _ hV hu hv => by rw [abs_mul]; exact mul_le_mul hu hv (abs_nonneg _) (le_trans (abs_nonneg _) hu)
  have h2 : ∀ u1 v1 u2 v2 : ℝ, |u1| ≤ A1 → |v1| ≤ B0 → |u2| ≤ A0 → |v2| ≤ B1 →
      |u1 * v1 + u2 * v2| ≤ A1 * B0 + A0 * B1 := fun u1 v1 u2 v2 p1 q1 p2 q2 =>
    (abs_add_le _ _).trans (add_le_add (h1 _ _ _ _ hA1 hB0 p1 q1) (h1 _ _ _ _ hA0 hB1 p2 q2))
  have h3 : ∀ u1 v1 u2 v2 u3 v3 u4 v4 : ℝ,
      |u1| ≤ A2 → |v1| ≤ B0 → |u2| ≤ A1 → |v2| ≤ B1 →
      |u3| ≤ A1 → |v3| ≤ B1 → |u4| ≤ A0 → |v4| ≤ B2 →
      |(u1 * v1 + u2 * v2) + (u3 * v3 + u4 * v4)| ≤ A2 * B0 + 2 * A1 * B1 + A0 * B2 :=
    fun _ _ _ _ _ _ _ _ p1 q1 p2 q2 p3 q3 p4 q4 => by
      have s1 := (abs_add_le _ _).trans (add_le_add (h1 _ _ _ _ hA2 hB0 p1 q1) (h1 _ _ _ _ hA1 hB1 p2 q2))
      have s2 := (abs_add_le _ _).trans (add_le_add (h1 _ _ _ _ hA1 hB1 p3 q3) (h1 _ _ _ _ hA0 hB2 p4 q4))
      have s3 := (abs_add_le _ _).trans (add_le_add s1 s2)
      linarith only [s3]
  have h4 : ∀ u1 v1 u2 v2 u3 v3 u4 v4 u5 v5 u6 v6 u7 v7 u8 v8 : ℝ,
      |u1| ≤ A3 → |v1| ≤ B0 → |u2| ≤ A2 → |v2| ≤ B1 →
      |u3| ≤ A2 → |v3| ≤ B1 → |u4| ≤ A1 → |v4| ≤ B2 →
      |u5| ≤ A2 → |v5| ≤ B1 → |u6| ≤ A1 → |v6| ≤ B2 →
      |u7| ≤ A1 → |v7| ≤ B2 → |u8| ≤ A0 → |v8| ≤ B3 →
      |((u1 * v1 + u2 * v2) + (u3 * v3 + u4 * v4)) + ((u5 * v5 + u6 * v6) + (u7 * v7 + u8 * v8))| ≤
        A3 * B0 + 3 * A2 * B1 + 3 * A1 * B2 + A0 * B3 :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p1 q1 p2 q2 p3 q3 p4 q4 p5 q5 p6 q6 p7 q7 p8 q8 => by
      have t1 := (abs_add_le _ _).trans (add_le_add (h1 _ _ _ _ _hA3 hB0 p1 q1) (h1 _ _ _ _ hA2 hB1 p2 q2))
      have t2 := (abs_add_le _ _).trans (add_le_add (h1 _ _ _ _ hA2 hB1 p3 q3) (h1 _ _ _ _ hA1 hB2 p4 q4))
      have t3 := (abs_add_le _ _).trans (add_le_add (h1 _ _ _ _ hA2 hB1 p5 q5) (h1 _ _ _ _ hA1 hB2 p6 q6))
      have t4 := (abs_add_le _ _).trans (add_le_add (h1 _ _ _ _ hA1 hB2 p7 q7) (h1 _ _ _ _ hA0 _hB3 p8 q8))
      have t12 := (abs_add_le _ _).trans (add_le_add t1 t2)
      have t34 := (abs_add_le _ _).trans (add_le_add t3 t4)
      have tall := (abs_add_le _ _).trans (add_le_add t12 t34)
      linarith only [tall]
  dsimp only [C3BoundAt]
  rw [dx_mul_eq hf hg, dy_mul_eq hf hg]
  rw [dx_add_eq (hfx.mul hg) (hf.mul hgx), dx_mul_eq hfx hg, dx_mul_eq hf hgx,
      dx_add_eq (hfy.mul hg) (hf.mul hgy), dx_mul_eq hfy hg, dx_mul_eq hf hgy,
      dy_add_eq (hfx.mul hg) (hf.mul hgx), dy_mul_eq hfx hg, dy_mul_eq hf hgx,
      dy_add_eq (hfy.mul hg) (hf.mul hgy), dy_mul_eq hfy hg, dy_mul_eq hf hgy]
  have expand_dx : ∀ {p1 q1 p2 q2 p3 q3 p4 q4 : ℂ → ℝ},
      ContDiff ℝ smTop p1 → ContDiff ℝ smTop q1 → ContDiff ℝ smTop p2 → ContDiff ℝ smTop q2 →
      ContDiff ℝ smTop p3 → ContDiff ℝ smTop q3 → ContDiff ℝ smTop p4 → ContDiff ℝ smTop q4 →
      dx (fun u => (p1 u * q1 u + p2 u * q2 u) + (p3 u * q3 u + p4 u * q4 u)) =
        fun u => ((dx p1 u * q1 u + p1 u * dx q1 u) + (dx p2 u * q2 u + p2 u * dx q2 u)) +
                 ((dx p3 u * q3 u + p3 u * dx q3 u) + (dx p4 u * q4 u + p4 u * dx q4 u)) :=
    fun hp1 hq1 hp2 hq2 hp3 hq3 hp4 hq4 => by
      rw [dx_add_eq ((hp1.mul hq1).add (hp2.mul hq2)) ((hp3.mul hq3).add (hp4.mul hq4)),
          dx_add_eq (hp1.mul hq1) (hp2.mul hq2), dx_add_eq (hp3.mul hq3) (hp4.mul hq4),
          dx_mul_eq hp1 hq1, dx_mul_eq hp2 hq2, dx_mul_eq hp3 hq3, dx_mul_eq hp4 hq4]
  have expand_dy : ∀ {p1 q1 p2 q2 p3 q3 p4 q4 : ℂ → ℝ},
      ContDiff ℝ smTop p1 → ContDiff ℝ smTop q1 → ContDiff ℝ smTop p2 → ContDiff ℝ smTop q2 →
      ContDiff ℝ smTop p3 → ContDiff ℝ smTop q3 → ContDiff ℝ smTop p4 → ContDiff ℝ smTop q4 →
      dy (fun u => (p1 u * q1 u + p2 u * q2 u) + (p3 u * q3 u + p4 u * q4 u)) =
        fun u => ((dy p1 u * q1 u + p1 u * dy q1 u) + (dy p2 u * q2 u + p2 u * dy q2 u)) +
                 ((dy p3 u * q3 u + p3 u * dy q3 u) + (dy p4 u * q4 u + p4 u * dy q4 u)) :=
    fun hp1 hq1 hp2 hq2 hp3 hq3 hp4 hq4 => by
      rw [dy_add_eq ((hp1.mul hq1).add (hp2.mul hq2)) ((hp3.mul hq3).add (hp4.mul hq4)),
          dy_add_eq (hp1.mul hq1) (hp2.mul hq2), dy_add_eq (hp3.mul hq3) (hp4.mul hq4),
          dy_mul_eq hp1 hq1, dy_mul_eq hp2 hq2, dy_mul_eq hp3 hq3, dy_mul_eq hp4 hq4]
  rw [expand_dx hfxx hg hfx hgx hfx hgx hf hgxx,
      expand_dx hfxy hg hfy hgx hfx hgy hf hgxy,
      expand_dx hfyx hg hfx hgy hfy hgx hf hgyx,
      expand_dx hfyy hg hfy hgy hfy hgy hf hgyy,
      expand_dy hfxx hg hfx hgx hfx hgx hf hgxx,
      expand_dy hfxy hg hfy hgx hfx hgy hf hgxy,
      expand_dy hfyx hg hfx hgy hfy hgx hf hgyx,
      expand_dy hfyy hg hfy hgy hfy hgy hf hgyy]
  refine ⟨h1 _ _ _ _ hA0 hB0 a0 b0,
    h2 _ _ _ _ ax b0 a0 bx, h2 _ _ _ _ ay b0 a0 by_,
    h3 _ _ _ _ _ _ _ _ a2xx b0 ax bx ax bx a0 b2xx,
    h3 _ _ _ _ _ _ _ _ a2xy b0 ay bx ax by_ a0 b2xy,
    h3 _ _ _ _ _ _ _ _ a2yx b0 ax by_ ay bx a0 b2yx,
    h3 _ _ _ _ _ _ _ _ a2yy b0 ay by_ ay by_ a0 b2yy,
    h4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a3xxx b0 a2xx bx a2xx bx ax b2xx a2xx bx ax b2xx ax b2xx a0 b3xxx,
    h4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a3xxy b0 a2xy bx a2xy bx ay b2xx a2xx by_ ax b2xy ax b2xy a0 b3xxy,
    h4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a3xyx b0 a2yx bx a2xx by_ ax b2xy a2xy bx ay b2xx ax b2yx a0 b3xyx,
    h4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a3xyy b0 a2yy bx a2xy by_ ay b2xy a2xy by_ ay b2xy ax b2yy a0 b3xyy,
    h4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a3yxx b0 a2xx by_ a2yx bx ax b2yx a2yx bx ax b2yx ay b2xx a0 b3yxx,
    h4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a3yxy b0 a2xy by_ a2yy bx ay b2yx a2yx by_ ax b2yy ay b2xy a0 b3yxy,
    h4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a3yyx b0 a2yx by_ a2yx by_ ax b2yy a2yy bx ay b2yx ay b2yx a0 b3yyx,
    h4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a3yyy b0 a2yy by_ a2yy by_ ay b2yy a2yy by_ ay b2yy ay b2yy a0 b3yyy⟩

lemma c3Bound_re_sub (b x : ℂ) : C3BoundAt (fun u : ℂ => u.re - b.re) x ‖x - b‖ 1 0 0 := by
  have h1 : dx (fun u : ℂ => u.re - b.re) = fun _ => (1 : ℝ) := funext fun u => by
    have hd : HasDerivAt (fun t : ℝ => (u + (t : ℂ)).re - b.re) 1 0 := by
      have : (fun t : ℝ => (u + (t : ℂ)).re - b.re) = fun t => u.re - b.re + t := funext fun t => by simp; ring
      rw [this]; simpa using (hasDerivAt_id (0 : ℝ)).const_add (u.re - b.re)
    exact hd.deriv
  have h2 : dy (fun u : ℂ => u.re - b.re) = fun _ => (0 : ℝ) := funext fun u => by
    have : (fun t : ℝ => (u + Complex.I * (t : ℂ)).re - b.re) = fun _ => u.re - b.re := funext fun t => by simp
    dsimp only [dy]; rw [this, deriv_const]
  have hc0 : ∀ c : ℝ, dx (fun _ : ℂ => c) = fun _ => 0 := fun c => funext fun _ => by dsimp [dx]; exact deriv_const _ _
  have hc0y : ∀ c : ℝ, dy (fun _ : ℂ => c) = fun _ => 0 := fun c => funext fun _ => by dsimp [dy]; exact deriv_const _ _
  dsimp only [C3BoundAt]
  rw [h1, h2, hc0, hc0, hc0y, hc0y, hc0, hc0y]
  refine ⟨?_, by simp, by simp, by simp, by simp, by simp, by simp,
    by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
  simpa only [Complex.sub_re] using Complex.abs_re_le_norm (x - b)

lemma c3Bound_im_sub (b x : ℂ) : C3BoundAt (fun u : ℂ => u.im - b.im) x ‖x - b‖ 1 0 0 := by
  have h1 : dx (fun u : ℂ => u.im - b.im) = fun _ => (0 : ℝ) := funext fun u => by
    have : (fun t : ℝ => (u + (t : ℂ)).im - b.im) = fun _ => u.im - b.im := funext fun t => by simp
    dsimp only [dx]; rw [this, deriv_const]
  have h2 : dy (fun u : ℂ => u.im - b.im) = fun _ => (1 : ℝ) := funext fun u => by
    have hd : HasDerivAt (fun t : ℝ => (u + Complex.I * (t : ℂ)).im - b.im) 1 0 := by
      have : (fun t : ℝ => (u + Complex.I * (t : ℂ)).im - b.im) = fun t => u.im - b.im + t := funext fun t => by simp; ring
      rw [this]; simpa using (hasDerivAt_id (0 : ℝ)).const_add (u.im - b.im)
    exact hd.deriv
  have hc0 : ∀ c : ℝ, dx (fun _ : ℂ => c) = fun _ => 0 := fun c => funext fun _ => by dsimp [dx]; exact deriv_const _ _
  have hc0y : ∀ c : ℝ, dy (fun _ : ℂ => c) = fun _ => 0 := fun c => funext fun _ => by dsimp [dy]; exact deriv_const _ _
  dsimp only [C3BoundAt]
  rw [h1, h2, hc0, hc0, hc0y, hc0y, hc0, hc0y]
  refine ⟨?_, by simp, by simp, by simp, by simp, by simp, by simp,
    by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
  simpa only [Complex.sub_im] using Complex.abs_im_le_norm (x - b)

lemma c3Bound_param_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [BorelSpace E] [SecondCountableTopology E]
    {K U : Set E} (hK : IsCompact K) (hK_meas : MeasurableSet K) (hK_fin : volume K ≠ ⊤)
    (hU : IsOpen U) (hKU : K ⊆ U)
    {F : ℂ → E → ℝ} (hF : ContDiffOn ℝ smTop (fun p : ℂ × E => F p.1 p.2) (Set.univ ×ˢ U))
    {x : ℂ} {B0 B1 B2 B3 : E → ℝ}
    (hB0 : IntegrableOn B0 K) (hB1 : IntegrableOn B1 K) (hB2 : IntegrableOn B2 K) (hB3 : IntegrableOn B3 K)
    (hpt : ∀ y ∈ K, C3BoundAt (fun u => F u y) x (B0 y) (B1 y) (B2 y) (B3 y)) :
    C3BoundAt (fun u => ∫ y in K, F u y) x
      (∫ y in K, B0 y) (∫ y in K, B1 y) (∫ y in K, B2 y) (∫ y in K, B3 y) := by
  have hstep_dx : ∀ (G : ℂ → E → ℝ), ContDiffOn ℝ smTop (fun p : ℂ × E => G p.1 p.2) (Set.univ ×ˢ U) →
      ContDiffOn ℝ smTop (fun p : ℂ × E => dx (fun u => G u p.2) p.1) (Set.univ ×ˢ U) :=
    fun _ hG => contDiffOn_dx_param hU hG
  have hstep_dy : ∀ (G : ℂ → E → ℝ), ContDiffOn ℝ smTop (fun p : ℂ × E => G p.1 p.2) (Set.univ ×ˢ U) →
      ContDiffOn ℝ smTop (fun p : ℂ × E => dy (fun u => G u p.2) p.1) (Set.univ ×ˢ U) :=
    fun _ hG => contDiffOn_dy_param hU hG
  have hint_le : ∀ (G : ℂ → E → ℝ) {B : E → ℝ},
      ContDiffOn ℝ smTop (fun p : ℂ × E => G p.1 p.2) (Set.univ ×ˢ U) →
      IntegrableOn B K → (∀ y ∈ K, |G x y| ≤ B y) → |∫ y in K, G x y| ≤ ∫ y in K, B y := by
    intro G B hG hB hle
    have hpair_c : ContinuousOn (fun y : E => (x, y)) K :=
      continuousOn_const.prodMk continuousOn_id
    have hGc : ContinuousOn (G x) K :=
      hG.continuousOn.comp hpair_c fun y hy => ⟨Set.mem_univ _, hKU hy⟩
    have hGi : IntegrableOn (G x) K := continuousOn_integrableOn_of_fin hK hK_meas hK_fin hGc
    calc |∫ y in K, G x y| ≤ ∫ y in K, |G x y| := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (G x)
      _ ≤ ∫ y in K, B y := setIntegral_mono_on hGi.norm hB hK_meas hle
  let Fx : ℂ → E → ℝ := fun u y => dx (fun v => F v y) u
  let Fy : ℂ → E → ℝ := fun u y => dy (fun v => F v y) u
  let Fxx : ℂ → E → ℝ := fun u y => dx (fun v => Fx v y) u
  let Fxy : ℂ → E → ℝ := fun u y => dx (fun v => Fy v y) u
  let Fyx : ℂ → E → ℝ := fun u y => dy (fun v => Fx v y) u
  let Fyy : ℂ → E → ℝ := fun u y => dy (fun v => Fy v y) u
  let Fxxx : ℂ → E → ℝ := fun u y => dx (fun v => Fxx v y) u
  let Fxxy : ℂ → E → ℝ := fun u y => dx (fun v => Fxy v y) u
  let Fxyx : ℂ → E → ℝ := fun u y => dx (fun v => Fyx v y) u
  let Fxyy : ℂ → E → ℝ := fun u y => dx (fun v => Fyy v y) u
  let Fyxx : ℂ → E → ℝ := fun u y => dy (fun v => Fxx v y) u
  let Fyxy : ℂ → E → ℝ := fun u y => dy (fun v => Fxy v y) u
  let Fyyx : ℂ → E → ℝ := fun u y => dy (fun v => Fyx v y) u
  let Fyyy : ℂ → E → ℝ := fun u y => dy (fun v => Fyy v y) u
  have hFx : ContDiffOn ℝ smTop (fun p : ℂ × E => Fx p.1 p.2) (Set.univ ×ˢ U) := hstep_dx F hF
  have hFy : ContDiffOn ℝ smTop (fun p : ℂ × E => Fy p.1 p.2) (Set.univ ×ˢ U) := hstep_dy F hF
  have hFxx : ContDiffOn ℝ smTop (fun p : ℂ × E => Fxx p.1 p.2) (Set.univ ×ˢ U) := hstep_dx Fx hFx
  have hFxy : ContDiffOn ℝ smTop (fun p : ℂ × E => Fxy p.1 p.2) (Set.univ ×ˢ U) := hstep_dx Fy hFy
  have hFyx : ContDiffOn ℝ smTop (fun p : ℂ × E => Fyx p.1 p.2) (Set.univ ×ˢ U) := hstep_dy Fx hFx
  have hFyy : ContDiffOn ℝ smTop (fun p : ℂ × E => Fyy p.1 p.2) (Set.univ ×ˢ U) := hstep_dy Fy hFy
  have hFxxx : ContDiffOn ℝ smTop (fun p : ℂ × E => Fxxx p.1 p.2) (Set.univ ×ˢ U) := hstep_dx Fxx hFxx
  have hFxxy : ContDiffOn ℝ smTop (fun p : ℂ × E => Fxxy p.1 p.2) (Set.univ ×ˢ U) := hstep_dx Fxy hFxy
  have hFxyx : ContDiffOn ℝ smTop (fun p : ℂ × E => Fxyx p.1 p.2) (Set.univ ×ˢ U) := hstep_dx Fyx hFyx
  have hFxyy : ContDiffOn ℝ smTop (fun p : ℂ × E => Fxyy p.1 p.2) (Set.univ ×ˢ U) := hstep_dx Fyy hFyy
  have hFyxx : ContDiffOn ℝ smTop (fun p : ℂ × E => Fyxx p.1 p.2) (Set.univ ×ˢ U) := hstep_dy Fxx hFxx
  have hFyxy : ContDiffOn ℝ smTop (fun p : ℂ × E => Fyxy p.1 p.2) (Set.univ ×ˢ U) := hstep_dy Fxy hFxy
  have hFyyx : ContDiffOn ℝ smTop (fun p : ℂ × E => Fyyx p.1 p.2) (Set.univ ×ˢ U) := hstep_dy Fyx hFyx
  have hFyyy : ContDiffOn ℝ smTop (fun p : ℂ × E => Fyyy p.1 p.2) (Set.univ ×ˢ U) := hstep_dy Fyy hFyy
  have p0 := param_setIntegral_smooth hK hK_meas hK_fin hU hKU hF
  have px := param_setIntegral_smooth hK hK_meas hK_fin hU hKU hFx
  have py := param_setIntegral_smooth hK hK_meas hK_fin hU hKU hFy
  have pxx := param_setIntegral_smooth hK hK_meas hK_fin hU hKU hFxx
  have pxy := param_setIntegral_smooth hK hK_meas hK_fin hU hKU hFxy
  have pyx := param_setIntegral_smooth hK hK_meas hK_fin hU hKU hFyx
  have pyy := param_setIntegral_smooth hK hK_meas hK_fin hU hKU hFyy
  have e_x : dx (fun u => ∫ y in K, F u y) = fun u => ∫ y in K, Fx u y := funext p0.2.1
  have e_y : dy (fun u => ∫ y in K, F u y) = fun u => ∫ y in K, Fy u y := funext p0.2.2
  have e_xx : dx (dx (fun u => ∫ y in K, F u y)) = fun u => ∫ y in K, Fxx u y := by rw [e_x]; exact funext px.2.1
  have e_xy : dx (dy (fun u => ∫ y in K, F u y)) = fun u => ∫ y in K, Fxy u y := by rw [e_y]; exact funext py.2.1
  have e_yx : dy (dx (fun u => ∫ y in K, F u y)) = fun u => ∫ y in K, Fyx u y := by rw [e_x]; exact funext px.2.2
  have e_yy : dy (dy (fun u => ∫ y in K, F u y)) = fun u => ∫ y in K, Fyy u y := by rw [e_y]; exact funext py.2.2
  dsimp only [C3BoundAt]
  rw [e_xx, e_xy, e_yx, e_yy, e_x, e_y]
  rw [pxx.2.1 x, pxy.2.1 x, pyx.2.1 x, pyy.2.1 x, pxx.2.2 x, pxy.2.2 x, pyx.2.2 x, pyy.2.2 x]
  exact ⟨hint_le F hF hB0 fun y hy => (hpt y hy).1,
    hint_le Fx hFx hB1 fun y hy => (hpt y hy).2.1,
    hint_le Fy hFy hB1 fun y hy => (hpt y hy).2.2.1,
    hint_le Fxx hFxx hB2 fun y hy => (hpt y hy).2.2.2.1,
    hint_le Fxy hFxy hB2 fun y hy => (hpt y hy).2.2.2.2.1,
    hint_le Fyx hFyx hB2 fun y hy => (hpt y hy).2.2.2.2.2.1,
    hint_le Fyy hFyy hB2 fun y hy => (hpt y hy).2.2.2.2.2.2.1,
    hint_le Fxxx hFxxx hB3 fun y hy => (hpt y hy).2.2.2.2.2.2.2.1,
    hint_le Fxxy hFxxy hB3 fun y hy => (hpt y hy).2.2.2.2.2.2.2.2.1,
    hint_le Fxyx hFxyx hB3 fun y hy => (hpt y hy).2.2.2.2.2.2.2.2.2.1,
    hint_le Fxyy hFxyy hB3 fun y hy => (hpt y hy).2.2.2.2.2.2.2.2.2.2.1,
    hint_le Fyxx hFyxx hB3 fun y hy => (hpt y hy).2.2.2.2.2.2.2.2.2.2.2.1,
    hint_le Fyxy hFyxy hB3 fun y hy => (hpt y hy).2.2.2.2.2.2.2.2.2.2.2.2.1,
    hint_le Fyyx hFyyx hB3 fun y hy => (hpt y hy).2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hint_le Fyyy hFyyy hB3 fun y hy => (hpt y hy).2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

end GeoSampleMI1
