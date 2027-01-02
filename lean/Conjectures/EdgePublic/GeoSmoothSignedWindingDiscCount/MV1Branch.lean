import Mathlib
import Conjectures.EdgePublic.GeoSmoothSignedWindingDiscCount.MV1Taylor

open MeasureTheory Filter Topology Real
open scoped ContDiff BigOperators ENNReal

namespace GeoMV1

open GeoFreeBdy

private lemma mv1_hasDerivAt_xc {g : ℂ → ℂ} (hg : ContDiff ℝ sm g) (z : ℂ) :
    HasDerivAt (fun t : ℝ => g (z + (t : ℂ))) (dxc g z) 0 :=
  ((hg.comp (contDiff_const.add Complex.ofRealCLM.contDiff)).differentiable smTop_ne_zero 0).hasDerivAt

private lemma mv1_hasDerivAt_yc {g : ℂ → ℂ} (hg : ContDiff ℝ sm g) (z : ℂ) :
    HasDerivAt (fun t : ℝ => g (z + Complex.I * (t : ℂ))) (dyc g z) 0 :=
  ((hg.comp (contDiff_const.add (contDiff_const.mul Complex.ofRealCLM.contDiff))).differentiable smTop_ne_zero 0).hasDerivAt

private lemma mv1_natCast_le_smTop (n : ℕ) : (n : WithTop ℕ∞) ≤ smTop := by
  change ((n : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
  exact WithTop.coe_le_coe.mpr le_top

private lemma mv1_iteratedDeriv_add_left (n : ℕ) (g : ℝ → ℝ) (t u : ℝ) :
    iteratedDeriv n (fun s : ℝ => g (t + s)) u = iteratedDeriv n g (t + u) := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    rw [show iteratedDeriv n (fun s : ℝ => g (t + s)) = fun s => iteratedDeriv n g (t + s) from funext ih]
    exact deriv_comp_const_add (iteratedDeriv n g) t u

/-- Coordinate rotation of an entire GL solution preserves `SatisfiesEntireGL`. -/
noncomputable def magRot (θ : ℝ) (u : ℂ → ℂ) (w : ℂ) : ℂ :=
  u (Complex.exp (Complex.I * (θ : ℂ)) * w)

lemma satisfiesEntireGL_magRot {c_pot : ℝ} {u : ℂ → ℂ} (h : SatisfiesEntireGL c_pot u) (θ : ℝ) :
    SatisfiesEntireGL c_pot (magRot θ u) := by
  obtain ⟨hu, hbd, hpde⟩ := h
  set e : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have he_norm : ‖e‖ = 1 := by
    dsimp [e]; rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I]
  have hc : ContDiff ℝ sm (fun w : ℂ => e * w) := contDiff_const.mul contDiff_id
  refine ⟨hu.comp hc, fun w => by dsimp [magRot]; exact hbd _, fun w => ?_⟩
  have hdx_r : ∀ (g : ℂ → ℂ) (hg : ContDiff ℝ sm g) (z : ℂ),
      dxc (fun y => g (e * y)) z = e.re * dxc g (e * z) + e.im * dyc g (e * z) := fun g hg z => by
    have heq : (fun t : ℝ => g (e * (z + (t : ℂ)))) = fun t : ℝ => g (e * z + (t : ℂ) * e) :=
      funext fun t => by congr 1; ring
    unfold dxc; rw [heq]
    have hlin : HasDerivAt (fun t : ℝ => e * z + (t : ℂ) * e) e 0 := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const e).const_add (e * z)
    have hfd := HasFDerivAt.comp_hasDerivAt 0
      (by simpa using (diff_of_sm hg (e * z)).hasFDerivAt) hlin
    change deriv (g ∘ fun t : ℝ => e * z + (t : ℂ) * e) 0 = _
    rw [hfd.deriv]
    have hv : e = e.re • (1 : ℂ) + e.im • Complex.I := by apply Complex.ext <;> simp [Complex.real_smul]
    have happ : fderiv ℝ g (e * z) e = (e.re : ℂ) * dxc g (e * z) + (e.im : ℂ) * dyc g (e * z) := by
      have h := congrArg (fderiv ℝ g (e * z)) hv
      rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul,
          ← deriv_x_eq_fderiv (diff_of_sm hg (e * z)), ← deriv_y_eq_fderiv (diff_of_sm hg (e * z))] at h
      exact h
    exact happ
  have hdy_r : ∀ (g : ℂ → ℂ) (hg : ContDiff ℝ sm g) (z : ℂ),
      dyc (fun y => g (e * y)) z = -e.im * dxc g (e * z) + e.re * dyc g (e * z) := fun g hg z => by
    have heq : (fun t : ℝ => g (e * (z + Complex.I * (t : ℂ)))) =
        fun t : ℝ => g (e * z + (t : ℂ) * (Complex.I * e)) :=
      funext fun t => by congr 1; ring
    unfold dyc; rw [heq]
    have hlin : HasDerivAt (fun t : ℝ => e * z + (t : ℂ) * (Complex.I * e)) (Complex.I * e) 0 := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (Complex.I * e)).const_add (e * z)
    have hfd := HasFDerivAt.comp_hasDerivAt 0
      (by simpa using (diff_of_sm hg (e * z)).hasFDerivAt) hlin
    change deriv (g ∘ fun t : ℝ => e * z + (t : ℂ) * (Complex.I * e)) 0 = _
    rw [hfd.deriv]
    have hv : Complex.I * e = (-e.im) • (1 : ℂ) + e.re • Complex.I := by
      apply Complex.ext <;> simp [Complex.real_smul]
    have happ : fderiv ℝ g (e * z) (Complex.I * e) =
        -(e.im : ℂ) * dxc g (e * z) + (e.re : ℂ) * dyc g (e * z) := by
      have h := congrArg (fderiv ℝ g (e * z)) hv
      rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul,
          ← deriv_x_eq_fderiv (diff_of_sm hg (e * z)), ← deriv_y_eq_fderiv (diff_of_sm hg (e * z))] at h
      simpa [dxc, dyc] using h
    exact happ
  have hxx : dxc (dxc (magRot θ u)) w =
      e.re ^ 2 * dxc (dxc u) (e * w) + 2 * e.re * e.im * dxc (dyc u) (e * w) +
      e.im ^ 2 * dyc (dyc u) (e * w) := by
    have hfn : dxc (magRot θ u) = fun z => (e.re : ℂ) * dxc u (e * z) + (e.im : ℂ) * dyc u (e * z) :=
      funext fun z => hdx_r u hu z
    rw [hfn]
    have hadd : dxc (fun z => (e.re : ℂ) * dxc u (e * z) + (e.im : ℂ) * dyc u (e * z)) w =
        (e.re : ℂ) * dxc (fun z => dxc u (e * z)) w +
        (e.im : ℂ) * dxc (fun z => dyc u (e * z)) w := by
      unfold dxc
      have hA : HasDerivAt (fun t : ℝ => (e.re : ℂ) * dxc u (e * (w + (t : ℂ))))
          ((e.re : ℂ) * dxc (fun z => dxc u (e * z)) w) 0 :=
        (mv1_hasDerivAt_xc ((contDiff_dxc hu).comp hc) w).const_mul (e.re : ℂ)
      have hB : HasDerivAt (fun t : ℝ => (e.im : ℂ) * dyc u (e * (w + (t : ℂ))))
          ((e.im : ℂ) * dxc (fun z => dyc u (e * z)) w) 0 :=
        (mv1_hasDerivAt_xc ((contDiff_dyc hu).comp hc) w).const_mul (e.im : ℂ)
      exact (hA.add hB).deriv
    rw [hadd, hdx_r (dxc u) (contDiff_dxc hu) w, hdx_r (dyc u) (contDiff_dyc hu) w,
        ← dxc_dyc_comm hu (e * w)]
    push_cast; ring
  have hyy : dyc (dyc (magRot θ u)) w =
      e.im ^ 2 * dxc (dxc u) (e * w) - 2 * e.re * e.im * dxc (dyc u) (e * w) +
      e.re ^ 2 * dyc (dyc u) (e * w) := by
    have hfn : dyc (magRot θ u) = fun z => ((-e.im : ℝ) : ℂ) * dxc u (e * z) + (e.re : ℂ) * dyc u (e * z) :=
      funext fun z => hdy_r u hu z
    rw [hfn]
    have hadd : dyc (fun z => ((-e.im : ℝ) : ℂ) * dxc u (e * z) + (e.re : ℂ) * dyc u (e * z)) w =
        ((-e.im : ℝ) : ℂ) * dyc (fun z => dxc u (e * z)) w +
        (e.re : ℂ) * dyc (fun z => dyc u (e * z)) w := by
      unfold dyc
      have hA : HasDerivAt (fun t : ℝ => ((-e.im : ℝ) : ℂ) * dxc u (e * (w + Complex.I * (t : ℂ))))
          (((-e.im : ℝ) : ℂ) * dyc (fun z => dxc u (e * z)) w) 0 :=
        (mv1_hasDerivAt_yc ((contDiff_dxc hu).comp hc) w).const_mul ((-e.im : ℝ) : ℂ)
      have hB : HasDerivAt (fun t : ℝ => (e.re : ℂ) * dyc u (e * (w + Complex.I * (t : ℂ))))
          ((e.re : ℂ) * dyc (fun z => dyc u (e * z)) w) 0 :=
        (mv1_hasDerivAt_yc ((contDiff_dyc hu).comp hc) w).const_mul (e.re : ℂ)
      exact (hA.add hB).deriv
    rw [hadd, hdy_r (dxc u) (contDiff_dxc hu) w, hdy_r (dyc u) (contDiff_dyc hu) w,
        ← dxc_dyc_comm hu (e * w)]
    push_cast; ring
  have he_sq : e.re ^ 2 + e.im ^ 2 = 1 := by
    have := congrArg (fun t : ℝ => t ^ 2) he_norm
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at this
    simpa [sq] using this
  have hnorm_eq : ‖magRot θ u w‖ = ‖u (e * w)‖ := rfl
  have hp := hpde (e * w)
  unfold lapc at hp ⊢
  rw [hxx, hyy, show dxc (magRot θ u) w = dxc (fun y => u (e * y)) w from rfl, hdx_r u hu w, show dyc (magRot θ u) w = dyc (fun y => u (e * y)) w from rfl, hdy_r u hu w, hnorm_eq]
  have hlap_eq :
      (e.re : ℂ) ^ 2 * dxc (dxc u) (e * w) + 2 * (e.re : ℂ) * (e.im : ℂ) * dxc (dyc u) (e * w) +
      (e.im : ℂ) ^ 2 * dyc (dyc u) (e * w) +
      ((e.im : ℂ) ^ 2 * dxc (dxc u) (e * w) - 2 * (e.re : ℂ) * (e.im : ℂ) * dxc (dyc u) (e * w) +
       (e.re : ℂ) ^ 2 * dyc (dyc u) (e * w)) =
      ((e.re ^ 2 + e.im ^ 2 : ℝ) : ℂ) * (dxc (dxc u) (e * w) + dyc (dyc u) (e * w)) := by
    push_cast; ring
  rw [hlap_eq, he_sq, Complex.ofReal_one, one_mul, hp]
  have hre_ew : (e * w).re = e.re * w.re - e.im * w.im := Complex.mul_re e w
  have him_ew : (e * w).im = e.re * w.im + e.im * w.re := Complex.mul_im e w
  rw [hre_ew, him_ew]
  have he_sqC : (e.re : ℂ) ^ 2 + (e.im : ℂ) ^ 2 = 1 := by exact_mod_cast he_sq
  dsimp [magRot]
  have hA2 : (-w.im / 2) ^ 2 + (w.re / 2) ^ 2 =
      (-(e.re * w.im + e.im * w.re) / 2) ^ 2 + ((e.re * w.re - e.im * w.im) / 2) ^ 2 := by
    nlinarith [he_sq]
  rw [hA2]; push_cast
  rw [show Complex.exp (Complex.I * (θ : ℂ)) = e from rfl]
  ring

/-- Constant unit-phase multiplication preserves `SatisfiesEntireGL`. -/
lemma satisfiesEntireGL_const_mul {c_pot : ℝ} {u : ℂ → ℂ} (h : SatisfiesEntireGL c_pot u)
    {c : ℂ} (hc : ‖c‖ = 1) :
    SatisfiesEntireGL c_pot (fun w => c * u w) := by
  obtain ⟨hu, hbd, hpde⟩ := h
  refine ⟨contDiff_const.mul hu, fun w => by rw [norm_mul, hc, one_mul]; exact hbd w, fun w => ?_⟩
  have hdx : ∀ (g : ℂ → ℂ) (hg : ContDiff ℝ sm g) (z : ℂ),
      dxc (fun y => c * g y) z = c * dxc g z := fun g hg z =>
    ((mv1_hasDerivAt_xc hg z).const_mul c).deriv
  have hdy : ∀ (g : ℂ → ℂ) (hg : ContDiff ℝ sm g) (z : ℂ),
      dyc (fun y => c * g y) z = c * dyc g z := fun g hg z =>
    ((mv1_hasDerivAt_yc hg z).const_mul c).deriv
  unfold lapc
  rw [show dxc (fun y => c * u y) = fun z => c * dxc u z from funext (hdx u hu),
      show dyc (fun y => c * u y) = fun z => c * dyc u z from funext (hdy u hu),
      hdx (dxc u) (contDiff_dxc hu) w, hdy (dyc u) (contDiff_dyc hu) w, norm_mul, hc, one_mul]
  have hp := hpde w; unfold lapc at hp
  linear_combination c * hp

/-- Conversion from `IsRealAnalyticAt2D` to a convergent 2D `FormalMultilinearSeries` on `ℝ × ℝ`. -/
noncomputable def taylor2DSeries (f : ℂ → ℝ) (z₀ : ℂ) : FormalMultilinearSeries ℝ (ℝ × ℝ) ℝ :=
  fun n => ((n.factorial : ℝ)⁻¹) • ∑ s : Fin n → Bool,
    (iterD (Finset.univ.filter (fun i => s i = true)).card
           (Finset.univ.filter (fun i => s i = false)).card f z₀) •
      (ContinuousMultilinearMap.mkPiAlgebraFin ℝ n ℝ).compContinuousLinearMap
        (fun i => if s i then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ)

lemma taylor2DSeries_norm_le {f : ℂ → ℝ} {z₀ : ℂ} {r C M : ℝ}
    (_hr : 0 < r) (_hC : 0 ≤ C) (_hM : 0 < M)
    (hbd : ∀ p q : ℕ, ∀ w ∈ Metric.ball z₀ r, |iterD p q f w| ≤ C * M ^ (p + q) * ((p + q).factorial : ℝ))
    (n : ℕ) : ‖taylor2DSeries f z₀ n‖ ≤ C * (2 * M) ^ n := by
  unfold taylor2DSeries
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity))]
  have hsum : ‖∑ s : Fin n → Bool,
      (iterD (Finset.univ.filter (fun i => s i = true)).card
             (Finset.univ.filter (fun i => s i = false)).card f z₀) •
        (ContinuousMultilinearMap.mkPiAlgebraFin ℝ n ℝ).compContinuousLinearMap
          (fun i => if s i then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ)‖ ≤
      (2 : ℝ) ^ n * (C * M ^ n * (n.factorial : ℝ)) := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ s : Fin n → Bool,
        ‖(iterD (Finset.univ.filter (fun i => s i = true)).card
                (Finset.univ.filter (fun i => s i = false)).card f z₀) •
          (ContinuousMultilinearMap.mkPiAlgebraFin ℝ n ℝ).compContinuousLinearMap
            (fun i => if s i then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ)‖ ≤
        C * M ^ n * (n.factorial : ℝ) := fun s => by
      rw [norm_smul, Real.norm_eq_abs]
      have hcard : (Finset.univ.filter (fun i : Fin n => s i = true)).card +
          (Finset.univ.filter (fun i : Fin n => s i = false)).card = n := by
        have hdisj : Disjoint (Finset.univ.filter (fun i : Fin n => s i = true))
            (Finset.univ.filter (fun i : Fin n => s i = false)) := by
          rw [Finset.disjoint_filter]; intro _ _ h1 h2; simp [h1] at h2
        rw [← Finset.card_union_of_disjoint hdisj]
        have hun : Finset.univ.filter (fun i : Fin n => s i = true) ∪
            Finset.univ.filter (fun i : Fin n => s i = false) = Finset.univ := by
          ext i; simp
        rw [hun, Finset.card_univ, Fintype.card_fin]
      have hiter : |iterD (Finset.univ.filter (fun i => s i = true)).card
          (Finset.univ.filter (fun i => s i = false)).card f z₀| ≤ C * M ^ n * (n.factorial : ℝ) := by
        have := hbd (Finset.univ.filter (fun i => s i = true)).card
          (Finset.univ.filter (fun i => s i = false)).card z₀ (Metric.mem_ball_self _hr)
        rwa [hcard] at this
      have hmap : ‖(ContinuousMultilinearMap.mkPiAlgebraFin ℝ n ℝ).compContinuousLinearMap
          (fun i => if s i then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ)‖ ≤ 1 := by
        refine ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun v => ?_
        rw [one_mul]; simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
          ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn]
        have hpeq : ∏ i : Fin n, (if s i then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ) (v i) =
            ∏ i : Fin n, (if s i then (v i).1 else (v i).2) :=
          Finset.prod_congr rfl fun i _ => by cases s i <;> rfl
        rw [hpeq]
        calc ‖∏ i : Fin n, (if s i then (v i).1 else (v i).2)‖
            = ∏ i : Fin n, ‖if s i then (v i).1 else (v i).2‖ := norm_prod _ _
          _ ≤ ∏ i : Fin n, ‖v i‖ := by
              gcongr with i
              cases s i <;> simp [Prod.norm_def]
      calc _ ≤ (C * M ^ n * (n.factorial : ℝ)) * 1 :=
            mul_le_mul hiter hmap (norm_nonneg _) (by positivity)
        _ = _ := mul_one _
    calc _ ≤ ∑ _s : Fin n → Bool, (C * M ^ n * (n.factorial : ℝ)) := Finset.sum_le_sum fun s _ => hterm s
      _ = (Fintype.card (Fin n → Bool) : ℝ) * (C * M ^ n * (n.factorial : ℝ)) := by simp
      _ = (2 : ℝ) ^ n * (C * M ^ n * (n.factorial : ℝ)) := by simp
  calc (n.factorial : ℝ)⁻¹ * ‖_‖
      ≤ (n.factorial : ℝ)⁻¹ * ((2 : ℝ) ^ n * (C * M ^ n * (n.factorial : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = C * (2 * M) ^ n := by
        rw [mul_pow]; field_simp [(show (n.factorial : ℝ) ≠ 0 by positivity)]

lemma taylor2DSeries_apply {f : ℂ → ℝ} (hf : ContDiff ℝ sm f) (z₀ : ℂ) (n : ℕ) (y : ℝ × ℝ) :
    taylor2DSeries f z₀ n (fun _ => y) =
      (n.factorial : ℝ)⁻¹ * iteratedDeriv n (fun t : ℝ => f (z₀ + (t : ℂ) * ⟨y.1, y.2⟩)) 0 := by
  unfold taylor2DSeries
  rw [iteratedDeriv_line_eq hf z₀ ⟨y.1, y.2⟩ n]
  simp only [smul_apply, sum_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn, smul_eq_mul]
  congr 1
  -- Group `s : Fin n → Bool` by `p = card {i | s i = true}`!
  have hgroup : ∑ s : Fin n → Bool,
      iterD (Finset.univ.filter (fun i => s i = true)).card
            (Finset.univ.filter (fun i => s i = false)).card f z₀ *
      ∏ i : Fin n, (if s i then y.1 else y.2) =
      ∑ p ∈ Finset.range (n + 1),
        (Nat.choose n p : ℝ) * iterD p (n - p) f z₀ * y.1 ^ p * y.2 ^ (n - p) := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun s : Fin n → Bool => (Finset.univ.filter (fun i => s i = true)).card)
      (t := Finset.range (n + 1)) (fun s _ => by
        rw [Finset.mem_range]
        exact Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (by simp)))]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hcongr : ∑ s ∈ Finset.univ.filter (fun s : Fin n → Bool =>
        (Finset.univ.filter (fun i => s i = true)).card = p),
        iterD (Finset.univ.filter (fun i => s i = true)).card
              (Finset.univ.filter (fun i => s i = false)).card f z₀ *
        ∏ i : Fin n, (if s i then y.1 else y.2) =
        ∑ _s ∈ Finset.univ.filter (fun s : Fin n → Bool =>
          (Finset.univ.filter (fun i => s i = true)).card = p),
        iterD p (n - p) f z₀ * y.1 ^ p * y.2 ^ (n - p) := by
      refine Finset.sum_congr rfl fun s hs => ?_
      have hp : (Finset.univ.filter (fun i : Fin n => s i = true)).card = p :=
        (Finset.mem_filter.mp hs).2
      have hdisj : Disjoint (Finset.univ.filter (fun i : Fin n => s i = true))
          (Finset.univ.filter (fun i : Fin n => s i = false)) := by
        rw [Finset.disjoint_filter]; intro _ _ h1 h2; simp [h1] at h2
      have htot : (Finset.univ.filter (fun i : Fin n => s i = true)).card +
          (Finset.univ.filter (fun i : Fin n => s i = false)).card = n := by
        rw [← Finset.card_union_of_disjoint hdisj]
        have : Finset.univ.filter (fun i : Fin n => s i = true) ∪
            Finset.univ.filter (fun i : Fin n => s i = false) = Finset.univ := by
          ext i; simp
        rw [this, Finset.card_univ, Fintype.card_fin]
      have hq : (Finset.univ.filter (fun i : Fin n => s i = false)).card = n - p := by omega
      have hprod : ∏ i : Fin n, (if s i then y.1 else y.2) = y.1 ^ p * y.2 ^ (n - p) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => s i = true)]
        have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin n => s i = true),
            (if s i then y.1 else y.2) = y.1 ^ p := by
          calc _ = ∏ _i ∈ Finset.univ.filter (fun i : Fin n => s i = true), y.1 :=
                Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2]
            _ = y.1 ^ p := by rw [Finset.prod_const, hp]
        have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin n => ¬(s i = true)),
            (if s i then y.1 else y.2) = y.2 ^ (n - p) := by
          have hfeq : Finset.univ.filter (fun i : Fin n => ¬(s i = true)) =
              Finset.univ.filter (fun i : Fin n => s i = false) := by
            ext i; simp
          rw [hfeq]
          calc _ = ∏ _i ∈ Finset.univ.filter (fun i : Fin n => s i = false), y.2 :=
                Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2]
            _ = y.2 ^ (n - p) := by rw [Finset.prod_const, hq]
        rw [h1, h2]
      rw [hp, hq, hprod]; ring
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have hcard_eq : (Finset.univ.filter (fun s : Fin n → Bool =>
        (Finset.univ.filter (fun i => s i = true)).card = p)).card = Nat.choose n p := by
      have heq : (Finset.univ.filter (fun s : Fin n → Bool =>
          (Finset.univ.filter (fun i => s i = true)).card = p)).card =
          (Finset.powersetCard p (Finset.univ : Finset (Fin n))).card :=
        Finset.card_bij (fun s _ => Finset.univ.filter (fun i => s i = true))
          (fun s hs => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hs).2⟩)
          (fun s₁ _ s₂ _ h => funext fun i => by
            have := Finset.ext_iff.mp h i; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
            cases h1 : s₁ i <;> cases h2 : s₂ i <;> simp_all)
          (fun S hS => ⟨fun i => decide (i ∈ S),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simpa using (Finset.mem_powersetCard.mp hS).2⟩,
            by ext i; simp⟩)
      rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [hcard_eq]; ring
  refine (Finset.sum_congr rfl fun s _ => ?_).trans (hgroup.trans (Finset.sum_congr rfl fun p _ => ?_))
  · congr 1; refine Finset.prod_congr rfl fun i _ => by cases s i <;> rfl
  · simp only [Complex.ofReal_zero, zero_mul, add_zero]; ring

/-- Every `IsRealAnalyticAt2D` smooth function is `AnalyticAt ℝ` on `ℝ × ℝ`. -/
theorem analyticAt_of_isRealAnalyticAt2D {f : ℂ → ℝ} (hf : ContDiff ℝ sm f) {z₀ : ℂ}
    (ha : IsRealAnalyticAt2D f z₀) :
    AnalyticAt ℝ (fun p : ℝ × ℝ => f ⟨p.1, p.2⟩) (z₀.re, z₀.im) := by
  obtain ⟨r, C, M, hr, hC, hM, hbd⟩ := ha
  let p := taylor2DSeries f z₀
  set ρ : ℝ := min (r / 2) (1 / (4 * M))
  have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
  have hr_le : ENNReal.ofReal ρ ≤ p.radius := by
    refine le_trans (ENNReal.ofReal_le_ofReal (min_le_right _ _)) ?_
    refine p.le_radius_of_bound C (r := (1 / (4 * M)).toNNReal) fun n => ?_
    rw [Real.coe_toNNReal _ (by positivity)]
    have h1 := taylor2DSeries_norm_le hr hC hM hbd n
    have hsub : ‖p n‖ * (1 / (4 * M)) ^ n ≤ C * (1 / 2 : ℝ) ^ n := calc
      ‖p n‖ * (1 / (4 * M)) ^ n
          ≤ (C * (2 * M) ^ n) * (1 / (4 * M)) ^ n := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = C * ((2 * M) * (1 / (4 * M))) ^ n := by rw [mul_assoc, ← mul_pow]
      _ = C * (1 / 2 : ℝ) ^ n := by congr 2; field_simp [hM.ne']; ring
    exact hsub.trans (mul_le_of_le_one_right hC (pow_le_one₀ (by norm_num) (by norm_num)))
  refine ⟨p, ENNReal.ofReal ρ, ⟨hr_le, ENNReal.ofReal_pos.mpr hρ_pos, fun {y} hy => ?_⟩⟩
  have hyn : ‖y‖ < ρ := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm,
        ENNReal.ofReal_lt_ofReal_iff hρ_pos] at hy
    exact hy
  have h2My : 2 * M * ‖y‖ < 1 / 2 := by
    have : ‖y‖ < 1 / (4 * M) := lt_of_lt_of_le hyn (min_le_right _ _)
    have := mul_lt_mul_of_pos_left this (by positivity : 0 < 2 * M)
    have heq : 2 * M * (1 / (4 * M)) = 1 / 2 := by field_simp [hM.ne']; ring
    linarith
  have hsumm : Summable (fun n : ℕ => p n fun _ => y) :=
    Summable.of_norm_bounded (g := fun n => C * (2 * M * ‖y‖) ^ n)
      ((summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left C)
      fun n => by
        calc ‖p n fun _ => y‖ ≤ ‖p n‖ * ∏ _i : Fin n, ‖y‖ := ContinuousMultilinearMap.le_opNorm _ _
          _ = ‖p n‖ * ‖y‖ ^ n := by simp
          _ ≤ (C * (2 * M) ^ n) * ‖y‖ ^ n :=
              mul_le_mul_of_nonneg_right (taylor2DSeries_norm_le hr hC hM hbd n) (by positivity)
          _ = C * (2 * M * ‖y‖) ^ n := by rw [mul_assoc, ← mul_pow]
  rw [hsumm.hasSum_iff_tendsto_nat]
  let g : ℝ → ℝ := fun t => f (z₀ + (t : ℂ) * ⟨y.1, y.2⟩)
  have hg_cd : ContDiff ℝ sm g :=
    hf.comp (contDiff_const.add ((Complex.ofRealCLM.contDiff).mul contDiff_const))
  have hval_eq : f ⟨z₀.re + y.1, z₀.im + y.2⟩ = g 1 := by
    dsimp [g]; congr 1; apply Complex.ext <;> simp
  rw [show ((z₀.re, z₀.im) + y).1 = z₀.re + y.1 from rfl,
      show ((z₀.re, z₀.im) + y).2 = z₀.im + y.2 from rfl, hval_eq]
  have hrem : ∀ N : ℕ, |g 1 - ∑ k ∈ Finset.range (N + 1), p k (fun _ => y)| ≤
      C * ((N + 1 : ℝ) * (2 * M * ‖y‖) ^ (N + 1)) := fun N => by
    have hN_le : ((N + 1 : ℕ) : WithTop ℕ∞) ≤ smTop := mv1_natCast_le_smTop (N + 1)
    have ht := taylor_mean_remainder_bound (f := g) (a := 0) (b := 1) (x := 1) (n := N)
      (C := C * (2 * M * ‖y‖) ^ (N + 1) * ((N + 1).factorial : ℝ))
      ((hg_cd.of_le hN_le).contDiffOn) ⟨by norm_num, le_rfl⟩
      (fun t ht => by
        rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1))
          (hg_cd.contDiffAt.of_le hN_le) ht]
        have hlin : (fun s : ℝ => g (t + s)) = fun s : ℝ => f ((z₀ + (t : ℂ) * ⟨y.1, y.2⟩) + (s : ℂ) * ⟨y.1, y.2⟩) :=
          funext fun s => by dsimp [g]; congr 1; push_cast; ring
        have hshift : iteratedDeriv (N + 1) g t =
            iteratedDeriv (N + 1) (fun s : ℝ => f ((z₀ + (t : ℂ) * ⟨y.1, y.2⟩) + (s : ℂ) * ⟨y.1, y.2⟩)) 0 := by
          rw [← hlin]; simpa only [add_zero] using (mv1_iteratedDeriv_add_left (N + 1) g t 0).symm
        rw [hshift, iteratedDeriv_line_eq hf _ ⟨y.1, y.2⟩ (N + 1), Real.norm_eq_abs]
        simp only [Complex.ofReal_zero, zero_mul, add_zero]
        have hmem : z₀ + (t : ℂ) * ⟨y.1, y.2⟩ ∈ Metric.ball z₀ r := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
              Real.norm_eq_abs, abs_of_nonneg ht.1]
          have hvy : ‖(⟨y.1, y.2⟩ : ℂ)‖ ≤ 2 * ‖y‖ := by
            have := Complex.norm_le_abs_re_add_abs_im (⟨y.1, y.2⟩ : ℂ)
            have h1 : |y.1| ≤ ‖y‖ := (by simp [Prod.norm_def] : |y.1| ≤ ‖y‖)
            have h2 : |y.2| ≤ ‖y‖ := (by simp [Prod.norm_def] : |y.2| ≤ ‖y‖)
            dsimp at this; linarith
          have hlt : ‖y‖ < r / 2 := lt_of_lt_of_le hyn (min_le_left _ _)
          nlinarith [ht.1, ht.2, hlt, hvy, norm_nonneg y, norm_nonneg (⟨y.1, y.2⟩ : ℂ)]
        calc |∑ j ∈ Finset.range (N + 2),
              (Nat.choose (N + 1) j : ℝ) * y.1 ^ j * y.2 ^ (N + 1 - j) *
                iterD j (N + 1 - j) f (z₀ + (t : ℂ) * ⟨y.1, y.2⟩)|
            ≤ ∑ j ∈ Finset.range (N + 2),
              (Nat.choose (N + 1) j : ℝ) * |iterD j (N + 1 - j) f (z₀ + (t : ℂ) * ⟨y.1, y.2⟩)| *
                |y.1| ^ j * |y.2| ^ (N + 1 - j) := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
              rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow, abs_pow]
              ring_nf; exact le_rfl
          _ ≤ ∑ j ∈ Finset.range (N + 2),
              (Nat.choose (N + 1) j : ℝ) * (C * M ^ (N + 1) * ((N + 1).factorial : ℝ)) * ‖y‖ ^ (N + 1) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjl : j ≤ N + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have hi := hbd j (N + 1 - j) _ hmem
            rw [show j + (N + 1 - j) = N + 1 by omega] at hi
            have hp1 : |y.1| ^ j ≤ ‖y‖ ^ j := pow_le_pow_left₀ (abs_nonneg _) (by simp [Prod.norm_def]) j
            have hp2 : |y.2| ^ (N + 1 - j) ≤ ‖y‖ ^ (N + 1 - j) :=
              pow_le_pow_left₀ (abs_nonneg _) (by simp [Prod.norm_def]) _
            have hpm : |y.1| ^ j * |y.2| ^ (N + 1 - j) ≤ ‖y‖ ^ (N + 1) := by
              calc _ ≤ ‖y‖ ^ j * ‖y‖ ^ (N + 1 - j) := mul_le_mul hp1 hp2 (by positivity) (by positivity)
                _ = ‖y‖ ^ (N + 1) := by rw [← pow_add, show j + (N + 1 - j) = N + 1 by omega]
            calc (Nat.choose (N + 1) j : ℝ) * |iterD j (N + 1 - j) f (z₀ + (t : ℂ) * ⟨y.1, y.2⟩)| *
                    |y.1| ^ j * |y.2| ^ (N + 1 - j)
                = ((Nat.choose (N + 1) j : ℝ) * |iterD j (N + 1 - j) f (z₀ + (t : ℂ) * ⟨y.1, y.2⟩)|) *
                    (|y.1| ^ j * |y.2| ^ (N + 1 - j)) := by ring
              _ ≤ ((Nat.choose (N + 1) j : ℝ) * (C * M ^ (N + 1) * ((N + 1).factorial : ℝ))) * ‖y‖ ^ (N + 1) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)) hpm (by positivity) (by positivity)
          _ = (2 : ℝ) ^ (N + 1) * (C * M ^ (N + 1) * ((N + 1).factorial : ℝ)) * ‖y‖ ^ (N + 1) := by
            simp_rw [← Finset.sum_mul]
            have hb : ∑ j ∈ Finset.range (N + 2), (Nat.choose (N + 1) j : ℝ) = (2 : ℝ) ^ (N + 1) := by
              exact_mod_cast Nat.sum_range_choose (N + 1)
            rw [hb]
          _ = C * (2 * M * ‖y‖) ^ (N + 1) * ((N + 1).factorial : ℝ) := by rw [mul_pow, mul_pow]; ring)
    have hte : taylorWithinEval g N (Set.Icc 0 1) 0 1 = ∑ k ∈ Finset.range (N + 1), p k (fun _ => y) := by
      rw [taylor_within_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk_le : ((k : ℕ) : WithTop ℕ∞) ≤ smTop := mv1_natCast_le_smTop k
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1))
        (hg_cd.contDiffAt.of_le hk_le) ⟨le_rfl, by norm_num⟩,
        taylor2DSeries_apply hf z₀ k y]
      simp only [smul_eq_mul, sub_zero, one_pow, mul_one]
      rfl
    rw [hte, Real.norm_eq_abs] at ht
    have hfact : ((N + 1).factorial : ℝ) / (N.factorial : ℝ) = (N + 1 : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; field_simp [(show (N.factorial : ℝ) ≠ 0 by positivity)]
    calc _ ≤ C * (2 * M * ‖y‖) ^ (N + 1) * ((N + 1).factorial : ℝ) * (1 - 0) ^ (N + 1) / (N.factorial : ℝ) := ht
      _ = C * ((N + 1 : ℝ) * (2 * M * ‖y‖) ^ (N + 1)) := by
          simp only [sub_zero, one_pow, mul_one]; rw [mul_div_assoc, hfact]; ring
  have hzero : Tendsto (fun N : ℕ => C * ((N + 1 : ℝ) * (2 * M * ‖y‖) ^ (N + 1))) atTop (𝓝 0) := by
    have h1 := tendsto_pow_const_mul_const_pow_of_lt_one (k := 1) (r := 2 * M * ‖y‖)
      (by positivity) (by linarith)
    have h2 : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) * (2 * M * ‖y‖) ^ (N + 1)) atTop (𝓝 0) := by
      simpa [Function.comp_def, pow_one, Nat.cast_add, Nat.cast_one] using h1.comp (tendsto_add_atTop_nat 1)
    simpa [Nat.cast_add, Nat.cast_one] using h2.const_mul C
  have hsum_eq : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (N + 1), p k (fun _ => y)) atTop (𝓝 (g 1)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun N => by rw [Real.norm_eq_abs, abs_sub_comm]; exact hrem N) hzero)
  exact (tendsto_add_atTop_iff_nat 1).mp hsum_eq

/-- 1D Hadamard division: if `H(x, x * t x) = 0`, then `H(x, y) = (y - x * t x) * Q(x, y)`. -/
lemma hadamard_div_line {r_x : ℝ} (_hrx : 0 < r_x) {H : ℝ × ℝ → ℝ} {t : ℝ → ℝ}
    (hH : ContDiffOn ℝ sm H (Set.Ioo (-r_x) r_x ×ˢ Set.univ))
    (ht : ContDiffOn ℝ sm t (Set.Ioo (-r_x) r_x))
    (hz : ∀ x ∈ Set.Ioo (-r_x) r_x, H (x, x * t x) = 0) :
    ∃ Q : ℝ × ℝ → ℝ,
      ContDiffOn ℝ sm Q (Set.Ioo (-r_x) r_x ×ˢ Set.univ) ∧
      ∀ p ∈ Set.Ioo (-r_x) r_x ×ˢ Set.univ, H p = (p.2 - p.1 * t p.1) * Q p := by
  let Hy : ℝ × ℝ → ℝ := fun q => fderiv ℝ H q (0, 1)
  have hHy_cd : ContDiffOn ℝ sm Hy (Set.Ioo (-r_x) r_x ×ˢ Set.univ) := by
    have hopen : IsOpen (Set.Ioo (-r_x) r_x ×ˢ (Set.univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
    exact ((hH.fderiv_of_isOpen hopen (by change sm ≤ sm; exact le_rfl)).clm_apply contDiffOn_const)
  let Q : ℝ × ℝ → ℝ := fun p =>
    ∫ s in (0 : ℝ)..1, Hy (p.1, p.1 * t p.1 + s * (p.2 - p.1 * t p.1))
  refine ⟨Q, ?_, ?_⟩
  · -- Smoothness of `Q` on `Ioo (-r_x) r_x × univ` via smooth bump + `ContDiff.parametric_intervalIntegral`!
    intro p hp
    have hopen : IsOpen (Set.Ioo (-r_x) r_x ×ˢ (Set.univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
    set δ := min (p.1 - (-r_x)) (r_x - p.1) / 4
    have hδ : 0 < δ := by
      have h1 : 0 < p.1 - (-r_x) := by linarith [hp.1.1]
      have h2 : 0 < r_x - p.1 := by linarith [hp.1.2]
      dsimp [δ]; positivity
    have hsub : ∀ x : ℝ, |x - p.1| ≤ 3 * δ → x ∈ Set.Ioo (-r_x) r_x := fun x hx => by
      have hd1 : δ ≤ (p.1 - (-r_x)) / 4 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
      have hd2 : δ ≤ (r_x - p.1) / 4 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      rw [abs_le] at hx; constructor <;> linarith
    let χ : ℝ → ℝ := fun x =>
      Real.smoothTransition (2 - (x - p.1) / δ) * Real.smoothTransition (2 + (x - p.1) / δ)
    have hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ :=
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub ((contDiff_id.sub contDiff_const).div_const δ))).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.add ((contDiff_id.sub contDiff_const).div_const δ)))
    have hχ_one : ∀ x, |x - p.1| < δ → χ x = 1 := fun x hx => by
      dsimp [χ]; rw [abs_lt] at hx
      have h1 : 1 ≤ 2 - (x - p.1) / δ := by rw [le_sub_iff_add_le]; linarith [(div_lt_one hδ).mpr hx.2]
      have h2 : 1 ≤ 2 + (x - p.1) / δ := by
        linarith [(lt_div_iff₀ hδ).mpr (by linarith [hx.1] : -1 * δ < x - p.1)]
      rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2, mul_one]
    have hχ_zero : ∀ x, 2 * δ < |x - p.1| → χ x = 0 := fun x hx => by
      dsimp [χ]; rcases lt_abs.mp hx with hpos | hneg
      · have : 2 - (x - p.1) / δ ≤ 0 := by linarith [(lt_div_iff₀ hδ).mpr (by linarith : 2 * δ < x - p.1)]
        rw [Real.smoothTransition.zero_of_nonpos this, zero_mul]
      · have : 2 + (x - p.1) / δ ≤ 0 := by linarith [(div_lt_iff₀ hδ).mpr (by linarith : x - p.1 < -2 * δ)]
        rw [Real.smoothTransition.zero_of_nonpos this, mul_zero]
    let F : (ℝ × ℝ) × ℝ → ℝ := fun q =>
      if q.1.1 ∈ Set.Ioo (-r_x) r_x then
        χ q.1.1 * Hy (q.1.1, q.1.1 * t q.1.1 + q.2 * (q.1.2 - q.1.1 * t q.1.1))
      else 0
    have hF_cd : ContDiff ℝ (⊤ : ℕ∞) F := by
      rw [contDiff_iff_contDiffAt]; intro q
      by_cases hmem : q.1.1 ∈ Set.Ioo (-r_x) r_x
      · have hmap_cd : ContDiffAt ℝ (⊤ : ℕ∞)
            (fun w : (ℝ × ℝ) × ℝ => (w.1.1, w.1.1 * t w.1.1 + w.2 * (w.1.2 - w.1.1 * t w.1.1))) q := by
          have ht_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : (ℝ × ℝ) × ℝ => t w.1.1) q :=
            (ht.contDiffAt (isOpen_Ioo.mem_nhds hmem)).comp q (contDiff_fst.comp contDiff_fst).contDiffAt
          exact (contDiff_fst.comp contDiff_fst).contDiffAt.prodMk
            (((contDiff_fst.comp contDiff_fst).contDiffAt.mul ht_at).add
              (contDiff_snd.contDiffAt.mul
                ((contDiff_snd.comp contDiff_fst).contDiffAt.sub
                  ((contDiff_fst.comp contDiff_fst).contDiffAt.mul ht_at))))
        have hHy_at : ContDiffAt ℝ (⊤ : ℕ∞) Hy
            (q.1.1, q.1.1 * t q.1.1 + q.2 * (q.1.2 - q.1.1 * t q.1.1)) :=
          hHy_cd.contDiffAt (hopen.mem_nhds ⟨hmem, Set.mem_univ _⟩)
        have hloc : ContDiffAt ℝ (⊤ : ℕ∞)
            (fun w : (ℝ × ℝ) × ℝ => χ w.1.1 * Hy (w.1.1, w.1.1 * t w.1.1 + w.2 * (w.1.2 - w.1.1 * t w.1.1))) q := by
          have hcomp : ContDiffAt ℝ (⊤ : ℕ∞)
              (Hy ∘ fun w : (ℝ × ℝ) × ℝ => (w.1.1, w.1.1 * t w.1.1 + w.2 * (w.1.2 - w.1.1 * t w.1.1))) q :=
            hHy_at.comp q hmap_cd
          exact (hχ_cd.contDiffAt.comp q (contDiff_fst.comp contDiff_fst).contDiffAt).mul hcomp
        have hev : F =ᶠ[𝓝 q] fun w => χ w.1.1 * Hy (w.1.1, w.1.1 * t w.1.1 + w.2 * (w.1.2 - w.1.1 * t w.1.1)) := by
          filter_upwards [(isOpen_Ioo.preimage (continuous_fst.comp continuous_fst)).mem_nhds hmem] with w hw
          exact ite_eq_left hw
        exact hloc.congr_of_eventuallyEq hev
      · have hgt : 2 * δ < |q.1.1 - p.1| := by
          by_contra hle; push Not at hle; exact hmem (hsub q.1.1 (by linarith))
        have hev : F =ᶠ[𝓝 q] fun _ => 0 := by
          have hc : Continuous (fun w : (ℝ × ℝ) × ℝ => |w.1.1 - p.1|) := by fun_prop
          filter_upwards [(isOpen_lt continuous_const hc).mem_nhds hgt] with w hw
          dsimp [F]; split_ifs
          · rw [hχ_zero w.1.1 hw, zero_mul]
          · rfl
        exact contDiffAt_const.congr_of_eventuallyEq hev
    have hQ_sm : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × ℝ => ∫ s in (0 : ℝ)..1, F (x, s)) :=
      hF_cd.parametric_intervalIntegral
    have hQ_eq : Q =ᶠ[𝓝 p] fun x : ℝ × ℝ => ∫ s in (0 : ℝ)..1, F (x, s) := by
      have hc : Continuous (fun x : ℝ × ℝ => |x.1 - p.1|) := by fun_prop
      filter_upwards [(isOpen_lt hc continuous_const).mem_nhds (by simpa using hδ)] with x hx
      refine intervalIntegral.integral_congr fun s _ => ?_
      have hxm : x.1 ∈ Set.Ioo (-r_x) r_x := hsub x.1 (by linarith)
      dsimp [F]; rw [ite_eq_left hxm, hχ_one x.1 hx, one_mul]
    exact (hQ_sm.contDiffAt.congr_of_eventuallyEq hQ_eq).contDiffWithinAt
  · intro p hp
    have hopen : IsOpen (Set.Ioo (-r_x) r_x ×ˢ (Set.univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
    let φ : ℝ → ℝ := fun s => H (p.1, p.1 * t p.1 + s * (p.2 - p.1 * t p.1))
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt φ ((p.2 - p.1 * t p.1) * Hy (p.1, p.1 * t p.1 + s * (p.2 - p.1 * t p.1))) s := by
      intro s _
      have hmem : (p.1, p.1 * t p.1 + s * (p.2 - p.1 * t p.1)) ∈ Set.Ioo (-r_x) r_x ×ˢ Set.univ :=
        ⟨hp.1, Set.mem_univ _⟩
      have hdH : DifferentiableAt ℝ H (p.1, p.1 * t p.1 + s * (p.2 - p.1 * t p.1)) :=
        (hH.contDiffAt (hopen.mem_nhds hmem)).differentiableAt smTop_ne_zero
      have hline : HasDerivAt (fun u : ℝ => (p.1, p.1 * t p.1 + u * (p.2 - p.1 * t p.1)))
          (0, p.2 - p.1 * t p.1) s :=
        (hasDerivAt_const s p.1).prodMk
          ((((hasDerivAt_id s).mul_const (p.2 - p.1 * t p.1)).const_add (p.1 * t p.1)).congr_deriv (one_mul _))
      have hc := hdH.hasFDerivAt.comp_hasDerivAt s hline
      have hsm : fderiv ℝ H (p.1, p.1 * t p.1 + s * (p.2 - p.1 * t p.1)) (0, p.2 - p.1 * t p.1) =
          (p.2 - p.1 * t p.1) * Hy (p.1, p.1 * t p.1 + s * (p.2 - p.1 * t p.1)) := by
        rw [show ((0 : ℝ), p.2 - p.1 * t p.1) = (p.2 - p.1 * t p.1) • ((0 : ℝ), (1 : ℝ)) by
          ext <;> simp, map_smul, smul_eq_mul]
      exact (hc.congr_deriv hsm)
    have hint : IntervalIntegrable
        (fun s : ℝ => (p.2 - p.1 * t p.1) * Hy (p.1, p.1 * t p.1 + s * (p.2 - p.1 * t p.1)))
        volume 0 1 := by
      have hcl : Continuous (fun s : ℝ => (p.1, p.1 * t p.1 + s * (p.2 - p.1 * t p.1))) := by fun_prop
      exact (continuous_const.mul (hHy_cd.continuousOn.comp_continuous hcl fun _ => ⟨hp.1, Set.mem_univ _⟩)).intervalIntegrable 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    rw [intervalIntegral.integral_const_mul] at hftc
    have h1 : φ 1 = H p := by dsimp [φ]; congr 1; ext <;> ring
    have h0 : φ 0 = 0 := by dsimp [φ]; simpa using hz p.1 hp.1
    rw [h1, h0, sub_zero] at hftc
    exact hftc.symm

/-- `m` strictly increasing simple roots of `t ↦ Re(e^{iπ/4} (1 + it)^m)` for every `m ≥ 1`. -/
lemma rotated_harmonic_roots {m : ℕ} (hm : 1 ≤ m) :
    let P : ℝ → ℝ := fun t => (Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) *
      (1 + Complex.I * (t : ℂ)) ^ m).re
    ∃ t₀ : Fin m → ℝ, StrictMono t₀ ∧
      (∀ j : Fin m, P (t₀ j) = 0 ∧ deriv P (t₀ j) ≠ 0) ∧
      (∀ t : ℝ, P t = 0 → ∃ j : Fin m, t = t₀ j) := by
  intro P
  by_cases hm1 : m = 1
  · subst hm1
    have hP_lin : ∀ t : ℝ, P t = Real.cos (Real.pi / 4) * (1 - t) := fun t => by
      dsimp [P]
      rw [pow_one, show Complex.I * ((Real.pi / 4 : ℝ) : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by ring,
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp [Complex.mul_re, Real.cos_pi_div_four, Real.sin_pi_div_four]
      ring
    have hc_pos : 0 < Real.cos (Real.pi / 4) := by rw [Real.cos_pi_div_four]; positivity
    refine ⟨fun _ => 1, fun i j hij => absurd (Subsingleton.elim i j) hij.ne, fun _ => ?_, fun t ht => ?_⟩
    · refine ⟨by rw [hP_lin]; ring, ?_⟩
      have hd : HasDerivAt P (-Real.cos (Real.pi / 4)) 1 := by
        rw [funext hP_lin]
        exact (((hasDerivAt_id (1 : ℝ)).const_sub 1).const_mul (Real.cos (Real.pi / 4))).congr_deriv (by ring)
      rw [hd.deriv]; linarith
    · rw [hP_lin] at ht
      have h1 : 1 - t = 0 := (mul_eq_zero.mp ht).resolve_left hc_pos.ne'
      exact ⟨0, by linarith⟩
  have hm2 : 2 ≤ m := by omega
  have hP_eq : ∀ t : ℝ, P t =
      Real.sqrt (1 + t ^ 2) ^ m * Real.cos (Real.pi / 4 + (m : ℝ) * Real.arctan t) := fun t => by
    have hpos : 0 < 1 + t ^ 2 := by positivity
    have h1t : (1 : ℂ) + Complex.I * (t : ℂ) =
        (Real.sqrt (1 + t ^ 2) : ℂ) * Complex.exp (Complex.I * (Real.arctan t : ℂ)) := by
      rw [show Complex.I * (Real.arctan t : ℂ) = (Real.arctan t : ℂ) * Complex.I by ring,
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have hc : Real.cos (Real.arctan t) = 1 / Real.sqrt (1 + t ^ 2) := by
        rw [Real.cos_arctan]
      have hs : Real.sin (Real.arctan t) = t / Real.sqrt (1 + t ^ 2) := by
        rw [Real.sin_arctan]
      apply Complex.ext
      · simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_mul, add_zero]
        rw [hc]; field_simp [(Real.sqrt_pos.mpr hpos).ne']
      · simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero, zero_mul, one_mul]
        rw [hs]; field_simp [(Real.sqrt_pos.mpr hpos).ne']; ring
    dsimp [P]
    rw [h1t, mul_pow, ← mul_assoc, mul_comm _ ((Real.sqrt (1 + t ^ 2) : ℂ) ^ m), mul_assoc,
        ← Complex.exp_nat_mul, ← Complex.exp_add]
    have harg : Complex.I * ((Real.pi / 4 : ℝ) : ℂ) + (m : ℕ) * (Complex.I * (Real.arctan t : ℂ)) =
        (((Real.pi / 4 + (m : ℝ) * Real.arctan t : ℝ) : ℂ)) * Complex.I := by push_cast; ring
    rw [harg, show (Real.sqrt (1 + t ^ 2) : ℂ) ^ m = ((Real.sqrt (1 + t ^ 2) ^ m : ℝ) : ℂ) by push_cast; rfl,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.add_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_mul, add_zero, mul_one]
  let θ : Fin m → ℝ := fun j => ((j.val : ℝ) - ((m / 2 : ℕ) : ℝ) + 1 / 4) * Real.pi / (m : ℝ)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hθ_range : ∀ j : Fin m, -Real.pi / 2 < θ j ∧ θ j < Real.pi / 2 := fun j => by
    dsimp [θ]
    have h1 : 2 * (m / 2) ≤ m := Nat.mul_div_le m 2
    have h2 : m ≤ 2 * (m / 2) + 1 := by omega
    have hj_lo : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
    have hj_hi : (j.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast j.isLt
    have h1r : (2 : ℝ) * ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast h1
    have h2r : (m : ℝ) ≤ 2 * ((m / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h2
    have hk_lo : -(m : ℝ) / 2 < (j.val : ℝ) - ((m / 2 : ℕ) : ℝ) + 1 / 4 := by linarith
    have hk_hi : (j.val : ℝ) - ((m / 2 : ℕ) : ℝ) + 1 / 4 < (m : ℝ) / 2 := by linarith
    constructor
    · rw [lt_div_iff₀ hm_pos]; nlinarith [Real.pi_pos, hk_lo]
    · rw [div_lt_iff₀ hm_pos]; nlinarith [Real.pi_pos, hk_hi]
  let t₀ : Fin m → ℝ := fun j => Real.tan (θ j)
  have hθ_mono : StrictMono θ := fun i j hij => by
    dsimp [θ]
    refine div_lt_div_of_pos_right (mul_lt_mul_of_pos_right ?_ Real.pi_pos) hm_pos
    have : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
    linarith
  have ht₀_mono : StrictMono t₀ := fun i j hij =>
    Real.strictMonoOn_tan
      ⟨by linarith [(hθ_range i).1], (hθ_range i).2⟩
      ⟨by linarith [(hθ_range j).1], (hθ_range j).2⟩ (hθ_mono hij)
  have hP_d : ∀ t : ℝ, HasDerivAt P
      ((m : ℝ) * t * Real.sqrt (1 + t ^ 2) ^ (m - 2) * Real.cos (Real.pi / 4 + (m : ℝ) * Real.arctan t) -
       (m : ℝ) * Real.sqrt (1 + t ^ 2) ^ (m - 2) * Real.sin (Real.pi / 4 + (m : ℝ) * Real.arctan t)) t := fun t => by
    have hpos : 0 < 1 + t ^ 2 := by positivity
    have hsq_eq : ∀ s : ℝ, Real.sqrt (1 + s ^ 2) ^ m = (1 + s ^ 2) ^ ((m : ℝ) / 2) := fun s => by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + s ^ 2)]
      ring_nf
    have hfn : P = fun s => (1 + s ^ 2) ^ ((m : ℝ) / 2) * Real.cos (Real.pi / 4 + (m : ℝ) * Real.arctan s) :=
      funext fun s => by rw [hP_eq s, hsq_eq s]
    rw [hfn]
    have h1 : HasDerivAt (fun s : ℝ => (1 + s ^ 2) ^ ((m : ℝ) / 2))
        (((m : ℝ) / 2) * (1 + t ^ 2) ^ ((m : ℝ) / 2 - 1) * (2 * t)) t := by
      have ha : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * t) t := by
        simpa using ((hasDerivAt_pow 2 t).const_add 1)
      exact (ha.rpow_const (p := (m : ℝ) / 2) (Or.inl hpos.ne')).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ => Real.cos (Real.pi / 4 + (m : ℝ) * Real.arctan s))
        (-Real.sin (Real.pi / 4 + (m : ℝ) * Real.arctan t) * ((m : ℝ) * (1 + t ^ 2)⁻¹)) t := by
      have ha : HasDerivAt (fun s : ℝ => Real.pi / 4 + (m : ℝ) * Real.arctan s)
          ((m : ℝ) * (1 + t ^ 2)⁻¹) t := by
        simpa [one_div] using ((Real.hasDerivAt_arctan t).const_mul (m : ℝ)).const_add (Real.pi / 4)
      exact (Real.hasDerivAt_cos _).comp t ha
    have hrpow : (1 + t ^ 2) ^ ((m : ℝ) / 2 - 1) = Real.sqrt (1 + t ^ 2) ^ (m - 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((1 + t ^ 2) ^ (1 / 2 : ℝ)), ← Real.rpow_mul hpos.le]
      congr 1; rw [Nat.cast_sub hm2]; push_cast; ring
    exact (h1.mul h2).congr_deriv (by
      rw [show (1 + t ^ 2) ^ ((m : ℝ) / 2) * (-Real.sin (Real.pi / 4 + (m : ℝ) * Real.arctan t) * ((m : ℝ) * (1 + t ^ 2)⁻¹)) =
        -(m : ℝ) * ((1 + t ^ 2) ^ ((m : ℝ) / 2) * (1 + t ^ 2)⁻¹) * Real.sin (Real.pi / 4 + (m : ℝ) * Real.arctan t) by ring,
        show (1 + t ^ 2) ^ ((m : ℝ) / 2) * (1 + t ^ 2)⁻¹ = (1 + t ^ 2) ^ ((m : ℝ) / 2 - 1) by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hpos]; ring_nf, hrpow]
      ring)
  refine ⟨t₀, ht₀_mono, fun j => ?_, fun t ht => ?_⟩
  · have harg : Real.pi / 4 + (m : ℝ) * Real.arctan (t₀ j) =
        ((j.val : ℝ) - ((m / 2 : ℕ) : ℝ) + 1 / 2) * Real.pi := by
      dsimp [t₀]
      rw [Real.arctan_tan (by linarith [(hθ_range j).1]) (hθ_range j).2]
      dsimp [θ]; field_simp [hm_pos.ne']; ring
    have hcos0 : Real.cos (Real.pi / 4 + (m : ℝ) * Real.arctan (t₀ j)) = 0 := by
      rw [harg]
      set half : ℕ := m / 2
      set k : ℤ := (j.val : ℤ) - (half : ℤ)
      rw [show (j.val : ℝ) - (half : ℝ) = (k : ℝ) by dsimp [k]; push_cast; rfl]
      rw [show ((k : ℝ) + 1 / 2) * Real.pi = Real.pi / 2 + (k : ℝ) * Real.pi by ring,
          Real.cos_add_int_mul_pi, Real.cos_pi_div_two, mul_zero]
    have hsin_nz : Real.sin (Real.pi / 4 + (m : ℝ) * Real.arctan (t₀ j)) ≠ 0 := by
      intro hs0
      have := Real.sin_sq_add_cos_sq (Real.pi / 4 + (m : ℝ) * Real.arctan (t₀ j))
      rw [hs0, hcos0] at this; norm_num at this
    refine ⟨by rw [hP_eq, hcos0, mul_zero], ?_⟩
    rw [(hP_d (t₀ j)).deriv, hcos0, mul_zero, zero_sub, neg_ne_zero]
    have hsq_pos : 0 < Real.sqrt (1 + t₀ j ^ 2) ^ (m - 2) := by positivity
    exact mul_ne_zero (mul_ne_zero hm_pos.ne' hsq_pos.ne') hsin_nz
  · rw [hP_eq] at ht
    have hcos0 : Real.cos (Real.pi / 4 + (m : ℝ) * Real.arctan t) = 0 :=
      (mul_eq_zero.mp ht).resolve_left (by positivity)
    rw [Real.cos_eq_zero_iff] at hcos0
    obtain ⟨k, hk⟩ := hcos0
    have hlo := Real.neg_pi_div_two_lt_arctan t
    have hhi := Real.arctan_lt_pi_div_two t
    set half : ℕ := m / 2
    have h1 : 2 * half ≤ m := Nat.mul_div_le m 2
    have h2 : m ≤ 2 * half + 1 := by dsimp [half]; omega
    have h1r : (2 : ℝ) * (half : ℝ) ≤ (m : ℝ) := by exact_mod_cast h1
    have h2r : (m : ℝ) ≤ 2 * (half : ℝ) + 1 := by exact_mod_cast h2
    have hk_lo : -(half : ℤ) ≤ k := by
      have hkr : -((m : ℝ) / 2) < (k : ℝ) + 1 / 4 := by nlinarith [Real.pi_pos, hk, hlo]
      have hreal : ((-(half : ℤ) - 1 : ℤ) : ℝ) < (k : ℝ) := by
        rw [Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one]; linarith
      have hint : -(half : ℤ) - 1 < k := Int.cast_lt.mp hreal
      omega
    have hk_hi : k < (m : ℤ) - (half : ℤ) := by
      have hkr : (k : ℝ) + 1 / 4 < (m : ℝ) / 2 := by nlinarith [Real.pi_pos, hk, hhi]
      have hreal : (k : ℝ) < ((m : ℝ) - (half : ℝ)) := by linarith
      exact_mod_cast hreal
    refine ⟨⟨(k + (half : ℤ)).toNat, by omega⟩, ?_⟩
    have hθ_eq : θ ⟨(k + (half : ℤ)).toNat, by omega⟩ = Real.arctan t := by
      dsimp [θ]
      have hz : ((k + (half : ℤ)).toNat : ℤ) - (half : ℤ) = k := by omega
      have hcast : ((k + (half : ℤ)).toNat : ℝ) - (half : ℝ) = (k : ℝ) := by exact_mod_cast hz
      rw [show (m / 2 : ℕ) = half from rfl, hcast]; field_simp [hm_pos.ne']; linarith
    change t = Real.tan (θ ⟨(k + (half : ℤ)).toNat, by omega⟩)
    rw [hθ_eq, Real.tan_arctan]

private lemma contDiff_iteratedDeriv_sm (n : ℕ) {g : ℝ → ℝ} (hg : ContDiff ℝ sm g) :
    ContDiff ℝ sm (iteratedDeriv n g) := by
  induction n with
  | zero => exact hg
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hsm : (1 : WithTop ℕ∞) + sm = sm := by
      change (1 : WithTop ℕ∞) + ((⊤ : ℕ∞) : WithTop ℕ∞) = ((⊤ : ℕ∞) : WithTop ℕ∞)
      norm_cast
    exact (contDiff_succ_iff_deriv.mp (hsm.symm ▸ ih)).2.2

/-- 1D integral Taylor remainder of order `m ≥ 1` on `[0, 1]`. -/
lemma integral_taylor_rem {m : ℕ} (hm : 1 ≤ m) {g : ℝ → ℝ} (hg : ContDiff ℝ sm g) :
    g 1 = (∑ k ∈ Finset.range m, ((k.factorial : ℝ)⁻¹) * iteratedDeriv k g 0) +
      (((m - 1).factorial : ℝ)⁻¹) * ∫ s in (0 : ℝ)..1, (1 - s) ^ (m - 1) * iteratedDeriv m g s := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      rw [zero_add, Finset.range_one, Finset.sum_singleton]
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, iteratedDeriv_zero,
        Nat.sub_self, pow_zero, iteratedDeriv_one]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => (hg.differentiable smTop_ne_zero s).hasDerivAt)
        (((hg.continuous_deriv one_le_smTop).intervalIntegrable 0 1))
      exact eq_add_of_sub_eq' hftc.symm
    | succ k =>
      have hprev := ih (Nat.succ_pos k)
      have hcd_s : ContDiff ℝ sm (iteratedDeriv (k + 1) g) := contDiff_iteratedDeriv_sm (k + 1) hg
      have hcd_s2 : ContDiff ℝ sm (iteratedDeriv (k + 2) g) := contDiff_iteratedDeriv_sm (k + 2) hg
      let F : ℝ → ℝ := fun s =>
        -((1 - s) ^ (k + 1) / ((k + 1 : ℝ))) * iteratedDeriv (k + 1) g s
      have hF_d : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt F ((1 - s) ^ k * iteratedDeriv (k + 1) g s -
            ((1 - s) ^ (k + 1) / (k + 1 : ℝ)) * iteratedDeriv (k + 2) g s) s := fun s _ => by
        have h1 : HasDerivAt (fun t : ℝ => -((1 - t) ^ (k + 1) / (k + 1 : ℝ)))
            ((1 - s) ^ k) s := by
          have hp : HasDerivAt (fun t : ℝ => (1 - t) ^ (k + 1))
              (((k + 1 : ℕ) : ℝ) * (1 - s) ^ k * (-1)) s :=
            (hasDerivAt_pow (k + 1) (1 - s)).comp s ((hasDerivAt_id s).const_sub 1)
          exact (hp.div_const (k + 1 : ℝ)).neg.congr_deriv (by
            push_cast; field_simp [(show (k + 1 : ℝ) ≠ 0 by positivity)])
        have h2 : HasDerivAt (iteratedDeriv (k + 1) g) (iteratedDeriv (k + 2) g s) s := by
          have := (hcd_s.differentiable smTop_ne_zero s).hasDerivAt
          rwa [show deriv (iteratedDeriv (k + 1) g) s = iteratedDeriv (k + 2) g s from
            (congrFun (iteratedDeriv_succ (n := k + 1) (f := g)) s).symm] at this
        exact (h1.mul h2).congr_deriv (by ring)
      have hi1 : IntervalIntegrable (fun s : ℝ => (1 - s) ^ k * iteratedDeriv (k + 1) g s) volume 0 1 :=
        (Continuous.mul (f := fun s : ℝ => (1 - s) ^ k) (g := iteratedDeriv (k + 1) g)
          ((continuous_const.sub continuous_id).pow k) hcd_s.continuous).intervalIntegrable 0 1
      have hi2 : IntervalIntegrable
          (fun s : ℝ => ((1 - s) ^ (k + 1) / (k + 1 : ℝ)) * iteratedDeriv (k + 2) g s) volume 0 1 :=
        (Continuous.mul (f := fun s : ℝ => (1 - s) ^ (k + 1) / (k + 1 : ℝ)) (g := iteratedDeriv (k + 2) g)
          (((continuous_const.sub continuous_id).pow (k + 1)).div_const _)
          hcd_s2.continuous).intervalIntegrable 0 1
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_d (hi1.sub hi2)
      rw [intervalIntegral.integral_sub hi1 hi2] at hftc
      have hF1 : F 1 = 0 := by dsimp [F]; simp [zero_pow (Nat.succ_ne_zero k)]
      have hF0 : F 0 = -(iteratedDeriv (k + 1) g 0 / (k + 1 : ℝ)) := by dsimp [F]; simp [div_eq_inv_mul]
      rw [hF1, hF0, zero_sub, neg_neg] at hftc
      have hpull : ∫ s in (0 : ℝ)..1,
            ((1 - s) ^ (k + 1) / (k + 1 : ℝ)) * iteratedDeriv (k + 2) g s =
          ((k + 1 : ℝ)⁻¹) * ∫ s in (0 : ℝ)..1, (1 - s) ^ (k + 1) * iteratedDeriv (k + 2) g s := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun s _ => by ring
      rw [hpull] at hftc
      have hrem_eq : ∫ s in (0 : ℝ)..1, (1 - s) ^ k * iteratedDeriv (k + 1) g s =
          iteratedDeriv (k + 1) g 0 / (k + 1 : ℝ) +
          ((k + 1 : ℝ)⁻¹) * ∫ s in (0 : ℝ)..1, (1 - s) ^ (k + 1) * iteratedDeriv (k + 2) g s := by
        linarith
      rw [hprev, Finset.sum_range_succ (n := k + 1), Finset.sum_range_succ (n := k),
          Nat.add_sub_cancel, Nat.add_sub_cancel, hrem_eq, Nat.factorial_succ]
      push_cast
      have hfk : (k.factorial : ℝ) ≠ 0 := by positivity
      have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hfk, hk1]
      ring

private lemma mv1_hG_an {m : ℕ} (hm1 : 1 ≤ m) {v : ℂ → ℂ}
    (hf_v_sm : ContDiff ℝ sm (fun w => (v w).re))
    (hvan_v : ∀ p q : ℕ, p + q < m → iterD p q (fun w => (v w).re) 0 = 0)
    (hv_re_an : IsRealAnalyticAt2D (fun w => (v w).re) 0)
    {U : ℝ × ℝ → ℝ} (hU_def : ∀ p : ℝ × ℝ, U p = (v ⟨p.1, p.2⟩).re)
    {G : ℝ × ℝ → ℝ}
    (hG_def : ∀ p : ℝ × ℝ, G p =
      (((m - 1).factorial : ℝ)⁻¹) * ∫ s in (0 : ℝ)..1, (1 - s) ^ (m - 1) *
        ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) * p.2 ^ j *
          iterD (m - j) j (fun w => (v w).re) ⟨s * p.1, s * p.1 * p.2⟩)
    (hU_factor_G : ∀ x t : ℝ, U (x, x * t) = x ^ m * G (x, t))
    (t₀ : ℝ) : AnalyticAt ℝ G (0, t₀) := by
  obtain ⟨r, C, M, hr, hC, hM, hbd⟩ := hv_re_an
  set K : ℝ := 1 + |t₀|
  have hK_pos : 0 < K := by dsimp [K]; positivity
  set L : ℝ := max 1 (4 * M * K)
  have hL_ge1 : 1 ≤ L := le_max_left _ _
  have hL_ge : 4 * M * K ≤ L := le_max_right _ _
  have hL_pos : 0 < L := by linarith
  set ρ : ℝ := min (min (r / (4 * K)) (1 / (8 * L))) (1 / 2)
  have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
  have hρ_le_half : ρ ≤ 1 / 2 := min_le_right _ _
  have hρ_r : ρ ≤ r / (4 * K) := le_trans (min_le_left _ _) (min_le_left _ _)
  have hρ_L : ρ ≤ 1 / (8 * L) := le_trans (min_le_left _ _) (min_le_right _ _)
  let P_n : ℕ → ℝ → ℝ := fun n t =>
    ∑ j ∈ Finset.range (n + 1),
      (iterD (n - j) j (fun w => (v w).re) 0 / (((n - j).factorial : ℝ) * (j.factorial : ℝ))) * t ^ j
  let coeff : ℕ → ℕ → ℝ := fun k l =>
    ∑ j ∈ Finset.range (m + k + 1),
      if l ≤ j then
        (iterD (m + k - j) j (fun w => (v w).re) 0 / (((m + k - j).factorial : ℝ) * (j.factorial : ℝ))) *
        (Nat.choose j l : ℝ) * t₀ ^ (j - l)
      else 0
  have hP_expand : ∀ k τ : ℝ, True := fun _ _ => trivial
  have _ := hP_expand
  have hP_eq_coeff : ∀ k : ℕ, ∀ τ : ℝ,
      P_n (m + k) (t₀ + τ) = ∑ l ∈ Finset.range (m + k + 1), coeff k l * τ ^ l := fun k τ => by
    dsimp [P_n, coeff]
    calc ∑ j ∈ Finset.range (m + k + 1),
            (iterD (m + k - j) j (fun w => (v w).re) 0 / (((m + k - j).factorial : ℝ) * (j.factorial : ℝ))) *
              (t₀ + τ) ^ j
        = ∑ j ∈ Finset.range (m + k + 1), ∑ l ∈ Finset.range (m + k + 1),
            (if l ≤ j then
              (iterD (m + k - j) j (fun w => (v w).re) 0 / (((m + k - j).factorial : ℝ) * (j.factorial : ℝ))) *
              (Nat.choose j l : ℝ) * t₀ ^ (j - l) * τ ^ l
            else 0) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjm : j ≤ m + k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hbin : (t₀ + τ) ^ j = ∑ l ∈ Finset.range (j + 1), τ ^ l * t₀ ^ (j - l) * (Nat.choose j l : ℝ) := by
            rw [add_comm, add_pow]
          rw [hbin, Finset.mul_sum]
          symm
          rw [← Finset.sum_filter]
          have hfilt : (Finset.range (m + k + 1)).filter (fun l => l ≤ j) = Finset.range (j + 1) := by
            ext l; simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [hfilt]
          exact Finset.sum_congr rfl fun l _ => by ring
      _ = ∑ l ∈ Finset.range (m + k + 1),
            (∑ j ∈ Finset.range (m + k + 1),
              if l ≤ j then
                (iterD (m + k - j) j (fun w => (v w).re) 0 / (((m + k - j).factorial : ℝ) * (j.factorial : ℝ))) *
                (Nat.choose j l : ℝ) * t₀ ^ (j - l)
              else 0) * τ ^ l := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  have hcoeff_bd : ∀ k l : ℕ, |coeff k l| ≤ C * L ^ (m + k) := fun k l => by
    dsimp [coeff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j ∈ Finset.range (m + k + 1), _
        ≤ ∑ j ∈ Finset.range (m + k + 1),
            (Nat.choose (m + k) j : ℝ) * (C * M ^ (m + k)) * (2 * K) ^ (m + k) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjm : j ≤ m + k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          by_cases hlj : l ≤ j
          · rw [ite_eq_left hlj, abs_mul, abs_mul, abs_div,
                abs_of_pos (by positivity : 0 < ((m + k - j).factorial : ℝ) * (j.factorial : ℝ)),
                abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), abs_pow]
            have hi := hbd (m + k - j) j 0 (Metric.mem_ball_self hr)
            rw [Nat.sub_add_cancel hjm] at hi
            have hch : (Nat.choose (m + k) j : ℝ) * (((m + k - j).factorial : ℝ) * (j.factorial : ℝ)) =
                ((m + k).factorial : ℝ) := by
              have h1 := Nat.choose_mul_factorial_mul_factorial hjm
              have h2 : (m + k).choose j * ((m + k - j).factorial * j.factorial) = (m + k).factorial := by
                nlinarith [mul_comm j.factorial (m + k - j).factorial]
              exact_mod_cast h2
            have hdiv : |iterD (m + k - j) j (fun w => (v w).re) 0| /
                  (((m + k - j).factorial : ℝ) * (j.factorial : ℝ)) ≤
                (Nat.choose (m + k) j : ℝ) * (C * M ^ (m + k)) := by
              rw [div_le_iff₀ (by positivity)]
              calc _ ≤ C * M ^ (m + k) * ((m + k).factorial : ℝ) := hi
                _ = (Nat.choose (m + k) j : ℝ) * (C * M ^ (m + k)) *
                    (((m + k - j).factorial : ℝ) * (j.factorial : ℝ)) := by
                    linear_combination -(C * M ^ (m + k)) * hch
            have hjl : (Nat.choose j l : ℝ) ≤ (2 : ℝ) ^ j := by
              have h1 : Nat.choose j l ≤ ∑ i ∈ Finset.range (j + 1), Nat.choose j i :=
                Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
              rw [Nat.sum_range_choose] at h1; exact_mod_cast h1
            have h2j : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (m + k) :=
              pow_le_pow_right₀ (by norm_num) hjm
            have ht0p : |t₀| ^ (j - l) ≤ K ^ (m + k) := by
              calc |t₀| ^ (j - l) ≤ K ^ (j - l) := pow_le_pow_left₀ (abs_nonneg _) (by dsimp [K]; linarith) _
                _ ≤ K ^ (m + k) := pow_le_pow_right₀ (by dsimp [K]; linarith [abs_nonneg t₀]) (by omega)
            calc _ ≤ ((Nat.choose (m + k) j : ℝ) * (C * M ^ (m + k))) * (2 : ℝ) ^ (m + k) * K ^ (m + k) := by
                  gcongr; exact hjl.trans h2j
              _ = (Nat.choose (m + k) j : ℝ) * (C * M ^ (m + k)) * (2 * K) ^ (m + k) := by
                  rw [mul_pow]; ring
          · rw [ite_eq_right hlj, abs_zero]; positivity
      _ = (2 : ℝ) ^ (m + k) * (C * M ^ (m + k)) * (2 * K) ^ (m + k) := by
          simp_rw [← Finset.sum_mul]
          have : ∑ j ∈ Finset.range (m + k + 1), (Nat.choose (m + k) j : ℝ) = (2 : ℝ) ^ (m + k) := by
            exact_mod_cast Nat.sum_range_choose (m + k)
          rw [this]
      _ = C * (4 * M * K) ^ (m + k) := by
          rw [show (4 * M * K : ℝ) = 2 * M * (2 * K) by ring, mul_pow, mul_pow]; ring
      _ ≤ C * L ^ (m + k) := by gcongr
  have hcoeff_zero : ∀ k l : ℕ, m + k < l → coeff k l = 0 := fun k l hlt =>
    Finset.sum_eq_zero fun j hj => by
      have hjm : j ≤ m + k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact ite_eq_right (by omega)
  let q : FormalMultilinearSeries ℝ (ℝ × ℝ) ℝ := fun d =>
    ∑ k ∈ Finset.range (d + 1),
      (coeff k (d - k)) •
        (ContinuousMultilinearMap.mkPiAlgebraFin ℝ d ℝ).compContinuousLinearMap
          (fun i : Fin d => if i.val < k then ContinuousLinearMap.fst ℝ ℝ ℝ
                            else ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hq_norm : ∀ d : ℕ, ‖q d‖ ≤ (C * L ^ m) * (2 * L) ^ d := fun d => by
    have hterm : ∀ k ∈ Finset.range (d + 1),
        ‖(coeff k (d - k)) •
          (ContinuousMultilinearMap.mkPiAlgebraFin ℝ d ℝ).compContinuousLinearMap
            (fun i : Fin d => if i.val < k then ContinuousLinearMap.fst ℝ ℝ ℝ
                              else ContinuousLinearMap.snd ℝ ℝ ℝ)‖ ≤
        (C * L ^ m) * L ^ d := fun k hk => by
      have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [norm_smul, Real.norm_eq_abs]
      have hmap : ‖(ContinuousMultilinearMap.mkPiAlgebraFin ℝ d ℝ).compContinuousLinearMap
          (fun i : Fin d => if i.val < k then ContinuousLinearMap.fst ℝ ℝ ℝ
                            else ContinuousLinearMap.snd ℝ ℝ ℝ)‖ ≤ 1 := by
        refine ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun w => ?_
        rw [one_mul]; simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
          ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn]
        have hpeq : ∏ i : Fin d, (if i.val < k then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ) (w i) =
            ∏ i : Fin d, (if i.val < k then (w i).1 else (w i).2) :=
          Finset.prod_congr rfl fun i _ => by split_ifs <;> rfl
        rw [hpeq]
        calc ‖∏ i : Fin d, (if i.val < k then (w i).1 else (w i).2)‖
            = ∏ i : Fin d, ‖if i.val < k then (w i).1 else (w i).2‖ := norm_prod _ _
          _ ≤ ∏ i : Fin d, ‖w i‖ := by
              gcongr with i
              split_ifs <;> simp [Prod.norm_def]
      have hpow : L ^ (m + k) ≤ L ^ m * L ^ d := by
        rw [pow_add]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL_ge1 hkd) (by positivity)
      calc _ ≤ (C * L ^ (m + k)) * 1 := mul_le_mul (hcoeff_bd k (d - k)) hmap (norm_nonneg _) (by positivity)
        _ ≤ (C * L ^ m) * L ^ d := by rw [mul_one]; nlinarith [hpow, hC]
    have hd_le : (d + 1 : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast Nat.lt_two_pow_self (n := d) |> Nat.succ_le_of_lt
    calc ‖q d‖ ≤ ∑ k ∈ Finset.range (d + 1), (C * L ^ m) * L ^ d :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
      _ = (d + 1 : ℝ) * ((C * L ^ m) * L ^ d) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
      _ ≤ (2 : ℝ) ^ d * ((C * L ^ m) * L ^ d) :=
          mul_le_mul_of_nonneg_right hd_le (by positivity)
      _ = (C * L ^ m) * (2 * L) ^ d := by rw [mul_pow]; ring
  have hq_rad : ENNReal.ofReal ρ ≤ q.radius := by
    refine le_trans (ENNReal.ofReal_le_ofReal (hρ_L.trans (by
      have : 1 / (8 * L) ≤ 1 / (4 * L) := by
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      exact this))) ?_
    refine q.le_radius_of_bound (C * L ^ m) (r := (1 / (4 * L)).toNNReal) fun d => ?_
    rw [Real.coe_toNNReal _ (by positivity)]
    calc ‖q d‖ * (1 / (4 * L)) ^ d
        ≤ (C * L ^ m * (2 * L) ^ d) * (1 / (4 * L)) ^ d :=
          mul_le_mul_of_nonneg_right (hq_norm d) (by positivity)
      _ = (C * L ^ m) * ((2 * L) * (1 / (4 * L))) ^ d := by rw [mul_assoc, ← mul_pow]
      _ = (C * L ^ m) * (1 / 2 : ℝ) ^ d := by congr 2; field_simp [hL_pos.ne']; ring
      _ ≤ C * L ^ m := by
          have : (1 / 2 : ℝ) ^ d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          nlinarith [show 0 ≤ C * L ^ m by positivity]
  have hq_apply : ∀ d : ℕ, ∀ y : ℝ × ℝ,
      q d (fun _ => y) = ∑ k ∈ Finset.range (d + 1), coeff k (d - k) * y.1 ^ k * y.2 ^ (d - k) := by
    intro d y
    simp only [q, sum_apply, smul_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn, smul_eq_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hprod_cast : ∏ i : Fin d,
        (if i.val < k then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ) y =
        ∏ i : Fin d, (if i.val < k then y.1 else y.2) :=
      Finset.prod_congr rfl fun i _ => by split_ifs <;> rfl
    rw [hprod_cast]
    have hprod : ∏ i : Fin d, (if i.val < k then y.1 else y.2) = y.1 ^ k * y.2 ^ (d - k) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin d => i.val < k)]
      have hc1 : (Finset.univ.filter (fun i : Fin d => i.val < k)).card = k := by
        have : (Finset.univ.filter (fun i : Fin d => i.val < k)).card = (Finset.range k).card :=
          Finset.card_bij (fun i _ => i.val)
            (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
            (fun _ _ _ _ h => Fin.ext h)
            (fun n hn => ⟨⟨n, lt_of_lt_of_le (Finset.mem_range.mp hn) hkd⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩, rfl⟩)
        rw [this, Finset.card_range]
      have hc2 : (Finset.univ.filter (fun i : Fin d => ¬(i.val < k))).card = d - k := by
        have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d)))
          (p := fun i : Fin d => i.val < k)
        simp only [Finset.card_univ, Fintype.card_fin] at htot
        omega
      have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin d => i.val < k),
          (if i.val < k then y.1 else y.2) = y.1 ^ k := by
        calc _ = ∏ _i ∈ Finset.univ.filter (fun i : Fin d => i.val < k), y.1 :=
              Finset.prod_congr rfl fun i hi => ite_eq_left (Finset.mem_filter.mp hi).2
          _ = y.1 ^ k := by rw [Finset.prod_const, hc1]
      have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin d => ¬(i.val < k)),
          (if i.val < k then y.1 else y.2) = y.2 ^ (d - k) := by
        calc _ = ∏ _i ∈ Finset.univ.filter (fun i : Fin d => ¬(i.val < k)), y.2 :=
              Finset.prod_congr rfl fun i hi => ite_eq_right (Finset.mem_filter.mp hi).2
          _ = y.2 ^ (d - k) := by rw [Finset.prod_const, hc2]
      rw [h1, h2]
    rw [hprod]; ring
  have hq_norm_le_14 : ∀ z : ℝ × ℝ, ‖z‖ < ρ → ∀ d : ℕ, ‖q d (fun _ => z)‖ ≤ (C * L ^ m) * (1 / 4 : ℝ) ^ d :=
    fun z hz d => by
      calc ‖q d (fun _ => z)‖ ≤ ‖q d‖ * ‖z‖ ^ d := by
            simpa using ContinuousMultilinearMap.le_opNorm (q d) (fun _ => z)
        _ ≤ ((C * L ^ m) * (2 * L) ^ d) * (1 / (8 * L)) ^ d :=
            mul_le_mul (hq_norm d) (pow_le_pow_left₀ (norm_nonneg _) (hz.le.trans hρ_L) d)
              (by positivity) (by positivity)
        _ = (C * L ^ m) * ((2 * L) * (1 / (8 * L))) ^ d := by rw [mul_assoc, ← mul_pow]
        _ = (C * L ^ m) * (1 / 4 : ℝ) ^ d := by congr 2; field_simp [hL_pos.ne']; ring
  have hq_eq_G : ∀ y : ℝ × ℝ, ‖y‖ < ρ → G (y.1, t₀ + y.2) = ∑' d : ℕ, q d (fun _ => y) := by
    intro y hy
    have hx_lt : |y.1| < ρ := by
      have := (max_lt_iff.mp (by simpa [Prod.norm_def] using hy)).1
      simpa [Real.norm_eq_abs] using this
    have hτ_lt : |y.2| < ρ := by
      have := (max_lt_iff.mp (by simpa [Prod.norm_def] using hy)).2
      simpa [Real.norm_eq_abs] using this
    have hq_summ : ∀ z : ℝ × ℝ, ‖z‖ < ρ → Summable (fun d : ℕ => q d (fun _ => z)) := fun z hz =>
      Summable.of_norm_bounded (g := fun d => (C * L ^ m) * (1 / 4 : ℝ) ^ d)
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _) (hq_norm_le_14 z hz)
    have hsum_eq_nz : ∀ x τ : ℝ, |x| < ρ → |τ| < ρ → x ≠ 0 →
        G (x, t₀ + τ) = ∑' d : ℕ, q d (fun _ => (x, τ)) := fun x τ hx hτ hxn => by
      have ht_le : |t₀ + τ| ≤ K := by
        have := abs_add_le t₀ τ; dsimp [K]; linarith
      let z : ℂ := ⟨x, x * (t₀ + τ)⟩
      let g : ℝ → ℝ := fun s => (v ((s : ℂ) * z)).re
      have hg_sm : ContDiff ℝ sm g :=
        hf_v_sm.comp ((Complex.ofRealCLM.contDiff).mul contDiff_const)
      have hP_val : ∀ n : ℕ, (n.factorial : ℝ)⁻¹ * iteratedDeriv n g 0 = x ^ n * P_n n (t₀ + τ) := fun n => by
        have heq_g : g = fun s : ℝ => (v (0 + (s : ℂ) * z)).re := funext fun s => by simp [g]
        rw [heq_g, iteratedDeriv_line_eq hf_v_sm 0 z n 0, ← Finset.sum_range_reflect, Finset.mul_sum, Finset.mul_sum]
        simp only [Complex.ofReal_zero, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [Nat.add_sub_cancel, show n - (n - j) = j by omega, Nat.choose_symm hjn]
        have hch : (Nat.choose n j : ℝ) * (((n - j).factorial : ℝ) * (j.factorial : ℝ)) = (n.factorial : ℝ) := by
          have h1 := Nat.choose_mul_factorial_mul_factorial hjn
          have h2 : n.choose j * ((n - j).factorial * j.factorial) = n.factorial := by
            nlinarith [mul_comm j.factorial (n - j).factorial]
          exact_mod_cast h2
        have hzre : z.re = x := rfl
        have hzim : z.im = x * (t₀ + τ) := rfl
        rw [hzre, hzim, mul_pow]
        have hxp : x ^ (n - j) * x ^ j = x ^ n := by rw [← pow_add, Nat.sub_add_cancel hjn]
        have hfn : (n.factorial : ℝ) ≠ 0 := by positivity
        have hp1 : ((n - j).factorial : ℝ) ≠ 0 := by positivity
        have hp2 : (j.factorial : ℝ) ≠ 0 := by positivity
        field_simp [hfn, hp1, hp2]
        linear_combination iterD (n - j) j (fun w => (v w).re) 0 * (t₀ + τ) ^ j *
          ((n - j).factorial : ℝ) * (j.factorial : ℝ) *
          (Nat.choose n j : ℝ) * hxp
          + iterD (n - j) j (fun w => (v w).re) 0 * (t₀ + τ) ^ j * x ^ n * hch
      have hP_zero : ∀ n < m, P_n n (t₀ + τ) = 0 := fun n hn =>
        Finset.sum_eq_zero fun j hj => by
          have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [hvan_v (n - j) j (by omega)]; simp
      have hG_lim : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (N + 1), x ^ k * P_n (m + k) (t₀ + τ))
          atTop (𝓝 (G (x, t₀ + τ))) := by
        have hrem : ∀ N : ℕ, |U (x, x * (t₀ + τ)) -
            ∑ n ∈ Finset.range (m + N + 1), x ^ n * P_n n (t₀ + τ)| ≤
            C * ((m + N + 1 : ℝ) * (1 / 4 : ℝ) ^ (m + N + 1)) := fun N => by
          set D := m + N
          have h2MK : 2 * M * K * ρ ≤ 1 / 4 := by
            have h1 := mul_le_mul_of_nonneg_left hρ_L (by positivity : 0 ≤ 2 * M * K)
            have h2 : 2 * M * K * (1 / (8 * L)) ≤ 1 / 4 := by
              rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
            exact h1.trans h2
          have hD_le : ((D + 1 : ℕ) : WithTop ℕ∞) ≤ smTop := mv1_natCast_le_smTop (D + 1)
          have ht := taylor_mean_remainder_bound (f := g) (a := 0) (b := 1) (x := 1) (n := D)
            (C := C * (2 * M * K * ρ) ^ (D + 1) * ((D + 1).factorial : ℝ))
            ((hg_sm.of_le hD_le).contDiffOn) ⟨by norm_num, le_rfl⟩
            (fun s hs => by
              rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1))
                (hg_sm.contDiffAt.of_le hD_le) hs]
              have hlin : (fun u : ℝ => g (s + u)) = fun u : ℝ => (v ((s : ℂ) * z + (u : ℂ) * z)).re :=
                funext fun u => by dsimp [g]; congr 2; push_cast; ring
              have hsh : iteratedDeriv (D + 1) g s =
                  iteratedDeriv (D + 1) (fun u : ℝ => (v ((s : ℂ) * z + (u : ℂ) * z)).re) 0 := by
                rw [← hlin]; simpa only [add_zero] using (mv1_iteratedDeriv_add_left (D + 1) g s 0).symm
              rw [hsh, iteratedDeriv_line_eq hf_v_sm _ z (D + 1) 0, Real.norm_eq_abs]
              simp only [Complex.ofReal_zero, zero_mul, add_zero]
              have hmem : (s : ℂ) * z ∈ Metric.ball 0 r := by
                rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
                    Real.norm_eq_abs, abs_of_nonneg hs.1]
                have hzn : ‖z‖ ≤ 2 * K * ρ := by
                  have h1 := Complex.norm_le_abs_re_add_abs_im z
                  have hre : |z.re| ≤ ρ := hx.le
                  have him : |z.im| ≤ K * ρ := by
                    change |x * (t₀ + τ)| ≤ K * ρ; rw [abs_mul, mul_comm K ρ]
                    exact mul_le_mul hx.le ht_le (abs_nonneg _) hρ_pos.le
                  have h1K : 1 ≤ K := by dsimp [K]; linarith [abs_nonneg t₀]
                  nlinarith [h1, hre, him, h1K, hρ_pos]
                have hsr : 2 * K * ρ ≤ r / 2 := by
                  have := mul_le_mul_of_nonneg_left hρ_r (by positivity : 0 ≤ 2 * K)
                  have : 2 * K * (r / (4 * K)) = r / 2 := by field_simp [hK_pos.ne']; ring
                  linarith
                nlinarith [hs.1, hs.2, hzn, hsr, hr]
              calc _ ≤ ∑ p ∈ Finset.range (D + 2),
                    (Nat.choose (D + 1) p : ℝ) * |z.re| ^ p * |z.im| ^ (D + 1 - p) *
                      |iterD p (D + 1 - p) (fun w => (v w).re) ((s : ℂ) * z)| := by
                    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
                    simp only [abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
                    exact le_rfl
                _ ≤ ∑ p ∈ Finset.range (D + 2),
                    (Nat.choose (D + 1) p : ℝ) * (K * ρ) ^ (D + 1) *
                      (C * M ^ (D + 1) * ((D + 1).factorial : ℝ)) := by
                    refine Finset.sum_le_sum fun p hp => ?_
                    have hpd : p ≤ D + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
                    have hi := hbd p (D + 1 - p) _ hmem
                    rw [Nat.add_sub_cancel' hpd] at hi
                    have h1K : 1 ≤ K := by dsimp [K]; linarith [abs_nonneg t₀]
                    have hre : |z.re| ≤ K * ρ := hx.le.trans (by nlinarith)
                    have him : |z.im| ≤ K * ρ := by
                      change |x * (t₀ + τ)| ≤ K * ρ; rw [abs_mul, mul_comm K ρ]
                      exact mul_le_mul hx.le ht_le (abs_nonneg _) hρ_pos.le
                    have h12 : |z.re| ^ p * |z.im| ^ (D + 1 - p) ≤ (K * ρ) ^ (D + 1) := by
                      calc _ ≤ (K * ρ) ^ p * (K * ρ) ^ (D + 1 - p) :=
                            mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hre p)
                              (pow_le_pow_left₀ (abs_nonneg _) him _) (by positivity) (by positivity)
                        _ = (K * ρ) ^ (D + 1) := by rw [← pow_add, Nat.add_sub_cancel' hpd]
                    calc _ = (Nat.choose (D + 1) p : ℝ) * (|z.re| ^ p * |z.im| ^ (D + 1 - p)) *
                            |iterD p (D + 1 - p) (fun w => (v w).re) ((s : ℂ) * z)| := by ring
                      _ ≤ (Nat.choose (D + 1) p : ℝ) * (K * ρ) ^ (D + 1) *
                            (C * M ^ (D + 1) * ((D + 1).factorial : ℝ)) := by gcongr
                _ = (2 : ℝ) ^ (D + 1) * (K * ρ) ^ (D + 1) *
                      (C * M ^ (D + 1) * ((D + 1).factorial : ℝ)) := by
                    simp_rw [← Finset.sum_mul]
                    have : ∑ p ∈ Finset.range (D + 2), (Nat.choose (D + 1) p : ℝ) = (2 : ℝ) ^ (D + 1) := by
                      exact_mod_cast Nat.sum_range_choose (D + 1)
                    rw [this]
                _ = C * (2 * M * K * ρ) ^ (D + 1) * ((D + 1).factorial : ℝ) := by
                    rw [mul_pow, mul_pow, mul_pow, mul_pow]; ring)
          have hte : taylorWithinEval g D (Set.Icc 0 1) 0 1 =
              ∑ n ∈ Finset.range (D + 1), x ^ n * P_n n (t₀ + τ) := by
            rw [taylor_within_apply]
            refine Finset.sum_congr rfl fun n _ => ?_
            have hn_le : ((n : ℕ) : WithTop ℕ∞) ≤ smTop := mv1_natCast_le_smTop n
            rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1))
              (hg_sm.contDiffAt.of_le hn_le) ⟨le_rfl, by norm_num⟩]
            simpa only [smul_eq_mul, sub_zero, one_pow, mul_one] using hP_val n
          have hg1 : g 1 = U (x, x * (t₀ + τ)) := by rw [hU_def]; dsimp [g, z]; simp
          rw [hte, hg1, Real.norm_eq_abs] at ht
          have hfac : ((D + 1).factorial : ℝ) / (D.factorial : ℝ) = (D + 1 : ℝ) := by
            rw [Nat.factorial_succ]; push_cast; field_simp [(show (D.factorial : ℝ) ≠ 0 by positivity)]
          calc _ ≤ C * (2 * M * K * ρ) ^ (D + 1) * ((D + 1).factorial : ℝ) * (1 - 0) ^ (D + 1) / (D.factorial : ℝ) := ht
            _ = C * ((D + 1 : ℝ) * (2 * M * K * ρ) ^ (D + 1)) := by
                simp only [sub_zero, one_pow, mul_one]; rw [mul_div_assoc, hfac]; ring
            _ ≤ C * ((m + N + 1 : ℝ) * (1 / 4 : ℝ) ^ (D + 1)) := by
                rw [show (m + N + 1 : ℝ) = (D + 1 : ℝ) by simp [D]]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2MK _) (by positivity)) hC
        have hfact_eq : ∀ N : ℕ, ∑ n ∈ Finset.range (m + N + 1), x ^ n * P_n n (t₀ + τ) =
            x ^ m * ∑ k ∈ Finset.range (N + 1), x ^ k * P_n (m + k) (t₀ + τ) := fun N => by
          rw [show m + N + 1 = m + (N + 1) by omega, Finset.sum_range_add,
              Finset.sum_eq_zero fun n hn => by rw [hP_zero n (Finset.mem_range.mp hn), mul_zero],
              zero_add, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by rw [pow_add]; ring
        have h0 : Tendsto (fun N : ℕ => (C / |x| ^ m) * ((m + N + 1 : ℝ) * (1 / 4 : ℝ) ^ (m + N + 1)))
            atTop (𝓝 0) := by
          have h1 := tendsto_pow_const_mul_const_pow_of_lt_one (k := 1) (r := (1 / 4 : ℝ))
            (by norm_num) (by norm_num)
          have h2 := h1.comp (tendsto_add_atTop_nat (m + 1))
          simpa [pow_one, Nat.cast_add, Nat.cast_one, add_comm, add_left_comm, add_assoc] using
            h2.const_mul (C / |x| ^ m)
        refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
          (fun N => ?_) h0)
        rw [Real.norm_eq_abs, abs_sub_comm]
        have hxm_pos : 0 < |x| ^ m := by positivity
        have hr := hrem N
        rw [hU_factor_G, hfact_eq, ← mul_sub, abs_mul, abs_pow] at hr
        calc |G (x, t₀ + τ) - ∑ k ∈ Finset.range (N + 1), x ^ k * P_n (m + k) (t₀ + τ)|
            = (|x| ^ m * |G (x, t₀ + τ) - ∑ k ∈ Finset.range (N + 1), x ^ k * P_n (m + k) (t₀ + τ)|) / |x| ^ m := by
              field_simp [hxm_pos.ne']
          _ ≤ (C * ((m + N + 1 : ℝ) * (1 / 4 : ℝ) ^ (m + N + 1))) / |x| ^ m :=
              div_le_div_of_nonneg_right hr hxm_pos.le
          _ = (C / |x| ^ m) * ((m + N + 1 : ℝ) * (1 / 4 : ℝ) ^ (m + N + 1)) := by ring
      -- Compare truncated sums `∑_{d ≤ 2N+m} q_d(x, τ)` and `∑_{k ≤ N} x^k P_{m+k}(t₀ + τ)`.
      have hdiff_zero : Tendsto (fun N : ℕ =>
          (∑ d ∈ Finset.range (2 * N + m + 1), q d (fun _ => (x, τ))) -
          (∑ k ∈ Finset.range (N + 1), x ^ k * P_n (m + k) (t₀ + τ))) atTop (𝓝 0) := by
        have hbd_N : ∀ N : ℕ,
            |(∑ d ∈ Finset.range (2 * N + m + 1), q d (fun _ => (x, τ))) -
             (∑ k ∈ Finset.range (N + 1), x ^ k * P_n (m + k) (t₀ + τ))| ≤
            (4 * C * L ^ m) * (1 / 8 : ℝ) ^ (N + 1) := fun N => by
          let S1 : Finset (ℕ × ℕ) :=
            (Finset.range (2 * N + m + 1) ×ˢ Finset.range (2 * N + m + 1)).filter
              (fun p => p.1 + p.2 < 2 * N + m + 1)
          let S2 : Finset (ℕ × ℕ) :=
            (Finset.range (N + 1) ×ˢ Finset.range (m + N + 1)).filter
              (fun p => p.2 < m + p.1 + 1)
          have hS2_sub : S2 ⊆ S1 := fun p hp => by
            simp only [S1, S2, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
            omega
          have hsum1 : ∑ d ∈ Finset.range (2 * N + m + 1), q d (fun _ => (x, τ)) =
              ∑ p ∈ S1, coeff p.1 p.2 * x ^ p.1 * τ ^ p.2 := by
            have h1 : ∑ d ∈ Finset.range (2 * N + m + 1), q d (fun _ => (x, τ)) =
                ∑ d ∈ Finset.range (2 * N + m + 1), ∑ k ∈ Finset.range (d + 1),
                  coeff k (d - k) * x ^ k * τ ^ (d - k) :=
              Finset.sum_congr rfl fun d _ => hq_apply d (x, τ)
            rw [h1]
            exact (Finset.sum_sigma (Finset.range (2 * N + m + 1)) (fun d => Finset.range (d + 1))
              (fun s => coeff s.2 (s.1 - s.2) * x ^ s.2 * τ ^ (s.1 - s.2))).symm.trans
              (Finset.sum_bij (fun s _ => (s.2, s.1 - s.2))
                (fun s hs => by
                  simp only [Finset.mem_sigma, Finset.mem_range] at hs
                  simp only [S1, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
                  omega)
                (fun s₁ hs₁ s₂ hs₂ h => by
                  simp only [Finset.mem_sigma, Finset.mem_range] at hs₁ hs₂
                  have h1' : s₁.2 = s₂.2 := congrArg Prod.fst h
                  have h2' : s₁.1 - s₁.2 = s₂.1 - s₂.2 := congrArg Prod.snd h
                  exact Sigma.ext (by omega) (heq_of_eq h1'))
                (fun p hp => by
                  simp only [S1, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
                  exact ⟨⟨p.1 + p.2, p.1⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega,
                    by ext <;> simp⟩)
                (fun _ _ => rfl))
          have hsum2 : ∑ k ∈ Finset.range (N + 1), x ^ k * P_n (m + k) (t₀ + τ) =
              ∑ p ∈ S2, coeff p.1 p.2 * x ^ p.1 * τ ^ p.2 := by
            have h2 : ∑ k ∈ Finset.range (N + 1), x ^ k * P_n (m + k) (t₀ + τ) =
                ∑ k ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (m + k + 1),
                  coeff k l * x ^ k * τ ^ l :=
              Finset.sum_congr rfl fun k _ => by
                rw [hP_eq_coeff k τ, Finset.mul_sum]
                exact Finset.sum_congr rfl fun l _ => by ring
            rw [h2]
            exact (Finset.sum_sigma (Finset.range (N + 1)) (fun k => Finset.range (m + k + 1))
              (fun s => coeff s.1 s.2 * x ^ s.1 * τ ^ s.2)).symm.trans
              (Finset.sum_bij (fun s _ => (s.1, s.2))
                (fun s hs => by
                  simp only [Finset.mem_sigma, Finset.mem_range] at hs
                  simp only [S2, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
                  omega)
                (fun _ _ _ _ h => Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h)))
                (fun p hp => by
                  simp only [S2, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
                  exact ⟨⟨p.1, p.2⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega, rfl⟩)
                (fun _ _ => rfl))
          rw [hsum1, hsum2, ← Finset.sum_sdiff hS2_sub, add_sub_cancel_right]
          have hrem_bd : ∀ p ∈ S1 \ S2, |coeff p.1 p.2 * x ^ p.1 * τ ^ p.2| ≤
              if p.2 ≤ m + p.1 ∧ N + 1 ≤ p.1 then (C * L ^ m) * (1 / 8 : ℝ) ^ p.1 * (1 / 2 : ℝ) ^ p.2
              else 0 := fun p hp => by
            simp only [Finset.mem_sdiff, S1, S2, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
            by_cases hl : p.2 ≤ m + p.1
            · have hk : N + 1 ≤ p.1 := by omega
              rw [ite_eq_left ⟨hl, hk⟩, abs_mul, abs_mul, abs_pow, abs_pow]
              have hcb := hcoeff_bd p.1 p.2
              have hLp : L ^ (m + p.1) * |x| ^ p.1 ≤ L ^ m * (1 / 8 : ℝ) ^ p.1 := by
                rw [pow_add, mul_assoc, ← mul_pow]
                refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ p.1) (by positivity)
                calc L * |x| ≤ L * (1 / (8 * L)) := mul_le_mul_of_nonneg_left (hx.le.trans hρ_L) hL_pos.le
                  _ = 1 / 8 := by field_simp [hL_pos.ne']
              have hτp : |τ| ^ p.2 ≤ (1 / 2 : ℝ) ^ p.2 :=
                pow_le_pow_left₀ (abs_nonneg _) (hτ.le.trans hρ_le_half) p.2
              calc _ ≤ (C * L ^ (m + p.1)) * |x| ^ p.1 * (1 / 2 : ℝ) ^ p.2 := by gcongr
                _ = C * (L ^ (m + p.1) * |x| ^ p.1) * (1 / 2 : ℝ) ^ p.2 := by ring
                _ ≤ C * (L ^ m * (1 / 8 : ℝ) ^ p.1) * (1 / 2 : ℝ) ^ p.2 := by gcongr
                _ = (C * L ^ m) * (1 / 8 : ℝ) ^ p.1 * (1 / 2 : ℝ) ^ p.2 := by ring
            · rw [ite_eq_right (fun h => hl h.1), hcoeff_zero p.1 p.2 (by omega)]; simp
          refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hrem_bd).trans ?_)
          calc ∑ p ∈ S1 \ S2, _
              ≤ ∑ p ∈ Finset.Ico (N + 1) (2 * N + m + 1) ×ˢ Finset.range (2 * N + m + 1),
                  (C * L ^ m) * (1 / 8 : ℝ) ^ p.1 * (1 / 2 : ℝ) ^ p.2 := by
                calc _ ≤ ∑ p ∈ (S1 \ S2).filter (fun p => p.2 ≤ m + p.1 ∧ N + 1 ≤ p.1),
                        (C * L ^ m) * (1 / 8 : ℝ) ^ p.1 * (1 / 2 : ℝ) ^ p.2 := by
                      rw [Finset.sum_filter]
                  _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => by
                      simp only [Finset.mem_filter, Finset.mem_sdiff, S1, Finset.mem_product,
                        Finset.mem_range, Finset.mem_Ico] at hp ⊢; omega) (fun _ _ _ => by positivity)
            _ = (∑ k ∈ Finset.Ico (N + 1) (2 * N + m + 1), (C * L ^ m) * (1 / 8 : ℝ) ^ k) *
                (∑ l ∈ Finset.range (2 * N + m + 1), (1 / 2 : ℝ) ^ l) := by
                rw [Finset.sum_product, Finset.sum_mul]
                exact Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
            _ ≤ ((C * L ^ m) * (2 * (1 / 8 : ℝ) ^ (N + 1))) * 2 := by
                have hgeom_half : ∀ n : ℕ, ∑ l ∈ Finset.range n, (1 / 2 : ℝ) ^ l ≤ 2 := fun n => by
                  rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
                  have hnn := pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n
                  rw [show ((1 / 2 : ℝ) ^ n - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ n by ring]
                  linarith
                have hgeom_8 : ∑ k ∈ Finset.Ico (N + 1) (2 * N + m + 1), (1 / 8 : ℝ) ^ k ≤
                    2 * (1 / 8 : ℝ) ^ (N + 1) := by
                  have : ∑ k ∈ Finset.Ico (N + 1) (2 * N + m + 1), (1 / 8 : ℝ) ^ k =
                      (1 / 8 : ℝ) ^ (N + 1) * ∑ j ∈ Finset.range (2 * N + m + 1 - (N + 1)), (1 / 8 : ℝ) ^ j := by
                    rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
                    exact Finset.sum_congr rfl fun j _ => by rw [pow_add]
                  rw [this]
                  have hg : ∑ j ∈ Finset.range (2 * N + m + 1 - (N + 1)), (1 / 8 : ℝ) ^ j ≤ 2 := by
                    rw [geom_sum_eq (by norm_num : (1 / 8 : ℝ) ≠ 1)]
                    have hnn := pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8) (2 * N + m + 1 - (N + 1))
                    rw [show ((1 / 8 : ℝ) ^ (2 * N + m + 1 - (N + 1)) - 1) / (1 / 8 - 1) =
                      (8 / 7 : ℝ) - (8 / 7 : ℝ) * (1 / 8 : ℝ) ^ (2 * N + m + 1 - (N + 1)) by ring]
                    linarith
                  nlinarith [show (0 : ℝ) ≤ (1 / 8 : ℝ) ^ (N + 1) by positivity]
                rw [← Finset.mul_sum]
                exact mul_le_mul (by nlinarith [show 0 ≤ C * L ^ m by positivity]) (hgeom_half _)
                  (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
            _ = (4 * C * L ^ m) * (1 / 8 : ℝ) ^ (N + 1) := by ring
        exact squeeze_zero_norm (a := fun N : ℕ => (4 * C * L ^ m) * (1 / 8 : ℝ) ^ (N + 1))
          (fun N => by rw [Real.norm_eq_abs]; exact hbd_N N)
          (by
            have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8)
              (by norm_num : (1 / 8 : ℝ) < 1)).comp (tendsto_add_atTop_nat 1)
            simpa [Function.comp_def, mul_zero] using h0.const_mul (4 * C * L ^ m))
      have hq_sub : Tendsto (fun N : ℕ => ∑ d ∈ Finset.range (2 * N + m + 1), q d (fun _ => (x, τ)))
          atTop (𝓝 (∑' d : ℕ, q d (fun _ => (x, τ)))) :=
        ((hq_summ (x, τ) (by
          rw [Prod.norm_def, max_lt_iff]
          exact ⟨by simpa [Real.norm_eq_abs] using hx, by simpa [Real.norm_eq_abs] using hτ⟩)).hasSum.tendsto_sum_nat).comp
          (by refine Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩)
      have hG_eq := tendsto_nhds_unique hq_sub (by simpa using hdiff_zero.add hG_lim)
      exact hG_eq.symm
    by_cases hxn : y.1 = 0
    · have hcontL : ContinuousAt (fun x : ℝ => G (x, t₀ + y.2)) 0 := by
        have hG_rw : (fun x : ℝ => G (x, t₀ + y.2)) = fun x : ℝ =>
            (((m - 1).factorial : ℝ)⁻¹) * ∫ s in (0 : ℝ)..1,
              (1 - s) ^ (m - 1) * ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) * (t₀ + y.2) ^ j *
                iterD (m - j) j (fun w => (v w).re) ⟨s * x, s * x * (t₀ + y.2)⟩ := funext fun x => hG_def (x, t₀ + y.2)
        have hfn_cd : ContDiff ℝ sm (fun p : ℝ × ℝ =>
            (1 - p.2) ^ (m - 1) * ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) * (t₀ + y.2) ^ j *
              iterD (m - j) j (fun w => (v w).re) ⟨p.2 * p.1, p.2 * p.1 * (t₀ + y.2)⟩) :=
          ((contDiff_const.sub contDiff_snd).pow (m - 1)).mul
            (ContDiff.sum fun j _ => contDiff_const.mul
              ((contDiff_iterD (m - j) j hf_v_sm).comp
                ((Complex.equivRealProdCLM.symm.contDiff.of_le smTop_le_top).comp
                  ((contDiff_snd.mul contDiff_fst).prodMk
                    ((contDiff_snd.mul contDiff_fst).mul contDiff_const)))))
        have hc_int : Continuous (fun x : ℝ => ∫ s in (0 : ℝ)..1,
            (1 - s) ^ (m - 1) * ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) * (t₀ + y.2) ^ j *
              iterD (m - j) j (fun w => (v w).re) ⟨s * x, s * x * (t₀ + y.2)⟩) :=
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (f := fun x s => (1 - s) ^ (m - 1) * ∑ j ∈ Finset.range (m + 1),
              (Nat.choose m j : ℝ) * (t₀ + y.2) ^ j *
                iterD (m - j) j (fun w => (v w).re) ⟨s * x, s * x * (t₀ + y.2)⟩)
            hfn_cd.continuous 0 1
        rw [hG_rw]; exact (continuous_const.mul hc_int).continuousAt
      have hcontR : ContinuousOn (fun x : ℝ => ∑' d : ℕ, q d (fun _ => (x, y.2))) (Set.Ioo (-ρ) ρ) := by
        refine continuousOn_tsum (fun d => ((q d).cont.comp
          (continuous_pi fun _ => continuous_id.prodMk continuous_const)).continuousOn)
          ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (C * L ^ m))
          fun d x hx => hq_norm_le_14 (x, y.2) (by
            rw [Prod.norm_def, max_lt_iff]
            exact ⟨by simpa [Real.norm_eq_abs] using abs_lt.mpr hx,
                   by simpa [Real.norm_eq_abs] using hτ_lt⟩) d
      have hmem0 : (0 : ℝ) ∈ Set.Ioo (-ρ) ρ := ⟨by linarith, hρ_pos⟩
      have hev : (fun x : ℝ => G (x, t₀ + y.2)) =ᶠ[𝓝[≠] 0]
          fun x => ∑' d : ℕ, q d (fun _ => (x, y.2)) := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hmem0), self_mem_nhdsWithin] with x hx hxn'
        exact hsum_eq_nz x y.2 (abs_lt.mpr hx) hτ_lt hxn'
      have hres := tendsto_nhds_unique hcontL.continuousWithinAt.tendsto
        ((hcontR.continuousAt (isOpen_Ioo.mem_nhds hmem0)).continuousWithinAt.tendsto.congr' hev.symm)
      rw [show y = (0, y.2) from Prod.ext hxn rfl]; exact hres
    · exact hsum_eq_nz y.1 y.2 hx_lt hτ_lt hxn
  refine ⟨q, ENNReal.ofReal ρ, ⟨hq_rad, ENNReal.ofReal_pos.mpr hρ_pos, fun {y} hy => ?_⟩⟩
  have hyn : ‖y‖ < ρ := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm,
        ENNReal.ofReal_lt_ofReal_iff hρ_pos] at hy
    exact hy
  have hs : Summable (fun d : ℕ => q d (fun _ => y)) :=
    Summable.of_norm_bounded (g := fun d => (C * L ^ m) * (1 / 4 : ℝ) ^ d)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _) (hq_norm_le_14 y hyn)
  rw [show (0, t₀) + y = (y.1, t₀ + y.2) by ext <;> simp, hq_eq_G y hyn]
  exact hs.hasSum

/-- Local real-analytic factorization of a nontrivial entire GL solution vanishing at `0`:
    after a rotation `θ` and unit phase `c`, `U(x, y) = q(x, y) * ∏_{j<m} (y - x * t_j x)`
    with `q(0, 0) ≠ 0`, `t_j` real-analytic at `0` with strictly increasing values at `0`,
    and `V_j(x) = V(x, x * t_j x)` real-analytic at `0`. -/
theorem entireGL_local_factor {c_pot : ℝ} (hc_pos : 0 < c_pot) {u : ℂ → ℂ}
    (hgl : SatisfiesEntireGL c_pot u) (hz0 : u 0 = 0) (hne : ¬(∀ z : ℂ, u z = 0)) :
    ∃ (θ : ℝ) (c : ℂ) (m : ℕ) (δ_x δ_y : ℝ)
      (q : ℝ × ℝ → ℝ) (t : Fin m → ℝ → ℝ),
      ‖c‖ = 1 ∧ 1 ≤ m ∧ 0 < δ_x ∧ 0 < δ_y ∧
      let v := magRot θ (fun w => c * u w)
      let U : ℝ × ℝ → ℝ := fun p => (v ⟨p.1, p.2⟩).re
      let V : ℝ × ℝ → ℝ := fun p => (v ⟨p.1, p.2⟩).im
      SatisfiesEntireGL c_pot v ∧
      ContDiffOn ℝ sm q (Set.Ioo (-δ_x) δ_x ×ˢ Set.Ioo (-δ_y) δ_y) ∧
      (∀ p ∈ Set.Ioo (-δ_x) δ_x ×ˢ Set.Ioo (-δ_y) δ_y, q p ≠ 0) ∧
      (∀ j : Fin m, AnalyticAt ℝ (t j) 0 ∧ ContDiffOn ℝ sm (t j) (Set.Ioo (-δ_x) δ_x)) ∧
      (∀ x ∈ Set.Ioo (-δ_x) δ_x, StrictMono (fun j => t j x)) ∧
      (∀ j : Fin m, ∀ x ∈ Set.Ioo (-δ_x) δ_x, |x * t j x| < δ_y) ∧
      (∀ p ∈ Set.Ioo (-δ_x) δ_x ×ˢ Set.Ioo (-δ_y) δ_y,
        U p = q p * ∏ j : Fin m, (p.2 - p.1 * t j p.1)) ∧
      (∀ j : Fin m, AnalyticAt ℝ (fun x => V (x, x * t j x)) 0) := by
  obtain ⟨m, a, b, hm1, hab_ne, hvan, hre_p, him_p⟩ := exists_leading_harmonic_poly hc_pos hgl hz0 hne
  -- Pick unit constant `c` so leading coefficient of `(c * u).re` is nonzero.
  obtain ⟨c, hc_norm, a', ha'_ne, hvan_cu, hre_p'⟩ :
      ∃ c : ℂ, ‖c‖ = 1 ∧ ∃ a' : ℂ, a' ≠ 0 ∧
        (∀ p q : ℕ, p + q < m → iterD p q (fun w => (c * u w).re) 0 = 0) ∧
        (∀ z : ℂ, ∑ p ∈ Finset.range (m + 1),
          (iterD p (m - p) (fun w => (c * u w).re) 0 / ((p.factorial : ℝ) * ((m - p).factorial : ℝ))) *
          z.re ^ p * z.im ^ (m - p) = (a' * z ^ m).re) := by
    by_cases ha : a ≠ 0
    · exact ⟨1, by simp, a, ha, fun p q hpq => by simpa using (hvan p q hpq).1,
        fun z => by simpa using hre_p z⟩
    · have hb : b ≠ 0 := hab_ne.resolve_left ha
      have heq : (fun w => (Complex.I * u w).re) = fun w => -((u w).im) :=
        funext fun w => by simp [Complex.mul_re]
      have hneg : ∀ p q : ℕ, iterD p q (fun w => -((u w).im)) 0 = -iterD p q (fun w => (u w).im) 0 :=
        fun p q => congrFun (iterD_neg p q (show ContDiff ℝ sm (fun w => (u w).im) from
          Complex.imCLM.contDiff.comp hgl.1)) 0
      refine ⟨Complex.I, Complex.norm_I, -b, neg_ne_zero.mpr hb, fun p q hpq => ?_, fun z => ?_⟩
      · rw [heq, hneg, (hvan p q hpq).2, neg_zero]
      · rw [heq]; simp_rw [hneg, neg_div, neg_mul]
        rw [Finset.sum_neg_distrib, him_p z]; simp
  -- Rotate by `θ` so `a' * exp(i m θ) = ‖a'‖ * exp(i π / 4)`.
  set θ : ℝ := (Real.pi / 4 - Complex.arg a') / (m : ℝ)
  set e : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  set v : ℂ → ℂ := magRot θ (fun w => c * u w)
  have hv_gl : SatisfiesEntireGL c_pot v :=
    satisfiesEntireGL_magRot (satisfiesEntireGL_const_mul hgl hc_norm) θ
  have hf_cu_sm : ContDiff ℝ sm (fun w => (c * u w).re) :=
    Complex.reCLM.contDiff.comp (contDiff_const.mul hgl.1)
  have hf_v_sm : ContDiff ℝ sm (fun w => (v w).re) := Complex.reCLM.contDiff.comp hv_gl.1
  have hline_eq : ∀ (k : ℕ) (z : ℂ),
      iteratedDeriv k (fun s : ℝ => (v ((s : ℂ) * z)).re) 0 =
      iteratedDeriv k (fun s : ℝ => (c * u ((s : ℂ) * (e * z))).re) 0 := fun k z => by
    congr 1; ext s; dsimp [v, magRot, e]; congr 2; ring
  have hvan_v : ∀ p q : ℕ, p + q < m → iterD p q (fun w => (v w).re) 0 = 0 := by
    intro p q hpq
    set k := p + q
    have hpoly_zero : ∀ t : ℝ,
        ∑ r ∈ Finset.range (k + 1),
          ((Nat.choose k r : ℝ) * iterD r (k - r) (fun w => (v w).re) 0) * t ^ (k - r) = 0 := by
      intro t
      let z : ℂ := ⟨1, t⟩
      have h1 : iteratedDeriv k (fun s : ℝ => (v ((s : ℂ) * z)).re) 0 = 0 := by
        rw [hline_eq k z]
        have heq_cu : (fun s : ℝ => (c * u ((s : ℂ) * (e * z))).re) =
            fun s : ℝ => (c * u (0 + (s : ℂ) * (e * z))).re := funext fun s => by simp
        rw [heq_cu, iteratedDeriv_line_eq hf_cu_sm 0 (e * z) k 0]
        simp only [Complex.ofReal_zero, zero_mul, add_zero]
        exact Finset.sum_eq_zero fun r hr => by
          have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          rw [hvan_cu r (k - r) (by omega)]; ring
      have heq_v : (fun s : ℝ => (v ((s : ℂ) * z)).re) =
          fun s : ℝ => (v (0 + (s : ℂ) * z)).re := funext fun s => by simp
      rw [heq_v, iteratedDeriv_line_eq hf_v_sm 0 z k 0] at h1
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at h1
      refine (Finset.sum_congr rfl fun r _ => ?_).trans h1
      change (Nat.choose k r : ℝ) * iterD r (k - r) (fun w => (v w).re) 0 * t ^ (k - r) =
        (Nat.choose k r : ℝ) * 1 ^ r * t ^ (k - r) * iterD r (k - r) (fun w => (v w).re) 0
      ring
    let Q : Polynomial ℝ := ∑ r ∈ Finset.range (k + 1),
      Polynomial.C ((Nat.choose k r : ℝ) * iterD r (k - r) (fun w => (v w).re) 0) * Polynomial.X ^ (k - r)
    have hQ0 : Q = 0 := Polynomial.funext fun t => by
      have hev : Q.eval t = ∑ r ∈ Finset.range (k + 1),
          ((Nat.choose k r : ℝ) * iterD r (k - r) (fun w => (v w).re) 0) * t ^ (k - r) := by
        change Polynomial.evalRingHom t Q = _
        rw [show Q = ∑ r ∈ Finset.range (k + 1),
          Polynomial.C ((Nat.choose k r : ℝ) * iterD r (k - r) (fun w => (v w).re) 0) *
            Polynomial.X ^ (k - r) from rfl, map_sum]
        refine Finset.sum_congr rfl fun r _ => by simp
      rw [hev, Polynomial.eval_zero]; exact hpoly_zero t
    have hcoeff : ∑ r ∈ Finset.range (k + 1),
        (if q = k - r then (Nat.choose k r : ℝ) * iterD r (k - r) (fun w => (v w).re) 0 else 0) = 0 := by
      have hc0 : (Polynomial.lcoeff ℝ q) Q = 0 := by rw [hQ0, map_zero]
      rw [show Q = ∑ r ∈ Finset.range (k + 1),
        Polynomial.C ((Nat.choose k r : ℝ) * iterD r (k - r) (fun w => (v w).re) 0) *
          Polynomial.X ^ (k - r) from rfl, map_sum] at hc0
      refine (Finset.sum_congr rfl fun r _ => ?_).trans hc0
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; split_ifs <;> simp
    have hsum_eq : ∑ r ∈ Finset.range (k + 1),
        (if q = k - r then (Nat.choose k r : ℝ) * iterD r (k - r) (fun w => (v w).re) 0 else 0) =
        (Nat.choose k p : ℝ) * iterD p q (fun w => (v w).re) 0 := by
      have hp_mem : p ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single p
        (fun r hr hne => by
          have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          rw [ite_eq_right (by omega : q ≠ k - r)])
        (fun h => absurd hp_mem h)]
      rw [ite_eq_left (by omega : q = k - p), show k - p = q by omega]
    rw [hsum_eq] at hcoeff
    exact (mul_eq_zero.mp hcoeff).resolve_left (by exact_mod_cast (Nat.choose_pos (by omega : p ≤ k)).ne')
  -- `G(x, t)` via integral Taylor remainder of order `m`!
  let U : ℝ × ℝ → ℝ := fun p => (v ⟨p.1, p.2⟩).re
  let V : ℝ × ℝ → ℝ := fun p => (v ⟨p.1, p.2⟩).im
  have hv_an := entireGL_isRealAnalyticAt2D hc_pos hv_gl 0
  have hV_an : AnalyticAt ℝ V (0, 0) :=
    analyticAt_of_isRealAnalyticAt2D (Complex.imCLM.contDiff.comp hv_gl.1) hv_an.2
  have hU_sm : ContDiff ℝ sm U :=
    hf_v_sm.comp Complex.equivRealProdCLM.symm.contDiff
  let G : ℝ × ℝ → ℝ := fun p =>
    (((m - 1).factorial : ℝ)⁻¹) * ∫ s in (0 : ℝ)..1, (1 - s) ^ (m - 1) *
      ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) * p.2 ^ j *
        iterD (m - j) j (fun w => (v w).re) ⟨s * p.1, s * p.1 * p.2⟩
  have hU_factor_G : ∀ x t : ℝ, U (x, x * t) = x ^ m * G (x, t) := by
    intro x t
    let z : ℂ := ⟨x, x * t⟩
    let g : ℝ → ℝ := fun s => (v ((s : ℂ) * z)).re
    have hg_sm : ContDiff ℝ sm g :=
      hf_v_sm.comp ((Complex.ofRealCLM.contDiff).mul contDiff_const)
    have hrem := integral_taylor_rem hm1 hg_sm
    have hzero_sum : ∑ k ∈ Finset.range m, ((k.factorial : ℝ)⁻¹) * iteratedDeriv k g 0 = 0 :=
      Finset.sum_eq_zero fun k hk => by
        have hkm : k < m := Finset.mem_range.mp hk
        have heq_g : g = fun s : ℝ => (v (0 + (s : ℂ) * z)).re := funext fun s => by simp [g]
        have hsum0 : iteratedDeriv k g 0 = 0 := by
          rw [heq_g, iteratedDeriv_line_eq hf_v_sm 0 z k 0]
          simp only [Complex.ofReal_zero, zero_mul, add_zero]
          exact Finset.sum_eq_zero fun r hr => by
            have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
            rw [hvan_v r (k - r) (by omega)]; ring
        rw [hsum0, mul_zero]
    rw [hzero_sum, zero_add] at hrem
    have hU_eq : U (x, x * t) = g 1 := by dsimp [U, g, z]; simp
    rw [hU_eq, hrem]
    dsimp [G]
    rw [mul_left_comm]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    have heq_g : g = fun r : ℝ => (v (0 + (r : ℂ) * z)).re := funext fun r => by simp [g]
    rw [heq_g, iteratedDeriv_line_eq hf_v_sm 0 z m s]
    simp only [zero_add]
    have hpt : (s : ℂ) * z = ⟨s * x, s * x * t⟩ := by
      apply Complex.ext <;> simp [z]; ring
    rw [hpt]
    have hrefl : ∑ p ∈ Finset.range (m + 1),
          (Nat.choose m p : ℝ) * z.re ^ p * z.im ^ (m - p) *
            iterD p (m - p) (fun w => (v w).re) ⟨s * x, s * x * t⟩ =
        x ^ m * ∑ j ∈ Finset.range (m + 1),
          (Nat.choose m j : ℝ) * t ^ j *
            iterD (m - j) j (fun w => (v w).re) ⟨s * x, s * x * t⟩ := by
      rw [← Finset.sum_range_reflect, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Nat.add_sub_cancel, show m - (m - j) = j by omega, Nat.choose_symm hjm]
      have hzre : z.re = x := rfl
      have hzim : z.im = x * t := rfl
      rw [hzre, hzim, mul_pow]
      have hxpow : x ^ (m - j) * x ^ j = x ^ m := by rw [← pow_add, Nat.sub_add_cancel hjm]
      linear_combination
        (Nat.choose m j : ℝ) * t ^ j * iterD (m - j) j (fun w => (v w).re) ⟨s * x, s * x * t⟩ * hxpow
    rw [hrefl]; ring
  have hG0 : ∀ t : ℝ, G (0, t) = ‖a'‖ * (Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) *
      (1 + Complex.I * (t : ℂ)) ^ m).re := by
    intro t
    have hint_pow : ∫ s in (0 : ℝ)..1, (1 - s) ^ (m - 1) = (m : ℝ)⁻¹ := by
      let F : ℝ → ℝ := fun s => -((1 - s) ^ m / (m : ℝ))
      have hFd : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((1 - s) ^ (m - 1)) s := fun s _ => by
        have hp : HasDerivAt (fun r : ℝ => (1 - r) ^ m)
            ((m : ℝ) * (1 - s) ^ (m - 1) * (-1)) s :=
          (hasDerivAt_pow m (1 - s)).comp s ((hasDerivAt_id s).const_sub 1)
        exact (hp.div_const (m : ℝ)).neg.congr_deriv (by
          field_simp [(show (m : ℝ) ≠ 0 by positivity)])
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hFd
        (((continuous_const.sub continuous_id).pow (m - 1)).intervalIntegrable 0 1)
      have hF1 : F 1 = 0 := by dsimp [F]; simp [zero_pow (by omega : m ≠ 0)]
      have hF0 : F 0 = -(m : ℝ)⁻¹ := by dsimp [F]; simp
      rw [hF1, hF0] at hftc; linarith
    dsimp [G]
    simp only [mul_zero, zero_mul]
    rw [intervalIntegral.integral_mul_const, hint_pow]
    have hfac : (((m - 1).factorial : ℝ)⁻¹) * (m : ℝ)⁻¹ = (m.factorial : ℝ)⁻¹ := by
      have heq : m.factorial = m * (m - 1).factorial := by
        cases m with | zero => omega | succ k => simp [Nat.factorial_succ]
      rw [heq]; push_cast; rw [mul_inv_rev, mul_comm]
    rw [← mul_assoc, hfac]
    have hsum_eq : (m.factorial : ℝ)⁻¹ * ∑ j ∈ Finset.range (m + 1),
          (Nat.choose m j : ℝ) * t ^ j * iterD (m - j) j (fun w => (v w).re) 0 =
        (m.factorial : ℝ)⁻¹ * iteratedDeriv m (fun s : ℝ => (v ((s : ℂ) * ⟨1, t⟩)).re) 0 := by
      congr 1
      have heq_s : (fun s : ℝ => (v ((s : ℂ) * ⟨1, t⟩)).re) =
          fun s : ℝ => (v (0 + (s : ℂ) * ⟨1, t⟩)).re := funext fun s => by simp
      rw [heq_s, iteratedDeriv_line_eq hf_v_sm 0 ⟨1, t⟩ m 0, ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Nat.add_sub_cancel, show m - (m - j) = j by omega, Nat.choose_symm hjm]
      simp
    have h0_eq : (0 : ℂ) = ⟨0, 0⟩ := rfl
    rw [← h0_eq, hsum_eq, hline_eq m ⟨1, t⟩]
    have heq_cu : (fun s : ℝ => (c * u ((s : ℂ) * (e * ⟨1, t⟩))).re) =
        fun s : ℝ => (c * u (0 + (s : ℂ) * (e * ⟨1, t⟩))).re := funext fun s => by simp
    rw [heq_cu, iteratedDeriv_line_eq hf_cu_sm 0 (e * ⟨1, t⟩) m 0, Finset.mul_sum]
    simp only [Complex.ofReal_zero, zero_mul, add_zero]
    have hterm_eq : ∑ p ∈ Finset.range (m + 1),
          (m.factorial : ℝ)⁻¹ * ((Nat.choose m p : ℝ) * (e * ⟨1, t⟩).re ^ p * (e * ⟨1, t⟩).im ^ (m - p) *
            iterD p (m - p) (fun w => (c * u w).re) 0) =
        ∑ p ∈ Finset.range (m + 1),
          (iterD p (m - p) (fun w => (c * u w).re) 0 / ((p.factorial : ℝ) * ((m - p).factorial : ℝ))) *
          (e * ⟨1, t⟩).re ^ p * (e * ⟨1, t⟩).im ^ (m - p) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpm : p ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      have hch : (Nat.choose m p : ℝ) * (p.factorial : ℝ) * ((m - p).factorial : ℝ) = (m.factorial : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hpm
      have hp1 : (p.factorial : ℝ) ≠ 0 := by positivity
      have hp2 : ((m - p).factorial : ℝ) ≠ 0 := by positivity
      have hfm : (m.factorial : ℝ) ≠ 0 := by positivity
      field_simp [hp1, hp2, hfm]
      linear_combination iterD p (m - p) (fun w => (c * u w).re) 0 *
        (e * ⟨1, t⟩).re ^ p * (e * ⟨1, t⟩).im ^ (m - p) * hch
    rw [hterm_eq, hre_p' (e * ⟨1, t⟩), mul_pow, ← mul_assoc]
    have haem : a' * e ^ m = (‖a'‖ : ℂ) * Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) := by
      have ha_pol : a' = (‖a'‖ : ℂ) * Complex.exp (Complex.I * (Complex.arg a' : ℂ)) := by
        have := Complex.norm_mul_exp_arg_mul_I a'
        rw [mul_comm Complex.I _]; exact this.symm
      conv_lhs => rw [ha_pol]
      rw [mul_assoc, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 2
      change Complex.I * (Complex.arg a' : ℂ) + (m : ℂ) * (Complex.I * (((Real.pi / 4 - Complex.arg a') / (m : ℝ) : ℝ) : ℂ)) =
        Complex.I * ((Real.pi / 4 : ℝ) : ℂ)
      have hm_ne : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      push_cast; field_simp [hm_ne]; ring
    rw [haem, show (⟨1, t⟩ : ℂ) = 1 + Complex.I * (t : ℂ) by apply Complex.ext <;> simp, mul_assoc]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  -- `G` is real-analytic at every `(0, t₀)` via the convergent 2D Taylor series of `U` at `(0, 0)`.
  have hG_an : ∀ t₀ : ℝ, AnalyticAt ℝ G (0, t₀) := fun t₀ =>
    mv1_hG_an hm1 hf_v_sm hvan_v hv_an.1 (fun _ => rfl) (fun _ => rfl) hU_factor_G t₀
  obtain ⟨t₀, ht₀_mono, ht₀_rt, ht₀_all⟩ := rotated_harmonic_roots hm1
  have hG0_rt : ∀ j : Fin m, G (0, t₀ j) = 0 := fun j => by
    have h0j : (Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) *
        (1 + Complex.I * ((t₀ j : ℝ) : ℂ)) ^ m).re = 0 := (ht₀_rt j).1
    rw [hG0, h0j, mul_zero]
  -- Apply `ContDiffAt.implicitFunction` at `(0, t₀ j)` with `n = ω`!
  have hG_cdω : ∀ j : Fin m, ContDiffAt ℝ ω G (0, t₀ j) := fun j => (hG_an (t₀ j)).contDiffAt
  have hinv : ∀ j : Fin m, (fderiv ℝ G (0, t₀ j) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    intro j
    have hd_nz : deriv (fun t : ℝ => G (0, t)) (t₀ j) ≠ 0 := by
      have hfn : (fun t : ℝ => G (0, t)) = fun t : ℝ => ‖a'‖ * (Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) *
          (1 + Complex.I * (t : ℂ)) ^ m).re := funext hG0
      rw [hfn, deriv_const_mul_field]
      exact mul_ne_zero (norm_ne_zero_iff.mpr ha'_ne) (ht₀_rt j).2
    have hval : fderiv ℝ G (0, t₀ j) (0, 1) = deriv (fun t : ℝ => G (0, t)) (t₀ j) := by
      have hd := ((hG_an (t₀ j)).differentiableAt.hasFDerivAt.comp_hasDerivAt (t₀ j)
        ((hasDerivAt_const (t₀ j) (0 : ℝ)).prodMk (hasDerivAt_id (t₀ j)))).deriv
      exact hd.symm
    refine ⟨ContinuousLinearEquiv.equivOfInverse
      (fderiv ℝ G (0, t₀ j) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ)
      ((fderiv ℝ G (0, t₀ j) (0, 1))⁻¹ • ContinuousLinearMap.id ℝ ℝ) ?_ ?_, rfl⟩
    · intro x
      have hx : ((0 : ℝ), x) = x • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
        smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      rw [hx, map_smul, smul_eq_mul, hval]; field_simp [hd_nz]
    · intro x
      have hx : ((0 : ℝ), ((fderiv ℝ G (0, t₀ j)) (0, 1))⁻¹ * x) =
          (((fderiv ℝ G (0, t₀ j)) (0, 1))⁻¹ * x) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
        smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      rw [hx, map_smul, smul_eq_mul, hval]; field_simp [hd_nz]
  let t : Fin m → ℝ → ℝ := fun j => (hG_cdω j).implicitFunction (by simp) (hinv j)
  have ht_0 : ∀ j : Fin m, t j 0 = t₀ j := fun j =>
    (hG_cdω j).implicitFunction_apply_self (by simp) (hinv j)
  have ht_an : ∀ j : Fin m, AnalyticAt ℝ (t j) 0 := fun j =>
    ((hG_cdω j).contDiffAt_implicitFunction (by simp) (hinv j)).analyticAt
  have ht_eq : ∀ j : Fin m, ∀ᶠ x in 𝓝 0, G (x, t j x) = 0 := fun j => by
    have h := (hG_cdω j).eventually_apply_implicitFunction (by simp) (hinv j)
    filter_upwards [h] with x hx; rw [hx, hG0_rt j]
  have ht_sm_ev : ∀ j : Fin m, ∀ᶠ x in 𝓝 0, ContDiffAt ℝ sm (t j) x := fun j => by
    have h := ((hG_cdω j).contDiffAt_implicitFunction (by simp) (hinv j)).eventually (by simp)
    filter_upwards [h] with x hx; exact hx.of_le smTop_le_top
  have ht_mono_ev : ∀ᶠ x in 𝓝 0, StrictMono (fun j : Fin m => t j x) := by
    have hpair : ∀ p : Fin m × Fin m, ∀ᶠ x in 𝓝 0, p.1 < p.2 → t p.1 x < t p.2 x := fun p => by
      by_cases hlt : p.1 < p.2
      · have h0 : t p.1 0 < t p.2 0 := by rw [ht_0, ht_0]; exact ht₀_mono hlt
        filter_upwards [((ht_an p.1).continuousAt.tendsto).eventually (isOpen_Iio.mem_nhds
          (by linarith : t p.1 0 < (t p.1 0 + t p.2 0) / 2)),
          ((ht_an p.2).continuousAt.tendsto).eventually (isOpen_Ioi.mem_nhds
          (by linarith : (t p.1 0 + t p.2 0) / 2 < t p.2 0))] with x h1 h2 _
        exact lt_trans h1 h2
      · exact Eventually.of_forall fun _ h => absurd h hlt
    filter_upwards [eventually_all.mpr hpair] with x hx i j hij
    exact hx (i, j) hij
  set B : ℝ := 1 + ∑ j : Fin m, |t₀ j|
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have ht_bd_ev : ∀ j : Fin m, ∀ᶠ x in 𝓝 0, |t j x| ≤ B := fun j => by
    have h0 : |t j 0| < B := by
      rw [ht_0]
      have hle : |t₀ j| ≤ ∑ i : Fin m, |t₀ i| :=
        Finset.single_le_sum (f := fun i : Fin m => |t₀ i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
      dsimp [B]; linarith
    filter_upwards [(continuous_abs.continuousAt.comp (ht_an j).continuousAt).tendsto.eventually
      (isOpen_Iio.mem_nhds h0)] with x hx
    exact hx.le
  have hall_ev : ∀ᶠ x in 𝓝 0,
      (∀ j : Fin m, G (x, t j x) = 0) ∧
      (∀ j : Fin m, ContDiffAt ℝ sm (t j) x) ∧
      StrictMono (fun j : Fin m => t j x) ∧
      (∀ j : Fin m, |t j x| ≤ B) := by
    filter_upwards [eventually_all.mpr ht_eq, eventually_all.mpr ht_sm_ev,
      ht_mono_ev, eventually_all.mpr ht_bd_ev] with x h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.eventually_nhds_iff.mp hall_ev
  have hr₀_mem : ∀ x ∈ Set.Ioo (-r₀) r₀,
      (∀ j : Fin m, G (x, t j x) = 0) ∧
      (∀ j : Fin m, ContDiffAt ℝ sm (t j) x) ∧
      StrictMono (fun j : Fin m => t j x) ∧
      (∀ j : Fin m, |t j x| ≤ B) := fun x hx =>
    hr₀ (by rw [dist_zero_right, Real.norm_eq_abs]; exact abs_lt.mpr hx)
  have ht_cdOn : ∀ j : Fin m, ContDiffOn ℝ sm (t j) (Set.Ioo (-r₀) r₀) := fun j x hx =>
    ((hr₀_mem x hx).2.1 j).contDiffWithinAt
  -- Iterative Hadamard division over `k = 0 .. m` on `Ioo (-r₀) r₀ × univ`.
  have hdiv : ∀ k : ℕ, k ≤ m → ∃ Q : ℝ × ℝ → ℝ,
      ContDiffOn ℝ sm Q (Set.Ioo (-r₀) r₀ ×ˢ Set.univ) ∧
      ∀ p ∈ Set.Ioo (-r₀) r₀ ×ˢ Set.univ,
        U p = Q p * ∏ j : Fin m, (if j.val < k then p.2 - p.1 * t j p.1 else 1) := by
    intro k hk; induction k with
    | zero =>
      exact ⟨U, hU_sm.contDiffOn, fun p _ => by simp⟩
    | succ k ih =>
      obtain ⟨Q, hQ_cd, hQ_eq⟩ := ih (by omega)
      let j₀ : Fin m := ⟨k, hk⟩
      have hQ_zero : ∀ x ∈ Set.Ioo (-r₀) r₀, Q (x, x * t j₀ x) = 0 := by
        have hnz : ∀ x ∈ Set.Ioo (-r₀) r₀, x ≠ 0 → Q (x, x * t j₀ x) = 0 := fun x hx hxn => by
          have hU0 : U (x, x * t j₀ x) = 0 := by
            rw [hU_factor_G, (hr₀_mem x hx).1 j₀, mul_zero]
          have hfac := hQ_eq (x, x * t j₀ x) ⟨hx, Set.mem_univ _⟩
          rw [hU0] at hfac
          have hprod_nz : ∏ j : Fin m, (if j.val < k then x * t j₀ x - x * t j x else 1) ≠ 0 := by
            refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
            by_cases hjk : j.val < k
            · rw [ite_eq_left hjk]
              have hlt : t j x < t j₀ x := (hr₀_mem x hx).2.2.1 (by show j.val < k; exact hjk)
              rw [show x * t j₀ x - x * t j x = x * (t j₀ x - t j x) by ring]
              exact mul_ne_zero hxn (by linarith)
            · rw [ite_eq_right hjk]; exact one_ne_zero
          exact (mul_eq_zero.mp hfac.symm).resolve_right hprod_nz
        intro x hx
        by_cases hxn : x = 0
        · subst hxn
          have hcont : ContinuousAt (fun r : ℝ => Q (r, r * t j₀ r)) 0 :=
            (hQ_cd.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hx, Set.mem_univ _⟩)).continuousAt.comp
              (continuousAt_id.prodMk (continuousAt_id.mul (ht_an j₀).continuousAt))
          have hlim : Tendsto (fun r : ℝ => Q (r, r * t j₀ r)) (𝓝[≠] 0) (𝓝 (Q (0, 0 * t j₀ 0))) :=
            hcont.continuousWithinAt.tendsto
          have hev : (fun r : ℝ => Q (r, r * t j₀ r)) =ᶠ[𝓝[≠] 0] fun _ => 0 := by
            filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hx), self_mem_nhdsWithin] with r hr hrn
            exact hnz r hr hrn
          simpa using tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev.symm)
        · exact hnz x hx hxn
      obtain ⟨Q', hQ'_cd, hQ'_eq⟩ := hadamard_div_line hr₀_pos hQ_cd (ht_cdOn j₀) hQ_zero
      refine ⟨Q', hQ'_cd, fun p hp => ?_⟩
      rw [hQ_eq p hp, hQ'_eq p hp]
      have hprod_split : (p.2 - p.1 * t j₀ p.1) *
          ∏ j : Fin m, (if j.val < k then p.2 - p.1 * t j p.1 else 1) =
          ∏ j : Fin m, (if j.val < k + 1 then p.2 - p.1 * t j p.1 else 1) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
            ← Finset.mul_prod_erase Finset.univ (fun j : Fin m =>
              if j.val < k + 1 then p.2 - p.1 * t j p.1 else 1) (Finset.mem_univ j₀)]
        have h1 : (if j₀.val < k then p.2 - p.1 * t j₀ p.1 else 1) = 1 :=
          ite_eq_right (by dsimp [j₀]; omega)
        have h2 : (if j₀.val < k + 1 then p.2 - p.1 * t j₀ p.1 else 1) = p.2 - p.1 * t j₀ p.1 :=
          ite_eq_left (by dsimp [j₀]; omega)
        rw [h1, h2, one_mul]
        congr 1
        refine Finset.prod_congr rfl fun j hj => ?_
        have hne_j : j.val ≠ k := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
        by_cases hjk : j.val < k
        · rw [ite_eq_left hjk, ite_eq_left (by omega)]
        · rw [ite_eq_right hjk, ite_eq_right (by omega)]
      rw [show (p.2 - p.1 * t j₀ p.1) * Q' p * ∏ j : Fin m, (if j.val < k then p.2 - p.1 * t j p.1 else 1) =
        Q' p * ((p.2 - p.1 * t j₀ p.1) * ∏ j : Fin m, (if j.val < k then p.2 - p.1 * t j p.1 else 1)) by ring,
        hprod_split]
  obtain ⟨q, hq_cd, hq_eq_all⟩ := hdiv m le_rfl
  have hq_eq : ∀ p ∈ Set.Ioo (-r₀) r₀ ×ˢ Set.univ,
      U p = q p * ∏ j : Fin m, (p.2 - p.1 * t j p.1) := fun p hp => by
    have := hq_eq_all p hp
    refine this.trans ?_
    congr 1
    exact Finset.prod_congr rfl fun j _ => ite_eq_left j.isLt
  -- Prove `q (0, 0) ≠ 0` by evaluating at a non-root slope `t_* = B` and letting `x → 0`.
  have hq00_ne : q (0, 0) ≠ 0 := by
    have hGtB_ne : G (0, B) ≠ 0 := by
      rw [hG0 B]
      refine mul_ne_zero (norm_ne_zero_iff.mpr ha'_ne) fun h0 => ?_
      obtain ⟨j, hj⟩ := ht₀_all B h0
      have hle : |t₀ j| ≤ ∑ i : Fin m, |t₀ i| :=
        Finset.single_le_sum (f := fun i : Fin m => |t₀ i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
      have := le_abs_self (t₀ j)
      dsimp [B] at hj; linarith
    have hrel : ∀ x ∈ Set.Ioo (-r₀) r₀, x ≠ 0 →
        G (x, B) = q (x, x * B) * ∏ j : Fin m, (B - t j x) := fun x hx hxn => by
      have h1 := hU_factor_G x B
      have h2 := hq_eq (x, x * B) ⟨hx, Set.mem_univ _⟩
      have hprod : ∏ j : Fin m, (x * B - x * t j x) = x ^ m * ∏ j : Fin m, (B - t j x) := by
        calc ∏ j : Fin m, (x * B - x * t j x)
            = ∏ j : Fin m, (x * (B - t j x)) := Finset.prod_congr rfl fun _ _ => by ring
          _ = (∏ _j : Fin m, x) * ∏ j : Fin m, (B - t j x) := Finset.prod_mul_distrib
          _ = x ^ m * ∏ j : Fin m, (B - t j x) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hprod] at h2
      have hxm_ne : x ^ m ≠ 0 := pow_ne_zero m hxn
      exact mul_left_cancel₀ hxm_ne (by linarith)
    have hmem0 : (0, 0) ∈ Set.Ioo (-r₀) r₀ ×ˢ (Set.univ : Set ℝ) := ⟨⟨by linarith, hr₀_pos⟩, Set.mem_univ _⟩
    have hcL : ContinuousAt (fun x : ℝ => G (x, B)) 0 :=
      (hG_an B).continuousAt.comp (f := fun x : ℝ => (x, B)) (continuousAt_id.prodMk continuousAt_const)
    have hcR : ContinuousAt (fun x : ℝ => q (x, x * B) * ∏ j : Fin m, (B - t j x)) 0 :=
      ((by simpa only [zero_mul] using
          (hq_cd.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hmem0)).continuousAt :
          ContinuousAt q (0, 0 * B)).comp
        (f := fun x : ℝ => (x, x * B))
        (continuousAt_id.prodMk (continuousAt_id.mul continuousAt_const))).mul
        (by
          have hprod : ContinuousAt (∏ j : Fin m, fun x : ℝ => B - t j x) 0 :=
            Finset.prod_induction (s := Finset.univ) (fun j : Fin m => fun x : ℝ => B - t j x)
              (fun g : ℝ → ℝ => ContinuousAt g 0)
              (fun _ _ ha hb => ha.mul hb) continuousAt_const
              (fun j _ => continuousAt_const.sub (ht_an j).continuousAt)
          rwa [show (∏ j : Fin m, fun x : ℝ => B - t j x) = fun x : ℝ => ∏ j : Fin m, (B - t j x) from
            funext fun x => Finset.prod_apply x Finset.univ _] at hprod)
    have hev : (fun x : ℝ => G (x, B)) =ᶠ[𝓝[≠] 0]
        fun x => q (x, x * B) * ∏ j : Fin m, (B - t j x) := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hr₀_pos, hr₀_pos⟩),
        self_mem_nhdsWithin] with x hx hxn
      exact hrel x hx hxn
    have hlim_eq : G (0, B) = q (0, 0) * ∏ j : Fin m, (B - t j 0) := by
      simpa using tendsto_nhds_unique hcL.continuousWithinAt.tendsto
        (hcR.continuousWithinAt.tendsto.congr' hev.symm)
    intro hq0
    rw [hq0, zero_mul] at hlim_eq
    exact hGtB_ne hlim_eq
  -- Shrink `δ_x, δ_y` so `q ≠ 0` on `Ioo (-δ_x) δ_x × Ioo (-δ_y) δ_y` and `|x * t j x| < δ_y`.
  have hq_nz_ev : ∀ᶠ p in 𝓝 ((0 : ℝ), (0 : ℝ)), q p ≠ 0 := by
    have hmem0 : (0, 0) ∈ Set.Ioo (-r₀) r₀ ×ˢ (Set.univ : Set ℝ) := ⟨⟨by linarith, hr₀_pos⟩, Set.mem_univ _⟩
    exact ((hq_cd.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hmem0)).continuousAt.tendsto).eventually
      (isOpen_ne.mem_nhds hq00_ne)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.eventually_nhds_iff.mp hq_nz_ev
  set δ_y : ℝ := δ / 2
  set δ_x : ℝ := min (min (δ / 2) r₀) (δ_y / (B + 1))
  have hδy_pos : 0 < δ_y := by dsimp [δ_y]; positivity
  have hδx_pos : 0 < δ_x := by dsimp [δ_x]; positivity
  have hδx_le_r0 : δ_x ≤ r₀ := le_trans (min_le_left _ _) (min_le_right _ _)
  have hsub_rect : Set.Ioo (-δ_x) δ_x ×ˢ Set.Ioo (-δ_y) δ_y ⊆ Set.Ioo (-r₀) r₀ ×ˢ Set.univ :=
    fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, Set.mem_univ _⟩
  refine ⟨θ, c, m, δ_x, δ_y, q, t, hc_norm, hm1, hδx_pos, hδy_pos, hv_gl,
    hq_cd.mono hsub_rect, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    refine hδ_sub ?_
    rw [show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, dist_zero_right, Prod.norm_def, max_lt_iff]
    have h1 : |p.1| < δ_x := abs_lt.mpr hp.1
    have h2 : |p.2| < δ_y := abs_lt.mpr hp.2
    have hδx_le : δ_x ≤ δ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    exact ⟨by simp [Real.norm_eq_abs]; linarith, by simp [Real.norm_eq_abs]; dsimp [δ_y] at h2; linarith⟩
  · exact fun j => ⟨ht_an j, (ht_cdOn j).mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
  · exact fun x hx => (hr₀_mem x ⟨by linarith [hx.1], by linarith [hx.2]⟩).2.2.1
  · intro j x hx
    have htb : |t j x| ≤ B := (hr₀_mem x ⟨by linarith [hx.1], by linarith [hx.2]⟩).2.2.2 j
    have hxb : |x| < δ_y / (B + 1) := lt_of_lt_of_le (abs_lt.mpr hx) (min_le_right _ _)
    rw [abs_mul]
    calc |x| * |t j x| ≤ |x| * B := mul_le_mul_of_nonneg_left htb (abs_nonneg _)
      _ < (δ_y / (B + 1)) * B := mul_lt_mul_of_pos_right hxb hB_pos
      _ < δ_y := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < B + 1)]
          nlinarith
  · exact fun p hp => hq_eq p (hsub_rect hp)
  · intro j
    exact (by simpa only [zero_mul] using hV_an : AnalyticAt ℝ V (0, 0 * t j 0)).comp
      (f := fun x : ℝ => (x, x * t j x)) (analyticAt_id.prod (analyticAt_id.mul (ht_an j)))

end GeoMV1
