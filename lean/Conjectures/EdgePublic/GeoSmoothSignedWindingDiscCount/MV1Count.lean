import Mathlib
import Conjectures.EdgePublic.GeoSmoothSignedWindingDiscCount.MV1CountA

open MeasureTheory Filter Topology Real
open scoped ContDiff BigOperators

namespace GeoMV1

open GeoFreeBdy

private lemma mv1_contDiffOn_prod {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {S : Finset ι} {f : ι → E → ℝ}
    (hf : ∀ i ∈ S, ContDiffOn ℝ sm (f i) s) :
    ContDiffOn ℝ sm (fun x => ∏ i ∈ S, f i x) s := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using contDiffOn_const (c := (1 : ℝ))
  | insert a t ha ih =>
    have heq : (fun x => ∏ i ∈ insert a t, f i x) = fun x => f a x * ∏ i ∈ t, f i x :=
      funext fun x => Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma mv1_contDiffAt_prod {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {S : Finset ι} {f : ι → E → ℝ}
    (hf : ∀ i ∈ S, ContDiffAt ℝ sm (f i) x) :
    ContDiffAt ℝ sm (fun y => ∏ i ∈ S, f i y) x := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using contDiffAt_const (c := (1 : ℝ))
  | insert a t ha ih =>
    have heq : (fun y => ∏ i ∈ insert a t, f i y) = fun y => f a y * ∏ i ∈ t, f i y :=
      funext fun y => Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma mv1_continuous_sum {E ι : Type*} [TopologicalSpace E] {S : Finset ι}
    {f : ι → E → ℝ} (hf : ∀ i ∈ S, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuous_const (y := (0 : ℝ))
  | insert a t ha ih =>
    have heq : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma mv1_tendsto_sum {α ι : Type*} {l : Filter α} {S : Finset ι}
    {f : ι → α → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ S, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x => ∑ i ∈ S, f i x) l (𝓝 (∑ i ∈ S, a i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert b t hb ih =>
    have h1 : (fun x => ∑ i ∈ insert b t, f i x) = fun x => f b x + ∑ i ∈ t, f i x :=
      funext fun x => Finset.sum_insert hb
    rw [h1, Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma mv3_const_mul_rot_conv {N : ℕ} (θ : ℝ) {c : ℂ} (hc_norm : ‖c‖ = 1)
    {W : ℕ → ℂ → ℂ} {u : ℂ → ℂ}
    (hW_cd : ∀ k, ContDiff ℝ sm (W k)) (hu_cd : ContDiff ℝ sm u)
    (hW_conv : ∀ p q : ℕ, p + q ≤ N → ∀ ε > 0, ∃ M : ℕ, ∀ k ≥ M,
      ∀ w ∈ Metric.closedBall (0 : ℂ) 1,
        |iterD p q (fun z => (W k z).re) w - iterD p q (fun z => (u z).re) w| ≤ ε ∧
        |iterD p q (fun z => (W k z).im) w - iterD p q (fun z => (u z).im) w| ≤ ε) :
    (∀ p q : ℕ, p + q ≤ N → ∀ ε > 0, ∃ M : ℕ, ∀ k ≥ M,
      ∀ w ∈ Metric.closedBall (0 : ℂ) 1,
        |iterD p q (fun z => (magRot θ (fun y => c * W k y) z).re) w -
         iterD p q (fun z => (magRot θ (fun y => c * u y) z).re) w| ≤ ε) ∧
    (∀ p q : ℕ, p + q ≤ N → ∀ ε > 0, ∃ M : ℕ, ∀ k ≥ M,
      ∀ w ∈ Metric.closedBall (0 : ℂ) 1,
        |iterD p q (fun z => (magRot θ (fun y => c * W k y) z).im) w -
         iterD p q (fun z => (magRot θ (fun y => c * u y) z).im) w| ≤ ε) := by
  have hcr : |c.re| ≤ 1 := (Complex.abs_re_le_norm c).trans_eq hc_norm
  have hci : |c.im| ≤ 1 := (Complex.abs_im_le_norm c).trans_eq hc_norm
  have hre_cd : ∀ {g : ℂ → ℂ}, ContDiff ℝ sm g → ContDiff ℝ sm (fun z => (c * g z).re) :=
    fun hg => Complex.reCLM.contDiff.comp (contDiff_const.mul hg)
  have him_cd : ∀ {g : ℂ → ℂ}, ContDiff ℝ sm g → ContDiff ℝ sm (fun z => (c * g z).im) :=
    fun hg => Complex.imCLM.contDiff.comp (contDiff_const.mul hg)
  have hre_id : ∀ (p q : ℕ) {g : ℂ → ℂ}, ContDiff ℝ sm g → ∀ w : ℂ,
      iterD p q (fun z => (c * g z).re) w =
      c.re * iterD p q (fun z => (g z).re) w - c.im * iterD p q (fun z => (g z).im) w :=
    fun p q {g} hg w => by
      have heq : (fun z => (c * g z).re) = fun z => c.re * (g z).re - c.im * (g z).im :=
        funext fun z => Complex.mul_re c (g z)
      rw [heq]
      have hg_re : ContDiff ℝ sm (fun z => (g z).re) := Complex.reCLM.contDiff.comp hg
      have hg_im : ContDiff ℝ sm (fun z => (g z).im) := Complex.imCLM.contDiff.comp hg
      rw [iterD_sub p q (contDiff_const.mul hg_re) (contDiff_const.mul hg_im),
          iterD_const_mul p q c.re hg_re, iterD_const_mul p q c.im hg_im]
  have him_id : ∀ (p q : ℕ) {g : ℂ → ℂ}, ContDiff ℝ sm g → ∀ w : ℂ,
      iterD p q (fun z => (c * g z).im) w =
      c.re * iterD p q (fun z => (g z).im) w + c.im * iterD p q (fun z => (g z).re) w :=
    fun p q {g} hg w => by
      have heq : (fun z => (c * g z).im) = fun z => c.re * (g z).im + c.im * (g z).re :=
        funext fun z => Complex.mul_im c (g z)
      rw [heq]
      have hg_re : ContDiff ℝ sm (fun z => (g z).re) := Complex.reCLM.contDiff.comp hg
      have hg_im : ContDiff ℝ sm (fun z => (g z).im) := Complex.imCLM.contDiff.comp hg
      rw [iterD_add p q (contDiff_const.mul hg_im) (contDiff_const.mul hg_re),
          iterD_const_mul p q c.re hg_im, iterD_const_mul p q c.im hg_re]
  constructor
  · exact iterD_rot_conv (N := N) (R := 1) θ
      (f := fun k z => (c * W k z).re) (f₀ := fun z => (c * u z).re)
      (fun k => hre_cd (hW_cd k)) (hre_cd hu_cd) fun p q hpq ε hε => by
      obtain ⟨M, hM⟩ := hW_conv p q hpq (ε / 2) (half_pos hε)
      refine ⟨M, fun k hk w hw => ?_⟩
      obtain ⟨hr, hi⟩ := hM k hk w hw
      rw [hre_id p q (hW_cd k) w, hre_id p q hu_cd w,
          show (c.re * iterD p q (fun z => (W k z).re) w - c.im * iterD p q (fun z => (W k z).im) w) -
               (c.re * iterD p q (fun z => (u z).re) w - c.im * iterD p q (fun z => (u z).im) w) =
               c.re * (iterD p q (fun z => (W k z).re) w - iterD p q (fun z => (u z).re) w) -
               c.im * (iterD p q (fun z => (W k z).im) w - iterD p q (fun z => (u z).im) w) by ring]
      refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_mul]
      have h1 := mul_le_mul hcr hr (abs_nonneg _) zero_le_one
      have h2 := mul_le_mul hci hi (abs_nonneg _) zero_le_one
      linarith
  · exact iterD_rot_conv (N := N) (R := 1) θ
      (f := fun k z => (c * W k z).im) (f₀ := fun z => (c * u z).im)
      (fun k => him_cd (hW_cd k)) (him_cd hu_cd) fun p q hpq ε hε => by
      obtain ⟨M, hM⟩ := hW_conv p q hpq (ε / 2) (half_pos hε)
      refine ⟨M, fun k hk w hw => ?_⟩
      obtain ⟨hr, hi⟩ := hM k hk w hw
      rw [him_id p q (hW_cd k) w, him_id p q hu_cd w,
          show (c.re * iterD p q (fun z => (W k z).im) w + c.im * iterD p q (fun z => (W k z).re) w) -
               (c.re * iterD p q (fun z => (u z).im) w + c.im * iterD p q (fun z => (u z).re) w) =
               c.re * (iterD p q (fun z => (W k z).im) w - iterD p q (fun z => (u z).im) w) +
               c.im * (iterD p q (fun z => (W k z).re) w - iterD p q (fun z => (u z).re) w) by ring]
      refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
      have h1 := mul_le_mul hcr hi (abs_nonneg _) zero_le_one
      have h2 := mul_le_mul hci hr (abs_nonneg _) zero_le_one
      linarith

lemma mv3_no_cluster {bstar : ℝ} (hb_pos : 0 < bstar) (hb_lt : bstar < 1)
    {ustar : ℂ → ℂ} (hmin : IsPlanarLocalMin bstar ustar) (hbd : ∀ z : ℂ, ‖ustar z‖ ≤ 1)
    (hgl : SatisfiesEntireGL (1 / bstar) ustar) (hz0 : ustar 0 = 0)
    (W : ℕ → ℂ → ℂ) (hW_cd : ∀ n, ContDiff ℝ sm (W n))
    (hW_conv : ∀ p q : ℕ, ∀ R : ℝ, 0 < R → ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      ∀ z ∈ Metric.closedBall (0 : ℂ) R,
        |iterD p q (fun w => (W n w).re) z - iterD p q (fun w => (ustar w).re) z| ≤ ε ∧
        |iterD p q (fun w => (W n w).im) z - iterD p q (fun w => (ustar w).im) z| ≤ ε) :
    ∃ (N_star : ℕ) (r_star : ℝ) (N₀ : ℕ), 0 < r_star ∧
      ∀ n ≥ N₀, ∀ z : Fin N_star → ℂ, Function.Injective z →
        (∀ i, z i ∈ Metric.closedBall (0 : ℂ) r_star) → ¬(∀ i, W n (z i) = 0) := by
  have hc_pos : 0 < 1 / bstar := by positivity
  have hne : ¬(∀ z : ℂ, ustar z = 0) := planarLocalMin_not_identically_zero hb_pos hb_lt hmin
  obtain ⟨θ, c, m, δ_x, δ_y, q, t, hc_norm, hm1, hδx, hδy, hv_gl, hq_cd, hq_nz,
    ht_an, ht_mono, ht_bd, hU_eq, hVj_an⟩ := entireGL_local_factor hc_pos hgl hz0 hne
  let v : ℂ → ℂ := magRot θ (fun w => c * ustar w)
  let U : ℝ × ℝ → ℝ := fun p => (v ⟨p.1, p.2⟩).re
  let V : ℝ × ℝ → ℝ := fun p => (v ⟨p.1, p.2⟩).im
  have hv_min : IsPlanarLocalMin bstar v :=
    isPlanarLocalMin_magRot θ (isPlanarLocalMin_const_mul hc_norm hmin)
  have hv_disc := entire_gl_discrete_zeros hb_pos hb_lt hv_min
    (fun z => by
      dsimp [v, magRot]; rw [norm_mul, hc_norm, one_mul]; exact hbd _)
    hv_gl 0
  obtain ⟨r_disc, hrd_pos, hrd⟩ := hv_disc
  have hVj_nz : ∀ j : Fin m, ¬(∀ᶠ x in 𝓝 (0 : ℝ), V (x, x * t j x) = 0) := fun j hzero => by
    obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.eventually_nhds_iff.mp hzero
    obtain ⟨ρ', hρ'_pos, hρ'⟩ := Metric.eventually_nhds_iff.mp
      ((continuous_abs.continuousAt.comp (continuousAt_id.mul (ht_an j).1.continuousAt)).tendsto.eventually
        (isOpen_Iio.mem_nhds (by change |0 * t j 0| < r_disc / 2; rw [zero_mul, abs_zero]; exact half_pos hrd_pos)))
    let x' : ℝ := min (min (ρ / 2) (δ_x / 2)) (min (ρ' / 2) (r_disc / 2))
    have hx'_pos : 0 < x' :=
      lt_min (lt_min (half_pos hρ_pos) (half_pos hδx)) (lt_min (half_pos hρ'_pos) (half_pos hrd_pos))
    have hx'_le_ρ : x' ≤ ρ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hx'_le_dx : x' ≤ δ_x / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hx'_le_ρ' : x' ≤ ρ' / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hx'_le_rd : x' ≤ r_disc / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hx'_dx : x' ∈ Set.Ioo (-δ_x) δ_x := ⟨by linarith, by linarith⟩
    have hV0 : V (x', x' * t j x') = 0 := hρ (by rw [Real.dist_eq, sub_zero, abs_of_pos hx'_pos]; linarith)
    have hU0 : U (x', x' * t j x') = 0 := by
      have hU' := hU_eq (x', x' * t j x') ⟨hx'_dx, abs_lt.mp (ht_bd j x' hx'_dx)⟩
      change U (x', x' * t j x') = q (x', x' * t j x') * ∏ i : Fin m, (x' * t j x' - x' * t i x') at hU'
      rw [hU', Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _), mul_zero]
    have hnorm_lt : ‖(⟨x', x' * t j x'⟩ : ℂ)‖ < r_disc := by
      have h1 : |x' * t j x'| < r_disc / 2 := hρ' (by rw [Real.dist_eq, sub_zero, abs_of_pos hx'_pos]; linarith)
      exact lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _)
        (by change |x'| + |x' * t j x'| < r_disc; rw [abs_of_pos hx'_pos]; linarith)
    have hne0 : (⟨x', x' * t j x'⟩ : ℂ) ≠ 0 := fun h => hx'_pos.ne' (congrArg Complex.re h)
    exact hrd ⟨x', x' * t j x'⟩ (by simpa [Metric.mem_ball, dist_zero_right] using hnorm_lt) hne0 (Complex.ext hU0 hV0)
  have hVj_fac : ∀ j : Fin m, ∃ (k : ℕ) (w : ℝ → ℝ), 1 ≤ k ∧ AnalyticAt ℝ w 0 ∧ w 0 ≠ 0 ∧
      ∀ᶠ x in 𝓝 (0 : ℝ), V (x, x * t j x) = x ^ k * w x := fun j =>
    analyticAt_eq_pow_mul_ne_zero (hVj_an j)
      (by simp only [V, v, magRot, zero_mul]
          show (c * ustar (Complex.exp (Complex.I * ↑θ) * (0 : ℂ))).im = 0; simp [hz0])
      (hVj_nz j)
  choose kj wj hkj_pos hwj_cd hwj_ne hwj_eq using hVj_fac
  set Q : ℕ := ∑ j : Fin m, kj j
  have hQ_pos : 1 ≤ Q := by
    have h0 : kj ⟨0, by omega⟩ ≤ Q := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    linarith [hkj_pos ⟨0, by omega⟩]
  -- Construct smooth `A₁, B₁, A₂, B₂` on `Ioo (-r_id) r_id × Ioo (-r_id) r_id` with
  -- `x^Q = A₁ U + B₁ V` and `y^(mQ) = A₂ U + B₂ V`!
  have hV_sm : ContDiff ℝ sm V :=
    (Complex.imCLM.contDiff.comp hv_gl.1).comp Complex.equivRealProdCLM.symm.contDiff
  have hU_sm : ContDiff ℝ sm U :=
    (Complex.reCLM.contDiff.comp hv_gl.1).comp Complex.equivRealProdCLM.symm.contDiff
  have hH_ex : ∀ j : Fin m, ∃ H : ℝ × ℝ → ℝ,
      ContDiffOn ℝ sm H (Set.Ioo (-δ_x) δ_x ×ˢ Set.univ) ∧
      ∀ p ∈ Set.Ioo (-δ_x) δ_x ×ˢ Set.univ,
        V (p.1, p.1 * t j p.1) - V p = (p.2 - p.1 * t j p.1) * H p := fun j => by
    let Diff : ℝ × ℝ → ℝ := fun p => V (p.1, p.1 * t j p.1) - V p
    have htj_cd : ContDiffOn ℝ sm (fun p : ℝ × ℝ => t j p.1) (Set.Ioo (-δ_x) δ_x ×ˢ Set.univ) :=
      (ht_an j).2.comp contDiffOn_fst (fun _ hp => hp.1)
    have hD_cd : ContDiffOn ℝ sm Diff (Set.Ioo (-δ_x) δ_x ×ˢ Set.univ) :=
      (hV_sm.contDiffOn.comp (contDiffOn_fst.prodMk (contDiffOn_fst.mul htj_cd))
        (fun _ _ => Set.mem_univ _)).sub hV_sm.contDiffOn
    exact hadamard_div_line hδx hD_cd (ht_an j).2 (fun x _ => sub_self _)
  choose Hj hHj_cd hHj_eq using hH_ex
  -- Expand `∏_{j} (V_j - V) = ∏_{j} ((y - x t_j) H_j)`:
  have hprod_ide : ∀ (S : Finset (Fin m)) (p : ℝ × ℝ),
      ∃ B : ℝ, ∏ j ∈ S, V (p.1, p.1 * t j p.1) =
        (∏ j ∈ S, (V (p.1, p.1 * t j p.1) - V p)) + B * V p := by
    intro S p; induction S using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert a s ha ih =>
      obtain ⟨B, hB⟩ := ih
      refine ⟨(∏ j ∈ s, V (p.1, p.1 * t j p.1)) + B * (V (p.1, p.1 * t a p.1) - V p), ?_⟩
      rw [Finset.prod_insert ha, Finset.prod_insert ha, hB]; ring
  -- Explicit smooth `B` via `fun p => ∏ j, V_j(p.1) - ∏ j, (V_j(p.1) - V p)` — factor `V p` by induction!
  have hB_sm : ∃ B : ℝ × ℝ → ℝ, ContDiffOn ℝ sm B (Set.Ioo (-δ_x) δ_x ×ˢ Set.univ) ∧
      ∀ p ∈ Set.Ioo (-δ_x) δ_x ×ˢ Set.univ,
        ∏ j : Fin m, V (p.1, p.1 * t j p.1) =
          (∏ j : Fin m, (V (p.1, p.1 * t j p.1) - V p)) + B p * V p := by
    have haux : ∀ k : ℕ, k ≤ m → ∃ B : ℝ × ℝ → ℝ, ContDiffOn ℝ sm B (Set.Ioo (-δ_x) δ_x ×ˢ Set.univ) ∧
        ∀ p ∈ Set.Ioo (-δ_x) δ_x ×ˢ Set.univ,
          ∏ j : Fin m, (if j.val < k then V (p.1, p.1 * t j p.1) else 1) =
            (∏ j : Fin m, (if j.val < k then V (p.1, p.1 * t j p.1) - V p else 1)) + B p * V p := by
      intro k hk; induction k with
      | zero => exact ⟨fun _ => 0, contDiffOn_const, fun _ _ => by simp⟩
      | succ k ih =>
        obtain ⟨B, hB_cd, hB_eq⟩ := ih (by omega)
        let j₀ : Fin m := ⟨k, hk⟩
        have hVj0 : ContDiffOn ℝ sm (fun p : ℝ × ℝ => V (p.1, p.1 * t j₀ p.1)) (Set.Ioo (-δ_x) δ_x ×ˢ Set.univ) :=
          hV_sm.contDiffOn.comp (contDiffOn_fst.prodMk (contDiffOn_fst.mul ((ht_an j₀).2.comp contDiffOn_fst fun _ hp => hp.1)))
            (fun _ _ => Set.mem_univ _)
        have hQ_cd : ContDiffOn ℝ sm (fun p : ℝ × ℝ => ∏ j : Fin m, if j.val < k then V (p.1, p.1 * t j p.1) - V p else 1)
            (Set.Ioo (-δ_x) δ_x ×ˢ Set.univ) :=
          mv1_contDiffOn_prod fun j _ => by
            have htj : ContDiffOn ℝ sm (fun p : ℝ × ℝ => t j p.1) (Set.Ioo (-δ_x) δ_x ×ˢ Set.univ) :=
              (ht_an j).2.comp contDiffOn_fst fun _ hp => hp.1
            split_ifs
            · exact (hV_sm.contDiffOn.comp (contDiffOn_fst.prodMk (contDiffOn_fst.mul htj))
                (fun _ _ => Set.mem_univ _)).sub hV_sm.contDiffOn
            · exact contDiffOn_const
        refine ⟨fun p => (∏ j : Fin m, if j.val < k then V (p.1, p.1 * t j p.1) - V p else 1) +
            B p * V (p.1, p.1 * t j₀ p.1),
          hQ_cd.add (hB_cd.mul hVj0), fun p hp => ?_⟩
        have hsp : ∀ f : Fin m → ℝ,
            ∏ j : Fin m, (if j.val < k + 1 then f j else 1) =
            f j₀ * ∏ j : Fin m, (if j.val < k then f j else 1) := fun f => by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
              ← Finset.mul_prod_erase Finset.univ (fun j : Fin m => if j.val < k then f j else 1) (Finset.mem_univ j₀)]
          simp only [j₀, Nat.lt_succ_self, ↓reduceIte, Nat.lt_irrefl, one_mul]
          congr 1; refine Finset.prod_congr rfl fun j hj => ?_
          have hne' : j.val ≠ k := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
          by_cases hlt : j.val < k <;> simp [hlt, show j.val < k + 1 ↔ j.val < k by omega]
        rw [hsp, hsp, hB_eq p hp]; ring
    obtain ⟨B, hB_cd, hB_eq⟩ := haux m le_rfl
    exact ⟨B, hB_cd, fun p hp => by simpa only [Fin.isLt, ↓reduceIte] using hB_eq p hp⟩
  obtain ⟨B_raw, hBraw_cd, hBraw_eq⟩ := hB_sm
  -- Combine with `∏ V_j = x^Q * ∏ w_j` and divide by `∏ w_j ≠ 0`!
  have hW_ev : ∀ᶠ x in 𝓝 (0 : ℝ), ContDiffAt ℝ sm (fun r => ∏ j : Fin m, wj j r) x ∧
      (∏ j : Fin m, wj j x) ≠ 0 ∧ (∏ j : Fin m, V (x, x * t j x)) = x ^ Q * ∏ j : Fin m, wj j x := by
    have hcd_all : ∀ᶠ x in 𝓝 (0 : ℝ), ∀ j : Fin m, ContDiffAt ℝ sm (wj j) x :=
      eventually_all.mpr fun j => (hwj_cd j).eventually_analyticAt.mono fun _ h => h.contDiffAt.of_le smTop_le_top
    have hnz_all : ∀ᶠ x in 𝓝 (0 : ℝ), ∀ j : Fin m, wj j x ≠ 0 :=
      eventually_all.mpr fun j => (hwj_cd j).continuousAt.tendsto.eventually (isOpen_ne.mem_nhds (hwj_ne j))
    filter_upwards [hcd_all, hnz_all, eventually_all.mpr hwj_eq] with x h1 h2 h3
    refine ⟨mv1_contDiffAt_prod fun j _ => h1 j, Finset.prod_ne_zero_iff.mpr fun j _ => h2 j, ?_⟩
    calc ∏ j : Fin m, V (x, x * t j x)
        = ∏ j : Fin m, (x ^ kj j * wj j x) := Finset.prod_congr rfl fun j _ => h3 j
      _ = (∏ j : Fin m, x ^ kj j) * ∏ j : Fin m, wj j x := Finset.prod_mul_distrib
      _ = x ^ Q * ∏ j : Fin m, wj j x := by rw [Finset.prod_pow_eq_pow_sum]
  obtain ⟨δ_w, hδw_pos, hδw⟩ := Metric.eventually_nhds_iff.mp hW_ev
  set r_id : ℝ := min (min δ_x δ_y) δ_w
  have hrid_pos : 0 < r_id := lt_min (lt_min hδx hδy) hδw_pos
  have hrid_dx : r_id ≤ δ_x := (min_le_left _ _).trans (min_le_left _ _)
  have hrid_dy : r_id ≤ δ_y := (min_le_left _ _).trans (min_le_right _ _)
  have hrid_dw : r_id ≤ δ_w := min_le_right _ _
  have hsub_rect : ∀ p ∈ Set.Ioo (-r_id) r_id ×ˢ Set.Ioo (-r_id) r_id,
      p ∈ Set.Ioo (-δ_x) δ_x ×ˢ Set.Ioo (-δ_y) δ_y := fun p hp =>
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  have hrect_sub : Metric.ball (0 : ℂ) r_id ⊆ {z : ℂ | (z.re, z.im) ∈ Set.Ioo (-δ_x) δ_x ×ˢ Set.Ioo (-δ_y) δ_y} :=
    fun z hz => by
      have hn : ‖z‖ < r_id := by simpa [Metric.mem_ball, dist_zero_right] using hz
      exact ⟨abs_lt.mp (lt_of_le_of_lt (Complex.abs_re_le_norm z) (lt_of_lt_of_le hn hrid_dx)),
             abs_lt.mp (lt_of_le_of_lt (Complex.abs_im_le_norm z) (lt_of_lt_of_le hn hrid_dy))⟩
  let Wp : ℝ → ℝ := fun x => ∏ j : Fin m, wj j x
  let A₁ : ℝ × ℝ → ℝ := fun p => (Wp p.1)⁻¹ * (q p)⁻¹ * ∏ j : Fin m, Hj j p
  let B₁ : ℝ × ℝ → ℝ := fun p => (Wp p.1)⁻¹ * B_raw p
  have hA1_cd : ContDiffOn ℝ sm A₁ (Set.Ioo (-r_id) r_id ×ˢ Set.Ioo (-r_id) r_id) := by
    intro p hp
    have h1 : p.1 ∈ Metric.ball (0 : ℝ) δ_w := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
      exact lt_of_lt_of_le (abs_lt.mpr hp.1) hrid_dw
    have hp_r := hsub_rect p hp
    have hWp_inv : ContDiffAt ℝ sm (fun r : ℝ × ℝ => (Wp r.1)⁻¹) p :=
      ((hδw h1).1.comp p contDiffAt_fst).inv (by simpa [Wp, Function.comp_apply] using (hδw h1).2.1)
    exact (hWp_inv.mul ((hq_cd.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp_r)).inv (hq_nz p hp_r))).mul
      (mv1_contDiffAt_prod fun j _ =>
        (hHj_cd j).contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hp_r.1, Set.mem_univ _⟩))
      |>.contDiffWithinAt
  have hB1_cd : ContDiffOn ℝ sm B₁ (Set.Ioo (-r_id) r_id ×ˢ Set.Ioo (-r_id) r_id) := by
    intro p hp
    have h1 : p.1 ∈ Metric.ball (0 : ℝ) δ_w := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
      exact lt_of_lt_of_le (abs_lt.mpr hp.1) hrid_dw
    have hx_d : p.1 ∈ Set.Ioo (-δ_x) δ_x := (hsub_rect p hp).1
    have hWp_inv : ContDiffAt ℝ sm (fun r : ℝ × ℝ => (Wp r.1)⁻¹) p :=
      ((hδw h1).1.comp p contDiffAt_fst).inv (by simpa [Wp, Function.comp_apply] using (hδw h1).2.1)
    exact (hWp_inv.mul
      (hBraw_cd.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hx_d, Set.mem_univ _⟩))).contDiffWithinAt
  have hxQ_id : ∀ p ∈ Set.Ioo (-r_id) r_id ×ˢ Set.Ioo (-r_id) r_id,
      p.1 ^ Q = A₁ p * U p + B₁ p * V p := fun p hp => by
    have h1 : p.1 ∈ Metric.ball (0 : ℝ) δ_w := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
      exact lt_of_lt_of_le (abs_lt.mpr hp.1) hrid_dw
    have hp_r := hsub_rect p hp
    have hprod_eq : ∏ j : Fin m, (V (p.1, p.1 * t j p.1) - V p) =
        (∏ j : Fin m, (p.2 - p.1 * t j p.1)) * (∏ j : Fin m, Hj j p) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ => hHj_eq j p ⟨hp_r.1, Set.mem_univ _⟩
    have hb := hBraw_eq p ⟨hp_r.1, Set.mem_univ _⟩
    rw [hprod_eq, (hδw h1).2.2] at hb
    have hU : U p = q p * ∏ j : Fin m, (p.2 - p.1 * t j p.1) := by
      dsimp only [U, v]; exact hU_eq p hp_r
    have hW_ne := (hδw h1).2.1
    have hq_ne := hq_nz p hp_r
    dsimp only [A₁, B₁, Wp]
    rw [hU]; field_simp [hW_ne, hq_ne]; linarith
  -- Expand `∏_{j < m} (y - x * t j x) = y^m + x * R p`!
  have hR_ex : ∃ R : ℝ × ℝ → ℝ, ContDiffOn ℝ sm R (Set.Ioo (-δ_x) δ_x ×ˢ Set.univ) ∧
      ∀ p ∈ Set.Ioo (-δ_x) δ_x ×ˢ Set.univ,
        ∏ j : Fin m, (p.2 - p.1 * t j p.1) = p.2 ^ m + p.1 * R p := by
    have haux : ∀ k : ℕ, k ≤ m → ∃ R : ℝ × ℝ → ℝ, ContDiffOn ℝ sm R (Set.Ioo (-δ_x) δ_x ×ˢ Set.univ) ∧
        ∀ p ∈ Set.Ioo (-δ_x) δ_x ×ˢ Set.univ,
          ∏ j : Fin m, (if j.val < k then p.2 - p.1 * t j p.1 else 1) = p.2 ^ k + p.1 * R p := by
      intro k hk; induction k with
      | zero => exact ⟨fun _ => 0, contDiffOn_const, fun _ _ => by simp⟩
      | succ k ih =>
        obtain ⟨R, hR_cd, hR_eq⟩ := ih (by omega)
        let j₀ : Fin m := ⟨k, hk⟩
        have htj0 : ContDiffOn ℝ sm (fun p : ℝ × ℝ => t j₀ p.1) (Set.Ioo (-δ_x) δ_x ×ˢ Set.univ) :=
          (ht_an j₀).2.comp contDiffOn_fst fun p hp => hp.1
        refine ⟨fun p => R p * p.2 - t j₀ p.1 * (p.2 ^ k + p.1 * R p),
          (hR_cd.mul contDiffOn_snd).sub (htj0.mul ((contDiffOn_snd.pow k).add (contDiffOn_fst.mul hR_cd))),
          fun p hp => ?_⟩
        have hsp : ∏ j : Fin m, (if j.val < k + 1 then p.2 - p.1 * t j p.1 else 1) =
            (p.2 - p.1 * t j₀ p.1) * ∏ j : Fin m, (if j.val < k then p.2 - p.1 * t j p.1 else 1) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
              ← Finset.mul_prod_erase Finset.univ (fun j : Fin m => if j.val < k then p.2 - p.1 * t j p.1 else 1) (Finset.mem_univ j₀)]
          simp only [j₀, Nat.lt_succ_self, ↓reduceIte, Nat.lt_irrefl, one_mul]
          congr 1; refine Finset.prod_congr rfl fun j hj => ?_
          have hne' : j.val ≠ k := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
          by_cases hlt : j.val < k <;> simp [hlt, show j.val < k + 1 ↔ j.val < k by omega]
        rw [hsp, hR_eq p hp, pow_succ]; ring
    obtain ⟨R, hR_cd, hR_eq⟩ := haux m le_rfl
    exact ⟨R, hR_cd, fun p hp => by simpa only [Fin.isLt, ↓reduceIte] using hR_eq p hp⟩
  obtain ⟨R_p, hRp_cd, hRp_eq⟩ := hR_ex
  -- `y^m = q⁻¹ U - x R` ⇒ `y^(mQ) = (-1)^Q R^Q x^Q + C_2 U` = `A₂ U + B₂ V`!
  have hpow_bin : ∀ (a b : ℝ) (k : ℕ), ∃ C : ℝ, (a + b) ^ k = a ^ k + C * b := by
    intro a b k; induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      obtain ⟨C, hC⟩ := ih; exact ⟨a ^ k + C * (a + b), by rw [pow_succ, hC]; ring⟩
  let C2 : ℝ × ℝ → ℝ := fun p =>
    ∑ i ∈ Finset.range Q, (Nat.choose Q i : ℝ) * (-p.1 * R_p p) ^ i * ((q p)⁻¹ * U p) ^ (Q - 1 - i) * (q p)⁻¹
  let A₂ : ℝ × ℝ → ℝ := fun p => C2 p + (-R_p p) ^ Q * A₁ p
  let B₂ : ℝ × ℝ → ℝ := fun p => (-R_p p) ^ Q * B₁ p
  have hA2_cd : ContDiffOn ℝ sm A₂ (Set.Ioo (-r_id) r_id ×ˢ Set.Ioo (-r_id) r_id) := by
    intro p hp
    have hp_r := hsub_rect p hp
    have hq_i : ContDiffAt ℝ sm (fun x => (q x)⁻¹) p :=
      (hq_cd.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp_r)).inv (hq_nz p hp_r)
    have hRp_a : ContDiffAt ℝ sm R_p p :=
      hRp_cd.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hp_r.1, Set.mem_univ _⟩)
    have hC2_a : ContDiffAt ℝ sm C2 p :=
      ContDiffAt.sum fun i _ =>
        (((contDiffAt_const.mul ((contDiffAt_fst.neg.mul hRp_a).pow i)).mul
          ((hq_i.mul hU_sm.contDiffAt).pow (Q - 1 - i))).mul hq_i)
    exact (hC2_a.add ((hRp_a.neg.pow Q).mul (hA1_cd.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp)))).contDiffWithinAt
  have hB2_cd : ContDiffOn ℝ sm B₂ (Set.Ioo (-r_id) r_id ×ˢ Set.Ioo (-r_id) r_id) := by
    intro p hp
    have hx_d : p.1 ∈ Set.Ioo (-δ_x) δ_x := (hsub_rect p hp).1
    exact (((hRp_cd.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hx_d, Set.mem_univ _⟩)).neg.pow Q).mul
      (hB1_cd.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp))).contDiffWithinAt
  have hymQ_id : ∀ p ∈ Set.Ioo (-r_id) r_id ×ˢ Set.Ioo (-r_id) r_id,
      p.2 ^ (m * Q) = A₂ p * U p + B₂ p * V p := fun p hp => by
    have hp_r := hsub_rect p hp
    have hym : p.2 ^ m = -p.1 * R_p p + (q p)⁻¹ * U p := by
      have h1 : U p = q p * ∏ j : Fin m, (p.2 - p.1 * t j p.1) := by
        dsimp only [U, v]; exact hU_eq p hp_r
      rw [hRp_eq p ⟨hp_r.1, Set.mem_univ _⟩] at h1
      have := hq_nz p hp_r; field_simp [this]; linarith
    have hbin : (-p.1 * R_p p + (q p)⁻¹ * U p) ^ Q = (-p.1 * R_p p) ^ Q + C2 p * U p := by
      rw [add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero]
      rw [Nat.cast_one, mul_one, mul_one, add_comm]
      have hLHS : ∑ x ∈ Finset.range Q, (-p.1 * R_p p) ^ x * ((q p)⁻¹ * U p) ^ (Q - x) * (Nat.choose Q x : ℝ) =
          C2 p * U p := by
        dsimp only [C2]; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hlt : i < Q := Finset.mem_range.mp hi
        have hpow : ((q p)⁻¹ * U p) ^ (Q - i) = ((q p)⁻¹ * U p) ^ (Q - 1 - i) * ((q p)⁻¹ * U p) := by
          rw [← pow_succ]; congr 1; omega
        rw [hpow]; ring
      rw [hLHS]
    rw [pow_mul, hym, hbin, show (-p.1 * R_p p) ^ Q = (-R_p p) ^ Q * p.1 ^ Q by
      rw [show -p.1 * R_p p = (-R_p p) * p.1 by ring, mul_pow], hxQ_id p hp]
    dsimp [A₂, B₂]; ring
  -- Now set `N_star := m * Q^2 + 1` and derive contradiction from a sequence of `N_star` distinct zeros converging to `0`!
  set N_star : ℕ := m * Q ^ 2 + 1
  by_contra hno; push Not at hno
  choose nseq hnseq_ge zseq hz_inj hz_ball hz_zero using fun k : ℕ =>
    hno N_star (1 / ((k : ℝ) + 1)) k (by positivity)
  have hz_tend : ∀ i : Fin N_star, Tendsto (fun k => zseq k i) atTop (𝓝 0) := fun i => by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
    refine ⟨K, fun k hk => ?_⟩
    have h1 : ‖zseq k i‖ ≤ 1 / ((k : ℝ) + 1) := by simpa [Metric.mem_closedBall, dist_zero_right] using hz_ball k i
    have h2 : 1 / ((k : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have : 1 / ε < (k : ℝ) + 1 := lt_of_lt_of_le hK (by exact_mod_cast (by omega : K ≤ k + 1))
      linarith [(div_lt_iff₀ hε).mp this]
    rw [dist_zero_right]; linarith
  -- Apply Gram–Schmidt to evaluation functionals of rotated zeros `zrot k i := e_rot⁻¹ * zseq k i`!
  set e_rot0 : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have her0_ne : e_rot0 ≠ 0 := Complex.exp_ne_zero _
  let zrot : ℕ → Fin N_star → ℂ := fun k i => e_rot0⁻¹ * zseq k i
  have hzr_inj : ∀ k, Function.Injective (zrot k) := fun k i j hij =>
    hz_inj k (mul_left_cancel₀ (inv_ne_zero her0_ne) hij)
  let L_ev : ℕ → Fin N_star → PolyIdx N_star → ℝ := fun k i idx =>
    (zrot k i).re ^ idx.val.1.val * (zrot k i).im ^ idx.val.2.val
  have hL_li : ∀ k, LinearIndependent ℝ (L_ev k) := fun k => by
    have h := poly_eval_lin_indep (hzr_inj k)
    rw [Fintype.linearIndependent_iff] at h ⊢
    intro g hg; apply h g; funext c
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, evalPoly2D]
    calc ∑ i : Fin N_star, g i * ∑ idx : PolyIdx N_star, c idx * (zrot k i).re ^ idx.val.1.val * (zrot k i).im ^ idx.val.2.val
        = ∑ i : Fin N_star, g i * ∑ idx : PolyIdx N_star, c idx * L_ev k i idx :=
          Finset.sum_congr rfl fun i _ => congrArg (g i * ·)
            (Finset.sum_congr rfl fun idx _ => by dsimp only [L_ev]; ring)
      _ = ∑ idx : PolyIdx N_star, c idx * ∑ i : Fin N_star, g i * L_ev k i idx := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by
          have h0 : ∀ idx : PolyIdx N_star, ∑ i : Fin N_star, g i * L_ev k i idx = 0 := fun idx => by
            simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hg idx
          simp [h0]
  choose e_gs he_orth he_span using fun k => gram_schmidt_exists (L_ev k) (hL_li k)
  -- Compactness of product of unit spheres in `(PolyIdx N_star → ℝ)`!
  let S_unit : Set (Fin N_star → PolyIdx N_star → ℝ) :=
    {e | ∀ i : Fin N_star, ∑ idx : PolyIdx N_star, e i idx ^ 2 = 1}
  have hS_cpt : IsCompact S_unit := by
    have hbd_S : S_unit ⊆ Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (-1 : ℝ) 1 := by
      intro e he i _ idx _
      have hsq : e i idx ^ 2 ≤ 1 := by
        rw [← he i]; exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ idx)
      exact abs_le.mp (by rw [← sq_abs] at hsq; nlinarith [abs_nonneg (e i idx)])
    have hcl_S : IsClosed S_unit := by
      have heq : S_unit = ⋂ i : Fin N_star, {e : Fin N_star → PolyIdx N_star → ℝ |
          ∑ idx : PolyIdx N_star, e i idx ^ 2 = 1} := by ext e; simp [S_unit]
      rw [heq]
      exact isClosed_iInter fun i => isClosed_eq
        (mv1_continuous_sum (S := Finset.univ) fun idx _ => ((continuous_apply idx).comp (continuous_apply i)).pow 2)
        continuous_const
    exact (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hcl_S hbd_S
  have he_in_S : ∀ k, e_gs k ∈ S_unit := fun k i => by
    have h := he_orth k i i; simp only [↓reduceIte] at h
    exact (Finset.sum_congr rfl fun idx _ => by ring).trans h
  obtain ⟨e_lim, _, φ, hφ_mono, he_lim⟩ := hS_cpt.tendsto_subseq he_in_S
  have he_lim_orth : ∀ i j : Fin N_star, ∑ idx : PolyIdx N_star, e_lim i idx * e_lim j idx =
      if i = j then 1 else 0 := fun i j => by
    have hl : Tendsto (fun k => ∑ idx : PolyIdx N_star, e_gs (φ k) i idx * e_gs (φ k) j idx)
        atTop (𝓝 (∑ idx : PolyIdx N_star, e_lim i idx * e_lim j idx)) :=
      mv1_tendsto_sum fun idx _ =>
        (((continuous_apply idx).comp (continuous_apply i)).tendsto _ |>.comp he_lim).mul
          (((continuous_apply idx).comp (continuous_apply j)).tendsto _ |>.comp he_lim)
    exact tendsto_nhds_unique hl (tendsto_const_nhds.congr fun k => (he_orth (φ k) i j).symm)
  -- For every `idx : PolyIdx N_star` with `Q ≤ idx.1 ∨ m * Q ≤ idx.2`, prove `∀ i, e_lim i idx = 0`!
  obtain ⟨ζ, hζ_cd, _, hζ_one, hζ_out, _⟩ := IntReg.exists_radial_cutoff (0 : ℂ) (half_pos hrid_pos) (show r_id / 2 < 3 * r_id / 4 by linarith)
  set e_rot : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have her_norm : ‖e_rot‖ = 1 := by
    dsimp only [e_rot]
    rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I]
  have her_ne : e_rot ≠ 0 := Complex.exp_ne_zero _
  have hvan_high : ∀ (idx : PolyIdx N_star), Q ≤ idx.val.1.val ∨ m * Q ≤ idx.val.2.val →
      ∀ i : Fin N_star, e_lim i idx = 0 := by
    intro idx hhigh i_vec
    obtain ⟨A_m, B_m, hAm_cd, hBm_cd, hmon_eq⟩ :
        ∃ A_m B_m : ℝ × ℝ → ℝ,
          ContDiffOn ℝ sm A_m (Set.Ioo (-r_id) r_id ×ˢ Set.Ioo (-r_id) r_id) ∧
          ContDiffOn ℝ sm B_m (Set.Ioo (-r_id) r_id ×ˢ Set.Ioo (-r_id) r_id) ∧
          ∀ p ∈ Set.Ioo (-r_id) r_id ×ˢ Set.Ioo (-r_id) r_id,
            p.1 ^ idx.val.1.val * p.2 ^ idx.val.2.val = A_m p * U p + B_m p * V p := by
      rcases hhigh with hQ | hmQ
      · refine ⟨fun p => p.1 ^ (idx.val.1.val - Q) * p.2 ^ idx.val.2.val * A₁ p,
                fun p => p.1 ^ (idx.val.1.val - Q) * p.2 ^ idx.val.2.val * B₁ p,
                ((contDiffOn_fst.pow _).mul (contDiffOn_snd.pow _)).mul hA1_cd,
                ((contDiffOn_fst.pow _).mul (contDiffOn_snd.pow _)).mul hB1_cd, fun p hp => ?_⟩
        rw [show p.1 ^ idx.val.1.val = p.1 ^ (idx.val.1.val - Q) * p.1 ^ Q by rw [← pow_add]; congr 1; omega,
            hxQ_id p hp]; ring
      · refine ⟨fun p => p.1 ^ idx.val.1.val * p.2 ^ (idx.val.2.val - m * Q) * A₂ p,
                fun p => p.1 ^ idx.val.1.val * p.2 ^ (idx.val.2.val - m * Q) * B₂ p,
                ((contDiffOn_fst.pow _).mul (contDiffOn_snd.pow _)).mul hA2_cd,
                ((contDiffOn_fst.pow _).mul (contDiffOn_snd.pow _)).mul hB2_cd, fun p hp => ?_⟩
        rw [show p.2 ^ idx.val.2.val = p.2 ^ (idx.val.2.val - m * Q) * p.2 ^ (m * Q) by rw [← pow_add]; congr 1; omega,
            hymQ_id p hp]; ring
    let A_c : ℂ → ℝ := fun z => ζ z * A_m (z.re, z.im)
    let B_c : ℂ → ℝ := fun z => ζ z * B_m (z.re, z.im)
    have hAc_cd : ContDiff ℝ sm A_c := by
      rw [contDiff_iff_contDiffAt]; intro z
      by_cases hz : ‖z‖ < r_id
      · have hp : (z.re, z.im) ∈ Set.Ioo (-r_id) r_id ×ˢ Set.Ioo (-r_id) r_id :=
          ⟨abs_lt.mp (lt_of_le_of_lt (Complex.abs_re_le_norm z) hz),
           abs_lt.mp (lt_of_le_of_lt (Complex.abs_im_le_norm z) hz)⟩
        exact hζ_cd.contDiffAt.mul ((hAm_cd.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp)).comp z
          (Complex.reCLM.contDiff.prodMk Complex.imCLM.contDiff).contDiffAt)
      · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
          (Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds
            (show 3 * r_id / 4 < ‖z‖ by linarith)) fun y hy => by
              simp [A_c, hζ_out y (by rw [sub_zero]; exact le_of_lt hy)])
    have hBc_cd : ContDiff ℝ sm B_c := by
      rw [contDiff_iff_contDiffAt]; intro z
      by_cases hz : ‖z‖ < r_id
      · have hp : (z.re, z.im) ∈ Set.Ioo (-r_id) r_id ×ˢ Set.Ioo (-r_id) r_id :=
          ⟨abs_lt.mp (lt_of_le_of_lt (Complex.abs_re_le_norm z) hz),
           abs_lt.mp (lt_of_le_of_lt (Complex.abs_im_le_norm z) hz)⟩
        exact hζ_cd.contDiffAt.mul ((hBm_cd.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp)).comp z
          (Complex.reCLM.contDiff.prodMk Complex.imCLM.contDiff).contDiffAt)
      · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
          (Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds
            (show 3 * r_id / 4 < ‖z‖ by linarith)) fun y hy => by
              simp [B_c, hζ_out y (by rw [sub_zero]; exact le_of_lt hy)])
    let Vn : ℕ → ℂ → ℂ := fun k w => magRot θ (fun z => c * W (nseq (φ k)) z) w
    let fn : ℕ → ℂ → ℝ := fun k w => A_c w * (Vn k w).re + B_c w * (Vn k w).im
    let f₀ : ℂ → ℝ := fun w => A_c w * (v w).re + B_c w * (v w).im
    have hVn_cd : ∀ k, ContDiff ℝ sm (Vn k) := fun k =>
      (contDiff_const.mul (hW_cd (nseq (φ k)))).comp (contDiff_const.mul contDiff_id)
    have hfn_cd : ∀ k, ContDiff ℝ sm (fn k) := fun k =>
      (hAc_cd.mul (Complex.reCLM.contDiff.comp (hVn_cd k))).add (hBc_cd.mul (Complex.imCLM.contDiff.comp (hVn_cd k)))
    have hf0_cd : ContDiff ℝ sm f₀ :=
      (hAc_cd.mul (Complex.reCLM.contDiff.comp hv_gl.1)).add (hBc_cd.mul (Complex.imCLM.contDiff.comp hv_gl.1))
    have hf0_mon : ∀ w ∈ Metric.ball (0 : ℂ) (r_id / 2), f₀ w = w.re ^ idx.val.1.val * w.im ^ idx.val.2.val := fun w hw => by
      have hn : ‖w‖ < r_id / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hw
      have hζ1 : ζ w = 1 := hζ_one w (by rw [sub_zero]; linarith)
      have hp : (w.re, w.im) ∈ Set.Ioo (-r_id) r_id ×ˢ Set.Ioo (-r_id) r_id :=
        ⟨abs_lt.mp (lt_of_le_of_lt (Complex.abs_re_le_norm w) (by linarith)),
         abs_lt.mp (lt_of_le_of_lt (Complex.abs_im_le_norm w) (by linarith))⟩
      dsimp [f₀, A_c, B_c]; rw [hζ1, one_mul, one_mul]
      exact (hmon_eq (w.re, w.im) hp).symm
    have hW_sub_tend : ∀ p q : ℕ, p + q ≤ N_star → ∀ ε > 0, ∃ M : ℕ, ∀ k ≥ M,
        ∀ w ∈ Metric.closedBall (0 : ℂ) 1,
          |iterD p q (fun z => (W (nseq (φ k)) z).re) w - iterD p q (fun z => (ustar z).re) w| ≤ ε ∧
          |iterD p q (fun z => (W (nseq (φ k)) z).im) w - iterD p q (fun z => (ustar z).im) w| ≤ ε := fun p q _ ε hε => by
      obtain ⟨M, hM⟩ := hW_conv p q 1 one_pos ε hε
      exact ⟨M, fun k hk => hM (nseq (φ k)) (le_trans hk (le_trans (hφ_mono.id_le k) (hnseq_ge (φ k))))⟩
    obtain ⟨hVn_conv_re, hVn_conv_im⟩ := mv3_const_mul_rot_conv (N := N_star) θ hc_norm
      (fun k => hW_cd (nseq (φ k))) hgl.1 hW_sub_tend
    have hfn_conv : ∀ p q : ℕ, p + q < N_star → ∀ ε > 0, ∃ M : ℕ, ∀ k ≥ M,
        ∀ w ∈ Metric.closedBall (0 : ℂ) 1, |iterD p q (fn k) w - iterD p q f₀ w| ≤ ε := fun p q hpq ε hε => by
      obtain ⟨M1, hM1⟩ := iterD_mul_conv (f := fun _ => A_c) (g := fun k y => (Vn k y).re)
        (f₀ := A_c) (g₀ := fun y => (v y).re)
        (fun _ => hAc_cd) (fun k => Complex.reCLM.contDiff.comp (hVn_cd k))
        hAc_cd (Complex.reCLM.contDiff.comp hv_gl.1)
        (fun _ _ _ δ hδ => ⟨0, fun _ _ _ _ => by simp [hδ.le]⟩) hVn_conv_re p q hpq.le (ε / 2) (half_pos hε)
      obtain ⟨M2, hM2⟩ := iterD_mul_conv (f := fun _ => B_c) (g := fun k y => (Vn k y).im)
        (f₀ := B_c) (g₀ := fun y => (v y).im)
        (fun _ => hBc_cd) (fun k => Complex.imCLM.contDiff.comp (hVn_cd k))
        hBc_cd (Complex.imCLM.contDiff.comp hv_gl.1)
        (fun _ _ _ δ hδ => ⟨0, fun _ _ _ _ => by simp [hδ.le]⟩) hVn_conv_im p q hpq.le (ε / 2) (half_pos hε)
      refine ⟨max M1 M2, fun k hk w hw => ?_⟩
      have hre_vn : ContDiff ℝ sm (fun y => (Vn k y).re) := Complex.reCLM.contDiff.comp (hVn_cd k)
      have him_vn : ContDiff ℝ sm (fun y => (Vn k y).im) := Complex.imCLM.contDiff.comp (hVn_cd k)
      have hre_v : ContDiff ℝ sm (fun y => (v y).re) := Complex.reCLM.contDiff.comp hv_gl.1
      have him_v : ContDiff ℝ sm (fun y => (v y).im) := Complex.imCLM.contDiff.comp hv_gl.1
      dsimp [fn, f₀]
      rw [iterD_add p q (hAc_cd.mul hre_vn) (hBc_cd.mul him_vn),
          iterD_add p q (hAc_cd.mul hre_v) (hBc_cd.mul him_v),
          show (iterD p q (fun y => A_c y * (Vn k y).re) w + iterD p q (fun y => B_c y * (Vn k y).im) w) -
               (iterD p q (fun y => A_c y * (v y).re) w + iterD p q (fun y => B_c y * (v y).im) w) =
               (iterD p q (fun y => A_c y * (Vn k y).re) w - iterD p q (fun y => A_c y * (v y).re) w) +
               (iterD p q (fun y => B_c y * (Vn k y).im) w - iterD p q (fun y => B_c y * (v y).im) w) by ring]
      have h1 := hM1 k (le_trans (le_max_left _ _) hk) w hw
      have h2 := hM2 k (le_trans (le_max_right _ _) hk) w hw
      exact (abs_add_le _ _).trans (by linarith [h1, h2])
    let zr : ℕ → Fin N_star → ℂ := fun k i => e_rot⁻¹ * zseq (φ k) i
    have hzr_tend : ∀ i, Tendsto (fun k => zr k i) atTop (𝓝 0) := fun i => by
      simpa using ((hz_tend i).comp hφ_mono.tendsto_atTop).const_mul e_rot⁻¹
    obtain ⟨ck, hck_ev, hck_lim⟩ := mv3_interp_coeffs_limit hfn_cd hf0_cd hfn_conv hzr_tend
    have hdot_0 : ∀ᶠ k in atTop, ∑ j : PolyIdx N_star, e_gs (φ k) i_vec j * ck k j = 0 := by
      filter_upwards [eventually_all.mpr fun i : Fin N_star =>
        (hzr_tend i).eventually (Metric.ball_mem_nhds (0 : ℂ) (half_pos hrid_pos))] with k hk
      have hfn0 : ∀ i : Fin N_star, fn k (zr k i) = 0 := fun i => by
        dsimp [fn, Vn, magRot, zr]
        rw [← mul_assoc, mul_inv_cancel₀ her_ne, one_mul, hz_zero (φ k) i, mul_zero]; simp
      have hL0 : ∀ i : Fin N_star, ∑ j : PolyIdx N_star, L_ev (φ k) i j * ck k j = 0 := fun i => by
        have := hck_ev k i; rw [hfn0 i] at this
        simpa [evalPoly2D, L_ev, mul_comm, mul_assoc] using this
      have hsp := he_span (φ k) i_vec
      refine Submodule.span_induction (p := fun u _ => ∑ j : PolyIdx N_star, u j * ck k j = 0)
        (by rintro _ ⟨i, rfl⟩; exact hL0 i) (by simp)
        (fun a b _ _ ha hb => by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, ha, hb, add_zero])
        (fun t a _ ha => by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ha, mul_zero])
        hsp
    have hlim_0 : ∑ j : PolyIdx N_star, e_lim i_vec j * taylorCoeff2D N_star f₀ j = 0 := by
      have ht := mv1_tendsto_sum (S := (Finset.univ : Finset (PolyIdx N_star))) fun j _ =>
        (((continuous_apply j).comp (continuous_apply i_vec)).tendsto _ |>.comp he_lim).mul
          ((continuous_apply j).tendsto _ |>.comp hck_lim)
      exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' (hdot_0.mono fun _ h => h.symm))
    have htaylor_eq : taylorCoeff2D N_star f₀ = fun j => if j = idx then 1 else 0 := by
      funext j
      have hev : f₀ =ᶠ[𝓝 (0 : ℂ)] fun w => w.re ^ idx.val.1.val * w.im ^ idx.val.2.val :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hrid_pos))) hf0_mon
      have hid_eq : iterD j.val.1.val j.val.2.val f₀ 0 =
          iterD j.val.1.val j.val.2.val (fun w : ℂ => w.re ^ idx.val.1.val * w.im ^ idx.val.2.val) 0 := by
        have hrec : ∀ a b : ℕ, iterD a b f₀ =ᶠ[𝓝 (0 : ℂ)]
            iterD a b (fun w : ℂ => w.re ^ idx.val.1.val * w.im ^ idx.val.2.val) := fun a b => by
          induction a generalizing b with
          | zero =>
            induction b with
            | zero => exact hev
            | succ b ihb =>
              filter_upwards [eventually_eventually_nhds.mpr ihb] with w hw
              have hcw : ContinuousAt (fun t : ℝ => w + Complex.I * (t : ℂ)) 0 :=
                continuousAt_const.add (continuousAt_const.mul Complex.continuous_ofReal.continuousAt)
              have hev' : (fun t : ℝ => iterD 0 b f₀ (w + Complex.I * (t : ℂ))) =ᶠ[𝓝 (0 : ℝ)]
                  fun t : ℝ => iterD 0 b (fun z : ℂ => z.re ^ idx.val.1.val * z.im ^ idx.val.2.val) (w + Complex.I * (t : ℂ)) :=
                Filter.EventuallyEq.comp_tendsto hw (by simpa using hcw.tendsto)
              exact Filter.EventuallyEq.deriv_eq hev'
          | succ a iha =>
            filter_upwards [eventually_eventually_nhds.mpr (iha b)] with w hw
            have hcw : ContinuousAt (fun t : ℝ => w + (t : ℂ)) 0 :=
              continuousAt_const.add Complex.continuous_ofReal.continuousAt
            have hev' : (fun t : ℝ => iterD a b f₀ (w + (t : ℂ))) =ᶠ[𝓝 (0 : ℝ)]
                fun t : ℝ => iterD a b (fun z : ℂ => z.re ^ idx.val.1.val * z.im ^ idx.val.2.val) (w + (t : ℂ)) :=
              Filter.EventuallyEq.comp_tendsto hw (by simpa using hcw.tendsto)
            exact Filter.EventuallyEq.deriv_eq hev'
        exact (hrec j.val.1.val j.val.2.val).self_of_nhds
      have hpc := congrFun (polyCoeff_eq_taylor ((Complex.reCLM.contDiff.pow idx.val.1.val).mul
        (Complex.imCLM.contDiff.pow idx.val.2.val)) (c := fun j' => if j' = idx then 1 else 0)
        (fun w => by simp [evalPoly2D])) j
      unfold taylorCoeff2D at hpc ⊢
      rw [hid_eq]
      exact hpc.symm
    rw [htaylor_eq] at hlim_0; simpa using hlim_0
  -- Now `e_lim` gives `N_star = m * Q^2 + 1` linearly independent vectors in `P_low` (card `≤ m * Q^2`)!
  let P_low : Finset (PolyIdx N_star) :=
    Finset.univ.filter fun idx => idx.val.1.val < Q ∧ idx.val.2.val < m * Q
  have hP_card : P_low.card ≤ m * Q ^ 2 := by
    calc P_low.card ≤ Q * (m * Q) := by
          have h := Finset.card_le_card_of_injOn (s := P_low)
            (t := Finset.range Q ×ˢ Finset.range (m * Q))
            (fun idx : PolyIdx N_star => (idx.val.1.val, idx.val.2.val))
            (fun idx hidx => by
              have hmem := (Finset.mem_filter.mp (Finset.mem_coe.mp hidx)).2
              exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hmem.1, Finset.mem_range.mpr hmem.2⟩))
            (fun a _ b _ h => by
              simp only [Prod.mk.injEq] at h
              exact Subtype.ext (Prod.ext (Fin.ext h.1) (Fin.ext h.2)))
          simpa [Finset.card_product] using h
      _ = m * Q ^ 2 := by ring
  let restrict : (PolyIdx N_star → ℝ) →ₗ[ℝ] (P_low → ℝ) :=
    { toFun := fun f idx => f idx.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hli_res : LinearIndependent ℝ (fun i : Fin N_star => restrict (e_lim i)) := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hg0 : ∑ i : Fin N_star, g i • e_lim i = 0 := by
      funext idx
      by_cases hlow : idx ∈ P_low
      · simpa [restrict, Finset.sum_apply] using congrFun hg ⟨idx, hlow⟩
      · have hhi : Q ≤ idx.val.1.val ∨ m * Q ≤ idx.val.2.val := by
          simp only [P_low, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt] at hlow
          exact hlow
        simp [Finset.sum_apply, hvan_high idx hhi]
    intro j
    have hdot := congrArg (fun f : PolyIdx N_star → ℝ => ∑ idx : PolyIdx N_star, f idx * e_lim j idx) hg0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero] at hdot
    rw [Finset.sum_comm] at hdot
    simp_rw [mul_assoc, ← Finset.mul_sum, he_lim_orth] at hdot
    simpa using hdot
  have hle_dim := hli_res.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_pi, Fintype.card_coe] at hle_dim
  omega

private lemma mv3_magTrans_conv (z₀ : ℂ) {W_raw : ℕ → ℂ → ℂ} {ustar : ℂ → ℂ}
    (hWraw_cd : ∀ n, ContDiff ℝ sm (W_raw n)) (hustar_cd : ContDiff ℝ sm ustar)
    (hconv : ∀ p q : ℕ, ∀ R : ℝ, 0 < R → ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      ∀ z ∈ Metric.closedBall (0 : ℂ) R,
        |iterD p q (fun w => (W_raw n w).re) z - iterD p q (fun w => (ustar w).re) z| ≤ ε ∧
        |iterD p q (fun w => (W_raw n w).im) z - iterD p q (fun w => (ustar w).im) z| ≤ ε) :
    ∀ p q : ℕ, ∀ R : ℝ, 0 < R → ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      ∀ z ∈ Metric.closedBall (0 : ℂ) R,
        |iterD p q (fun w => (magTrans z₀ (W_raw n) w).re) z - iterD p q (fun w => (magTrans z₀ ustar w).re) z| ≤ ε ∧
        |iterD p q (fun w => (magTrans z₀ (W_raw n) w).im) z - iterD p q (fun w => (magTrans z₀ ustar w).im) z| ≤ ε := by
  let φ_t : ℂ → ℝ := fun y => -(z₀.re * y.im - z₀.im * y.re) / 2
  have hφ_cd : ContDiff ℝ sm φ_t :=
    (((contDiff_const.mul Complex.imCLM.contDiff).sub
      (contDiff_const.mul Complex.reCLM.contDiff)).neg).div_const 2
  have hcos_cd : ContDiff ℝ sm (fun w => Real.cos (φ_t w)) := (Real.contDiff_cos.of_le smTop_le_top).comp hφ_cd
  have hsin_cd : ContDiff ℝ sm (fun w => Real.sin (φ_t w)) := (Real.contDiff_sin.of_le smTop_le_top).comp hφ_cd
  have hsh_conv : ∀ (f : ℕ → ℂ → ℝ) (f₀ : ℂ → ℝ) (R : ℝ), 0 < R →
      (∀ p q : ℕ, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ w ∈ Metric.closedBall (0 : ℂ) (‖z₀‖ + R), |iterD p q (f n) w - iterD p q f₀ w| ≤ ε) →
      ∀ p q : ℕ, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ w ∈ Metric.closedBall (0 : ℂ) R,
        |iterD p q (fun y => f n (z₀ + y)) w - iterD p q (fun y => f₀ (z₀ + y)) w| ≤ ε := fun f f₀ R _ hc p q ε hε => by
    have hsh : ∀ g : ℂ → ℝ, ∀ p q y, iterD p q (fun z => g (z₀ + z)) y = iterD p q g (z₀ + y) := fun g p q y => by
      induction p generalizing q y with
      | zero => induction q generalizing y with | zero => rfl | succ q ih =>
          change dy (iterD 0 q (fun z => g (z₀ + z))) y = dy (iterD 0 q g) (z₀ + y)
          rw [funext ih]; unfold dy
          exact congrArg (fun f : ℝ → ℝ => deriv f 0) (funext fun t => congrArg (iterD 0 q g) (by ring))
      | succ p ih =>
          change dx (iterD p q (fun z => g (z₀ + z))) y = dx (iterD p q g) (z₀ + y)
          rw [funext (fun w => ih q w)]; unfold dx
          exact congrArg (fun f : ℝ → ℝ => deriv f 0) (funext fun t => congrArg (iterD p q g) (by ring))
    obtain ⟨N, hN⟩ := hc p q ε hε
    refine ⟨N, fun n hn w hw => ?_⟩
    rw [hsh (f n) p q w, hsh f₀ p q w]
    exact hN n hn (z₀ + w) (by
      rw [Metric.mem_closedBall, dist_zero_right]
      have : ‖w‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
      linarith [norm_add_le z₀ w])
  have hexp_re : ∀ w, (Complex.exp (-Complex.I * (((z₀.re * w.im - z₀.im * w.re) / 2 : ℝ) : ℂ))).re = Real.cos (φ_t w) := fun w => by
    have he : -Complex.I * (((z₀.re * w.im - z₀.im * w.re) / 2 : ℝ) : ℂ) = (φ_t w : ℂ) * Complex.I := by
      dsimp only [φ_t]; push_cast; ring
    rw [he, Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re,
        Complex.mul_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]; ring
  have hexp_im : ∀ w, (Complex.exp (-Complex.I * (((z₀.re * w.im - z₀.im * w.re) / 2 : ℝ) : ℂ))).im = Real.sin (φ_t w) := fun w => by
    have he : -Complex.I * (((z₀.re * w.im - z₀.im * w.re) / 2 : ℝ) : ℂ) = (φ_t w : ℂ) * Complex.I := by
      dsimp only [φ_t]; push_cast; ring
    rw [he, Complex.exp_mul_I, Complex.add_im, Complex.cos_ofReal_im,
        Complex.mul_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]; ring
  intro p q R hR ε hε
  have hcr := hsh_conv (fun n w => (W_raw n w).re) (fun w => (ustar w).re) R hR
    (fun a b δ hδ => let ⟨N, hN⟩ := hconv a b (‖z₀‖ + R) (by positivity) δ hδ; ⟨N, fun n hn w hw => (hN n hn w hw).1⟩)
  have hci := hsh_conv (fun n w => (W_raw n w).im) (fun w => (ustar w).im) R hR
    (fun a b δ hδ => let ⟨N, hN⟩ := hconv a b (‖z₀‖ + R) (by positivity) δ hδ; ⟨N, fun n hn w hw => (hN n hn w hw).2⟩)
  have hre_sh : ∀ {g : ℂ → ℂ}, ContDiff ℝ sm g → ContDiff ℝ sm (fun w => (g (z₀ + w)).re) :=
    fun hg => Complex.reCLM.contDiff.comp (hg.comp (contDiff_const.add contDiff_id))
  have him_sh : ∀ {g : ℂ → ℂ}, ContDiff ℝ sm g → ContDiff ℝ sm (fun w => (g (z₀ + w)).im) :=
    fun hg => Complex.imCLM.contDiff.comp (hg.comp (contDiff_const.add contDiff_id))
  obtain ⟨M1, hM1⟩ := iterD_mul_conv (N := p + q) (R := R) (fun _ => hcos_cd)
    (fun n => hre_sh (hWraw_cd n)) hcos_cd (hre_sh hustar_cd)
    (fun _ _ _ δ hδ => ⟨0, fun _ _ _ _ => by simp [hδ.le]⟩)
    (fun a b _ => hcr a b) p q le_rfl (ε / 2) (half_pos hε)
  obtain ⟨M2, hM2⟩ := iterD_mul_conv (N := p + q) (R := R) (fun _ => hsin_cd)
    (fun n => him_sh (hWraw_cd n)) hsin_cd (him_sh hustar_cd)
    (fun _ _ _ δ hδ => ⟨0, fun _ _ _ _ => by simp [hδ.le]⟩)
    (fun a b _ => hci a b) p q le_rfl (ε / 2) (half_pos hε)
  obtain ⟨M3, hM3⟩ := iterD_mul_conv (N := p + q) (R := R) (fun _ => hsin_cd)
    (fun n => hre_sh (hWraw_cd n)) hsin_cd (hre_sh hustar_cd)
    (fun _ _ _ δ hδ => ⟨0, fun _ _ _ _ => by simp [hδ.le]⟩)
    (fun a b _ => hcr a b) p q le_rfl (ε / 2) (half_pos hε)
  obtain ⟨M4, hM4⟩ := iterD_mul_conv (N := p + q) (R := R) (fun _ => hcos_cd)
    (fun n => him_sh (hWraw_cd n)) hcos_cd (him_sh hustar_cd)
    (fun _ _ _ δ hδ => ⟨0, fun _ _ _ _ => by simp [hδ.le]⟩)
    (fun a b _ => hci a b) p q le_rfl (ε / 2) (half_pos hε)
  refine ⟨max (max M1 M2) (max M3 M4), fun n hn z hz => ⟨?_, ?_⟩⟩
  · have hre_eq : ∀ g : ℂ → ℂ, (fun w => (magTrans z₀ g w).re) =
        fun w => Real.cos (φ_t w) * (g (z₀ + w)).re - Real.sin (φ_t w) * (g (z₀ + w)).im :=
      fun g => funext fun w => by dsimp [magTrans]; rw [Complex.mul_re, hexp_re, hexp_im]
    rw [hre_eq (W_raw n), hre_eq ustar,
        iterD_sub p q (hcos_cd.mul (hre_sh (hWraw_cd n))) (hsin_cd.mul (him_sh (hWraw_cd n))),
        iterD_sub p q (hcos_cd.mul (hre_sh hustar_cd)) (hsin_cd.mul (him_sh hustar_cd))]
    have e1 := hM1 n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn) z hz
    have e2 := hM2 n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn) z hz
    rw [show (iterD p q (fun y => Real.cos (φ_t y) * (W_raw n (z₀ + y)).re) z - iterD p q (fun y => Real.sin (φ_t y) * (W_raw n (z₀ + y)).im) z) -
             (iterD p q (fun y => Real.cos (φ_t y) * (ustar (z₀ + y)).re) z - iterD p q (fun y => Real.sin (φ_t y) * (ustar (z₀ + y)).im) z) =
             (iterD p q (fun y => Real.cos (φ_t y) * (W_raw n (z₀ + y)).re) z - iterD p q (fun y => Real.cos (φ_t y) * (ustar (z₀ + y)).re) z) -
             (iterD p q (fun y => Real.sin (φ_t y) * (W_raw n (z₀ + y)).im) z - iterD p q (fun y => Real.sin (φ_t y) * (ustar (z₀ + y)).im) z) by ring]
    exact (abs_sub _ _).trans (by linarith [e1, e2])
  · have him_eq : ∀ g : ℂ → ℂ, (fun w => (magTrans z₀ g w).im) =
        fun w => Real.sin (φ_t w) * (g (z₀ + w)).re + Real.cos (φ_t w) * (g (z₀ + w)).im :=
      fun g => funext fun w => by dsimp [magTrans]; rw [Complex.mul_im, hexp_re, hexp_im]; ring
    rw [him_eq (W_raw n), him_eq ustar,
        iterD_add p q (hsin_cd.mul (hre_sh (hWraw_cd n))) (hcos_cd.mul (him_sh (hWraw_cd n))),
        iterD_add p q (hsin_cd.mul (hre_sh hustar_cd)) (hcos_cd.mul (him_sh hustar_cd))]
    have e3 := hM3 n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn) z hz
    have e4 := hM4 n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn) z hz
    rw [show (iterD p q (fun y => Real.sin (φ_t y) * (W_raw n (z₀ + y)).re) z + iterD p q (fun y => Real.cos (φ_t y) * (W_raw n (z₀ + y)).im) z) -
             (iterD p q (fun y => Real.sin (φ_t y) * (ustar (z₀ + y)).re) z + iterD p q (fun y => Real.cos (φ_t y) * (ustar (z₀ + y)).im) z) =
             (iterD p q (fun y => Real.sin (φ_t y) * (W_raw n (z₀ + y)).re) z - iterD p q (fun y => Real.sin (φ_t y) * (ustar (z₀ + y)).re) z) +
             (iterD p q (fun y => Real.cos (φ_t y) * (W_raw n (z₀ + y)).im) z - iterD p q (fun y => Real.cos (φ_t y) * (ustar (z₀ + y)).im) z) by ring]
    exact (abs_add_le _ _).trans (by linarith [e3, e4])

/-- Full `MV3` theorem: uniform zero-count bound on every interior unit disc of `Ω`. -/
theorem mv3_unit_disc_count {Ω : Set ℂ} (hΩ : SmoothDom Ω) {l u : ℝ}
    (hl : 0 < l) (hlu : l ≤ u) (hu : u < 1) :
    ∃ (D_w : ℝ) (M_c M_0 : ℕ), 10 ≤ D_w ∧ 1 ≤ M_0 ∧
      ∀ (κ b : ℝ) (U : Field) (x₀ : ℂ),
        (M_0 : ℝ) ≤ κ → b ∈ Set.Icc l u →
        GeoMovingDisc.hMin Ω (Real.sqrt 2 * κ) (b * κ ^ 2) U →
        Metric.ball x₀ ((1 + D_w) / Real.sqrt (b * κ ^ 2)) ⊆ Ω →
        ∃ F : Finset ℂ,
          (∀ z : ℂ, z ∈ F ↔ z ∈ Metric.closedBall (0 : ℂ) 1 ∧ U.1 (x₀ + z / (Real.sqrt (b * κ ^ 2) : ℂ)) = 0) ∧
          F.card ≤ M_c := by
  obtain ⟨_, _, D₀, M₀_raw, _, _, hD₀, hM₀_raw, hsubseq⟩ := mv1_exists_subseq_limit hΩ hl hlu hu
  by_contra hno; push Not at hno
  -- Contradiction sequence with `D_w = D₀ + n + 10`, `M_c = n`, `M_0 = ⌈M₀_raw⌉₊ + n + 1`!
  choose κ b U x₀ hκ hb hmin hball hcard using fun n : ℕ =>
    hno (D₀ + (n : ℝ) + 10) n (Nat.ceil M₀_raw + n + 1) (by linarith) (by omega)
  have hκ_ge : ∀ n, M₀_raw ≤ κ n := fun n =>
    le_trans (Nat.le_ceil M₀_raw) (by exact_mod_cast (by omega : Nat.ceil M₀_raw ≤ Nat.ceil M₀_raw + n + 1))
      |> fun h => le_trans h (hκ n)
  have hh_tend : Tendsto (fun n => b n * κ n ^ 2) atTop atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun B => ?_
    obtain ⟨K, hK⟩ := exists_nat_gt (Real.sqrt (max B 0 / l))
    refine ⟨K, fun n hn => ?_⟩
    have hkn : Real.sqrt (max B 0 / l) ≤ κ n :=
      le_trans hK.le (le_trans (by exact_mod_cast (by omega : K ≤ Nat.ceil M₀_raw + n + 1)) (hκ n))
    have hsq : max B 0 / l ≤ κ n ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hkn 2
      rwa [Real.sq_sqrt (div_nonneg (le_max_right B 0) hl.le)] at this
    calc B ≤ max B 0 := le_max_left _ _
      _ = l * (max B 0 / l) := by field_simp [hl.ne']
      _ ≤ b n * κ n ^ 2 := mul_le_mul (hb n).1 hsq (div_nonneg (le_max_right B 0) hl.le)
          (le_trans hl.le (hb n).1)
  have hρ_tend : Tendsto (fun n : ℕ => (n : ℝ) + 11) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hball' : ∀ n, Metric.ball (x₀ n) (((n : ℝ) + 11 + D₀) / Real.sqrt (b n * κ n ^ 2)) ⊆ Ω := fun n => by
    have heq : (n : ℝ) + 11 + D₀ = 1 + (D₀ + (n : ℝ) + 10) := by ring
    rw [heq]; exact hball n
  obtain ⟨φ, bstar, ustar, hφ_mono, hbstar, _, hustar_cd, hustar_bd, hustar_min, hustar_gl, hustar_ne, hconv⟩ :=
    hsubseq κ b U x₀ (fun n => (n : ℝ) + 11) hκ_ge hb hh_tend hmin (fun n => by linarith [Nat.cast_nonneg (α := ℝ) n]) hρ_tend hball'
  -- The zero set of `ustar` in `closedBall 0 1` is finite (compact + discrete)!
  have hz_fin : ({z ∈ Metric.closedBall (0 : ℂ) 1 | ustar z = 0}).Finite := by
    choose r_d hrd_pos hrd using entire_gl_discrete_zeros (lt_of_lt_of_le hl hbstar.1)
      (lt_of_le_of_lt hbstar.2 hu) hustar_min hustar_bd hustar_gl
    have hcl : IsClosed {z ∈ Metric.closedBall (0 : ℂ) 1 | ustar z = 0} :=
      Metric.isClosed_closedBall.inter (isClosed_eq hustar_cd.continuous continuous_const)
    have hcpt := (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset hcl (fun _ h => h.1)
    obtain ⟨T, hT⟩ := hcpt.elim_finite_subcover (fun z : ℂ => Metric.ball z (r_d z))
      (fun _ => Metric.isOpen_ball) (fun z _ => Set.mem_iUnion.mpr ⟨z, Metric.mem_ball_self (hrd_pos z)⟩)
    refine T.finite_toSet.subset fun w hw => ?_
    obtain ⟨z, hzT, hwz⟩ := Set.mem_iUnion₂.mp (hT hw)
    by_cases heq : w = z
    · subst heq; exact Finset.mem_coe.mpr hzT
    · exact absurd hw.2 (hrd z w hwz heq)
  let Z_fin : Finset ℂ := hz_fin.toFinset
  -- For each `z₀ ∈ Z_fin`, apply `mv3_no_cluster` on shifted `W (φ n) (z₀ + ·)` to get `(N_z, r_z, n₀_z)`!
  have hloc_z : ∀ z₀ ∈ Z_fin, ∃ (Nz : ℕ) (rz : ℝ) (n0z : ℕ), 0 < rz ∧
      ∀ n ≥ n0z, ∀ z : Fin Nz → ℂ, Function.Injective z →
        (∀ i, z i ∈ Metric.closedBall z₀ rz) →
        ¬(∀ i, (radGauge (rescaleField (U (φ n)) (x₀ (φ n)) (b (φ n) * κ (φ n) ^ 2))).1 (z i) = 0) := by
    intro z₀ hz₀
    have hz0_u : ustar z₀ = 0 := (hz_fin.mem_toFinset.mp hz₀).2
    have hgl_sh := satisfiesEntireGL_magTrans hustar_gl z₀
    have hmin_sh : IsPlanarLocalMin bstar (magTrans z₀ ustar) :=
      isPlanarLocalMin_magTrans z₀ hustar_min
    have hbd_sh : ∀ z : ℂ, ‖magTrans z₀ ustar z‖ ≤ 1 := fun z => by
      unfold magTrans
      rw [norm_mul, show -Complex.I * (((z₀.re * z.im - z₀.im * z.re) / 2 : ℝ) : ℂ) =
          (((-(z₀.re * z.im - z₀.im * z.re) / 2 : ℝ) : ℂ) * Complex.I) by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul]
      exact hustar_bd _
    let W_raw : ℕ → ℂ → ℂ := fun n => (radGauge (rescaleField (U (φ n)) (x₀ (φ n)) (b (φ n) * κ (φ n) ^ 2))).1
    let Wn : ℕ → ℂ → ℂ := fun n w => magTrans z₀ (W_raw n) w
    have hWraw_cd : ∀ n, ContDiff ℝ sm (W_raw n) := fun n =>
      (okS_radGauge (okS_rescaleField (hmin (φ n)).1 (x₀ (φ n)) (b (φ n) * κ (φ n) ^ 2))).1
    have hWn_cd : ∀ n, ContDiff ℝ sm (Wn n) := fun n => by
      have heq_f : Wn n = fun w =>
          Complex.exp (-Complex.I * (((z₀.re * w.im - z₀.im * w.re) / 2 : ℝ) : ℂ)) * W_raw n (z₀ + w) := rfl
      rw [heq_f]
      have hphase : ContDiff ℝ sm (fun w : ℂ => -Complex.I * (((z₀.re * w.im - z₀.im * w.re) / 2 : ℝ) : ℂ)) :=
        contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
          ((((contDiff_const.mul Complex.imCLM.contDiff).sub (contDiff_const.mul Complex.reCLM.contDiff))).div_const 2))
      exact (Complex.contDiff_exp.comp hphase).mul ((hWraw_cd n).comp (contDiff_const.add contDiff_id))
    have hWn_conv := mv3_magTrans_conv z₀ hWraw_cd hustar_cd fun p q R hR ε hε => by
      obtain ⟨N, hN⟩ := hconv p q R hR ε hε
      exact ⟨N, fun n hn z hz => ⟨(hN n hn z hz).1, (hN n hn z hz).2.1⟩⟩
    obtain ⟨Nz, rz, n0z, hrz, hno_z⟩ := mv3_no_cluster (lt_of_lt_of_le hl hbstar.1)
      (lt_of_le_of_lt hbstar.2 hu) hmin_sh hbd_sh hgl_sh
      (by unfold magTrans; simp [hz0_u]) Wn hWn_cd hWn_conv
    refine ⟨Nz, rz, n0z, hrz, fun n hn z hinj hzb hz0 => hno_z n hn (fun i => z i - z₀)
      (fun i j hij => hinj (by linear_combination hij))
      (fun i => by simpa [Metric.mem_closedBall, dist_eq_norm] using hzb i)
      (fun i => by dsimp only [Wn, magTrans, W_raw]; rw [show z₀ + (z i - z₀) = z i by ring, hz0 i, mul_zero])⟩
  choose Nz rz n0z hrz_pos hno_z using fun z : Z_fin => hloc_z z.1 z.2
  -- Outside `⋃_{z₀ ∈ Z_fin} ball z₀ (rz z₀)`, `‖ustar‖` has a positive minimum, so eventually `W (φ n) ≠ 0`!
  let K_out : Set ℂ := Metric.closedBall (0 : ℂ) 1 \ ⋃ z : Z_fin, Metric.ball z.1 (rz z)
  have hKout_cpt : IsCompact K_out :=
    (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
      (Metric.isClosed_closedBall.sdiff (isOpen_iUnion fun _ => Metric.isOpen_ball)) Set.sdiff_subset
  have hmin_out : ∃ c_out : ℝ, 0 < c_out ∧ ∀ w ∈ K_out, c_out ≤ ‖ustar w‖ := by
    by_cases hem : K_out.Nonempty
    · obtain ⟨w₀, hw₀, hmin_w⟩ := hKout_cpt.exists_isMinOn hem (continuous_norm.comp hustar_cd.continuous).continuousOn
      have hpos : 0 < ‖ustar w₀‖ := norm_pos_iff.mpr fun h0 => by
        have hm : w₀ ∈ Z_fin := hz_fin.mem_toFinset.mpr ⟨hw₀.1, h0⟩
        exact hw₀.2 (Set.mem_iUnion.mpr ⟨⟨w₀, hm⟩, Metric.mem_ball_self (hrz_pos ⟨w₀, hm⟩)⟩)
      exact ⟨‖ustar w₀‖, hpos, fun w hw => hmin_w hw⟩
    · exact ⟨1, one_pos, fun w hw => absurd ⟨w, hw⟩ hem⟩
  obtain ⟨c_out, hcout_pos, hcout⟩ := hmin_out
  obtain ⟨N_out, hNout⟩ := hconv 0 0 1 one_pos (c_out / 4) (by positivity)
  set N_tot : ℕ := max N_out (Finset.univ.sup n0z)
  set M_tot : ℕ := ∑ z : Z_fin, Nz z
  -- Choose `k` large so `N_tot ≤ k` and `M_tot < φ k`!
  set k := max N_tot (M_tot + 1)
  have hk_ge_out : N_out ≤ k := le_trans (le_max_left _ _) (le_max_left _ _)
  have hk_phi : M_tot < φ k := lt_of_lt_of_le (by omega : M_tot < k) (hφ_mono.id_le k)
  have hF_fail := hcard (φ k)
  -- Every zero of `W (φ k)` in `closedBall 0 1` lies in some `closedBall z.1 (rz z)`,
  -- and each `closedBall z.1 (rz z)` contains `< Nz z` zeros!
  have hzero_cover : ∀ w ∈ Metric.closedBall (0 : ℂ) 1,
      (U (φ k)).1 (x₀ (φ k) + w / (Real.sqrt (b (φ k) * κ (φ k) ^ 2) : ℂ)) = 0 →
      ∃ z : Z_fin, w ∈ Metric.closedBall z.1 (rz z) := fun w hw hw0 => by
    have hW0 : (radGauge (rescaleField (U (φ k)) (x₀ (φ k)) (b (φ k) * κ (φ k) ^ 2))).1 w = 0 := by
      simp [radGauge, rescaleField, hw0]
    by_contra hno_c; push Not at hno_c
    have hw_out : w ∈ K_out := ⟨hw, fun hm => by
      obtain ⟨z, hz⟩ := Set.mem_iUnion.mp hm
      exact absurd (Metric.ball_subset_closedBall hz) (not_le.mpr (by simpa [Metric.mem_closedBall] using hno_c z))⟩
    obtain ⟨hr, hi, _, _⟩ := hNout k hk_ge_out w hw
    change |((radGauge (rescaleField (U (φ k)) (x₀ (φ k)) (b (φ k) * κ (φ k) ^ 2))).1 w).re - (ustar w).re| ≤ c_out / 4 at hr
    change |((radGauge (rescaleField (U (φ k)) (x₀ (φ k)) (b (φ k) * κ (φ k) ^ 2))).1 w).im - (ustar w).im| ≤ c_out / 4 at hi
    rw [hW0, Complex.zero_re, zero_sub, abs_neg] at hr
    rw [hW0, Complex.zero_im, zero_sub, abs_neg] at hi
    have hle : ‖ustar w‖ ≤ |(ustar w).re| + |(ustar w).im| := Complex.norm_le_abs_re_add_abs_im _
    linarith [hcout w hw_out]
  -- Prove `{w ∈ closedBall 0 1 | W (φ k) w = 0}` is finite of card `≤ M_tot ≤ φ k`!
  have hfin_ball : ∀ z : Z_fin,
      ({w ∈ Metric.closedBall z.1 (rz z) | (radGauge (rescaleField (U (φ k)) (x₀ (φ k)) (b (φ k) * κ (φ k) ^ 2))).1 w = 0}).Finite ∧
      ({w ∈ Metric.closedBall z.1 (rz z) | (radGauge (rescaleField (U (φ k)) (x₀ (φ k)) (b (φ k) * κ (φ k) ^ 2))).1 w = 0}).ncard < Nz z := by
    intro z
    have hno' := hno_z z k (le_trans (Finset.le_sup (Finset.mem_univ z)) (le_trans (le_max_right _ _) (le_max_left _ _)))
    let S_z := {w ∈ Metric.closedBall z.1 (rz z) | (radGauge (rescaleField (U (φ k)) (x₀ (φ k)) (b (φ k) * κ (φ k) ^ 2))).1 w = 0}
    have hfin : S_z.Finite := by
      by_contra hinf
      obtain ⟨F, hF_sub, hF_card⟩ := Set.Infinite.exists_subset_card_eq hinf (Nz z)
      let e := F.equivFinOfCardEq hF_card
      exact hno' (fun i => (e.symm i).1)
        (fun i j hij => e.symm.injective (Subtype.ext hij))
        (fun i => (hF_sub (e.symm i).2).1)
        (fun i => (hF_sub (e.symm i).2).2)
    refine ⟨hfin, ?_⟩
    by_contra hge; push Not at hge
    have hcard_ge : Nz z ≤ hfin.toFinset.card := by rwa [← Set.ncard_eq_toFinset_card S_z hfin]
    obtain ⟨F, hF_sub, hF_card⟩ := Finset.exists_subset_card_eq hcard_ge
    let e := F.equivFinOfCardEq hF_card
    exact hno' (fun i => (e.symm i).1)
      (fun i j hij => e.symm.injective (Subtype.ext hij))
      (fun i => (hfin.mem_toFinset.mp (hF_sub (e.symm i).2)).1)
      (fun i => (hfin.mem_toFinset.mp (hF_sub (e.symm i).2)).2)
  let S_all := {w ∈ Metric.closedBall (0 : ℂ) 1 | (U (φ k)).1 (x₀ (φ k) + w / (Real.sqrt (b (φ k) * κ (φ k) ^ 2) : ℂ)) = 0}
  have hS_sub : S_all ⊆ ⋃ z : Z_fin, {w ∈ Metric.closedBall z.1 (rz z) |
      (radGauge (rescaleField (U (φ k)) (x₀ (φ k)) (b (φ k) * κ (φ k) ^ 2))).1 w = 0} := fun w ⟨hw, hw0⟩ => by
    obtain ⟨z, hzw⟩ := hzero_cover w hw hw0
    exact Set.mem_iUnion.mpr ⟨z, hzw, by simp [radGauge, rescaleField, hw0]⟩
  have hS_fin : S_all.Finite := (Set.finite_iUnion fun z => (hfin_ball z).1).subset hS_sub
  have hcard_le : hS_fin.toFinset.card ≤ φ k := by
    rw [← Set.ncard_eq_toFinset_card S_all hS_fin]
    calc S_all.ncard
        ≤ (⋃ z : Z_fin, {w ∈ Metric.closedBall z.1 (rz z) |
            (radGauge (rescaleField (U (φ k)) (x₀ (φ k)) (b (φ k) * κ (φ k) ^ 2))).1 w = 0}).ncard :=
          Set.ncard_le_ncard hS_sub (Set.finite_iUnion fun z => (hfin_ball z).1)
      _ ≤ ∑ z : Z_fin, ({w ∈ Metric.closedBall z.1 (rz z) |
            (radGauge (rescaleField (U (φ k)) (x₀ (φ k)) (b (φ k) * κ (φ k) ^ 2))).1 w = 0}).ncard := by
          classical
          let F_set : Z_fin → Set ℂ := fun z => {w ∈ Metric.closedBall z.1 (rz z) |
            (radGauge (rescaleField (U (φ k)) (x₀ (φ k)) (b (φ k) * κ (φ k) ^ 2))).1 w = 0}
          suffices ∀ S : Finset Z_fin, (⋃ z ∈ S, F_set z).ncard ≤ ∑ z ∈ S, (F_set z).ncard by
            simpa [F_set] using this Finset.univ
          intro S; induction S using Finset.induction_on with
          | empty => simp
          | insert a t ha ih =>
            rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
            exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
      _ ≤ ∑ z : Z_fin, Nz z := Finset.sum_le_sum fun z _ => (hfin_ball z).2.le
      _ = M_tot := rfl
      _ ≤ φ k := hk_phi.le
  exact not_le_of_gt (hF_fail hS_fin.toFinset fun w => hS_fin.mem_toFinset) hcard_le

end GeoMV1
