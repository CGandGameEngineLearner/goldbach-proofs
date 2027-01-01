import Mathlib
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.MP2Sobolev

open MeasureTheory Filter Topology

namespace GeoMovingDisc

private lemma deriv_eq_zero_on_Icc {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : Continuous (deriv f)) (hz : ∀ t ∈ Set.Icc a b, f t = 0) :
    ∀ t ∈ Set.Icc a b, deriv f t = 0 := fun t ht => by
  have hioo : ∀ s ∈ Set.Ioo a b, deriv f s = 0 := fun s hs =>
    Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) fun r hr => hz r ⟨hr.1.le, hr.2.le⟩)
      |>.trans (deriv_const s 0)
  rcases eq_or_lt_of_le ht.1 with h1 | h1
  · rw [← h1]
    exact tendsto_nhds_unique (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT hab) fun s hs => (hioo s hs).symm))
  · rcases eq_or_lt_of_le ht.2 with h2 | h2
    · rw [h2]
      exact tendsto_nhds_unique (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsLT hab) fun s hs => (hioo s hs).symm))
    · exact hioo t ⟨h1, h2⟩

private lemma c3_deriv_pack {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ (3 : ℕ) u) :
    let ux : ℝ × ℝ → ℝ := fun p => deriv (fun t => u (t, p.2)) p.1
    let uy : ℝ × ℝ → ℝ := fun p => deriv (fun q => u (p.1, q)) p.2
    let uxx : ℝ × ℝ → ℝ := fun p => deriv (fun s => ux (s, p.2)) p.1
    let uyy : ℝ × ℝ → ℝ := fun p => deriv (fun r => uy (p.1, r)) p.2
    let uxy : ℝ × ℝ → ℝ := fun p => deriv (fun r => ux (p.1, r)) p.2
    let uyx : ℝ × ℝ → ℝ := fun p => deriv (fun s => uy (s, p.2)) p.1
    let uxyy : ℝ × ℝ → ℝ := fun p => deriv (fun r => uxy (p.1, r)) p.2
    ContDiff ℝ (2 : ℕ) ux ∧ ContDiff ℝ (2 : ℕ) uy ∧
    ContDiff ℝ (1 : ℕ) uxx ∧ ContDiff ℝ (1 : ℕ) uxy ∧ ContDiff ℝ (1 : ℕ) uyy ∧
    Continuous uxyy ∧
    (∀ p, uxx p = fderiv ℝ ux p (1, 0)) ∧ (∀ p, uxy p = fderiv ℝ ux p (0, 1)) ∧
    (∀ p, uxy p = uyx p) ∧ (∀ p, deriv (fun s => uyy (s, p.2)) p.1 = uxyy p) := by
  intro ux uy uxx uyy uxy uyx uxyy
  have h2_le : (2 : WithTop ℕ∞) ≤ (3 : ℕ) := by norm_cast
  have hfd_c : ContDiff ℝ (2 : ℕ) (fderiv ℝ u) := hu.fderiv_right (by norm_cast : ((2 : ℕ) : WithTop ℕ∞) + 1 ≤ (3 : ℕ))
  have hux_eq : ∀ p, ux p = fderiv ℝ u p (1, 0) := fun p =>
    ((hu.differentiable (by norm_cast) p).hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
  have huy_eq : ∀ p, uy p = fderiv ℝ u p (0, 1) := fun p =>
    ((hu.differentiable (by norm_cast) p).hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv
  have hux_cd : ContDiff ℝ (2 : ℕ) ux := by
    rw [show ux = fun p => fderiv ℝ u p (1, 0) from funext hux_eq]
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp hfd_c
  have huy_cd : ContDiff ℝ (2 : ℕ) uy := by
    rw [show uy = fun p => fderiv ℝ u p (0, 1) from funext huy_eq]
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp hfd_c
  have huxx_eq : ∀ p, uxx p = fderiv ℝ ux p (1, 0) := fun p => by
    have hd := ((hux_cd.differentiable (by norm_cast) p).hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
    change deriv (fun s => ux (s, p.2)) p.1 = fderiv ℝ ux p (1, 0) at hd; exact hd
  have huxy_eq : ∀ p, uxy p = fderiv ℝ ux p (0, 1) := fun p => by
    have hd := ((hux_cd.differentiable (by norm_cast) p).hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv
    change deriv (fun r => ux (p.1, r)) p.2 = fderiv ℝ ux p (0, 1) at hd; exact hd
  have huyx_eq : ∀ p, uyx p = fderiv ℝ uy p (1, 0) := fun p => by
    have hd := ((huy_cd.differentiable (by norm_cast) p).hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
    change deriv (fun s => uy (s, p.2)) p.1 = fderiv ℝ uy p (1, 0) at hd; exact hd
  have huyy_eq : ∀ p, uyy p = fderiv ℝ uy p (0, 1) := fun p => by
    have hd := ((huy_cd.differentiable (by norm_cast) p).hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv
    change deriv (fun r => uy (p.1, r)) p.2 = fderiv ℝ uy p (0, 1) at hd; exact hd
  have hux_fd1 : ContDiff ℝ (1 : ℕ) (fderiv ℝ ux) := hux_cd.fderiv_right (by norm_cast : ((1 : ℕ) : WithTop ℕ∞) + 1 ≤ (2 : ℕ))
  have huy_fd1 : ContDiff ℝ (1 : ℕ) (fderiv ℝ uy) := huy_cd.fderiv_right (by norm_cast : ((1 : ℕ) : WithTop ℕ∞) + 1 ≤ (2 : ℕ))
  have huxx_cd : ContDiff ℝ (1 : ℕ) uxx := by
    rw [show uxx = fun p => fderiv ℝ ux p (1, 0) from funext huxx_eq]
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp hux_fd1
  have huxy_cd : ContDiff ℝ (1 : ℕ) uxy := by
    rw [show uxy = fun p => fderiv ℝ ux p (0, 1) from funext huxy_eq]
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp hux_fd1
  have huyy_cd : ContDiff ℝ (1 : ℕ) uyy := by
    rw [show uyy = fun p => fderiv ℝ uy p (0, 1) from funext huyy_eq]
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp huy_fd1
  have hschwarz : ∀ p, uxy p = uyx p := fun p => by
    have hsym := (hu.contDiffAt (x := p) |>.of_le h2_le).isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])
    have h1 : uxy p = fderiv ℝ (fderiv ℝ u) p (0, 1) (1, 0) := by
      rw [huxy_eq, show ux = (⇑(ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))) ∘ fderiv ℝ u) from funext hux_eq]
      have := ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp p
        (hfd_c.differentiable (by norm_cast) p).hasFDerivAt).fderiv
      rw [this]; rfl
    have h2 : uyx p = fderiv ℝ (fderiv ℝ u) p (1, 0) (0, 1) := by
      rw [huyx_eq, show uy = (⇑(ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))) ∘ fderiv ℝ u) from funext huy_eq]
      have := ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp p
        (hfd_c.differentiable (by norm_cast) p).hasFDerivAt).fderiv
      rw [this]; rfl
    rw [h1, h2]; exact hsym.eq (0, 1) (1, 0)
  have huxyy_eq : ∀ p, deriv (fun s => uyy (s, p.2)) p.1 = uxyy p := fun p => by
    have hsym2 := (huy_cd.contDiffAt (x := p)).isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; norm_cast)
    have h1 : deriv (fun s => uyy (s, p.2)) p.1 = fderiv ℝ (fderiv ℝ uy) p (1, 0) (0, 1) := by
      have hfd := ((huyy_cd.differentiable (by norm_cast) p).hasFDerivAt.comp_hasDerivAt p.1
        ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
      change deriv (fun s => uyy (s, p.2)) p.1 = fderiv ℝ uyy p (1, 0) at hfd
      rw [hfd, show uyy = (⇑(ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))) ∘ fderiv ℝ uy) from funext huyy_eq]
      have := ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp p
        (huy_fd1.differentiable (by norm_cast) p).hasFDerivAt).fderiv
      rw [this]; rfl
    have h2 : uxyy p = fderiv ℝ (fderiv ℝ uy) p (0, 1) (1, 0) := by
      have huxy_eq' : uxy = (⇑(ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))) ∘ fderiv ℝ uy) :=
        funext fun q => by rw [hschwarz q, huyx_eq q]; rfl
      have hfd := ((huxy_cd.differentiable (by norm_cast) p).hasFDerivAt.comp_hasDerivAt p.2
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv
      change uxyy p = fderiv ℝ uxy p (0, 1) at hfd
      rw [hfd, huxy_eq']
      have := ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp p
        (huy_fd1.differentiable (by norm_cast) p).hasFDerivAt).fderiv
      rw [this]; rfl
    rw [h1, h2]; exact hsym2.eq (1, 0) (0, 1)
  have huxyy_c : Continuous uxyy := by
    have heq : uxyy = fun p => fderiv ℝ uxy p (0, 1) := funext fun p => by
      have hd := ((huxy_cd.differentiable (by norm_cast) p).hasFDerivAt.comp_hasDerivAt p.2
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv
      change uxyy p = fderiv ℝ uxy p (0, 1) at hd; exact hd
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp
      (huxy_cd.continuous_fderiv (by norm_cast))
  exact ⟨hux_cd, huy_cd, huxx_cd, huxy_cd, huyy_cd, huxyy_c, huxx_eq, huxy_eq, hschwarz, huxyy_eq⟩

private lemma rect_ibp_x_step {a b d : ℝ} (hab : a ≤ b) (hd_lt : 0 < d)
    {ux uxx uyy uxyy : ℝ × ℝ → ℝ}
    (hux_cd : ContDiff ℝ (2 : ℕ) ux) (huxx_c : Continuous uxx) (huyy_cd : ContDiff ℝ (1 : ℕ) uyy)
    (huxyy_c : Continuous uxyy)
    (huxx_eq : ∀ p, uxx p = fderiv ℝ ux p (1, 0))
    (huxyy_eq : ∀ p, deriv (fun s => uyy (s, p.2)) p.1 = uxyy p)
    (hba_0 : ∀ y ∈ Set.Icc (0 : ℝ) d, uyy (a, y) = 0 ∧ uyy (b, y) = 0)
    {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) d) :
    ∫ x in a..b, uxx (x, y) * uyy (x, y) = -∫ x in a..b, ux (x, y) * uxyy (x, y) := by
  have _ := hab; have _ := hd_lt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => ux (x, y) * uyy (x, y))
    (f' := fun x => uxx (x, y) * uyy (x, y) + ux (x, y) * uxyy (x, y)) (a := a) (b := b) (fun x _ => by
      have h1 : HasDerivAt (fun s => ux (s, y)) (uxx (x, y)) x := by
        have hc := (hux_cd.differentiable (by norm_cast) (x, y)).hasFDerivAt.comp_hasDerivAt x
          ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
        change HasDerivAt (fun s => ux (s, y)) _ x at hc
        exact hc.congr_deriv (huxx_eq (x, y)).symm
      have h2 : HasDerivAt (fun s => uyy (s, y)) (uxyy (x, y)) x := by
        have hc := (huyy_cd.differentiable (by norm_cast) (x, y)).hasFDerivAt.comp_hasDerivAt x
          ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
        change HasDerivAt (fun s => uyy (s, y)) _ x at hc
        have hd := hc.deriv; rw [huxyy_eq (x, y)] at hd
        exact hc.congr_deriv hd.symm
      exact h1.mul h2)
    ((((huxx_c.mul huyy_cd.continuous).add (hux_cd.continuous.mul huxyy_c)).comp
      (continuous_id.prodMk continuous_const)).intervalIntegrable (μ := volume) a b)
  have hadd := intervalIntegral.integral_add (μ := volume)
    (f := fun x => uxx (x, y) * uyy (x, y)) (g := fun x => ux (x, y) * uxyy (x, y))
    (((huxx_c.mul huyy_cd.continuous).comp (continuous_id.prodMk continuous_const)).intervalIntegrable (μ := volume) a b)
    (((hux_cd.continuous.mul huxyy_c).comp (continuous_id.prodMk continuous_const)).intervalIntegrable (μ := volume) a b)
  rw [(hba_0 y hy).1, (hba_0 y hy).2, mul_zero, mul_zero, sub_self, hadd] at hftc
  linarith only [hftc]

private lemma rect_ibp_y_step {d : ℝ}
    {ux uxy uxyy : ℝ × ℝ → ℝ}
    (hux_cd : ContDiff ℝ (2 : ℕ) ux) (huxy_cd : ContDiff ℝ (1 : ℕ) uxy) (huxyy_c : Continuous uxyy)
    (huxy_eq : ∀ p, uxy p = fderiv ℝ ux p (0, 1))
    (huxyy_eq : ∀ p, uxyy p = deriv (fun r => uxy (p.1, r)) p.2)
    {x : ℝ} (hux_d : ux (x, d) = 0) (huxy_0 : uxy (x, 0) = 0) :
    -∫ y in (0 : ℝ)..d, ux (x, y) * uxyy (x, y) = ∫ y in (0 : ℝ)..d, uxy (x, y) ^ 2 := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => ux (x, y) * uxy (x, y))
    (f' := fun y => uxy (x, y) ^ 2 + ux (x, y) * uxyy (x, y)) (a := 0) (b := d) (fun y _ => by
      have h1 : HasDerivAt (fun r => ux (x, r)) (uxy (x, y)) y := by
        have hc := (hux_cd.differentiable (by norm_cast) (x, y)).hasFDerivAt.comp_hasDerivAt y
          ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
        change HasDerivAt (fun r => ux (x, r)) _ y at hc
        exact hc.congr_deriv (huxy_eq (x, y)).symm
      have h2 : HasDerivAt (fun r => uxy (x, r)) (uxyy (x, y)) y := by
        have hc := (huxy_cd.differentiable (by norm_cast) (x, y)).hasFDerivAt.comp_hasDerivAt y
          ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
        change HasDerivAt (fun r => uxy (x, r)) _ y at hc
        have hd := hc.deriv; rw [← huxyy_eq (x, y)] at hd
        exact hc.congr_deriv hd.symm
      exact (h1.mul h2).congr_deriv (by ring))
    ((((huxy_cd.continuous.pow 2).add (hux_cd.continuous.mul huxyy_c)).comp
      (continuous_const.prodMk continuous_id)).intervalIntegrable (μ := volume) 0 d)
  have hadd := intervalIntegral.integral_add (μ := volume)
    (f := fun y => uxy (x, y) ^ 2) (g := fun y => ux (x, y) * uxyy (x, y))
    (((huxy_cd.continuous.pow 2).comp (continuous_const.prodMk continuous_id)).intervalIntegrable (μ := volume) 0 d)
    (((hux_cd.continuous.mul huxyy_c).comp (continuous_const.prodMk continuous_id)).intervalIntegrable (μ := volume) 0 d)
  rw [hux_d, zero_mul, huxy_0, mul_zero, sub_self, hadd] at hftc
  linarith only [hftc]

private lemma rect_neumann_ibp_mixed_aux {a b d : ℝ} (hab : a ≤ b) (hd : 0 ≤ d)
    {u ux uy uxx uyy uxy uxyy : ℝ × ℝ → ℝ}
    (hux_cd : ContDiff ℝ (2 : ℕ) ux) (huy_cd : ContDiff ℝ (1 : ℕ) uy)
    (huxx_c : Continuous uxx) (huxy_cd : ContDiff ℝ (1 : ℕ) uxy)
    (huyy_cd : ContDiff ℝ (1 : ℕ) uyy)
    (huxyy_c : Continuous uxyy)
    (huxx_eq : ∀ p, uxx p = fderiv ℝ ux p (1, 0))
    (huxy_eq : ∀ p, uxy p = fderiv ℝ ux p (0, 1))
    (hschwarz : ∀ p, uxy p = deriv (fun s => uy (s, p.2)) p.1)
    (huyy_x_eq : ∀ p, deriv (fun s => uyy (s, p.2)) p.1 = uxyy p)
    (huxyy_eq : ∀ p, uxyy p = deriv (fun r => uxy (p.1, r)) p.2)
    (hux_eq : ∀ p, ux p = deriv (fun t => u (t, p.2)) p.1)
    (huy_eq : ∀ p, uy p = deriv (fun q => u (p.1, q)) p.2)
    (huyy_def : ∀ p, uyy p = deriv (fun r => uy (p.1, r)) p.2)
    (hbx_a : ∀ y ∈ Set.Icc (0 : ℝ) d, u (a, y) = 0)
    (hbx_b : ∀ y ∈ Set.Icc (0 : ℝ) d, u (b, y) = 0)
    (hby_d : ∀ x ∈ Set.Icc a b, u (x, d) = 0)
    (hneu : ∀ x ∈ Set.Icc a b, uy (x, 0) = 0) :
    ∫ x in a..b, ∫ y in (0 : ℝ)..d, uxx (x, y) * uyy (x, y) =
    ∫ x in a..b, ∫ y in (0 : ℝ)..d, uxy (x, y) ^ 2 := by
  by_cases hab0 : a = b
  · subst hab0; simp
  by_cases hd0 : d = 0
  · subst hd0; simp
  have hd_lt : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
  have hab_lt : a < b := lt_of_le_of_ne hab hab0
  have hba_0 : ∀ y ∈ Set.Icc (0 : ℝ) d, uyy (a, y) = 0 ∧ uyy (b, y) = 0 := fun y hy => by
    constructor
    · have hc1 : Continuous (fun q => deriv (fun r => u (a, r)) q) := by
        have : (fun q => deriv (fun r => u (a, r)) q) = fun q => uy (a, q) := funext fun q => (huy_eq (a, q)).symm
        rw [this]; exact huy_cd.continuous.comp (continuous_const.prodMk continuous_id)
      have h1 : ∀ r ∈ Set.Icc (0 : ℝ) d, uy (a, r) = 0 := fun r hr => by
        rw [huy_eq]; exact deriv_eq_zero_on_Icc hd_lt hc1 hbx_a r hr
      have hc2 : Continuous (deriv (fun r => uy (a, r))) := by
        have : deriv (fun r => uy (a, r)) = fun r => uyy (a, r) := funext fun r => (huyy_def (a, r)).symm
        rw [this]; exact huyy_cd.continuous.comp (continuous_const.prodMk continuous_id)
      rw [huyy_def]; exact deriv_eq_zero_on_Icc hd_lt hc2 h1 y hy
    · have hc1 : Continuous (fun q => deriv (fun r => u (b, r)) q) := by
        have : (fun q => deriv (fun r => u (b, r)) q) = fun q => uy (b, q) := funext fun q => (huy_eq (b, q)).symm
        rw [this]; exact huy_cd.continuous.comp (continuous_const.prodMk continuous_id)
      have h1 : ∀ r ∈ Set.Icc (0 : ℝ) d, uy (b, r) = 0 := fun r hr => by
        rw [huy_eq]; exact deriv_eq_zero_on_Icc hd_lt hc1 hbx_b r hr
      have hc2 : Continuous (deriv (fun r => uy (b, r))) := by
        have : deriv (fun r => uy (b, r)) = fun r => uyy (b, r) := funext fun r => (huyy_def (b, r)).symm
        rw [this]; exact huyy_cd.continuous.comp (continuous_const.prodMk continuous_id)
      rw [huyy_def]; exact deriv_eq_zero_on_Icc hd_lt hc2 h1 y hy
  have hux_d : ∀ x ∈ Set.Icc a b, ux (x, d) = 0 := fun x hx => by
    rw [hux_eq]
    have hc : Continuous (fun s => deriv (fun t => u (t, d)) s) := by
      have : (fun s => deriv (fun t => u (t, d)) s) = fun s => ux (s, d) := funext fun s => (hux_eq (s, d)).symm
      rw [this]; exact hux_cd.continuous.comp (continuous_id.prodMk continuous_const)
    exact deriv_eq_zero_on_Icc hab_lt hc hby_d x hx
  have huxy_0 : ∀ x ∈ Set.Icc a b, uxy (x, 0) = 0 := fun x hx => by
    rw [hschwarz (x, 0)]
    have hc : Continuous (fun s => deriv (fun s' => uy (s', 0)) s) := by
      have : (fun s => deriv (fun s' => uy (s', 0)) s) = fun s => uxy (s, 0) := funext fun s => (hschwarz (s, 0)).symm
      rw [this]; exact huxy_cd.continuous.comp (continuous_id.prodMk continuous_const)
    exact deriv_eq_zero_on_Icc hab_lt hc hneu x hx
  have hswap1 : ∫ x in a..b, ∫ y in (0 : ℝ)..d, uxx (x, y) * uyy (x, y) =
      ∫ y in (0 : ℝ)..d, ∫ x in a..b, uxx (x, y) * uyy (x, y) := by
    simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hd]
    exact integral_integral_swap (f := fun x y => uxx (x, y) * uyy (x, y)) (by
      rw [Measure.prod_restrict]
      exact ((huxx_c.mul huyy_cd.continuous).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self))
  have hswap2 : ∫ y in (0 : ℝ)..d, (-∫ x in a..b, ux (x, y) * uxyy (x, y)) =
      -∫ x in a..b, ∫ y in (0 : ℝ)..d, ux (x, y) * uxyy (x, y) := by
    rw [intervalIntegral.integral_neg (μ := volume)]; congr 1
    simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hd]
    exact integral_integral_swap (f := fun y x => ux (x, y) * uxyy (x, y)) (by
      rw [Measure.prod_restrict]
      have hsw : Continuous (fun p : ℝ × ℝ => ux (p.2, p.1) * uxyy (p.2, p.1)) :=
        (hux_cd.continuous.comp continuous_swap).mul (huxyy_c.comp continuous_swap)
      exact (hsw.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self))
  have hstep1 : ∫ y in (0 : ℝ)..d, ∫ x in a..b, uxx (x, y) * uyy (x, y) =
      ∫ y in (0 : ℝ)..d, (-∫ x in a..b, ux (x, y) * uxyy (x, y)) :=
    intervalIntegral.integral_congr (μ := volume) fun y hy =>
      rect_ibp_x_step hab hd_lt hux_cd huxx_c huyy_cd huxyy_c huxx_eq huyy_x_eq hba_0 (by rwa [Set.uIcc_of_le hd] at hy)
  have hstep2 : -∫ x in a..b, ∫ y in (0 : ℝ)..d, ux (x, y) * uxyy (x, y) =
      ∫ x in a..b, ∫ y in (0 : ℝ)..d, uxy (x, y) ^ 2 := by
    rw [← intervalIntegral.integral_neg (μ := volume)]
    exact intervalIntegral.integral_congr (μ := volume) fun x hx =>
      rect_ibp_y_step hux_cd huxy_cd huxyy_c huxy_eq huxyy_eq
        (hux_d x (by rwa [Set.uIcc_of_le hab] at hx)) (huxy_0 x (by rwa [Set.uIcc_of_le hab] at hx))
  rw [hswap1, hstep1, hswap2, hstep2]

/-- Fundamental integration by parts on a rectangle `[a, b] × [0, d]` for the mixed term
    `∫ (∂_x² u) (∂_y² u) = ∫ (∂_x ∂_y u)²` when `u = 0` on `x ∈ {a, b}`, `y = d`,
    and `∂_y u(x, 0) = 0` for all `x ∈ [a, b]`! -/
lemma rect_neumann_ibp_mixed {a b d : ℝ} (hab : a ≤ b) (hd : 0 ≤ d)
    {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ (3 : ℕ) u)
    (hbx_a : ∀ y ∈ Set.Icc (0 : ℝ) d, u (a, y) = 0)
    (hbx_b : ∀ y ∈ Set.Icc (0 : ℝ) d, u (b, y) = 0)
    (hby_d : ∀ x ∈ Set.Icc a b, u (x, d) = 0)
    (hneu : ∀ x ∈ Set.Icc a b, deriv (fun y => u (x, y)) 0 = 0) :
    ∫ x in a..b, ∫ y in (0 : ℝ)..d,
      deriv (fun s => deriv (fun t => u (t, y)) s) x *
      deriv (fun r => deriv (fun q => u (x, q)) r) y =
    ∫ x in a..b, ∫ y in (0 : ℝ)..d,
      deriv (fun r => deriv (fun t => u (t, r)) x) y ^ 2 := by
  obtain ⟨hux_cd, huy_cd, huxx_cd, huxy_cd, huyy_cd, huxyy_c, huxx_eq, huxy_eq, hschwarz, huyy_x_eq⟩ := c3_deriv_pack hu
  exact @rect_neumann_ibp_mixed_aux a b d hab hd u
    (fun p => deriv (fun t => u (t, p.2)) p.1)
    (fun p => deriv (fun q => u (p.1, q)) p.2)
    (fun p => deriv (fun s => deriv (fun t => u (t, p.2)) s) p.1)
    (fun p => deriv (fun r => deriv (fun q => u (p.1, q)) r) p.2)
    (fun p => deriv (fun r => deriv (fun t => u (t, r)) p.1) p.2)
    (fun p => deriv (fun r => deriv (fun r' => deriv (fun t => u (t, r')) p.1) r) p.2)
    hux_cd (huy_cd.of_le (by norm_cast)) huxx_cd.continuous huxy_cd huyy_cd huxyy_c
    huxx_eq huxy_eq hschwarz huyy_x_eq (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    hbx_a hbx_b hby_d hneu

end GeoMovingDisc
