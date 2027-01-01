import Mathlib
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.Defs
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.Carleman

open MeasureTheory Filter Topology

namespace GeoFreeBdy
namespace Carleman

noncomputable def dt (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun s : ℝ => f (s, p.2)) p.1
noncomputable def dθ (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun s : ℝ => f (p.1, s)) p.2

lemma dt_eq_fderiv {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    dt f p = fderiv ℝ f p (1, 0) := by
  unfold dt
  have hlin : HasDerivAt (fun s : ℝ => (s, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact (hf.hasFDerivAt.comp_hasDerivAt p.1 hlin).deriv

lemma dθ_eq_fderiv {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    dθ f p = fderiv ℝ f p (0, 1) := by
  unfold dθ
  have hlin : HasDerivAt (fun s : ℝ => (p.1, s)) ((0 : ℝ), (1 : ℝ)) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact (hf.hasFDerivAt.comp_hasDerivAt p.2 hlin).deriv

lemma contDiff_dt {f : ℝ × ℝ → ℝ} {n : WithTop ℕ∞} (hf : ContDiff ℝ (n + 1) f) :
    ContDiff ℝ n (dt f) := by
  have heq : dt f = fun p => fderiv ℝ f p (1, 0) :=
    funext fun p => dt_eq_fderiv (hf.differentiable (by
      intro h; have := congrArg (· = 0) h; simp [add_eq_zero] at this) p)
  rw [heq]; exact (hf.fderiv_right le_rfl).clm_apply contDiff_const

lemma contDiff_dθ {f : ℝ × ℝ → ℝ} {n : WithTop ℕ∞} (hf : ContDiff ℝ (n + 1) f) :
    ContDiff ℝ n (dθ f) := by
  have heq : dθ f = fun p => fderiv ℝ f p (0, 1) :=
    funext fun p => dθ_eq_fderiv (hf.differentiable (by
      intro h; have := congrArg (· = 0) h; simp [add_eq_zero] at this) p)
  rw [heq]; exact (hf.fderiv_right le_rfl).clm_apply contDiff_const

lemma dt_dθ_comm {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) (p : ℝ × ℝ) :
    dt (dθ f) p = dθ (dt f) p := by
  have hsymm : IsSymmSndFDerivAt ℝ f p :=
    (hf.contDiffAt (x := p)).isSymmSndFDerivAt (by norm_num)
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have h1 : dt (dθ f) p = fderiv ℝ (fun q => fderiv ℝ f q (0, 1)) p (1, 0) := by
    have heq : dθ f = fun q => fderiv ℝ f q (0, 1) := funext fun q =>
      dθ_eq_fderiv (hf.differentiable two_ne_zero q)
    rw [heq]
    exact dt_eq_fderiv (((hf1.clm_apply (contDiff_const (c := ((0 : ℝ), (1 : ℝ))))).differentiable one_ne_zero) p)
  have h2 : dθ (dt f) p = fderiv ℝ (fun q => fderiv ℝ f q (1, 0)) p (0, 1) := by
    have heq : dt f = fun q => fderiv ℝ f q (1, 0) := funext fun q =>
      dt_eq_fderiv (hf.differentiable two_ne_zero q)
    rw [heq]
    exact dθ_eq_fderiv (((hf1.clm_apply (contDiff_const (c := ((1 : ℝ), (0 : ℝ))))).differentiable one_ne_zero) p)
  have he1 : fderiv ℝ (fun q => fderiv ℝ f q (0, 1)) p (1, 0) =
      fderiv ℝ (fderiv ℝ f) p (1, 0) (0, 1) := by
    have hd := ((hf1.differentiable one_ne_zero p).hasFDerivAt).clm_apply (hasFDerivAt_const ((0 : ℝ), (1 : ℝ)) p)
    rw [hd.fderiv]; simp
  have he2 : fderiv ℝ (fun q => fderiv ℝ f q (1, 0)) p (0, 1) =
      fderiv ℝ (fderiv ℝ f) p (0, 1) (1, 0) := by
    have hd := ((hf1.differentiable one_ne_zero p).hasFDerivAt).clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) p)
    rw [hd.fderiv]; simp
  rw [h1, h2, he1, he2, hsymm.eq]

private lemma cyl_swap {a b T : ℝ} (hab : a ≤ b) (hT : 0 ≤ T) {F : ℝ × ℝ → ℝ} (hF : Continuous F) :
    ∫ t in a..b, ∫ θ in (0 : ℝ)..T, F (t, θ) = ∫ θ in (0 : ℝ)..T, ∫ t in a..b, F (t, θ) := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hT]
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hT]
  have hi : IntegrableOn F (Set.Ioc a b ×ˢ Set.Ioc 0 T) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod ℝ ℝ]
    exact (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  rw [IntegrableOn, ← Measure.prod_restrict] at hi
  exact MeasureTheory.integral_integral_swap hi

private lemma cyl_ibp_t {a b : ℝ} {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ smTop f) (hg : ContDiff ℝ smTop g)
    (hfg : ∀ t θ, t ∉ Set.Ioo a b → f (t, θ) * g (t, θ) = 0) (θ : ℝ) :
    ∫ t in a..b, dt f (t, θ) * g (t, θ) = -∫ t in a..b, f (t, θ) * dt g (t, θ) := by
  have hsm : smTop + 1 = smTop := rfl
  have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun t => f (t, θ)) (v := fun t => g (t, θ))
    (u' := fun t => dt f (t, θ)) (v' := fun t => dt g (t, θ))
    (fun t _ => by
      have := (hf.differentiable smTop_ne_zero (t, θ)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t θ))
      rwa [← dt_eq_fderiv (hf.differentiable smTop_ne_zero _)] at this)
    (fun t _ => by
      have := (hg.differentiable smTop_ne_zero (t, θ)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t θ))
      rwa [← dt_eq_fderiv (hg.differentiable smTop_ne_zero _)] at this)
    (((contDiff_dt (by rwa [hsm])).continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable (μ := volume) a b)
    (((contDiff_dt (by rwa [hsm])).continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable (μ := volume) a b)
  rw [hfg b θ (fun h => lt_irrefl b h.2), hfg a θ (fun h => lt_irrefl a h.1), sub_self, zero_sub] at h1
  linarith

private lemma cyl_ibp_θ {T : ℝ} {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ smTop f) (hg : ContDiff ℝ smTop g)
    (hfp : ∀ t θ, f (t, θ + T) = f (t, θ)) (hgp : ∀ t θ, g (t, θ + T) = g (t, θ)) (t : ℝ) :
    ∫ θ in (0 : ℝ)..T, dθ f (t, θ) * g (t, θ) = -∫ θ in (0 : ℝ)..T, f (t, θ) * dθ g (t, θ) := by
  have hsm : smTop + 1 = smTop := rfl
  have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun θ => f (t, θ)) (v := fun θ => g (t, θ))
    (u' := fun θ => dθ f (t, θ)) (v' := fun θ => dθ g (t, θ))
    (fun θ _ => by
      have := (hf.differentiable smTop_ne_zero (t, θ)).hasFDerivAt.comp_hasDerivAt θ
        ((hasDerivAt_const θ t).prodMk (hasDerivAt_id θ))
      rwa [← dθ_eq_fderiv (hf.differentiable smTop_ne_zero _)] at this)
    (fun θ _ => by
      have := (hg.differentiable smTop_ne_zero (t, θ)).hasFDerivAt.comp_hasDerivAt θ
        ((hasDerivAt_const θ t).prodMk (hasDerivAt_id θ))
      rwa [← dθ_eq_fderiv (hg.differentiable smTop_ne_zero _)] at this)
    (((contDiff_dθ (by rwa [hsm])).continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (μ := volume) 0 T)
    (((contDiff_dθ (by rwa [hsm])).continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (μ := volume) 0 T)
  have hT0 : f (t, T) * g (t, T) = f (t, 0) * g (t, 0) := by
    have hfT := hfp t 0; have hgT := hgp t 0; simp only [zero_add] at hfT hgT; rw [hfT, hgT]
  rw [hT0, sub_self, zero_sub] at h1
  linarith

private lemma cyl_dt_zero_out {a b : ℝ} {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ smTop f)
    (hz : ∀ t θ, t ∉ Set.Ioo a b → f (t, θ) = 0) :
    ∀ t θ, t ∉ Set.Ioo a b → dt f (t, θ) = 0 := by
  have hsm : smTop + 1 = smTop := rfl
  intro t θ ht
  have hcont : Continuous (fun s => dt f (s, θ)) :=
    (contDiff_dt (by rwa [hsm])).continuous.comp (continuous_id.prodMk continuous_const)
  by_cases hlt : t < a
  · have hev : (fun s => f (s, θ)) =ᶠ[𝓝 t] 0 :=
      Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs => hz s θ (fun h => not_lt.mpr (le_of_lt hs) h.1)
    exact hev.deriv_eq.trans (by simp)
  · by_cases hgt : b < t
    · have hev : (fun s => f (s, θ)) =ᶠ[𝓝 t] 0 :=
        Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun s hs => hz s θ (fun h => not_lt.mpr (le_of_lt hs) h.2)
      exact hev.deriv_eq.trans (by simp)
    · have hta : t = a ∨ t = b := by
        by_contra hne; push Not at hne
        exact ht ⟨lt_of_le_of_ne (not_lt.mp hlt) hne.1.symm, lt_of_le_of_ne (not_lt.mp hgt) hne.2⟩
      rcases hta with hta | htb
      · rw [hta]
        have hcont_a : Continuous (fun s => dt f (s, θ)) :=
          (contDiff_dt (by rwa [hsm])).continuous.comp (continuous_id.prodMk continuous_const)
        have hlim : Tendsto (fun k : ℕ => dt f (a - 1 / ((k : ℝ) + 1), θ)) atTop (𝓝 (dt f (a, θ))) :=
          (hcont_a.tendsto a).comp (by
            have h := (tendsto_const_nhds (x := a)).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
            rwa [sub_zero] at h)
        have h0 : ∀ k : ℕ, dt f (a - 1 / ((k : ℝ) + 1), θ) = 0 := fun k => by
          have hl : a - 1 / ((k : ℝ) + 1) < a := by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
          have hev : (fun s => f (s, θ)) =ᶠ[𝓝 (a - 1 / ((k : ℝ) + 1))] 0 :=
            Filter.eventually_of_mem (Iio_mem_nhds hl) fun s hs => hz s θ (fun h => not_lt.mpr (le_of_lt hs) h.1)
          exact hev.deriv_eq.trans (by simp)
        exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun k => (h0 k).symm)
      · rw [htb]
        have hcont_b : Continuous (fun s => dt f (s, θ)) :=
          (contDiff_dt (by rwa [hsm])).continuous.comp (continuous_id.prodMk continuous_const)
        have hlim : Tendsto (fun k : ℕ => dt f (b + 1 / ((k : ℝ) + 1), θ)) atTop (𝓝 (dt f (b, θ))) :=
          (hcont_b.tendsto b).comp (by
            have h := (tendsto_const_nhds (x := b)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
            rwa [add_zero] at h)
        have h0 : ∀ k : ℕ, dt f (b + 1 / ((k : ℝ) + 1), θ) = 0 := fun k => by
          have hg : b < b + 1 / ((k : ℝ) + 1) := by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
          have hev : (fun s => f (s, θ)) =ᶠ[𝓝 (b + 1 / ((k : ℝ) + 1))] 0 :=
            Filter.eventually_of_mem (Ioi_mem_nhds hg) fun s hs => hz s θ (fun h => not_lt.mpr (le_of_lt hs) h.2)
          exact hev.deriv_eq.trans (by simp)
        exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun k => (h0 k).symm)

private lemma cyl_cross_zero_t {a b T : ℝ} (hab : a ≤ b) (hT : 0 ≤ T) {g : ℝ × ℝ → ℝ}
    (hg : ContDiff ℝ smTop g) (hz : ∀ t θ, t ∉ Set.Ioo a b → g (t, θ) = 0) :
    ∫ t in a..b, ∫ θ in (0 : ℝ)..T, dt g (t, θ) * g (t, θ) = 0 := by
  have hsm : smTop + 1 = smTop := rfl
  have hc : Continuous (fun p : ℝ × ℝ => dt g p * g p) :=
    (contDiff_dt (by rwa [hsm])).continuous.mul hg.continuous
  rw [cyl_swap hab hT hc]
  refine (intervalIntegral.integral_congr fun θ _ => ?_).trans intervalIntegral.integral_zero
  have h := cyl_ibp_t (a := a) (b := b) hg hg (fun t θ' ht => by simp [hz t θ' ht]) θ
  have hcomm : ∫ t in a..b, g (t, θ) * dt g (t, θ) = ∫ t in a..b, dt g (t, θ) * g (t, θ) := by
    congr 1; ext t; ring
  rw [hcomm] at h; linarith

private lemma cyl_cross_dθθ_dt {a b T : ℝ} (hab : a ≤ b) (hT : 0 ≤ T) {v : ℝ × ℝ → ℝ}
    (hv_cd : ContDiff ℝ smTop v)
    (hv_per : ∀ t θ, v (t, θ + T) = v (t, θ))
    (hv_supp : ∀ t θ, t ∉ Set.Ioo a b → v (t, θ) = 0) :
    ∫ t in a..b, ∫ θ in (0 : ℝ)..T, dθ (dθ v) (t, θ) * dt v (t, θ) = 0 := by
  have hsm : smTop + 1 = smTop := rfl
  have hv_dt : ContDiff ℝ smTop (dt v) := contDiff_dt (by rwa [hsm])
  have hv_dθ : ContDiff ℝ smTop (dθ v) := contDiff_dθ (by rwa [hsm])
  have hdt_per : ∀ t θ, dt v (t, θ + T) = dt v (t, θ) := fun t θ => by
    unfold dt; dsimp; exact congrArg (deriv · t) (funext fun s => hv_per s θ)
  have hdθ_per : ∀ t θ, dθ v (t, θ + T) = dθ v (t, θ) := fun t θ => by
    unfold dθ; dsimp
    have hcomp := deriv_comp_add_const (fun s => v (t, s)) T θ
    simpa [hv_per t] using hcomp.symm
  have hdθ_z : ∀ t θ, t ∉ Set.Ioo a b → dθ v (t, θ) = 0 := fun t θ ht => by
    unfold dθ; dsimp; rw [show (fun s => v (t, s)) = fun _ => 0 from funext fun s => hv_supp t s ht, deriv_const]
  calc ∫ t in a..b, ∫ θ in (0 : ℝ)..T, dθ (dθ v) (t, θ) * dt v (t, θ)
      = ∫ t in a..b, -∫ θ in (0 : ℝ)..T, dθ v (t, θ) * dθ (dt v) (t, θ) :=
        intervalIntegral.integral_congr fun t _ => cyl_ibp_θ hv_dθ hv_dt hdθ_per hdt_per t
    _ = -∫ t in a..b, ∫ θ in (0 : ℝ)..T, dθ v (t, θ) * dt (dθ v) (t, θ) := by
        rw [intervalIntegral.integral_neg]; congr 1
        refine intervalIntegral.integral_congr fun t _ => intervalIntegral.integral_congr fun θ _ => ?_
        rw [dt_dθ_comm (hv_cd.of_le two_le_smTop) (t, θ)]
    _ = -∫ t in a..b, ∫ θ in (0 : ℝ)..T, dt (dθ v) (t, θ) * dθ v (t, θ) := by
        congr 1; refine intervalIntegral.integral_congr fun t _ => intervalIntegral.integral_congr fun θ _ => mul_comm _ _
    _ = 0 := by rw [cyl_cross_zero_t hab hT hv_dθ hdθ_z, neg_zero]

private lemma cyl_cross2_nn {a b T : ℝ} (hab : a ≤ b) (hT : 0 ≤ T) {v : ℝ × ℝ → ℝ}
    (hv_cd : ContDiff ℝ smTop v)
    (hv_per : ∀ t θ, v (t, θ + T) = v (t, θ))
    (hv_supp : ∀ t θ, t ∉ Set.Ioo a b → v (t, θ) = 0) :
    0 ≤ ∫ t in a..b, ∫ θ in (0 : ℝ)..T, dt (dt v) (t, θ) * dθ (dθ v) (t, θ) := by
  have hsm : smTop + 1 = smTop := rfl
  have hv_dt : ContDiff ℝ smTop (dt v) := contDiff_dt (by rwa [hsm])
  have hv_dθ : ContDiff ℝ smTop (dθ v) := contDiff_dθ (by rwa [hsm])
  have hv_dtt : ContDiff ℝ smTop (dt (dt v)) := contDiff_dt (by rwa [hsm])
  have hv_dθθ : ContDiff ℝ smTop (dθ (dθ v)) := contDiff_dθ (by rw [hsm]; exact hv_dθ)
  have hv_dtθ : ContDiff ℝ smTop (dt (dθ v)) := contDiff_dt (by rwa [hsm])
  have hv_dttθ : ContDiff ℝ smTop (dt (dθ (dθ v))) := contDiff_dt (by rwa [hsm])
  have hdt_per : ∀ t θ, dt v (t, θ + T) = dt v (t, θ) := fun t θ => by
    unfold dt; dsimp; exact congrArg (deriv · t) (funext fun s => hv_per s θ)
  have hdθ_per : ∀ t θ, dθ v (t, θ + T) = dθ v (t, θ) := fun t θ => by
    unfold dθ; dsimp
    have hcomp := deriv_comp_add_const (fun s => v (t, s)) T θ
    simpa [hv_per t] using hcomp.symm
  have hdtθ_per : ∀ t θ, dt (dθ v) (t, θ + T) = dt (dθ v) (t, θ) := fun t θ => by
    unfold dt; dsimp; exact congrArg (deriv · t) (funext fun s => hdθ_per s θ)
  have hdt_z := cyl_dt_zero_out hv_cd hv_supp
  have h1 : ∫ t in a..b, ∫ θ in (0 : ℝ)..T, dt (dt v) (t, θ) * dθ (dθ v) (t, θ) =
      -∫ t in a..b, ∫ θ in (0 : ℝ)..T, dt v (t, θ) * dt (dθ (dθ v)) (t, θ) := by
    rw [cyl_swap (F := fun p => dt (dt v) p * dθ (dθ v) p) hab hT (hv_dtt.continuous.mul hv_dθθ.continuous),
        cyl_swap (F := fun p => dt v p * dt (dθ (dθ v)) p) hab hT (hv_dt.continuous.mul hv_dttθ.continuous),
        ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun θ _ => cyl_ibp_t hv_dt hv_dθθ (fun t θ' ht => by simp [hdt_z t θ' ht]) θ
  have h2 : -∫ t in a..b, ∫ θ in (0 : ℝ)..T, dt v (t, θ) * dt (dθ (dθ v)) (t, θ) =
      ∫ t in a..b, ∫ θ in (0 : ℝ)..T, dt (dθ v) (t, θ) ^ 2 := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hibp := cyl_ibp_θ hv_dt hv_dtθ hdt_per hdtθ_per t
    have heq_l : ∫ θ in (0 : ℝ)..T, dt v (t, θ) * dt (dθ (dθ v)) (t, θ) =
        ∫ θ in (0 : ℝ)..T, dt v (t, θ) * dθ (dt (dθ v)) (t, θ) :=
      intervalIntegral.integral_congr fun θ _ => by rw [dt_dθ_comm (hv_dθ.of_le two_le_smTop) (t, θ)]
    have heq_r : ∫ θ in (0 : ℝ)..T, dθ (dt v) (t, θ) * dt (dθ v) (t, θ) =
        ∫ θ in (0 : ℝ)..T, dt (dθ v) (t, θ) ^ 2 :=
      intervalIntegral.integral_congr fun θ _ => by rw [← dt_dθ_comm (hv_cd.of_le two_le_smTop) (t, θ), sq]
    linarith
  rw [h1, h2]
  exact intervalIntegral.integral_nonneg hab fun t _ => intervalIntegral.integral_nonneg hT fun θ _ => sq_nonneg _

private lemma cyl_I_add {a b T : ℝ} {F G : ℝ × ℝ → ℝ} (hF : Continuous F) (hG : Continuous G) :
    ∫ t in a..b, ∫ θ in (0 : ℝ)..T, (F (t, θ) + G (t, θ)) =
      (∫ t in a..b, ∫ θ in (0 : ℝ)..T, F (t, θ)) +
      (∫ t in a..b, ∫ θ in (0 : ℝ)..T, G (t, θ)) := by
  have hinner : ∫ t in a..b, ∫ θ in (0 : ℝ)..T, (F (t, θ) + G (t, θ)) =
      ∫ t in a..b, ((∫ θ in (0 : ℝ)..T, F (t, θ)) + ∫ θ in (0 : ℝ)..T, G (t, θ)) :=
    intervalIntegral.integral_congr fun t _ =>
      intervalIntegral.integral_add
        ((hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (μ := volume) 0 T)
        ((hG.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (μ := volume) 0 T)
  rw [hinner]
  exact intervalIntegral.integral_add
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) (f := fun t θ => F (t, θ)) hF 0 T).intervalIntegrable (μ := volume) a b)
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) (f := fun t θ => G (t, θ)) hG 0 T).intervalIntegrable (μ := volume) a b)

private lemma cyl_I_mul {a b T : ℝ} (c : ℝ) (F : ℝ × ℝ → ℝ) :
    ∫ t in a..b, ∫ θ in (0 : ℝ)..T, c * F (t, θ) =
      c * ∫ t in a..b, ∫ θ in (0 : ℝ)..T, F (t, θ) := by
  calc ∫ t in a..b, ∫ θ in (0 : ℝ)..T, c * F (t, θ)
      = ∫ t in a..b, c * ∫ θ in (0 : ℝ)..T, F (t, θ) :=
        intervalIntegral.integral_congr fun _ _ => intervalIntegral.integral_const_mul _ _
    _ = c * ∫ t in a..b, ∫ θ in (0 : ℝ)..T, F (t, θ) := intervalIntegral.integral_const_mul _ _

private lemma cyl_Lv_eq (n : ℕ) {a b : ℝ} (hab : a ≤ b) {v : ℝ × ℝ → ℝ}
    (hv_cd : ContDiff ℝ smTop v)
    (hv_per : ∀ t θ, v (t, θ + 2 * Real.pi) = v (t, θ))
    (hv_supp : ∀ t θ, t ∉ Set.Ioo a b → v (t, θ) = 0) :
    let τ : ℝ := (n : ℝ) + 1 / 2
    let Lv : ℝ × ℝ → ℝ := fun p => dt (dt v) p + 2 * τ * dt v p + τ ^ 2 * v p + dθ (dθ v) p
    (∫ t in a..b, ∫ θ in (0 : ℝ)..(2 * Real.pi), Lv (t, θ) ^ 2) =
      (∫ t in a..b, ∫ θ in (0 : ℝ)..(2 * Real.pi), dt (dt v) (t, θ) ^ 2) +
      2 * (∫ t in a..b, ∫ θ in (0 : ℝ)..(2 * Real.pi), dt (dt v) (t, θ) * dθ (dθ v) (t, θ)) +
      (∫ t in a..b, ∫ θ in (0 : ℝ)..(2 * Real.pi), (dθ (dθ v) (t, θ) + τ ^ 2 * v (t, θ)) ^ 2) +
      2 * τ ^ 2 * (∫ t in a..b, ∫ θ in (0 : ℝ)..(2 * Real.pi), dt v (t, θ) ^ 2) := by
  intro τ Lv
  set T : ℝ := 2 * Real.pi
  have hT_pos : 0 < T := by dsimp [T]; positivity
  have hsm : smTop + 1 = smTop := rfl
  have hv_dt : ContDiff ℝ smTop (dt v) := contDiff_dt (by rwa [hsm])
  have hv_dθ : ContDiff ℝ smTop (dθ v) := contDiff_dθ (by rwa [hsm])
  have hv_dtt : ContDiff ℝ smTop (dt (dt v)) := contDiff_dt (by rwa [hsm])
  have hv_dθθ : ContDiff ℝ smTop (dθ (dθ v)) := contDiff_dθ (by rw [hsm]; exact hv_dθ)
  let A : ℝ × ℝ → ℝ := fun p => dt (dt v) p + (dθ (dθ v) p + τ ^ 2 * v p)
  let B : ℝ × ℝ → ℝ := fun p => 2 * τ * dt v p
  have hA_c : Continuous A := hv_dtt.continuous.add (hv_dθθ.continuous.add ((continuous_const (y := τ ^ 2)).mul hv_cd.continuous))
  have hB_c : Continuous B := (continuous_const (y := 2 * τ)).mul hv_dt.continuous
  have hAB : ∫ t in a..b, ∫ θ in (0 : ℝ)..T, A (t, θ) * B (t, θ) = 0 := by
    have h1 : ∫ t in a..b, ∫ θ in (0 : ℝ)..T, dt (dt v) (t, θ) * dt v (t, θ) = 0 :=
      cyl_cross_zero_t hab hT_pos.le hv_dt (cyl_dt_zero_out hv_cd hv_supp)
    have h2 : ∫ t in a..b, ∫ θ in (0 : ℝ)..T, v (t, θ) * dt v (t, θ) = 0 := by
      have : ∫ t in a..b, ∫ θ in (0 : ℝ)..T, v (t, θ) * dt v (t, θ) =
          ∫ t in a..b, ∫ θ in (0 : ℝ)..T, dt v (t, θ) * v (t, θ) := by
        congr 1; ext t; congr 1; ext θ; ring
      rw [this]; exact cyl_cross_zero_t hab hT_pos.le hv_cd hv_supp
    have h3 : ∫ t in a..b, ∫ θ in (0 : ℝ)..T, dθ (dθ v) (t, θ) * dt v (t, θ) = 0 :=
      cyl_cross_dθθ_dt hab hT_pos.le hv_cd hv_per hv_supp
    have hsplit : ∀ p : ℝ × ℝ, A p * B p = (2 * τ) *
        ((dt (dt v) p * dt v p + dθ (dθ v) p * dt v p) + τ ^ 2 * (v p * dt v p)) := fun p => by
      dsimp [A, B]; ring
    simp_rw [hsplit]
    rw [cyl_I_mul (2 * τ) (fun p => (dt (dt v) p * dt v p + dθ (dθ v) p * dt v p) + τ ^ 2 * (v p * dt v p)),
      cyl_I_add (F := fun p => dt (dt v) p * dt v p + dθ (dθ v) p * dt v p) (G := fun p => τ ^ 2 * (v p * dt v p))
        ((hv_dtt.continuous.mul hv_dt.continuous).add (hv_dθθ.continuous.mul hv_dt.continuous))
        ((continuous_const (y := τ ^ 2)).mul (hv_cd.continuous.mul hv_dt.continuous)),
      cyl_I_add (F := fun p => dt (dt v) p * dt v p) (G := fun p => dθ (dθ v) p * dt v p)
        (hv_dtt.continuous.mul hv_dt.continuous) (hv_dθθ.continuous.mul hv_dt.continuous),
      cyl_I_mul (τ ^ 2) (fun p => v p * dt v p), h1, h2, h3]; ring
  have hcross1 : ∫ t in a..b, ∫ θ in (0 : ℝ)..T, dt (dt v) (t, θ) * v (t, θ) =
      -∫ t in a..b, ∫ θ in (0 : ℝ)..T, dt v (t, θ) ^ 2 := by
    rw [cyl_swap (F := fun p => dt (dt v) p * v p) hab hT_pos.le (hv_dtt.continuous.mul hv_cd.continuous),
        cyl_swap (F := fun p => dt v p ^ 2) hab hT_pos.le (hv_dt.continuous.pow 2), ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun θ _ => by
      simpa [sq] using cyl_ibp_t (a := a) (b := b) hv_dt hv_cd (fun t θ' ht => by simp [hv_supp t θ' ht]) θ
  have h1 : ∀ p : ℝ × ℝ, Lv p ^ 2 = (A p ^ 2 + B p ^ 2) + 2 * (A p * B p) := fun p => by
    dsimp [Lv, A, B]; ring
  simp_rw [h1]
  rw [cyl_I_add (F := fun p => A p ^ 2 + B p ^ 2) (G := fun p => 2 * (A p * B p))
      ((hA_c.pow 2).add (hB_c.pow 2)) ((continuous_const (y := 2)).mul (hA_c.mul hB_c)),
    cyl_I_add (F := fun p => A p ^ 2) (G := fun p => B p ^ 2) (hA_c.pow 2) (hB_c.pow 2),
    cyl_I_mul 2 (fun p => A p * B p), hAB, mul_zero, add_zero]
  have h2 : ∀ p : ℝ × ℝ, A p ^ 2 =
      ((dt (dt v) p ^ 2 + (dθ (dθ v) p + τ ^ 2 * v p) ^ 2) + 2 * (dt (dt v) p * dθ (dθ v) p)) +
      (2 * τ ^ 2) * (dt (dt v) p * v p) := fun p => by dsimp [A]; ring
  have hc_mid : Continuous (fun p : ℝ × ℝ => dθ (dθ v) p + τ ^ 2 * v p) :=
    hv_dθθ.continuous.add ((continuous_const (y := τ ^ 2)).mul hv_cd.continuous)
  have hA2 : ∫ t in a..b, ∫ θ in (0 : ℝ)..T, A (t, θ) ^ 2 =
      (∫ t in a..b, ∫ θ in (0 : ℝ)..T, dt (dt v) (t, θ) ^ 2) +
      (∫ t in a..b, ∫ θ in (0 : ℝ)..T, (dθ (dθ v) (t, θ) + τ ^ 2 * v (t, θ)) ^ 2) +
      2 * (∫ t in a..b, ∫ θ in (0 : ℝ)..T, dt (dt v) (t, θ) * dθ (dθ v) (t, θ)) -
      2 * τ ^ 2 * (∫ t in a..b, ∫ θ in (0 : ℝ)..T, dt v (t, θ) ^ 2) := by
    simp_rw [h2]
    rw [cyl_I_add (F := fun p => (dt (dt v) p ^ 2 + (dθ (dθ v) p + τ ^ 2 * v p) ^ 2) + 2 * (dt (dt v) p * dθ (dθ v) p))
          (G := fun p => (2 * τ ^ 2) * (dt (dt v) p * v p))
          (((hv_dtt.continuous.pow 2).add (hc_mid.pow 2)).add ((continuous_const (y := 2)).mul (hv_dtt.continuous.mul hv_dθθ.continuous)))
          ((continuous_const (y := 2 * τ ^ 2)).mul (hv_dtt.continuous.mul hv_cd.continuous)),
        cyl_I_add (F := fun p => dt (dt v) p ^ 2 + (dθ (dθ v) p + τ ^ 2 * v p) ^ 2)
          (G := fun p => 2 * (dt (dt v) p * dθ (dθ v) p))
          ((hv_dtt.continuous.pow 2).add (hc_mid.pow 2))
          ((continuous_const (y := 2)).mul (hv_dtt.continuous.mul hv_dθθ.continuous)),
        cyl_I_add (F := fun p => dt (dt v) p ^ 2) (G := fun p => (dθ (dθ v) p + τ ^ 2 * v p) ^ 2)
          (hv_dtt.continuous.pow 2) (hc_mid.pow 2),
        cyl_I_mul 2 (fun p => dt (dt v) p * dθ (dθ v) p),
        cyl_I_mul (2 * τ ^ 2) (fun p => dt (dt v) p * v p), hcross1]; ring
  have hB2 : ∫ t in a..b, ∫ θ in (0 : ℝ)..T, B (t, θ) ^ 2 =
      (4 * τ ^ 2) * ∫ t in a..b, ∫ θ in (0 : ℝ)..T, dt v (t, θ) ^ 2 := by
    have hb : ∀ p : ℝ × ℝ, B p ^ 2 = (4 * τ ^ 2) * (dt v p ^ 2) := fun p => by dsimp [B]; ring
    simp_rw [hb]; exact cyl_I_mul (4 * τ ^ 2) (fun p => dt v p ^ 2)
  rw [hA2, hB2]; ring

private lemma cyl_spec (n : ℕ) {a b : ℝ} (hab : a ≤ b) {v : ℝ × ℝ → ℝ}
    (hv_cd : ContDiff ℝ smTop v)
    (hv_per : ∀ t θ, v (t, θ + 2 * Real.pi) = v (t, θ)) :
    let τ : ℝ := (n : ℝ) + 1 / 2
    (1 / 4 : ℝ) * (∫ t in a..b, ∫ θ in (0 : ℝ)..(2 * Real.pi), (τ ^ 2 * v (t, θ) ^ 2 + dθ v (t, θ) ^ 2)) ≤
      ∫ t in a..b, ∫ θ in (0 : ℝ)..(2 * Real.pi), (dθ (dθ v) (t, θ) + τ ^ 2 * v (t, θ)) ^ 2 := by
  intro τ
  have hsm : smTop + 1 = smTop := rfl
  have hv_dθ : ContDiff ℝ smTop (dθ v) := contDiff_dθ (by rw [hsm]; exact hv_cd)
  have hv_dθθ : ContDiff ℝ smTop (dθ (dθ v)) := contDiff_dθ (by rw [hsm]; exact hv_dθ)
  rw [← intervalIntegral.integral_const_mul]
  have hFl : Continuous (Function.uncurry fun t θ : ℝ => τ ^ 2 * v (t, θ) ^ 2 + dθ v (t, θ) ^ 2) := by
    change Continuous (fun p : ℝ × ℝ => τ ^ 2 * v p ^ 2 + dθ v p ^ 2)
    exact ((continuous_const (y := τ ^ 2)).mul (hv_cd.continuous.pow 2)).add (hv_dθ.continuous.pow 2)
  have hFr : Continuous (Function.uncurry fun t θ : ℝ => (dθ (dθ v) (t, θ) + τ ^ 2 * v (t, θ)) ^ 2) := by
    change Continuous (fun p : ℝ × ℝ => (dθ (dθ v) p + τ ^ 2 * v p) ^ 2)
    exact (hv_dθθ.continuous.add ((continuous_const (y := τ ^ 2)).mul hv_cd.continuous)).pow 2
  have hc_l := (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hFl 0 (2 * Real.pi)).const_mul (1 / 4 : ℝ)
  have hc_r := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hFr 0 (2 * Real.pi)
  refine intervalIntegral.integral_mono_on hab (hc_l.intervalIntegrable a b) (hc_r.intervalIntegrable a b) fun t _ => ?_
  have hgt_cd : ContDiff ℝ 2 (fun θ => v (t, θ)) :=
    (hv_cd.of_le two_le_smTop).comp (contDiff_const.prodMk contDiff_id)
  exact circle_spectral_bound n (fun θ => hv_per t θ) hgt_cd

/-- 2D Carleman estimate on a cylinder `[a, b] × [0, 2π]` for `v` compactly supported in `(a, b)`
    and `2π`-periodic in `θ`, with half-integer weight `τ = n + 1/2`. -/
lemma carleman_cylinder (n : ℕ) {a b : ℝ} (hab : a ≤ b) {v : ℝ × ℝ → ℝ}
    (hv_cd : ContDiff ℝ smTop v)
    (hv_per : ∀ t θ, v (t, θ + 2 * Real.pi) = v (t, θ))
    (hv_supp : ∀ t θ, t ∉ Set.Ioo a b → v (t, θ) = 0) :
    let τ : ℝ := (n : ℝ) + 1 / 2
    let Lv : ℝ × ℝ → ℝ := fun p => dt (dt v) p + 2 * τ * dt v p + τ ^ 2 * v p + dθ (dθ v) p
    (1 / 4 : ℝ) * (∫ t in a..b, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (dt v (t, θ) ^ 2 + dθ v (t, θ) ^ 2 + τ ^ 2 * v (t, θ) ^ 2)) ≤
      ∫ t in a..b, ∫ θ in (0 : ℝ)..(2 * Real.pi), Lv (t, θ) ^ 2 := by
  intro τ Lv
  have hsm : smTop + 1 = smTop := rfl
  have hv_dt : ContDiff ℝ smTop (dt v) := contDiff_dt (by rw [hsm]; exact hv_cd)
  have hv_dθ : ContDiff ℝ smTop (dθ v) := contDiff_dθ (by rw [hsm]; exact hv_cd)
  have hcross2 := cyl_cross2_nn hab (by positivity : (0 : ℝ) ≤ 2 * Real.pi) hv_cd hv_per hv_supp
  have hLv_eq := cyl_Lv_eq n hab hv_cd hv_per hv_supp
  have hspec := cyl_spec n hab hv_cd hv_per
  have hdt_nn : 0 ≤ ∫ t in a..b, ∫ θ in (0 : ℝ)..(2 * Real.pi), dt v (t, θ) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun _ _ => intervalIntegral.integral_nonneg (by positivity) fun _ _ => sq_nonneg _
  have hdtt_nn : 0 ≤ ∫ t in a..b, ∫ θ in (0 : ℝ)..(2 * Real.pi), dt (dt v) (t, θ) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun _ _ => intervalIntegral.integral_nonneg (by positivity) fun _ _ => sq_nonneg _
  have hτ_ge : (1 / 4 : ℝ) ≤ 2 * τ ^ 2 := by
    have : (1 / 2 : ℝ) ≤ τ := by dsimp [τ]; linarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith
  have hsum_eq :
      (∫ t in a..b, ∫ θ in (0 : ℝ)..(2 * Real.pi), (dt v (t, θ) ^ 2 + dθ v (t, θ) ^ 2 + τ ^ 2 * v (t, θ) ^ 2)) =
      (∫ t in a..b, ∫ θ in (0 : ℝ)..(2 * Real.pi), dt v (t, θ) ^ 2) +
      (∫ t in a..b, ∫ θ in (0 : ℝ)..(2 * Real.pi), (τ ^ 2 * v (t, θ) ^ 2 + dθ v (t, θ) ^ 2)) := by
    have hrew : ∀ p : ℝ × ℝ, dt v p ^ 2 + dθ v p ^ 2 + τ ^ 2 * v p ^ 2 =
        dt v p ^ 2 + (τ ^ 2 * v p ^ 2 + dθ v p ^ 2) := fun p => by ring
    have heq := congrArg (fun F : ℝ × ℝ → ℝ => ∫ t in a..b, ∫ θ in (0 : ℝ)..(2 * Real.pi), F (t, θ)) (funext hrew)
    exact heq.trans (cyl_I_add (F := fun p => dt v p ^ 2) (G := fun p => τ ^ 2 * v p ^ 2 + dθ v p ^ 2)
      (hv_dt.continuous.pow 2)
      (((continuous_const (y := τ ^ 2)).mul (hv_cd.continuous.pow 2)).add (hv_dθ.continuous.pow 2)))
  have hdt_term := mul_le_mul_of_nonneg_right hτ_ge hdt_nn
  dsimp only [τ, Lv] at hLv_eq hspec hsum_eq hdt_term ⊢
  linarith [hsum_eq, hLv_eq, hspec, hcross2, hdtt_nn, hdt_term]

/-- Smooth 1D cutoff `φ : ℝ → ℝ` with `0 ≤ φ ≤ 1`, `φ = 0` on `(-∞, a]`, `φ = 1` on `[b, ∞)`. -/
lemma exists_step_cutoff {a b : ℝ} (hab : a < b) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ smTop φ ∧ (∀ t, 0 ≤ φ t ∧ φ t ≤ 1) ∧
      (∀ t ≤ a, φ t = 0) ∧ (∀ t ≥ b, φ t = 1) := by
  let f : ℝ → ℝ := fun x => Real.smoothTransition ((x - a) / (b - a))
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · have hlin : ContDiff ℝ smTop (fun x : ℝ => (x - a) / (b - a)) :=
      (contDiff_id.sub contDiff_const).div_const (b - a)
    exact (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp hlin
  · intro t; exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · intro t ht
    exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  · intro t ht
    exact Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).mpr (by linarith))

lemma cylinder_dt_exp (τ : ℝ) {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ smTop g) (q : ℝ × ℝ) :
    dt (fun p => Real.exp (-τ * p.1) * g p) q = Real.exp (-τ * q.1) * (dt g q - τ * g q) := by
  have he : HasDerivAt (fun s : ℝ => Real.exp (-τ * s)) (-τ * Real.exp (-τ * q.1)) q.1 :=
    (((hasDerivAt_id q.1).const_mul (-τ)).exp).congr_deriv (by dsimp only [id]; ring)
  have hdg : HasDerivAt (fun s : ℝ => g (s, q.2)) (dt g q) q.1 := by
    have h1 := (hg.differentiable smTop_ne_zero q).hasFDerivAt.comp_hasDerivAt q.1
      ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))
    exact (dt_eq_fderiv (hg.differentiable smTop_ne_zero q)).symm ▸ h1
  have hhd : HasDerivAt (fun s : ℝ => Real.exp (-τ * s) * g (s, q.2))
      ((-τ * Real.exp (-τ * q.1)) * g q + Real.exp (-τ * q.1) * dt g q) q.1 := he.mul hdg
  change deriv (fun s : ℝ => Real.exp (-τ * s) * g (s, q.2)) q.1 = _
  rw [hhd.deriv]; ring

lemma cylinder_L_exp (τ : ℝ) {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ smTop g) (p : ℝ × ℝ) :
    let v : ℝ × ℝ → ℝ := fun q => Real.exp (-τ * q.1) * g q
    dt (dt v) p + 2 * τ * dt v p + τ ^ 2 * v p + dθ (dθ v) p =
      Real.exp (-τ * p.1) * (dt (dt g) p + dθ (dθ g) p) := by
  intro v
  have hsm : smTop + 1 = smTop := rfl
  have hdt_v : ∀ q : ℝ × ℝ, dt v q = Real.exp (-τ * q.1) * (dt g q - τ * g q) :=
    cylinder_dt_exp τ hg
  have hdtg_cd : ContDiff ℝ smTop (dt g) := contDiff_dt (by rwa [hsm] : ContDiff ℝ (smTop + 1) g)
  have hdt2_v : dt (dt v) p = Real.exp (-τ * p.1) * (dt (dt g) p - 2 * τ * dt g p + τ ^ 2 * g p) := by
    have he : HasDerivAt (fun s : ℝ => Real.exp (-τ * s)) (-τ * Real.exp (-τ * p.1)) p.1 :=
      (((hasDerivAt_id p.1).const_mul (-τ)).exp).congr_deriv (by dsimp only [id]; ring)
    have hdg1 : HasDerivAt (fun s : ℝ => dt g (s, p.2)) (dt (dt g) p) p.1 := by
      have h1 := (hdtg_cd.differentiable smTop_ne_zero p).hasFDerivAt.comp_hasDerivAt p.1
        ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
      exact (dt_eq_fderiv (hdtg_cd.differentiable smTop_ne_zero p)).symm ▸ h1
    have hdg0 : HasDerivAt (fun s : ℝ => g (s, p.2)) (dt g p) p.1 := by
      have h1 := (hg.differentiable smTop_ne_zero p).hasFDerivAt.comp_hasDerivAt p.1
        ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
      exact (dt_eq_fderiv (hg.differentiable smTop_ne_zero p)).symm ▸ h1
    have hhd : HasDerivAt (fun s : ℝ => Real.exp (-τ * s) * (dt g (s, p.2) - τ * g (s, p.2)))
        ((-τ * Real.exp (-τ * p.1)) * (dt g p - τ * g p) +
          Real.exp (-τ * p.1) * (dt (dt g) p - τ * dt g p)) p.1 :=
      he.mul (hdg1.sub (hdg0.const_mul τ))
    have hfun : (fun s => dt v (s, p.2)) = fun s => Real.exp (-τ * s) * (dt g (s, p.2) - τ * g (s, p.2)) :=
      funext fun s => hdt_v (s, p.2)
    change deriv (fun s => dt v (s, p.2)) p.1 = _
    rw [hfun, hhd.deriv]; ring
  have hdθ2_v : dθ (dθ v) p = Real.exp (-τ * p.1) * dθ (dθ g) p := by
    have h1 : ∀ q : ℝ × ℝ, dθ v q = Real.exp (-τ * q.1) * dθ g q := fun q => by
      unfold dθ; dsimp only [v]
      exact deriv_const_mul _ ((hg.differentiable smTop_ne_zero q).comp q.2
        ((differentiableAt_const _).prodMk differentiableAt_id))
    have hfun : (fun s : ℝ => dθ v (p.1, s)) = fun s => Real.exp (-τ * p.1) * dθ g (p.1, s) :=
      funext fun s => h1 (p.1, s)
    change deriv (fun s : ℝ => dθ v (p.1, s)) p.2 = _
    rw [hfun]
    have hdiff_θ : DifferentiableAt ℝ (dθ g ∘ fun s : ℝ => (p.1, s)) p.2 :=
      ((contDiff_dθ (by rwa [hsm] : ContDiff ℝ (smTop + 1) g)).differentiable smTop_ne_zero p).comp p.2
        ((differentiableAt_const p.1).prodMk differentiableAt_id)
    exact deriv_const_mul _ hdiff_θ
  rw [hdt2_v, hdt_v p, hdθ2_v]; dsimp only [v]; ring

lemma cylinder_grad_exp_le {τ : ℝ} (hτ_ge : (3 / 2 : ℝ) ≤ τ)
    {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ smTop g) (p : ℝ × ℝ) :
    let v : ℝ × ℝ → ℝ := fun q => Real.exp (-τ * q.1) * g q
    Real.exp (-2 * τ * p.1) * (dt g p ^ 2 + dθ g p ^ 2 + g p ^ 2) ≤
      3 * (dt v p ^ 2 + dθ v p ^ 2 + τ ^ 2 * v p ^ 2) := by
  intro v
  have hdt_v : dt v p = Real.exp (-τ * p.1) * (dt g p - τ * g p) := cylinder_dt_exp τ hg p
  have hdθ_v : dθ v p = Real.exp (-τ * p.1) * dθ g p := by
    unfold dθ; dsimp only [v]
    exact deriv_const_mul _ ((hg.differentiable smTop_ne_zero p).comp p.2
      ((differentiableAt_const _).prodMk differentiableAt_id))
  have he2 : Real.exp (-τ * p.1) ^ 2 = Real.exp (-2 * τ * p.1) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [hdt_v, hdθ_v]; dsimp only [v]
  have he_nn : 0 ≤ Real.exp (-2 * τ * p.1) := (Real.exp_pos _).le
  have hstep : dt g p ^ 2 + dθ g p ^ 2 + g p ^ 2 ≤
      3 * ((dt g p - τ * g p) ^ 2 + dθ g p ^ 2 + τ ^ 2 * g p ^ 2) := by
    have hτ2 : (1 : ℝ) ≤ (3 / 2 : ℝ) * τ ^ 2 := by nlinarith [hτ_ge]
    nlinarith [sq_nonneg (dt g p - (3 / 2 : ℝ) * τ * g p),
      mul_nonneg (sub_nonneg.mpr hτ2) (sq_nonneg (g p)), sq_nonneg (dθ g p)]
  have hrhs : 3 * ((Real.exp (-τ * p.1) * (dt g p - τ * g p)) ^ 2 +
      (Real.exp (-τ * p.1) * dθ g p) ^ 2 + τ ^ 2 * (Real.exp (-τ * p.1) * g p) ^ 2) =
      Real.exp (-2 * τ * p.1) * (3 * ((dt g p - τ * g p) ^ 2 + dθ g p ^ 2 + τ ^ 2 * g p ^ 2)) := by
    rw [← he2]; ring
  rw [hrhs]
  exact mul_le_mul_of_nonneg_left hstep he_nn

end Carleman
end GeoFreeBdy
