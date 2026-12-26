import Conjectures.TriangleLogSaving.Br01.Z13Odds

section PartRemove
noncomputable section
namespace Osc
open Filter MeasureTheory Topology Complex
open scoped Classical

def patch (h : ℂ → ℂ) (x : ℂ) := limUnder (𝓝[≠] x) h

lemma patch_eq {h : ℂ → ℂ} {x : ℂ} (hc : ContinuousAt h x) :
    patch h x = h x := hc.continuousWithinAt.tendsto.limUnder_eq

lemma patch_analytic {h g : ℂ → ℂ} {x : ℂ} (hg : AnalyticAt ℂ g x)
    (he : g =ᶠ[𝓝[≠] x] h) : AnalyticAt ℂ (patch h) x := by
  apply hg.congr
  have ha := eventually_nhdsWithin_iff.mp he
  filter_upwards [hg.eventually_analyticAt, ha.eventually_nhds] with y hy hy'
  by_cases eq : y = x
  · subst y
    exact (Tendsto.congr' he hg.continuousAt.continuousWithinAt.tendsto).limUnder_eq.symm
  · have hl : g =ᶠ[𝓝 y] h := by
      filter_upwards [hy', isOpen_compl_singleton.mem_nhds eq] with z hz hne
      exact hz hne
    exact (Tendsto.congr' (hl.filter_mono nhdsWithin_le_nhds)
      hy.continuousAt.continuousWithinAt.tendsto).limUnder_eq.symm

def principal (F : ℂ → ℂ) (w z : ℂ) := (analyticOrderNatAt F w:ℂ) / (z-w)

lemma pole_part {F : ℂ → ℂ} {x : ℂ} (hf : AnalyticAt ℂ F x)
    (hn : analyticOrderAt F x ≠ ⊤) :
    ∃ g, AnalyticAt ℂ g x ∧ (fun z => principal F x z + g z) =ᶠ[𝓝[≠] x] logDeriv F := by
  obtain ⟨h,ha,hx,he⟩ := hf.analyticOrderAt_ne_top.mp hn
  let m := analyticOrderNatAt F x
  let f := (fun z : ℂ => z^m) ∘ (fun z => z-x)
  have e : F =ᶠ[𝓝 x] f*h := he
  refine ⟨logDeriv h, ha.deriv.div ha hx, ?_⟩
  filter_upwards [e.filter_mono nhdsWithin_le_nhds, e.deriv.filter_mono nhdsWithin_le_nhds,
    ((ha.continuousAt.eventually_ne hx).filter_mono nhdsWithin_le_nhds),
    ha.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with z ez dz nz az zx
  have ne : z - x ≠ 0 := sub_ne_zero.mpr zx
  have e₁ : logDeriv F z = logDeriv (f*h) z := by rw [logDeriv_apply, ez, dz, logDeriv_apply]
  have e₂ : logDeriv f z = principal F x z := by
    unfold f
    rw [logDeriv_comp (by fun_prop) (by fun_prop), logDeriv_pow]
    simp [m,principal]
  rw [e₁, logDeriv_mul (f := f) z (pow_ne_zero m ne) nz (by unfold f; fun_prop) az.differentiableAt, e₂]

def rational (F : ℂ → ℂ) (S : Finset ℂ) := ∑ w ∈ S, principal F w

lemma rat_analytic {x : ℂ} {S : Finset ℂ} (F : ℂ → ℂ) (h : x ∉ S) :
    AnalyticAt ℂ (rational F S) x := by
  refine S.analyticAt_sum (f := principal F) fun w hw => ?_
  have ne : x-w ≠ 0 := sub_ne_zero.mpr (by rintro rfl; exact h hw)
  have hu : AnalyticAt ℂ (fun z => z - w) x := by fun_prop
  have hc : AnalyticAt ℂ (fun _ => (analyticOrderNatAt F w:ℂ)) x := analyticAt_const
  exact hc.div hu ne

lemma patch_rat {x : ℂ} {S : Finset ℂ} {F : ℂ → ℂ} (hf : AnalyticAt ℂ F x)
    (hs : x ∈ S ↔ F x = 0) (hn : analyticOrderAt F x ≠ ⊤) :
    AnalyticAt ℂ (patch (logDeriv F - rational F S)) x := by
  by_cases h : x ∈ S
  · obtain ⟨g,ha,he⟩ := pole_part hf hn
    apply patch_analytic (ha.sub (rat_analytic (S := S.erase x) F (Finset.notMem_erase _ _)))
    filter_upwards [he] with z hz
    rw [Pi.sub_apply, Pi.sub_apply, ← hz, rational, rational, ← S.sum_erase_add (principal F) h,
      Pi.add_apply]
    ring
  · have h₀ := (hf.deriv.div hf (mt hs.mpr h)).sub (rat_analytic F h)
    exact patch_analytic h₀ EventuallyEq.rfl
end Osc
end
end PartRemove

section PartTrace
noncomputable section
namespace Osc
open Filter MeasureTheory Topology Complex
open scoped Classical

def trace (F f : ℂ → ℂ) (S : Finset ℂ) := ∑ w ∈ S, (analyticOrderNatAt F w:ℂ) * f w

lemma rational_integral {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (F : ℂ → ℂ) (S : Finset ℂ) :
    Integrable (fun z => barD f z * rational F S z) ∧
      (∫ z, barD f z * rational F S z) = -mass * trace F f S := by
  let g := fun (w z : ℂ) => (analyticOrderNatAt F w:ℂ) * (barD f z * (z-w)⁻¹)
  have he : (fun z => barD f z * rational F S z) = fun z => ∑ w ∈ S, g w z := by
    ext1 z
    rw [rational, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    unfold principal g
    ring
  have hi (w : ℂ) (_ : w ∈ S) : Integrable (g w) :=
    (int_pole (barD_cont hf) (barD_compact hc) w).const_mul _
  rw [he, integral_finsetSum _ hi]
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  unfold g
  rw [integral_const_mul, kernel_id hf hc]
  ring
end Osc
end
end PartTrace

section PartWeighted
/-! Weighted sums of zeros with orders. -/
noncomputable section
namespace Osc
open Filter MeasureTheory Topology Complex
open scoped Classical

theorem weighted {F f : ℂ → ℂ} {S : Finset ℂ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (hF : ∀ z ∈ tsupport f, AnalyticAt ℂ F z)
    (hS : ∀ z ∈ tsupport f, z ∈ S ↔ F z = 0)
    (hn : ∀ z ∈ S, 0 < analyticOrderNatAt F z) :
    Integrable (fun z => barD f z * logDeriv F z) ∧
      (∫ z, barD f z * logDeriv F z) = -mass * trace F f S := by
  let g := logDeriv F - rational F S
  have ha (z : ℂ) (hz : z ∈ tsupport f) : AnalyticAt ℂ (patch g) z := by
    apply patch_rat (hF z hz) (hS z hz)
    by_cases he : F z = 0
    · exact fun ht => (hn z ((hS z hz).mpr he)).ne'
        (by simp [analyticOrderNatAt, ht])
    · rw [(hF _ hz).analyticOrderAt_eq_zero.mpr he]
      simp
  obtain ⟨hi,hv⟩ := holo_zero hf hc ha
  obtain ⟨hj,hw⟩ := rational_integral hf hc F S
  have he : (fun z => barD f z * logDeriv F z) =ᵐ[volume]
      fun z => barD f z * patch g z + barD f z * rational F S z := by
    have hs : ∀ᵐ z : ℂ ∂volume, z ∉ S := by
      rw [ae_iff]
      simpa using S.finite_toSet.countable.measure_zero (volume : Measure ℂ)
    filter_upwards [hs] with z hz'
    by_cases hx : z ∈ tsupport f
    · have h₀ := hF z hx
      have h₁ : F z ≠ 0 := mt (hS z hx).mpr hz'
      have hg : AnalyticAt ℂ g z := (h₀.deriv.div h₀ h₁).sub (rat_analytic F hz')
      rw [patch_eq hg.continuousAt, show g z = logDeriv F z - rational F S z from rfl]
      ring
    · simp [barD_vanish hx]
  refine ⟨(hi.add hj).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_add hi hj, hv, zero_add, hw]
end Osc
end
end PartWeighted

section PartTranslation
noncomputable section
namespace Osc
open MeasureTheory Filter Topology Complex

lemma right_deriv {f g : ℂ → ℂ} (hf : Continuous f) (hc : HasCompactSupport f)
    (hg : ContDiff ℝ 1 g) (hk : HasCompactSupport g) (v : ℂ) :
    Integrable (fun z => f z * fderiv ℝ g z v) ∧
    HasDerivAt (fun r : ℝ => ∫ z, f z * g (z + r • v))
      (∫ z, f z * fderiv ℝ g z v) 0 := by
  obtain ⟨B,hB⟩ := (supp_compact hk v).exists_bound_of_continuous
    ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  let F := fun (r : ℝ) (z : ℂ) => f z * g (z + r • v)
  let H := fun (r : ℝ) (z : ℂ) => f z * fderiv ℝ g (z + r • v) v
  have h0 (r : ℝ) : Continuous (F r) := by unfold F; fun_prop
  have h1 (r : ℝ) : Continuous (H r) :=
    hf.mul (((hg.continuous_fderiv one_ne_zero).comp
      (continuous_id.add continuous_const)).clm_apply continuous_const)
  have h2 (z : ℂ) (r : ℝ) : HasDerivAt (fun r => F r z) (H r z) r := by
    have hq : HasDerivAt (fun s : ℝ => z + s • v) v r := by
      simpa using (((hasDerivAt_id' r).smul_const v).const_add z)
    exact (((hg.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt r hq).const_mul (f z))
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (F := F) (F' := H)
    (bound := fun z => ‖f z‖ * B) (x₀ := 0) (s := Set.univ) Filter.univ_mem
    (Eventually.of_forall fun r => (h0 r).aestronglyMeasurable)
    ((h0 _).integrable_of_hasCompactSupport hc.mul_right)
    ((h1 _).aestronglyMeasurable)
    (Eventually.of_forall fun z r _ => by
      unfold H; rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _))
    ((hf.integrable_of_hasCompactSupport hc).norm.mul_const B)
    (Eventually.of_forall fun z r _ => h2 z r)
  simpa [H,F] using h
end Osc
end
end PartTranslation

section PartDTransfer
noncomputable section
namespace Osc
open MeasureTheory Filter Topology Complex

lemma ip_bound {f g : ℂ → ℂ} {K : ℝ} (hk0 : 0 ≤ K)
    (hL : ∀ z w : ℂ, ‖f z - f w‖ ≤ K * ‖z-w‖)
    (hf : Continuous f) (hc : HasCompactSupport f)
    (hg : ContDiff ℝ 1 g) (hk : HasCompactSupport g)
    (v : ℂ) (hv : ‖v‖ = 1) :
    ‖∫ z, f z * fderiv ℝ g z v‖ ≤ K * ∫ z, ‖g z‖ := by
  apply le_of_tendsto (right_deriv hf hc hg hk v).2.tendsto_slope_zero.norm
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : r ≠ (0 : ℝ) := hr
  let A : ℂ → ℂ := fun z => f (z-r • v) * g z
  let B : ℂ → ℂ := fun z => f z * g z
  have he : (∫ z, f z * g (z + (0 + r) • v)) = ∫ z, A z := by
    rw [← integral_add_right_eq_self A (r • v)]
    simp [A]
  have hi : Integrable A :=
    ((hf.comp (continuous_id.sub continuous_const)).mul hg.continuous).integrable_of_hasCompactSupport
      hk.mul_left
  have hj : Integrable B := (hf.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_right
  rw [he, zero_smul, show (∫ z, f z * g (z + 0)) = ∫ z, B z by simp [B],
    ← integral_sub hi hj, ← integral_smul, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hg.continuous.integrable_of_hasCompactSupport hk).norm.const_mul K) ?_
  filter_upwards with z
  change ‖r⁻¹ • (f (z-r • v) * g z - f z * g z)‖ ≤ K * ‖g z‖
  rw [← sub_mul, norm_smul, norm_inv, norm_mul, ← mul_assoc, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (inv_mul_le_iff₀ (abs_pos.mpr hr')).mpr
  simpa [sub_right_comm z (r • v) z, norm_smul, hv, mul_comm] using hL (z - r • v) z

lemma ibp_dir {f g : ℂ → ℂ} {K : ℝ} (hk0 : 0 ≤ K)
    (hL : ∀ z w : ℂ, ‖f z - f w‖ ≤ K * ‖z-w‖)
    (hf : Continuous f) (hc : HasCompactSupport f)
    (hg : ContDiff ℝ 1 g) (hk : HasCompactSupport g) :
    ‖∫ z, f z * dirD g z‖ ≤ 2 * K * ∫ z, ‖g z‖ := by
  simp only [dirD, mul_sub, mul_left_comm _ I]
  have ha := (right_deriv hf hc hg hk 1).1
  have hb := (right_deriv hf hc hg hk I).1
  rw [integral_sub ha (hb.const_mul I), integral_const_mul, two_mul, add_mul]
  apply (norm_sub_le ..).trans
  rw [norm_mul, norm_I, one_mul]
  exact add_le_add (ip_bound hk0 hL hf hc hg hk _ norm_one)
    (ip_bound hk0 hL hf hc hg hk _ norm_I)
end Osc
end
end PartDTransfer

section PartLocal
noncomputable section
namespace Osc
open MeasureTheory Filter Topology Complex

lemma extend {D S : Set ℂ} {g : ℂ → ℂ} (hd : IsCompact D)
    (hs : IsClosed S) (hsub : S ⊆ interior D) (hg : ∀ z ∈ D, ContDiffAt ℝ 1 g z) :
    ∃ u : ℂ → ℂ, HasCompactSupport u ∧ ContDiff ℝ 1 u ∧
      (∀ z ∈ S, g =ᶠ[𝓝 z] u) ∧ (∫ z, ‖u z‖) ≤ (∫ z in D, ‖g z‖) := by
  obtain ⟨V,ho,hv,hcl⟩ := normal_exists_closure_subset hs isOpen_interior hsub
  obtain ⟨b,hb,hbr,hbs,hb1⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := 1) isOpen_interior isClosed_closure hcl
  let p : ℂ → ℂ := fun z => b z
  have pb : ContDiff ℝ 1 p := ofRealCLM.contDiff.comp hb
  have hp : tsupport p ⊆ D := by
    apply closure_minimal _ hd.isClosed
    intro z hz
    apply interior_subset
    rw [← hbs, Function.mem_support]
    exact fun he => hz (by simp [p,he])
  have pc : HasCompactSupport p := hd.of_isClosed_subset (isClosed_tsupport _) hp
  let u := fun z => p z * g z
  have hc : ContDiff ℝ 1 u := local_product pb (fun z hz => hg z (hp hz))
  refine ⟨u, pc.mul_right, hc, ?_, ?_⟩
  · intro z hz
    filter_upwards [ho.mem_nhds (hv hz)] with w hw
    simp [u,p,(hb1 w).mp (subset_closure hw)]
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D) (f := fun z => ‖u z‖)
      (fun z hz => by simp [u,image_eq_zero_of_notMem_tsupport (mt (@hp z) hz)])]
    have hcg : ContinuousOn g D := fun z hz => (hg z hz).continuousAt.continuousWithinAt
    refine setIntegral_mono_on (hc.continuous.norm.continuousOn.integrableOn_compact hd)
      (hcg.norm.integrableOn_compact hd) hd.measurableSet fun z hz => ?_
    have hval : b z ∈ Set.Icc (0:ℝ) 1 := hbr (Set.mem_range_self z)
    simp only [u, p, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hval.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hval.2

lemma dirD_congr {f g : ℂ → ℂ} {z : ℂ} (he : f =ᶠ[𝓝 z] g) :
    dirD f z = dirD g z := by rw [dirD, dirD, he.fderiv_eq]

lemma local_ibp {D : Set ℂ} {f g : ℂ → ℂ} {K : ℝ} (hd : IsCompact D)
    (hf : Continuous f) (hsub : tsupport f ⊆ interior D)
    (hk : 0 ≤ K) (hL : ∀ z w : ℂ, ‖f z - f w‖ ≤ K * ‖z-w‖)
    (hg : ∀ z ∈ D, ContDiffAt ℝ 1 g z) :
    ‖∫ z in D, f z * dirD g z‖ ≤ 2 * K * ∫ z in D, ‖g z‖ := by
  obtain ⟨u,hc,hu,he,hb⟩ := extend hd (isClosed_tsupport _) hsub hg
  have hs : tsupport f ⊆ D := hsub.trans interior_subset
  have ht := hd.of_isClosed_subset (isClosed_tsupport _) hs
  have hi : (fun z => f z * dirD g z) = fun z => f z * dirD u z := by
    ext1 z
    by_cases h : z ∈ tsupport f
    · rw [dirD_congr (he _ h)]
    · simp [image_eq_zero_of_notMem_tsupport h]
  rw [hi, setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun z hz => by simp [image_eq_zero_of_notMem_tsupport (mt (@hs z) hz)])]
  exact (ibp_dir hk hL hf ht hu hc).trans (mul_le_mul_of_nonneg_left hb (by positivity))
end Osc
end
end PartLocal

section PartHeat
noncomputable section
namespace Osc
open MeasureTheory Filter Topology Complex
open scoped ComplexConjugate

def lift (q : ℂ → ℝ) (z : ℂ) : ℂ := q z
def damp (q : ℂ → ℝ) (F : ℂ → ℂ) (t : ℝ) (z : ℂ) :=
  Real.exp (-(t^2 * (q z * ‖F z‖^2)))
def mark (q : ℂ → ℝ) (F : ℂ → ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  2*t*q z*conj (F z)*deriv F z*(damp q F t z:ℂ)

lemma dirD_mul {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    dirD (f*g) z = dirD f z * g z + f z * dirD g z := by
  simp only [dirD, (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv, add_apply, smul_apply, smul_eq_mul]
  ring

lemma dirD_hol {F : ℂ → ℂ} {z : ℂ} (h : DifferentiableAt ℂ F z) :
    dirD F z = 2 * deriv F z := by
  simp [dirD, (h.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv,
    smul_eq_mul, ← mul_assoc]
  ring

lemma dirD_anti {F : ℂ → ℂ} {z : ℂ} (h : DifferentiableAt ℂ F z) :
    dirD (conj ∘ F) z = 0 := by
  have hh := (conjCLE.hasFDerivAt (x := F z)).comp z
    (h.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  change dirD (conjCLE ∘ F) z = 0
  rw [dirD, hh.fderiv]
  simp [smul_eq_mul, ← mul_assoc]

lemma dirD_damp {q : ℂ → ℝ} {F : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ F z)
    (hq : DifferentiableAt ℝ q z) (t : ℝ) :
    dirD (lift (damp q F t)) z = -(t:ℂ) * mark q F t z -
      (t:ℂ)^2 * dirD (lift q) z * (‖F z‖:ℂ)^2 * (damp q F t z:ℂ) := by
  let c : ℂ → ℂ := fun _ => -(t:ℂ)^2
  let b := c * (lift q * (F * (conj ∘ F)))
  have he : lift (damp q F t) = fun x => Complex.exp (b x) := by
    ext1 x
    simp [b,c,lift,damp,mul_conj,normSq_eq_norm_sq]
  have h₁ : DifferentiableAt ℝ (lift q) z := ofRealCLM.differentiableAt.comp z hq
  have h₂ := hf.restrictScalars ℝ
  have h₃ : DifferentiableAt ℝ (conj ∘ F) z := conjCLE.differentiableAt.comp z h₂
  have h₄ : DifferentiableAt ℝ c z := differentiableAt_const _
  have hb : DifferentiableAt ℝ b z := h₄.mul (h₁.mul (h₂.mul h₃))
  have hx : dirD (lift (damp q F t)) z = (damp q F t z:ℂ) * dirD b z := by
    change _ = lift (damp q F t) z * dirD b z
    rw [he]
    simp [dirD,hb.hasFDerivAt.cexp.fderiv,smul_eq_mul]
    ring
  have hc : dirD c z = 0 := by simp [c,dirD]
  rw [hx, show b = _ from (rfl : b = c * (lift q * (F * (conj ∘ F)))),
    dirD_mul h₄ (h₁.mul (h₂.mul h₃)), dirD_mul h₁ (h₂.mul h₃),
    dirD_mul h₂ h₃, dirD_hol hf, dirD_anti hf, hc]
  simp [lift, c, mark, mul_conj, normSq_eq_norm_sq]
  ring
end Osc
end
end PartHeat

section PartFrame
noncomputable section
namespace Osc
open MeasureTheory Filter Topology Complex
open scoped ComplexConjugate

structure Test (D : Set ℂ) (f : ℂ → ℂ) (K : ℝ) : Prop where
  comp : IsCompact D
  sm : ContDiff ℝ 1 f
  sub : tsupport f ⊆ interior D
  one : 1 ≤ K
  bound : ∀ z ∈ D, ‖barD f z‖ ≤ K
  lip : ∀ z w, ‖barD f z - barD f w‖ ≤ K * ‖z-w‖

structure Gain (D : Set ℂ) (q : ℂ → ℝ) (K : ℝ) : Prop where
  sm : ∀ z ∈ D, ContDiffAt ℝ 1 q z
  pos : ∀ z ∈ D, 1 ≤ K * q z
  budget : ∀ z ∈ D, ‖dirD (lift q) z‖ ≤ K * q z

variable {D : Set ℂ} {f F : ℂ → ℂ} {q : ℂ → ℝ} {K : ℝ}

lemma Test.compact (h : Test D f K) : HasCompactSupport f :=
  h.comp.of_isClosed_subset (isClosed_tsupport _) (h.sub.trans interior_subset)

lemma Test.nn (h : Test D f K) : 0 ≤ K := zero_le_one.trans h.one

lemma Test.bar_sub (h : Test D f K) : tsupport (barD f) ⊆ interior D := by
  refine Set.Subset.trans (closure_minimal ?_ (isClosed_tsupport f)) h.sub
  exact fun z hz => by_contra fun hn => hz (barD_vanish hn)

lemma Gain.qpos (h : Gain D q K) (hk : 0 ≤ K) (z : ℂ) (hz : z ∈ D) : 0 < q z := by
  by_contra! hn
  exact not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hk hn) (zero_lt_one.trans_le (h.pos z hz))

lemma Gain.damp_cd (h : Gain D q K) (ha : AnalyticOnNhd ℂ F D) (t : ℝ) (z : ℂ) (hz : z ∈ D) :
    ContDiffAt ℝ 1 (damp q F t) z := by
  have hh : ContDiffAt ℝ 1 F z := (ha z hz).contDiffAt.restrict_scalars ℝ
  have hq := h.sm z hz
  unfold damp
  exact (contDiffAt_const.mul (hq.mul (hh.norm_sq (𝕜 := ℝ)))).neg.exp

lemma Gain.damp_cont (h : Gain D q K) (ha : AnalyticOnNhd ℂ F D) (t : ℝ) :
    ContinuousOn (damp q F t) D := fun z hz =>
  (h.damp_cd ha t z hz).continuousAt.continuousWithinAt

lemma Gain.mark_cont (h : Gain D q K) (ha : AnalyticOnNhd ℂ F D) (t : ℝ) :
    ContinuousOn (mark q F t) D := by
  have hq : ContinuousOn q D := fun z hz => (h.sm z hz).continuousAt.continuousWithinAt
  have hu := h.damp_cont ha t
  have hc := ha.continuousOn
  have hd : ContinuousOn (deriv F) D := fun z hz => (ha z hz).deriv.continuousAt.continuousWithinAt
  unfold mark
  fun_prop

lemma damp_pos (q : ℂ → ℝ) (F : ℂ → ℂ) (t : ℝ) (z : ℂ) : 0 < damp q F t z :=
  Real.exp_pos _
lemma damp_le {z : ℂ} (hp : 0 ≤ q z) (F : ℂ → ℂ) (t : ℝ) : damp q F t z ≤ 1 :=
  Real.exp_le_one_iff.mpr (by simp only [neg_nonpos]; positivity)

lemma damp_ineq (u : ℝ) (hu : 0 ≤ u) :
    Real.exp (-u) ≤ Real.exp (-(u/4)) ∧ u * Real.exp (-u) ≤ 2 * Real.exp (-(u/4)) := by
  have h := Real.add_one_le_exp (3*u/4)
  refine ⟨Real.exp_le_exp.mpr (by linarith), ?_⟩
  have he : Real.exp (-(u/4)) = Real.exp (3*u/4) * Real.exp (-u) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [he, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
end Osc
end
end PartFrame
