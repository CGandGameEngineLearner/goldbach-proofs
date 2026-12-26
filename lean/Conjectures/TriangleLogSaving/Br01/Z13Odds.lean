import Conjectures.TriangleLogSaving.Br01.Z05Group
import Conjectures.TriangleLogSaving.Br01.Z09Lp
import Mathlib

section PartOdds
noncomputable section
namespace Osc
open MeasureTheory Finset Complex
open PrimeRows (X)
variable {K n : ℕ} {G : ℂ → ℂ} {d : ℕ → ℝ}

lemma level_pos (hn : 0 < n) (z : ℂ) : 0 < level G d z n := by
  exact div_pos (mul_pos (by norm_num) (Real.cosh_pos _)) (Real.sqrt_pos.mpr (by positivity))

lemma level_bound (hn : 0 < n) (z : ℂ) : (level G d z n)⁻¹^2 ≤ (n:ℝ)/4 := by
  rw [level,inv_div,div_pow,Real.sq_sqrt (by positivity)]
  exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by
    nlinarith [Real.one_le_cosh (offset G d z n).im])

def patches (hK : 16 ≤ K) (G : ℂ → ℂ) (d : ℕ → ℝ) (z : ℂ) :
    Tiny.Patch (fun x => (rnd G K d x z).re) where
  ids := upperOdd K
  ne := card_pos.mp (by have := upperOdd_card hK; omega)
  f := continuous_re.comp (rnd_cont G K d z)
  c := fun i => level G d z i.val
  a := fun i => (offset G d z i.val).re
  pos i hi := (level_pos (by have := upperOdd_large hK hi; omega) z).ne'
  size i hi := by
    have hu : (K:ℝ) ≤ 16*((upperOdd K).card:ℝ) := by exact_mod_cast upperOdd_card hK
    have hv := upperOdd_large hK hi
    have hn : (i.val:ℝ) ≤ K := by exact_mod_cast hv.2
    exact (level_bound (n := i.val) (by omega) z).trans (by linarith)
  wave i hi x := num_projection hK hi z x

lemma rnd_negative (hK : 16 ≤ K) (G : ℂ → ℂ) (d : ℕ → ℝ) (z : ℂ) :
    (∀ᵐ x ∂cube (Fin (K+1)), rnd G K d x z ≠ 0) ∧
    Integrable (fun x => ‖rnd G K d x z‖^(-(1/12):ℝ)) (cube (Fin (K+1))) ∧
    (∫ x, ‖rnd G K d x z‖^(-(1/12):ℝ) ∂cube (Fin (K+1))) ≤ 130 :=
  (patches hK G d z).negative (rnd_cont G K d z) (fun _ => rfl)
end Osc
end
end PartOdds

section PartAveraging
noncomputable section
namespace Osc
open MeasureTheory Filter
open scoped ENNReal
variable {X Y E : Type} [MeasurableSpace X] [MeasurableSpace Y] [NormedAddCommGroup E]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsFiniteMeasure ν]
    {p : ℕ} {A : ℝ} {F : X → Y → E}

lemma int_prod_aux {G : X → Y → ℝ} {C : ℝ}
    (hm : AEStronglyMeasurable (Function.uncurry G) (μ.prod ν))
    (hi : ∀ᵐ y ∂ν, Integrable (fun x => G x y) μ ∧ (∫ x, ‖G x y‖ ∂μ) ≤ C) :
    Integrable (Function.uncurry G) (μ.prod ν) := by
  refine (integrable_prod_iff' hm).mpr ⟨hi.mono (fun _ h => h.1), ?_⟩
  refine Integrable.of_bound hm.norm.prod_swap.integral_prod_right' C ?_
  filter_upwards [hi] with y hy
  change ‖∫ x, ‖G x y‖ ∂μ‖ ≤ C
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  exact hy.2

lemma Mom.prod_power (hm : AEStronglyMeasurable (Function.uncurry F) (μ.prod ν))
    (hi : ∀ᵐ y ∂ν, Mom μ p (fun x => F x y) A) :
    Integrable (fun u : X × Y => ‖F u.1 u.2‖^p) (μ.prod ν) := by
  apply int_prod_aux (G := fun x y => ‖F x y‖^p) (C := A^p)
  · exact (hm.norm.aemeasurable.pow_const p).aestronglyMeasurable
  filter_upwards [hi] with y hy
  refine ⟨hy.power_int, ?_⟩
  simpa using hy.power

lemma Mom.prod (hp : 1 ≤ p)
    (hm : AEStronglyMeasurable (Function.uncurry F) (μ.prod ν))
    (hi : ∀ᵐ y ∂ν, Mom μ p (fun x => F x y) A) :
    Integrable (Function.uncurry F) (μ.prod ν) :=
  (lp_nat hp hm (prod_power hm hi)).integrable (by exact_mod_cast hp)

lemma Mom.integral [NormedSpace ℝ E] (hp : 1 ≤ p) (ha : 0 ≤ A)
    (hm : AEStronglyMeasurable (Function.uncurry F) (μ.prod ν))
    (hi : ∀ᵐ y ∂ν, Mom μ p (fun x => F x y) A) :
    Mom μ p (fun x => ∫ y, F x y ∂ν) (A * ν.real Set.univ) := by
  have hx := prod_power hm hi
  have hy := prod hp hm hi
  apply Mom.from_mono hp (mul_nonneg ha measureReal_nonneg)
    hy.integral_prod_left.aestronglyMeasurable
    (hx.integral_prod_left.mul_const ((ν.real Set.univ)^(p-1)))
  · filter_upwards [hx.prod_right_ae,hy.prod_right_ae] with x ht hu
    exact integral_power hp hu.aestronglyMeasurable ht
  rw [integral_mul_const,integral_integral_swap (f := fun x y => ‖F x y‖^p) hx]
  have hb : (∫ y, ∫ x, ‖F x y‖^p ∂μ ∂ν) ≤ ∫ _y, A^p ∂ν := by
    exact integral_mono_ae hx.integral_prod_right (integrable_const _)
      (hi.mono fun y h => h.power)
  apply (mul_le_mul_of_nonneg_right hb (pow_nonneg measureReal_nonneg _)).trans
  rw [integral_const, smul_eq_mul,mul_comm (ν.real _),mul_assoc,← pow_succ',
    Nat.sub_add_cancel hp,mul_pow]
end Osc
end
end PartAveraging

section PartPlane
/-! First order integration on the complex plane. -/
noncomputable section
namespace Osc
open MeasureTheory Filter Topology Complex
open scoped ComplexConjugate

def barD (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  fderiv ℝ f z 1 + I * fderiv ℝ f z I

def dirD (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  fderiv ℝ f z 1 - I * fderiv ℝ f z I

lemma barD_of_has {f : ℂ → ℂ} {z : ℂ} {L : ℂ →L[ℝ] ℂ}
    (h : HasFDerivAt f L z) : barD f z = L 1 + I * L I := by
  rw [barD, h.fderiv]

lemma barD_holo {f : ℂ → ℂ} {z : ℂ} (h : DifferentiableAt ℂ f z) : barD f z = 0 := by
  rw [barD_of_has (h.hasFDerivAt.restrictScalars ℝ)]
  simp [h.hasDerivAt.hasFDerivAt.fderiv, smul_eq_mul, ← mul_assoc]

lemma barD_mul {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    barD (fun w => f w * g w) z = barD f z * g z + f z * barD g z := by
  change barD (f * g) z = _
  rw [barD_of_has (hf.hasFDerivAt.mul hg.hasFDerivAt)]
  simp [barD, smul_eq_mul]
  ring

lemma supp_compact {f : ℂ → ℂ} (hc : HasCompactSupport f) (v : ℂ) :
    HasCompactSupport (fun z => fderiv ℝ f z v) := by
  exact (hc.fderiv ℝ).comp_left (g := fun (L : ℂ →L[ℝ] ℂ) => L v) rfl

lemma barD_cont {f : ℂ → ℂ} (h : ContDiff ℝ 1 f) : Continuous (barD f) :=
  ((h.continuous_fderiv one_ne_zero).clm_apply continuous_const).add
    (continuous_const.mul ((h.continuous_fderiv one_ne_zero).clm_apply continuous_const))

lemma barD_compact {f : ℂ → ℂ} (hc : HasCompactSupport f) :
    HasCompactSupport (barD f) := by
  exact (supp_compact hc 1).add (supp_compact hc I).mul_left

lemma barD_ibp {f g : ℂ → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hg : ContDiff ℝ 1 g) :
    (∫ z, barD f z * g z) = -(∫ z, f z * barD g z) := by
  have cf (v : ℂ) := (hf.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := v))
  have cg (v : ℂ) := (hg.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := v))
  have ha (v : ℂ) : Integrable (fun z => fderiv ℝ f z v * g z) :=
    ((cf v).mul hg.continuous).integrable_of_hasCompactSupport (supp_compact hc v).mul_right
  have hb (v : ℂ) : Integrable (fun z => f z * fderiv ℝ g z v) :=
    (hf.continuous.mul (cg v)).integrable_of_hasCompactSupport hc.mul_right
  have he (v : ℂ) := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (ha v) (hb v)
    ((hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_right)
    (fun z _ => hf.differentiable one_ne_zero z)
    (fun z _ => hg.differentiable one_ne_zero z)
  simp only [barD, add_mul, mul_add, mul_assoc I, mul_left_comm _ I]
  rw [integral_add (ha 1) ((ha I).const_mul I), integral_add (hb 1) ((hb I).const_mul I),
    integral_const_mul, integral_const_mul, he 1, he I]
  ring
end Osc
end
end PartPlane

section PartPole
noncomputable section
namespace Osc
open MeasureTheory Filter Topology Complex
open scoped ComplexConjugate

def reg (a : ℝ) (z : ℂ) := conj z / ((a : ℂ) + z * conj z)

lemma den_ne {a : ℝ} (ha : 0 < a) (z : ℂ) : (a : ℂ) + z * conj z ≠ 0 := by
  rw [Complex.mul_conj, ← ofReal_add, ofReal_ne_zero]
  exact (add_pos_of_pos_of_nonneg ha (normSq_nonneg _)).ne'

lemma reg_cd {a : ℝ} (ha : 0 < a) (w : ℂ) :
    ContDiff ℝ 1 (fun z : ℂ => reg a (z - w)) := by
  have H : ContDiff ℝ 1 (fun z => conj (z-w)) :=
    conjCLE.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)
  unfold reg
  simp only [div_eq_mul_inv]
  apply ContDiff.mul H
  apply ContDiff.inv (contDiff_const.add ((contDiff_id.sub contDiff_const).mul H))
  exact fun z => den_ne ha _

lemma barD_conj (w z : ℂ) : barD (fun z => conj (z - w)) z = 2 := by
  have h := (conjCLE.hasFDerivAt (x := z - w)).comp z ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const w)
  change barD (conjCLE ∘ fun x => id x - w) z = _
  rw [barD_of_has h]
  simp
  ring

lemma barD_reg {a : ℝ} (ha : 0 < a) (w z : ℂ) :
    barD (fun z => reg a (z - w)) z = 2 * (a : ℂ) / ((a : ℂ) + (z-w)*conj (z-w))^2 := by
  let g := fun z => (a : ℂ) + (z-w)*conj (z-w)
  have dg : DifferentiableAt ℝ g z := by unfold g; fun_prop
  have idg : barD g z = 2 * (z-w) := by
    have h := (barD_mul (f := fun z => z-w) (g := fun z => conj (z-w)) (z := z)
      (by fun_prop) (by fun_prop))
    rw [barD_conj, barD_holo (by fun_prop : DifferentiableAt ℂ (fun x => x-w) z)] at h
    change barD (fun z => (a : ℂ) + (z-w)*conj (z-w)) z = _
    unfold barD at *
    rw [fderiv_const_add]
    linear_combination h
  have hb := barD_mul ((reg_cd ha w).differentiable one_ne_zero z) dg
  have he : (fun z => reg a (z-w) * g z) = (fun z => conj (z-w)) := by
    ext1 y
    exact div_mul_cancel₀ _ (den_ne ha _)
  rw [he, barD_conj, idg] at hb
  have hne := den_ne ha (z-w)
  apply mul_right_cancel₀ hne
  simp only [reg, g] at *
  field_simp at hb ⊢
  linear_combination -hb
end Osc
end
end PartPole

section PartDirac
noncomputable section
namespace Osc
open MeasureTheory Filter Topology Complex
open scoped ComplexConjugate

lemma int_pole {f : ℂ → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) (w : ℂ) :
    Integrable (fun z => f z * (z - w)⁻¹) := by
  have h : LocallyIntegrable (fun z : ℂ => z⁻¹) volume := by
    apply locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1) (by simp) (by norm_num)
    · filter_upwards with z
      simpa [Real.rpow_neg (norm_nonneg z)]
    · exact (measurable_id.inv).aestronglyMeasurable
  have hi := (h.integrable_smul_left_of_hasCompactSupport (hf.comp (continuous_id.add_const w))
    (hc.comp_homeomorph (Homeomorph.addRight w))).comp_sub_right w
  simpa [smul_eq_mul] using hi

lemma reg_bound {a : ℝ} (ha : 0 < a) (z : ℂ) : ‖reg a z‖ ≤ ‖z⁻¹‖ := by
  by_cases hz : z = 0
  · simp [hz, reg]
  rw [reg, norm_div, norm_conj, norm_inv, mul_conj, ← ofReal_add, norm_real,
    Real.norm_eq_abs, normSq_eq_norm_sq, abs_of_pos (by positivity)]
  rw [div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ (norm_pos_iff.mpr hz)]
  nlinarith

lemma reg_at (z : ℂ) : Tendsto (fun r : ℝ => reg (r^2) z) (𝓝[>] 0) (𝓝 z⁻¹) := by
  by_cases hz : z = 0
  · simp [hz,reg]
  have h : ContinuousAt (fun r : ℝ => reg (r^2) z) 0 := by
    unfold reg
    fun_prop (disch := simp [hz])
  have h0 : reg (0^2) z = z⁻¹ := by
    have hc : conj z ≠ 0 := by simpa
    rw [reg, zero_pow (by decide), ofReal_zero, zero_add]
    field_simp
  have hh := (h.continuousWithinAt (s := Set.Ioi (0:ℝ))).tendsto
  rw [h0] at hh
  exact hh

lemma reg_limit {f : ℂ → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) (w : ℂ) :
    Tendsto (fun r : ℝ => ∫ z, f z * reg (r^2) (z-w)) (𝓝[>] 0)
      (𝓝 (∫ z, f z * (z - w)⁻¹)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z => ‖f z * (z-w)⁻¹‖) ?_ ?_ (int_pole hf hc w).norm ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact (hf.mul (reg_cd (sq_pos_of_pos (Set.mem_Ioi.mp hr)) w).continuous).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with r hr
    filter_upwards with z
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (reg_bound (sq_pos_of_pos (Set.mem_Ioi.mp hr)) _) (norm_nonneg _)
  · filter_upwards with z
    exact (reg_at _).const_mul _
end Osc
end
end PartDirac

section PartMass
noncomputable section
namespace Osc
open MeasureTheory Filter Topology Complex

def delta (z : ℂ) : ℝ := 2 / (1 + ‖z‖ ^ 2)^2
def mass : ℝ := ∫ z, delta z

lemma delta_int : Integrable delta := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := ℂ) (μ := volume)
    (r := 4) (by norm_num)
  convert h.const_mul 2 using 1
  ext1 z
  rw [show -(4:ℝ)/2 = -(2:ℝ) by norm_num, Real.rpow_neg (by positivity)]
  norm_cast

lemma delta_pos (z : ℂ) : 0 < delta z := by unfold delta; positivity

lemma mass_pos : 0 < mass := integral_pos_of_integrable_nonneg_ne_zero
  (by unfold delta; fun_prop (disch := intro x; positivity)) delta_int
    (fun z => (delta_pos z).le) (delta_pos 0).ne'

lemma delta_limit {f : ℂ → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) (w : ℂ) :
    Tendsto (fun r : ℝ => ∫ z : ℂ, f (r • z + w) * (delta z : ℂ)) (𝓝[>] 0)
      (𝓝 (f w * (mass : ℂ))) := by
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuous hf
  unfold mass
  rw [← integral_complex_ofReal, ← integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence (fun z => B * delta z)
    (Eventually.of_forall fun r => Continuous.aestronglyMeasurable ?_) ?_
    (delta_int.const_mul B) ?_
  · have hdc : Continuous delta := by unfold delta; fun_prop (disch := intro x; positivity)
    fun_prop
  · refine Eventually.of_forall fun r => Eventually.of_forall fun z => ?_
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (delta_pos _)]
    exact mul_le_mul_of_nonneg_right (hB _) (delta_pos _).le
  · refine Eventually.of_forall fun z => ?_
    have hh : Tendsto (fun r : ℝ => r • z + w) (𝓝[>] 0) (𝓝 w) := by
      have hr : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using (hr.smul_const z).add_const w
    exact (hf.continuousAt.tendsto.comp hh).mul_const _
end Osc
end
end PartMass

section PartScale
noncomputable section
namespace Osc
open MeasureTheory Filter Topology Complex
open scoped ComplexConjugate

lemma rescaled {r : ℝ} (hr : 0 < r) (w z : ℂ) :
    ((r:ℂ)^2) * barD (fun z => reg (r^2) (z-w)) (r • z + w) = (delta z : ℂ) := by
  rw [barD_reg (by positivity : 0 < r ^ 2), add_sub_cancel_right, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  unfold delta
  push_cast
  have hn : (1 + (‖z‖:ℂ)^2) ≠ 0 := by exact_mod_cast (by positivity : 1 + ‖z‖^2 ≠ 0)
  rw [show (r:ℂ)^2 + ((r:ℂ)*‖z‖)^2 = (r:ℂ)^2*(1+(‖z‖:ℂ)^2) by ring]
  have hrc : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp

lemma rescale_int {r : ℝ} (hr : 0 < r) (f : ℂ → ℂ) (w : ℂ) :
    (∫ z, f z * barD (fun z => reg (r^2) (z-w)) z) =
      ∫ z : ℂ, f (r • z + w) * (delta z : ℂ) := by
  let h := fun z => f z * barD (fun z => reg (r^2) (z-w)) z
  have he := (volume : Measure ℂ).integral_comp_smul (fun z => h (z+w)) r
  rw [integral_add_right_eq_self, finrank_real_complex, abs_of_pos (by positivity),
    Complex.real_smul, ofReal_inv, ofReal_pow] at he
  simp_rw [← rescaled hr w]
  have hfun (z : ℂ) : f (r • z + w) * ((r:ℂ)^2 * barD (fun z => reg (r^2) (z-w)) (r • z + w)) =
      (r:ℂ)^2 * h (r • z + w) := by unfold h; ring
  simp_rw [hfun]
  have hn : (r : ℂ)^2 ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.mpr hr.ne')
  rw [integral_const_mul, he, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
end Osc
end
end PartScale

section PartKernel
noncomputable section
namespace Osc
open MeasureTheory Filter Topology Complex

lemma kernel_id {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (w : ℂ) :
    (∫ z, barD f z * (z-w)⁻¹) = -(f w * (mass : ℂ)) := by
  refine tendsto_nhds_unique (reg_limit (barD_cont hf) (barD_compact hc) w) ?_
  refine (delta_limit hf.continuous hc w).neg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [barD_ibp hf hc (reg_cd (sq_pos_of_pos (Set.mem_Ioi.mp hr)) w),
    rescale_int (Set.mem_Ioi.mp hr)]

lemma total_barD {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    ∫ z, barD f z = 0 := by
  have h := barD_ibp hf hc (g := fun _ => (1:ℂ)) contDiff_const
  simpa [barD] using h
end Osc
end
end PartKernel

section PartHolo
noncomputable section
namespace Osc
open MeasureTheory Filter Topology Complex

lemma vanish_near {f : ℂ → ℂ} {z : ℂ} (hz : z ∉ tsupport f) : f =ᶠ[𝓝 z] (fun _ => 0) := by
  filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hz] with y hy
  exact image_eq_zero_of_notMem_tsupport hy

lemma barD_congr {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) : barD f z = barD g z := by
  rw [barD, barD, h.fderiv_eq]

lemma barD_vanish {f : ℂ → ℂ} {z : ℂ} (hz : z ∉ tsupport f) : barD f z = 0 := by
  rw [barD_congr (vanish_near hz)]
  simp [barD]

lemma local_product {f g : ℂ → ℂ} (hf : ContDiff ℝ 1 f)
    (hg : ∀ z ∈ tsupport f, ContDiffAt ℝ 1 g z) : ContDiff ℝ 1 (fun z => f z * g z) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z ∈ tsupport f
  · exact hf.contDiffAt.mul (hg z hz)
  · apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [vanish_near hz] with u hu
    simp [hu]

lemma holo_zero {f g : ℂ → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hg : ∀ z ∈ tsupport f, AnalyticAt ℂ g z) :
    Integrable (fun z => barD f z * g z) ∧ (∫ z, barD f z * g z) = 0 := by
  let h := fun z => f z * g z
  have hd : ContDiff ℝ 1 h :=
    local_product hf (fun z hz => (hg z hz).contDiffAt.restrict_scalars ℝ)
  have hh : (fun z => barD f z * g z) = barD h := by
    ext1 z
    by_cases hz : z ∈ tsupport f
    · dsimp only [h]
      have ha := (hg z hz).differentiableAt
      rw [barD_mul (hf.differentiable one_ne_zero z) (ha.restrictScalars ℝ),
        barD_holo ha, mul_zero, add_zero]
    · have he : h =ᶠ[𝓝 z] (fun _ => 0) := by
        filter_upwards [vanish_near hz] with u hu
        simp [h,hu]
      rw [barD_congr he, barD_vanish hz]
      simp [barD]
  have hh' : HasCompactSupport h := hc.mul_right
  rw [hh]
  exact ⟨(barD_cont hd).integrable_of_hasCompactSupport (barD_compact hh'), total_barD hd hh'⟩
end Osc
end
end PartHolo
