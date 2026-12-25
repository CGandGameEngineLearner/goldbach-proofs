import Mathlib
import Conjectures.Bsd.ShaStarGrowStepV1.P00Ifaces
import Conjectures.Bsd.ShaStarGrowStepV1.ScC01SoftView

noncomputable section

namespace Conjectures.Bsd.SgCapacityScreenV1.Mom

open Conjectures.Bsd.ShaAvInitialBaseV1
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Momentum
open Filter Topology MeasureTheory
open scoped Classical

-- === RankCircuits/Momentum/Theta.lean ===
section




open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal RealInnerProductSpace Topology
namespace Theta

def c (n : ℕ) : ℝ := π * ((n:ℝ) + 1) ^ 2
def f (x : ℝ) (n : ℕ) : ℝ := exp (-(c n * x^2))
def T (x : ℝ) : ℝ := ∑' n, f x n
def D (x : ℝ) : ℝ := x⁻¹ - 2 * T x

variable {x : ℝ}

lemma three_le_c (n : ℕ) : 3 ≤ c n := by
  unfold c
  exact (pi_gt_three.le.trans <| le_mul_of_one_le_right pi_pos.le
    (one_le_pow₀ (by simp)))

lemma f_nonneg (x : ℝ) (n) : 0 ≤ f x n := (exp_pos _).le

lemma T_nonneg (x : ℝ) : 0 ≤ T x := tsum_nonneg (f_nonneg x)

lemma sum_f (hx : 0 < x) : HasSum (f x) (T x) := by
  suffices h : Summable (f x) from h.hasSum
  have h : exp (-(x^2)) < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
  refine (summable_geometric_of_lt_one (exp_pos _).le h).of_nonneg_of_le (f_nonneg x) ?_
  intro n
  rw [f, ← exp_nat_mul, exp_le_exp, mul_neg, neg_le_neg_iff]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg x)
  calc (n:ℝ) ≤ (n + 1 : ℝ)^2 := by nlinarith
    _ ≤ c n := le_mul_of_one_le_left (sq_nonneg _) (by linarith [pi_gt_three])

lemma T_cont (hx : 0 < x) : ContinuousAt T x := by
  obtain ⟨y,hy,hyx⟩ := exists_between hx
  refine ContinuousOn.continuousAt (continuousOn_tsum (f := fun n x => f x n)
    (by intro n; unfold f; fun_prop) (sum_f hy).summable ?_) (Ici_mem_nhds hyx)
  intro n z hyz
  rw [Real.norm_of_nonneg (f_nonneg ..), f, f, exp_le_exp, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.le hyz _) (by linarith [three_le_c n])

lemma D_cont (hx : 0 < x) : ContinuousAt D x :=
  (continuousAt_id.inv₀ hx.ne').sub (continuousAt_const.mul (T_cont hx))

private lemma sum_ℤ (hx : 0 < x) :
    ∑' n : ℤ, exp (-π * x^2 * (n:ℝ)^2) = 1 + 2 * T x := by
  rw [two_mul, ← add_assoc]
  refine (HasSum.of_nat_of_neg_add_one ?_ ?_).tsum_eq
  · apply (hasSum_nat_add_iff' 1).mp
    simp
    convert! sum_f hx using 1
    ext n; unfold f c; ring_nf
  · push_cast
    convert! sum_f hx using 1
    ext n; unfold f c; ring_nf

lemma D_dual (hx : 0 < x) : D x = 1 - 2 * x⁻¹ * T x⁻¹ := by
  have h := tsum_exp_neg_mul_int_sq (show 0 < x^2 by positivity)
  rw [← sqrt_eq_rpow, sqrt_sq hx.le, show -π / x^2 = -π * x⁻¹^2 by ring,
    sum_ℤ hx, sum_ℤ (by positivity), one_div] at h
  unfold D
  linear_combination -h

private lemma deriv_f (x : ℝ) (n) : HasDerivAt (fun t => f t n) (-(2*c n*x*f x n)) x := by
  unfold f
  convert! (((hasDerivAt_pow 2 x).const_mul (c n)).neg.exp) using 1
  push_cast; simp only [Pi.neg_apply]; ring

private lemma anti_dual (n) : AntitoneOn (fun x => x * f x n) (Ici (1/2)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _) (by unfold f; fun_prop) (by unfold f; fun_prop)
  intro x hx
  rw [((hasDerivAt_id' x).fun_mul (deriv_f x n)).deriv]
  have hx2 : 1/2 ≤ x := interior_subset hx
  have h : 1 ≤ 2*c n*x^2 := by
    calc (1:ℝ) ≤ 2*3*(1/2)^2 := by norm_num
      _ ≤ _ := by gcongr <;> linarith [three_le_c n]
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) (f_nonneg x n)]

private lemma D_small : AntitoneOn D (Ioc 0 2) := by
  intro x hx y hy h
  rw [D_dual hx.1, D_dual hy.1, mul_assoc, mul_assoc]
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine hasSum_le (fun n => anti_dual n ?_ ?_ (inv_anti₀ hx.1 h))
    ((sum_f (inv_pos.mpr hx.1)).mul_left _) ((sum_f (inv_pos.mpr hy.1)).mul_left _)
  · rw [mem_Ici, one_div]; exact inv_anti₀ hy.1 hy.2
  · rw [mem_Ici, one_div]; exact inv_anti₀ hx.1 hx.2

private def w (n : ℕ) : ℝ := (1/2) ^ (n + 1)
private lemma sum_w : HasSum w 1 := by
  unfold w
  simp_rw [pow_succ]
  convert! (hasSum_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).mul_right (1/2)
    using 1
  norm_num

private lemma exp_lower {y : ℝ} (hy : 0 ≤ y) : 2*y ≤ exp y := by
  calc 2*y ≤ exp 1 * exp (y-1) :=
          mul_le_mul (by linarith [add_one_le_exp 1]) (by linarith [add_one_le_exp (y-1)])
            hy (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

private lemma f_large (hx : 2 ≤ x) (n) :
    4 * x * (c n * x^2) * f x n ≤ exp (-x) * w n := by
  have xp : 0 < x := by linarith
  set A := c n * x^2
  have hA : 2 * (2*x + (n:ℝ) + 2) ≤ A := by
    unfold A c
    calc _ ≤ 6 * x * ((n:ℝ)+1) := by nlinarith [show (0:ℝ) ≤ n by positivity]
      _ = 3 * ((n:ℝ)+1) * (2*x) := by ring
      _ ≤ _ := by
        gcongr
        · exact pi_gt_three.le
        · nlinarith
        · nlinarith
  have Ap : 0 ≤ A := by linarith [show (0:ℝ) ≤ n by positivity]
  have h4 : 4 * x ≤ exp (1+x) := by
    rw [exp_add]
    nlinarith [exp_lower xp.le, exp_lower (by norm_num : (0:ℝ) ≤ 1)]
  calc 4 * x * A * exp (-A)
      ≤ exp (1+x) * exp (A/2) * exp (-A) := by
        gcongr
        linarith [exp_lower (by positivity : 0 ≤ A/2)]
    _ ≤ exp (-x) * exp (((n+1:ℕ):ℝ)*(-1)) := by
        rw [← exp_add, ← exp_add, ← exp_add, exp_le_exp]
        push_cast; linarith
    _ ≤ _ := by
        rw [exp_nat_mul, w]
        gcongr
        rw [exp_neg, one_div]
        exact inv_anti₀ (by norm_num) (by linarith [add_one_le_exp 1])

private lemma anti_w (n) : AntitoneOn (fun x => x⁻¹ * w n - 2 * f x n) (Ici 2) := by
  have d (x : ℝ) (hx : x ∈ Ici 2) :=
    ((hasDerivAt_inv (show x ≠ 0 by linarith [mem_Ici.mp hx])).mul_const (w n)).fun_sub
      ((deriv_f x n).const_mul 2)
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
    (fun x hx => (d x hx).continuousAt.continuousWithinAt)
    (fun x hx => (d x (interior_subset hx)).hasDerivWithinAt) ?_
  intro x hx
  have hx2 : 2 ≤ x := interior_subset hx
  have xp : 0 < x := by linarith
  have h := (f_large hx2 n).trans (mul_le_of_le_one_left
    (show 0 ≤ w n by unfold w; positivity) (exp_le_one_iff.mpr (neg_nonpos.mpr xp.le)))
  field_simp
  linarith only [h]

private lemma D_large : AntitoneOn D (Ici 2) := by
  have sum {x} (hx : x ∈ Ici 2) : HasSum (fun n => x⁻¹ * w n - 2 * f x n) (D x) := by
    simpa [D] using (sum_w.mul_left x⁻¹).sub
      ((sum_f (show 0 < x by linarith [mem_Ici.mp hx])).mul_left 2)
  exact fun _ hx _ hy h => hasSum_le (fun n => anti_w n hx hy h) (sum hy) (sum hx)

lemma D_anti : AntitoneOn D (Ioi 0) := by
  intro x hx y hy h
  rcases le_total 2 x with hx2 | hx2
  · exact D_large hx2 (hx2.trans h) h
  rcases le_total y 2 with hy2 | hy2
  · exact D_small ⟨hx,hx2⟩ ⟨hy,hy2⟩ h
  exact (D_large (show 2 ∈ Ici (2:ℝ) by simp) hy2 hy2).trans
    (D_small ⟨hx,hx2⟩ ⟨by norm_num,le_rfl⟩ hx2)

lemma T_large (hx : 2 ≤ x) : 2 * x * T x ≤ exp (-x) := by
  have xp : 0 < x := by linarith
  conv => rhs; rw [← mul_one (exp (-x))]
  refine hasSum_le ?_ ((sum_f xp).mul_left _) (sum_w.mul_left _)
  intro n
  apply le_trans _ (f_large hx n)
  apply mul_le_mul_of_nonneg_right _ (f_nonneg ..)
  have h : 1 ≤ c n * x^2 := one_le_mul_of_one_le_of_one_le
    (by linarith [three_le_c n]) (by nlinarith)
  nlinarith

lemma D_le_one (hx : 0 < x) : D x ≤ 1 := by
  rw [D_dual hx]
  exact sub_le_self _ (mul_nonneg (by positivity) (T_nonneg _))

lemma D_error (hx : 0 < x) (hx2 : 2 ≤ x⁻¹) :
    1 - D x ≤ exp (-x⁻¹) := by
  rw [D_dual hx, sub_sub_cancel]
  exact T_large hx2

lemma D_atTop : Tendsto D atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    tendsto_inv_atTop_zero ?_ ?_
  · filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
    unfold D
    rw [sub_nonneg, ← one_div, le_div_iff₀ (show 0 < x by linarith)]
    linarith [T_large hx, exp_le_one_iff.mpr (show -x ≤ 0 by linarith)]
  · exact Eventually.of_forall fun x => sub_le_self _ (mul_nonneg (by norm_num) (T_nonneg _))

lemma D_atZero : Tendsto D (𝓝[>] 0) (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => exp (-x⁻¹)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp tendsto_inv_nhdsGT_zero
  have h' := (tendsto_const_nhds (x := (1:ℝ))).sub h
  rw [sub_zero] at h'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h' tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin,
      tendsto_inv_nhdsGT_zero.eventually (eventually_ge_atTop (2:ℝ))]
      with x hx hx2 using sub_le_comm.mp (D_error hx hx2)
  · filter_upwards [self_mem_nhdsWithin] with x hx using D_le_one hx

end Theta

end


-- === RankCircuits/Momentum/Homogeneous.lean ===
section





open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal RealInnerProductSpace Topology

def homogeneousLaw : Measure ℝ :=
  (volume.restrict (Ioi 0)).map scaleInv

lemma measurable_scaleInv : Measurable scaleInv := by
  unfold scaleInv
  fun_prop

lemma scaleInv_pos {r : ℝ} (hr : 0 < r) : 0 < scaleInv r := by
  unfold scaleInv
  positivity

lemma lt_scaleInv_iff {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    s < scaleInv r ↔ r < scaleInv s := by
  unfold scaleInv
  rw [lt_div_iff₀ hr, lt_div_iff₀ hs, mul_comm]

lemma homogeneousLaw_tail {s : ℝ} (hs : 0 < s) :
    homogeneousLaw (Ioi s) = ENNReal.ofReal (scaleInv s) := by
  rw [homogeneousLaw, Measure.map_apply measurable_scaleInv measurableSet_Ioi,
    Measure.restrict_apply (measurableSet_Ioi.preimage measurable_scaleInv)]
  have : scaleInv ⁻¹' Ioi s ∩ Ioi 0 = Ioo 0 (scaleInv s) := by
    ext r
    simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_Ioo]
    rw [and_comm]
    exact and_congr_right fun hr => lt_scaleInv_iff hr hs
  rw [this, volume_Ioo, sub_zero]

lemma ae_pos_homogeneousLaw : ∀ᵐ r ∂homogeneousLaw, 0 < r := by
  rw [homogeneousLaw, ae_map_iff measurable_scaleInv.aemeasurable measurableSet_Ioi]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] using fun _ hr => scaleInv_pos hr

lemma eq_of_tail {μ ρ : Measure ℝ}
    (hμ : ∀ᵐ r ∂μ, 0 < r) (hρ : ∀ᵐ r ∂ρ, 0 < r)
    (hf : ∀ s, 0 < s → μ (Ioi s) < ∞)
    (he : ∀ s, 0 < s → μ (Ioi s) = ρ (Ioi s)) : μ = ρ := by
  let r (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have rpos n : 0 < r n := by unfold r; positivity
  have aux : Ioi 0 = ⋃ n, Ioi (r n) := by
    ext x
    simp only [mem_Ioi, mem_iUnion]
    exact ⟨exists_nat_one_div_lt, fun ⟨n,h⟩ => (rpos n).trans h⟩
  rw [← Measure.restrict_eq_self_of_ae_mem (s := Ioi 0) hμ,
    ← Measure.restrict_eq_self_of_ae_mem (s := Ioi 0) hρ,
    aux, Measure.restrict_iUnion_congr]
  intro n
  refine Measure.ext_of_generateFrom_of_cover (borel_eq_generateFrom_Ioi ℝ)
    (countable_singleton univ) isPiSystem_Ioi (by simp) ?_ ?_ ?_
  · rintro _ rfl; simpa using (hf _ (rpos n)).ne
  · rintro _ rfl _ ⟨s, rfl⟩
    simp [Ioi_inter_Ioi, he _ ((rpos n).trans_le (le_max_right s _))]
  · rintro _ rfl; simp [he _ (rpos n)]

lemma ae_pos_smul {μ : Measure ℝ} (c : ℝ≥0∞)
    (h : ∀ᵐ r ∂μ, 0 < r) : ∀ᵐ r ∂(c • μ), 0 < r := by
  rw [ae_iff] at *
  rw [smul_apply, h, smul_zero]

lemma tail_map {μ : Measure ℝ} {a : ℝ} (ha : 0 < a) (s : ℝ) :
    (μ.map (a * ·)) (Ioi s) = μ (Ioi (s / a)) := by
  rw [Measure.map_apply (by fun_prop) measurableSet_Ioi]
  congr 1
  ext x; simp [div_lt_iff₀' ha]

lemma ae_pos_map {μ : Measure ℝ} {a : ℝ} (ha : 0 < a)
    (h : ∀ᵐ r ∂μ, 0 < r) : ∀ᵐ r ∂(μ.map (a * ·)), 0 < r := by
  rw [ae_map_iff (by fun_prop) measurableSet_Ioi]
  filter_upwards [h] using fun _ => mul_pos ha

instance : SFinite homogeneousLaw := by unfold homogeneousLaw; infer_instance

lemma map_homogeneousLaw {a : ℝ} (ha : 0 < a) :
    homogeneousLaw.map (a * ·) = ENNReal.ofReal a • homogeneousLaw := by
  refine eq_of_tail (ae_pos_map ha ae_pos_homogeneousLaw)
    (ae_pos_smul _ ae_pos_homogeneousLaw) ?_ ?_
  · intro s hs; rw [tail_map ha, homogeneousLaw_tail (div_pos hs ha)]; exact ENNReal.ofReal_lt_top
  · intro s hs
    rw [tail_map ha, homogeneousLaw_tail (div_pos hs ha), smul_apply,
      homogeneousLaw_tail hs, smul_eq_mul, ← ENNReal.ofReal_mul ha.le]
    congr 1
    unfold scaleInv
    field_simp

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma blend_map (μ : Measure ℝ) [SFinite μ] {f : ℝ → ℝ} (hf : Measurable f) :
    blend E (μ.map f) =
      (((stdGaussian E).prod μ).map
        (fun p : E × ℝ => f p.2 • p.1)).restrict {0}ᶜ := by
  unfold blend
  rw [← Measure.map_id (μ := stdGaussian E), Measure.map_prod_map _ _ measurable_id hf,
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_id]
  rfl

lemma blend_smul (μ : Measure ℝ) [SFinite μ] (c : ℝ≥0∞) :
    blend E (c • μ) = c • blend E μ := by
  rw [blend, Measure.prod_smul_right, Measure.map_smul, Measure.restrict_smul, blend]
  exact (by fun_prop : Measurable (fun p : E × ℝ => p.2 • p.1)).aemeasurable

lemma map_blend {a : ℝ} (ha : a ≠ 0) (μ : Measure ℝ) [SFinite μ] :
    (blend E μ).map (a • ·) = blend E (μ.map (a * ·)) := by
  rw [blend_map E _ (by fun_prop), blend]
  have h : (a • ·) ⁻¹' {(0:E)}ᶜ = {0}ᶜ := by ext; simp [ha]
  conv => lhs; rw [← h, ← Measure.restrict_map (by fun_prop) (measurableSet_singleton _).compl]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  simp [Function.comp_def, mul_smul]

lemma Λ_eq_blend : Λ E = blend E homogeneousLaw :=
  (blend_map E _ measurable_scaleInv).symm

lemma map_Λ {a : ℝ} (ha : 0 < a) :
    (Λ E).map (a • ·) = ENNReal.ofReal a • Λ E := by
  rw [Λ_eq_blend, map_blend E ha.ne', map_homogeneousLaw ha, blend_smul]

lemma Λ_tail {s : ℝ} (hs : 0 < s) :
    Λ E {x | s < ‖x‖} =
      ENNReal.ofReal (∫ x : E, scaleInv s * ‖x‖ ∂stdGaussian E) := by
  have hm : MeasurableSet {x : E | s < ‖x‖} := measurableSet_lt measurable_const measurable_norm
  have hsub : {x : E | s < ‖x‖} ⊆ {0}ᶜ := by
    intro x hx h
    change x = 0 at h
    change s < ‖x‖ at hx
    rw [h, norm_zero] at hx
    exact hs.not_gt hx
  have hms : Measurable (fun p : E × ℝ => scaleInv p.2 • p.1) := (measurable_scaleInv.comp measurable_snd).smul measurable_fst
  rw [Λ, Measure.restrict_apply hm, inter_eq_self_of_subset_left hsub,
    Measure.map_apply hms hm, Measure.prod_apply (hm.preimage hms), ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    ext x
    rw [Measure.restrict_apply ((hm.preimage hms).preimage measurable_prodMk_left),
      ← sub_zero (scaleInv s * ‖x‖), ← volume_Ioo]
    congr 1
    ext r
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_Ioi, mem_Ioo]
    rw [and_comm]
    refine and_congr_right fun hr => ?_
    rw [norm_smul, Real.norm_of_nonneg (scaleInv_pos hr).le]
    unfold scaleInv
    rw [div_mul_eq_mul_div, lt_div_iff₀ hr, div_mul_eq_mul_div, lt_div_iff₀ hs, mul_comm s]
  · exact IsGaussian.integrable_id.norm.const_mul _
  · exact Eventually.of_forall fun x => mul_nonneg (scaleInv_pos hs).le (norm_nonneg x)

lemma Λ_tail_lt_top {s : ℝ} (hs : 0 < s) :
    Λ E {x | s < ‖x‖} < ∞ := by
  rw [Λ_tail E hs]
  exact ENNReal.ofReal_lt_top

lemma Λ_singleton_zero : Λ E {0} = 0 := by
  rw [Λ, Measure.restrict_apply (measurableSet_singleton _)]
  simp

instance : SigmaFinite (Λ E) := by
  refine ⟨⟨⟨fun n => {0} ∪ {x | 1 / ((n:ℝ) + 1) < ‖x‖}, fun _ => trivial, ?_, ?_⟩⟩⟩
  · intro n
    refine (measure_union_le _ _).trans_lt ?_
    rw [Λ_singleton_zero, zero_add]
    exact Λ_tail_lt_top _ (by positivity)
  · refine eq_univ_of_forall fun x => mem_iUnion.mpr ?_
    by_cases hx : x = 0
    · exact ⟨0, Or.inl hx⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hx)
      exact ⟨n, Or.inr hn⟩


end


-- === RankCircuits/Chip/Book.lean ===
section




open Set
open scoped RealInnerProductSpace

variable {X Y : Type}

structure Pair (X : Type) where
  site : X
  score : ℝ

namespace Pair

def Fits (p q : Pair X) : Prop :=
  p.site = q.site ∧ p.score ≤ q.score

def map (f : X → Y) (p : Pair X) : Pair Y := ⟨f p.site, p.score⟩

def profile [NormedAddCommGroup X] [InnerProductSpace ℝ X] (p : Pair X) (k : X) : ℝ :=
  p.score + ⟪p.site,k⟫

end Pair

structure Book (X : Type) where
  row : Pair X
  other : Finset (Pair X)
  strict : ∀ p ∈ other, p.score < row.score

namespace Book

open scoped Classical

def single (p : Pair X) : Book X := ⟨p, ∅, by simp⟩

def pairs (A : Book X) : Finset (Pair X) := insert A.row A.other

theorem pairs_nonempty (A : Book X) : A.pairs.Nonempty :=
  Finset.insert_nonempty ..

def sites (A : Book X) : Set X := Pair.site '' A.pairs

def Fits (A B : Book X) : Prop :=
  ∀ p ∈ A.pairs, ∃ q ∈ B.pairs, p.Fits q

def map (f : X → Y) (A : Book X) : Book Y :=
  ⟨A.row.map f, A.other.image (Pair.map f), by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    exact A.strict p hp⟩

def profile [NormedAddCommGroup X] [InnerProductSpace ℝ X] (A : Book X) (k : X) : ℝ :=
  A.pairs.sup' A.pairs_nonempty fun p => p.profile k

end Book


end


-- === RankCircuits/Momentum/Defect.lean ===
section




open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal RealInnerProductSpace Topology
namespace Theta

variable {x : ℝ}

lemma D_nonneg (h : 0 < x) : 0 ≤ D x := by
  refine le_of_tendsto D_atTop ?_
  filter_upwards [eventually_ge_atTop x] with y hy using D_anti h (h.trans_le hy) hy

def F (x : ℝ) : ℝ := if 0 < x then 1 - D x else 0

lemma tendsto_F {l : Filter ℝ} (h : ∀ᶠ x in l, 0 < x) {a : ℝ} (ha : Tendsto D l (𝓝 a)) :
    Tendsto F l (𝓝 (1 - a)) :=
  (tendsto_const_nhds.sub ha).congr' (by filter_upwards [h] with x hx; simp [F, hx])

lemma tendsto_F_zero {l : Filter ℝ} (h : ∀ᶠ x in l, x ≤ 0) : Tendsto F l (𝓝 0) :=
  tendsto_const_nhds.congr' (by filter_upwards [h] with x hx; simp [F,hx.not_gt])

def defectCDF : StieltjesFunction ℝ where
  toFun := F
  mono' := by
    intro x y h
    by_cases hx : 0 < x
    · rw [F, F, ite_eq_left hx, ite_eq_left (hx.trans_le h)]
      exact sub_le_sub_left (D_anti hx (hx.trans_le h) h) _
    · rw [F, F, ite_eq_right hx]
      split
      · exact sub_nonneg.mpr (D_le_one ‹_›)
      · exact le_rfl
  right_continuous' x := by
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt]
    rcases lt_trichotomy x 0 with h | rfl | h
    · rw [F, ite_eq_right h.not_gt]
      exact tendsto_F_zero (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds h))
    · simpa [F] using tendsto_F (l := 𝓝[>] 0) self_mem_nhdsWithin D_atZero
    · rw [F, ite_eq_left h]
      exact tendsto_F (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h))
        (D_cont h).continuousWithinAt

lemma defectCDF_top : Tendsto defectCDF atTop (𝓝 1) := by
  change Tendsto F _ _
  simpa using tendsto_F (eventually_gt_atTop 0) D_atTop

lemma defectCDF_bot : Tendsto defectCDF atBot (𝓝 0) :=
  tendsto_F_zero (eventually_le_atBot 0)

instance : IsProbabilityMeasure defectCDF.measure := by
  constructor
  simp [defectCDF.measure_univ defectCDF_bot defectCDF_top]

lemma ae_pos_defect : ∀ᵐ x ∂defectCDF.measure, 0 < x := by
  rw [ae_iff]
  simp only [not_lt]
  change defectCDF.measure (Iic 0) = 0
  rw [defectCDF.measure_Iic defectCDF_bot 0]
  change ENNReal.ofReal (F 0 - _) = _
  simp [F]

lemma defect_tail (h : 0 < x) :
    defectCDF.measure (Ioi x) = ENNReal.ofReal (D x) := by
  rw [defectCDF.measure_Ioi defectCDF_top]
  change ENNReal.ofReal (_ - F x) = _
  rw [F, ite_eq_left h, sub_sub_cancel]

end Theta

def defectLaw (t : ℝ) : Measure ℝ :=
  Theta.defectCDF.measure.map ((t * √(2*π)) * ·)

instance (t) : IsProbabilityMeasure (defectLaw t) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

variable {t x : ℝ}

lemma defectLaw_tail (ht : 0 < t) (hx : 0 < x) :
    defectLaw t (Ioi x) = ENNReal.ofReal (Theta.D (x / (t * √(2*π)))) := by
  rw [defectLaw, tail_map (by positivity), Theta.defect_tail (by positivity)]

lemma defectLaw_small (ht : 0 < t) (hx : 0 < x) (h : 2 ≤ t * √(2*π) / x) :
    defectLaw t (Iic x) ≤ ENNReal.ofReal (exp (-(t * √(2*π) / x))) := by
  rw [← compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top _ _),
    defectLaw_tail ht hx, measure_univ, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (Theta.D_nonneg (by positivity))]
  apply ENNReal.ofReal_le_ofReal
  simpa [inv_div] using Theta.D_error (show 0 < x / (t * √(2*π)) by positivity) (by rwa [inv_div])

instance : IsProbabilityMeasure intervalLaw := by
  constructor
  simp [intervalLaw]

lemma intervalLaw_eq : intervalLaw = volume.restrict (Ioo 0 1) := by
  rw [intervalLaw, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]

lemma intervalLaw_ae : ∀ᵐ u ∂intervalLaw, u ∈ Ioo 0 1 := by
  rw [intervalLaw_eq]
  exact ae_restrict_mem measurableSet_Ioo

lemma measurable_rayleigh : Measurable rayleigh := by unfold rayleigh; fun_prop

lemma rayleigh_pos {u} (hu : u ∈ Ioo 0 1) : 0 < rayleigh u :=
  sqrt_pos.mpr (mul_pos_of_neg_of_neg (by norm_num) (log_neg hu.1 hu.2))

lemma rayleigh_lt {u} (hu : 0 < u) (hx : 0 < x) :
    x < rayleigh u ↔ u < exp (-(x^2)/2) := by
  rw [rayleigh, lt_sqrt hx.le, ← log_lt_iff_lt_exp hu]
  constructor <;> intro <;> linarith

def radius (t : ℝ) (n : ℕ) (u : ℝ) := t * rayleigh u / ((n:ℝ) + 1)

lemma measurable_radius (t) (n) : Measurable (radius t n) := by
  unfold radius rayleigh
  exact (measurable_const.mul (Real.continuous_sqrt.measurable.comp (measurable_const.mul measurable_id.log))).div_const _

lemma radialLaw_eq (t) :
    radialLaw t = ENNReal.ofReal (2 / t) • Measure.sum fun n => intervalLaw.map (radius t n) :=
  rfl

instance (t) : SFinite (radialLaw t) := by rw [radialLaw_eq]; infer_instance

lemma radius_tail (ht : 0 < t) (hx : 0 < x) (n) :
    intervalLaw.map (radius t n) (Ioi x) =
      ENNReal.ofReal (Theta.f (x / (t * √(2*π))) n) := by
  rw [Measure.map_apply (measurable_radius t n) measurableSet_Ioi, intervalLaw_eq,
    Measure.restrict_apply (measurableSet_Ioi.preimage (measurable_radius ..))]
  set y := x * (n+1:ℝ) / t
  have yp : 0 < y := by unfold y; positivity
  have hf : Theta.f (x / (t * √(2*π))) n = exp (-(y^2)/2) := by
    rw [Theta.f, Theta.c]
    congr 1
    unfold y
    field_simp
    rw [sq_sqrt (by positivity)]
  rw [hf, ← sub_zero (exp _), ← volume_Ioo]
  congr 1
  ext u
  simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_Ioo]
  rw [radius, lt_div_iff₀ (by positivity), ← div_lt_iff₀' ht]
  constructor
  · exact fun ⟨h,hu,_⟩ => ⟨hu,(rayleigh_lt hu yp).mp h⟩
  · exact fun ⟨hu,h⟩ => ⟨(rayleigh_lt hu yp).mpr h, hu,
      h.trans_le (exp_le_one_iff.mpr (by nlinarith))⟩

lemma radialLaw_tail (ht : 0 < t) (hx : 0 < x) :
    radialLaw t (Ioi x) =
      ENNReal.ofReal (2 / t * Theta.T (x / (t * √(2*π)))) := by
  rw [radialLaw_eq, smul_apply, Measure.sum_apply _ measurableSet_Ioi,
    smul_eq_mul, ENNReal.ofReal_mul (by positivity), Theta.T,
    ENNReal.ofReal_tsum_of_nonneg (Theta.f_nonneg _) (Theta.sum_f (by positivity)).summable]
  simp_rw [radius_tail ht hx]

lemma ae_pos_radialLaw (ht : 0 < t) : ∀ᵐ r ∂radialLaw t, 0 < r := by
  rw [radialLaw_eq]
  apply ae_pos_smul
  rw [ae_iff, Measure.sum_apply _ (show MeasurableSet {a : ℝ | ¬0 < a} from (measurableSet_Ioi (a := (0:ℝ))).compl)]
  apply tsum_eq_zero_iff.mpr
  intro n
  rw [← ae_iff, ae_map_iff (measurable_radius t n).aemeasurable measurableSet_Ioi]
  filter_upwards [intervalLaw_ae] with u hu
  exact div_pos (mul_pos ht (rayleigh_pos hu)) (by positivity)

lemma homogeneousLaw_eq (ht : 0 < t) :
    homogeneousLaw = radialLaw t + ENNReal.ofReal t⁻¹ • defectLaw t := by
  refine eq_of_tail ae_pos_homogeneousLaw
    (ae_add_measure_iff.mpr ⟨ae_pos_radialLaw ht, ae_pos_smul _
      (ae_pos_map (by positivity) Theta.ae_pos_defect)⟩) ?_ ?_
  · intro x hx
    rw [homogeneousLaw_tail hx]
    exact ENNReal.ofReal_lt_top
  · intro x hx
    rw [add_apply, smul_apply, homogeneousLaw_tail hx,
      radialLaw_tail ht hx, defectLaw_tail ht hx, smul_eq_mul,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add
        (mul_nonneg (by positivity) (Theta.T_nonneg _))
        (mul_nonneg (by positivity) (Theta.D_nonneg (by positivity)))]
    congr 1
    rw [Theta.D, inv_div, scaleInv]
    field_simp; ring

lemma map_radialLaw {a : ℝ} (ha : 0 < a) (ht : 0 < t) :
    (radialLaw t).map (a * ·) = ENNReal.ofReal a • radialLaw (a*t) := by
  refine eq_of_tail (ae_pos_map ha (ae_pos_radialLaw ht))
    (ae_pos_smul _ (ae_pos_radialLaw (mul_pos ha ht))) ?_ ?_
  · intro x hx
    rw [tail_map ha, radialLaw_tail ht (div_pos hx ha)]
    exact ENNReal.ofReal_lt_top
  · intro x hx
    rw [tail_map ha, radialLaw_tail ht (div_pos hx ha), smul_apply,
      radialLaw_tail (mul_pos ha ht) hx, smul_eq_mul, ← ENNReal.ofReal_mul ha.le]
    congr 1
    field_simp

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma map_ν {a : ℝ} (ha : 0 < a) (ht : 0 < t) :
    (ν E t).map (a • ·) = ENNReal.ofReal a • ν E (a*t) := by
  rw [ν, map_blend E ha.ne', map_radialLaw ha ht, blend_smul, ν]

def defect (t : ℝ) : Measure E :=
  ENNReal.ofReal t⁻¹ • blend E (defectLaw t)

lemma blend_add (μ ρ : Measure ℝ) [SFinite μ] [SFinite ρ] :
    blend E (μ + ρ) = blend E μ + blend E ρ := by
  unfold blend
  rw [Measure.prod_add, Measure.map_add _ _ (by fun_prop), Measure.restrict_add]

lemma Λ_eq (ht : 0 < t) : Λ E = ν E t + defect E t := by
  rw [Λ_eq_blend, homogeneousLaw_eq ht, blend_add, blend_smul, defect, ν]

lemma defect_univ_le (t) : defect E t univ ≤ ENNReal.ofReal t⁻¹ := by
  rw [defect, smul_apply, blend, smul_eq_mul]
  apply mul_le_of_le_one_right bot_le
  apply le_trans (Measure.restrict_le_self _)
  rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, measure_univ]

instance (t) : IsFiniteMeasure (defect E t) :=
  ⟨(defect_univ_le E t).trans_lt ENNReal.ofReal_lt_top⟩

omit [BorelSpace E] in
lemma ν_of_nonpos (ht : t ≤ 0) : ν E t = 0 := by
  rw [ν, blend, radialLaw,
    ENNReal.ofReal_of_nonpos (div_nonpos_of_nonneg_of_nonpos (by norm_num) ht)]
  simp

lemma ν_le_Λ (t) : ν E t ≤ Λ E := by
  rcases lt_or_ge 0 t with ht|ht
  · rw [Λ_eq E ht]; intro s; rw [add_apply]; exact le_self_add
  · rw [ν_of_nonpos E ht]; exact bot_le

lemma ν_tail_lt_top (t) {s : ℝ} (hs : 0 < s) :
    ν E t {x | s < ‖x‖} < ∞ :=
  (ν_le_Λ E t _).trans_lt (Λ_tail_lt_top E hs)

instance (t) : SigmaFinite (ν E t) :=
  ⟨⟨⟨spanningSets (Λ E), fun _ => trivial,
    fun n => (ν_le_Λ E t _).trans_lt (measure_spanningSets_lt_top _ n),
    iUnion_spanningSets _⟩⟩⟩


end


end Conjectures.Bsd.SgCapacityScreenV1.Mom
