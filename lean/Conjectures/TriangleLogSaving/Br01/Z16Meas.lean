import Conjectures.TriangleLogSaving.Br01.Z15Beat
import Conjectures.TriangleLogSaving.Br01.Z12Grid
import Conjectures.TriangleLogSaving.Br01.Z14Remove
import Conjectures.TriangleLogSaving.Br01.Z11Unity

section PartMeas
noncomputable section
namespace Osc
open MeasureTheory Filter Topology Complex
variable {ι : Type} [Fintype ι]

def Rooted (F : (ι → ℝ) → ℂ → ℂ) (f : ℂ → ℂ) (W : (ι → ℝ) → ℂ) :=
  ∀ x, ∃ S : Finset ℂ, (∀ z ∈ tsupport f, z ∈ S ↔ F x z = 0) ∧
    (∀ z ∈ S, 0 < analyticOrderNatAt (F x) z) ∧ W x = trace (F x) f S

def regular (D : Set ℂ) (q : ℂ → ℝ) (f : ℂ → ℂ) (F : (ι → ℝ) → ℂ → ℂ)
    (R : ℝ) (x : ι → ℝ) : ℂ := -approx D q f (F x) R / mass

variable {D : Set ℂ} {F : (ι → ℝ) → ℂ → ℂ} {f : ℂ → ℂ}
  {q : ℂ → ℝ} {K : ℝ} {W : (ι → ℝ) → ℂ}

lemma mass_ne : (mass:ℂ) ≠ 0 := ofReal_ne_zero.mpr mass_pos.ne'

namespace Pack
variable (h : Pack D F)
include h

lemma approx_meas (hg : Gain D q K) (ht : Test D f K) (R : ℝ) :
    AEStronglyMeasurable (fun x => approx D q f (F x) R) (cube ι) := by
  let μ := (cube ι).prod (volume.restrict D)
  have hq : ContinuousOn (fun u : (ι → ℝ) × ℂ => q u.2) (Set.univ ×ˢ D) :=
    (show ContinuousOn q D from fun z hz => (hg.sm z hz).continuousAt.continuousWithinAt).comp
      continuous_snd.continuousOn (fun _ hu => hu.2)
  have hd : ContinuousOn (fun u : (ι → ℝ) × ℂ => damp q (F u.1) R u.2) (Set.univ ×ˢ D) :=
    Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (hq.mul (h.joint.norm.pow 2))).neg
  have hd' : AEStronglyMeasurable (fun u : (ι → ℝ) × ℂ =>
      (1:ℂ) - damp q (F u.1) R u.2) μ :=
    joint_aesm h.comp (continuousOn_const.sub (continuous_ofReal.comp_continuousOn hd))
  have hl : AEStronglyMeasurable (fun u : (ι → ℝ) × ℂ => logDeriv (F u.1) u.2) μ := by
    simp only [logDeriv_apply]
    exact ((joint_aesm h.comp h.derivs).aemeasurable.div
      (joint_aesm h.comp h.joint).aemeasurable).aestronglyMeasurable
  exact ((((barD_cont ht.sm).comp continuous_snd).aestronglyMeasurable.mul hl).mul hd').integral_prod_right'

lemma regular_meas (hg : Gain D q K) (ht : Test D f K) (R : ℝ) :
    AEStronglyMeasurable (regular D q f F R) (cube ι) :=
  ((h.approx_meas hg ht R).neg.aemeasurable.div aemeasurable_const).aestronglyMeasurable

lemma rooted_meas (hg : Gain D q K) (ht : Test D f K) (hw : Rooted F f W) :
    AEStronglyMeasurable W (cube ι) := by
  refine aestronglyMeasurable_of_tendsto_ae atTop (h.regular_meas hg ht)
    (Eventually.of_forall fun x => ?_)
  obtain ⟨S,hS,hn,he⟩ := hw x
  have h₀ := (hg.approx_limit ht (h.hol x) hS hn).neg.div_const (mass:ℂ)
  rw [neg_mul,neg_neg,mul_comm, mul_div_cancel_right₀ _ mass_ne, ← he] at h₀
  exact h₀

lemma error_bound (hg : Gain D q K) (ht : Test D f K) (hw : Rooted F f W)
    {R : ℝ} (hR : 0 < R) :
    ∀ᵐ x ∂cube ι, ‖W x - regular D q f F R x‖ ≤
      768*K^3*R^(-(1/48):ℝ)/mass * (∫ z in D, weight F x z) := by
  filter_upwards [h.ae_ne,h.weight_ae] with x hx hi
  obtain ⟨S,hS,hn,he⟩ := hw x
  have hv := hg.tail ht (h.hol x) hS hn (by norm_num : (0:ℝ)<1/48) (by norm_num) hx hi hR
  rw [he, regular,show ∀ A B : ℂ, A - -B/(mass:ℂ) = (B + (mass:ℂ)*A)/mass by
    intros; have := mass_ne; field_simp; ring, norm_div,norm_real,Real.norm_eq_abs,abs_of_pos mass_pos]
  apply (div_le_div_of_nonneg_right hv mass_pos.le).trans
  unfold weight
  exact le_of_eq (by ring)
end Pack
end Osc
end
end PartMeas

section PartGMark
noncomputable section
namespace Osc
open MeasureTheory Complex Filter
open scoped ComplexConjugate

def osc (t : ℝ) (u : ℝ × ℝ) (V W : ℂ) : ℂ := W * cis (t * proj u V)

lemma osc_norm (t : ℝ) (u : ℝ × ℝ) (V W : ℂ) :
    ‖osc t u V W‖ = ‖W‖ := by rw [osc,norm_mul,cis_norm,mul_one]

lemma proj_scale (r : ℝ) (u : ℝ × ℝ) (V : ℂ) :
    proj u ((r:ℂ)*V) = r * proj u V := by
  simp only [proj,re_ofReal_mul,im_ofReal_mul]
  ring

lemma gauss_mark (r : ℝ) (F : ℂ → ℂ) (t : ℝ) (z : ℂ) :
    mark (fun _ => r^2) F t z =
    ∫ u, spear u * osc t u ((r:ℂ)*F z) ((r:ℂ)*deriv F z) ∂gau2 := by
  have he := gau2_first ((t:ℂ)*((r:ℂ)*F z))
  simp only [proj_scale t,norm_mul,norm_real,Real.norm_eq_abs,mul_pow,sq_abs,map_mul,
    conj_ofReal] at he
  simp only [osc,show ∀ a b c : ℂ, a*(b*c) = a*c*b from fun _ _ _ => by ring]
  rw [integral_mul_const,integral_mul_const,he,mark,damp,ofReal_pow]
  ring

lemma kernel_repr {ι : Type} (D : Set ℂ) (f : ℂ → ℂ) (Φ : (ι → ℝ) → ℂ → ℂ) (x : ι → ℝ) {R : ℝ} (hr : 0 ≤ R) (r : ℝ) :
    regular D (fun _ => r^2) f Φ R x =
    ∫ z in D, ∫ t in Set.Icc 0 R, ∫ u, (-barD f z / mass * spear u) *
      osc t u ((r:ℂ)*Φ x z) ((r:ℂ)*deriv (Φ x) z) ∂gau2 := by
  rw [regular,approx,← integral_neg,← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have he := mark_integral (q := fun _ => r^2) (F := Φ x) (f := f) z hr
  simp only [damp,zero_pow (by decide : 2 ≠ 0),zero_mul,neg_zero,Real.exp_zero,
    ofReal_one,sub_self,mul_zero,sub_zero] at he
  dsimp only [damp]
  rw [← he,← integral_neg,← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [gauss_mark,← integral_const_mul,← integral_neg,← integral_div]
  exact integral_congr_ae (Eventually.of_forall fun u => by ring)
end Osc
end
end PartGMark

section PartControl
noncomputable section
namespace Osc
open Complex

structure Bnd (f : ℂ → ℂ) (K : ℝ) : Prop where
  nn : 0 ≤ K
  sup : ∀ z, ‖f z‖ ≤ K
  lip : ∀ z w, ‖f z - f w‖ ≤ K * ‖z-w‖

structure Mild (f : ℂ → ℂ) (K : ℝ) : Prop where
  sm : ContDiff ℝ 1 f
  val : Bnd f K
  bar : Bnd (barD f) K

variable {f g : ℂ → ℂ} {A B : ℝ}

lemma Bnd.weak (hf : Bnd f A) (hb : A ≤ B) : Bnd f B :=
  ⟨hf.nn.trans hb,fun z => (hf.sup z).trans hb,fun z w =>
    (hf.lip z w).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))⟩

lemma Bnd.add (hf : Bnd f A) (hg : Bnd g B) : Bnd (fun z => f z + g z) (A+B) := by
  refine ⟨add_nonneg hf.nn hg.nn,fun z => (norm_add_le _ _).trans
    (add_le_add (hf.sup z) (hg.sup z)),fun z w => ?_⟩
  rw [add_sub_add_comm,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hf.lip z w) (hg.lip z w))

lemma Bnd.mul (hf : Bnd f A) (hg : Bnd g B) : Bnd (fun z => f z * g z) (2*A*B) := by
  have ha := hf.nn
  have hb := hg.nn
  refine ⟨by positivity,fun z => ?_, fun z w => ?_⟩
  · rw [norm_mul]
    exact mul_le_mul ((hf.sup z).trans (by linarith)) (hg.sup z) (norm_nonneg _) (by positivity)
  rw [show f z*g z - f w*g w = (f z-f w)*g z + f w*(g z-g w) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  exact (add_le_add (mul_le_mul (hf.lip z w) (hg.sup z) (norm_nonneg _) (by positivity))
    (mul_le_mul (hf.sup w) (hg.lip z w) (norm_nonneg _) ha)).trans_eq (by ring)

lemma Bnd.const_mul (hf : Bnd f A) (c : ℂ) : Bnd (fun z => c * f z) (‖c‖*A) := by
  refine ⟨mul_nonneg (norm_nonneg _) hf.nn,fun z => ?_,fun z w => ?_⟩
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hf.sup z) (norm_nonneg _)
  rw [← mul_sub,norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf.lip z w) (norm_nonneg _)

lemma Mild.weak (hf : Mild f A) (hb : A ≤ B) : Mild f B :=
  ⟨hf.sm,hf.val.weak hb,hf.bar.weak hb⟩

lemma Mild.mul (hf : Mild f A) (hg : Mild g B) : Mild (fun z => f z*g z) (4*A*B) := by
  have ha := hf.val.nn
  have hb := hg.val.nn
  refine ⟨hf.sm.mul hg.sm,(hf.val.mul hg.val).weak (by nlinarith), ?_⟩
  rw [show barD (fun z => f z*g z) = fun z => barD f z*g z + f z*barD g z from
    funext fun z => barD_mul (hf.sm.differentiable one_ne_zero z) (hg.sm.differentiable one_ne_zero z)]
  exact ((hf.bar.mul hg.val).add (hf.val.mul hg.bar)).weak (by linarith)

lemma Mild.add (hf : Mild f A) (hg : Mild g B) : Mild (fun z => f z+g z) (A+B) := by
  refine ⟨hf.sm.add hg.sm,hf.val.add hg.val,?_⟩
  rw [show barD (fun z => f z+g z) = fun z => barD f z + barD g z by
    ext1 z
    change barD (f+g) z = _
    rw [barD_of_has ((hf.sm.differentiable one_ne_zero z).hasFDerivAt.add
      (hg.sm.differentiable one_ne_zero z).hasFDerivAt)]
    simp [barD];ring]
  exact hf.bar.add hg.bar

lemma Mild.test {D : Set ℂ} (hf : Mild f A) (hc : IsCompact D)
    (hs : tsupport f ⊆ interior D) (ha : 1 ≤ A) : Test D f A :=
  ⟨hc,hf.sm,hs,ha,fun z _ => hf.bar.sup z,hf.bar.lip⟩
end Osc
end
end PartControl

section PartAxis
noncomputable section
namespace Osc
open Filter Topology Complex Real

lemma bell_lip (x y : ℝ) : |bell x - bell y| ≤ 4 * |x-y| := by
  rw [bell_trim,bell_trim,sq_sub_sq,abs_mul]
  let a := π*trim x/2
  let b := π*trim y/2
  have he : |a-b| ≤ 2*|x-y| := by
    rw [show a-b = (π/2)*(trim x-trim y) by unfold a b;ring, abs_mul,
      abs_of_pos (by positivity : 0 < π/2)]
    exact mul_le_mul (by linarith [pi_lt_four]) (trim_lip _ _) (abs_nonneg _) (by norm_num)
  have hs : |Real.cos a + Real.cos b| ≤ 2 :=
    (abs_add_le _ _).trans (by linarith [Real.abs_cos_le_one a,Real.abs_cos_le_one b])
  exact (mul_le_mul hs ((Real.abs_cos_sub_cos_le _ _).trans he)
      (abs_nonneg _) (by norm_num)).trans_eq (by ring)

lemma edge_abs (x : ℝ) : |edge x| ≤ 2 := by
  rw [edge,abs_mul,abs_neg,abs_of_pos (by positivity : 0 < π/2)]
  exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans (by linarith [pi_lt_four])

lemma edge_lip (x y : ℝ) : |edge x - edge y| ≤ 8 * |x-y| := by
  rw [edge,edge,← mul_sub,abs_mul,abs_neg,abs_of_pos (by positivity : 0 < π/2)]
  have hh := Real.abs_sin_sub_sin_le (π*trim x) (π*trim y)
  rw [← mul_sub,abs_mul,abs_of_pos pi_pos] at hh
  apply (mul_le_mul_of_nonneg_left hh (by positivity)).trans
  rw [← mul_assoc]
  exact mul_le_mul (by nlinarith [pi_lt_four,pi_pos]) (trim_lip _ _) (abs_nonneg _) (by norm_num)

def track (l : ℂ →L[ℝ] ℝ) (a c : ℝ) (z : ℂ) := (bell (a*l z+c):ℂ)
def markAxis (l : ℂ →L[ℝ] ℝ) (a : ℝ) := (a:ℂ) * ((l 1:ℂ) + I*(l I:ℂ))

lemma bar_track (l : ℂ →L[ℝ] ℝ) (a c : ℝ) :
    barD (track l a c) = fun z => markAxis l a * (edge (a*l z+c):ℂ) := by
  ext1 z
  have he := (((bell_der (a*l z+c)).hasFDerivAt).comp z
    (((a • l).hasFDerivAt).add_const c))
  have hd := (ofRealCLM.hasFDerivAt (x := bell (a*l z+c))).comp z he
  rw [barD_of_has (show HasFDerivAt (track l a c) _ z from hd)]
  simp [markAxis, smul_eq_mul]
  ring

lemma axis_bnd (l : ℂ →L[ℝ] ℝ) (hl : ∀ z, |l z| ≤ ‖z‖)
    (g : ℝ → ℝ) (hg : ∀ x, |g x| ≤ 8) (hlip : ∀ x y, |g x-g y| ≤ 8*|x-y|)
    {A a : ℝ} (hA : 1 ≤ A) (ha : |a| ≤ A) (c : ℝ) :
    Bnd (fun z => (g (a*l z+c):ℂ)) (8*A) := by
  refine ⟨by linarith,fun z => ?_,fun z w => ?_⟩
  · rw [norm_real,Real.norm_eq_abs]; linarith [hg (a*l z+c)]
  rw [← ofReal_sub,norm_real,Real.norm_eq_abs,mul_assoc]
  apply (hlip _ _).trans
  rw [add_sub_add_right_eq_sub, ← mul_sub, ← map_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul ha (hl _) (abs_nonneg _) (by linarith)) (by norm_num)

lemma track_mild (l : ℂ →L[ℝ] ℝ) (hl : ∀ z, |l z| ≤ ‖z‖)
    {A a : ℝ} (hA : 1 ≤ A) (ha : |a| ≤ A) (c : ℝ) :
    Mild (track l a c) (16*A^2) := by
  refine ⟨?_,?_,?_⟩
  · exact ofRealCLM.contDiff.comp (bell_smooth.comp
      ((contDiff_const.mul l.contDiff).add contDiff_const))
  · exact (axis_bnd l hl bell (fun x => by rw [abs_of_nonneg (bell_nonneg x)]; linarith [bell_le x])
      (fun x y => (bell_lip _ _).trans (by linarith [abs_nonneg (x-y)])) hA ha c).weak (by nlinarith)
  rw [bar_track]
  apply ((axis_bnd l hl edge (fun x => (edge_abs x).trans (by norm_num))
    edge_lip hA ha c).const_mul _).weak
  have hm : ‖markAxis l a‖ ≤ A*2 := by
    rw [markAxis, norm_mul,norm_real,Real.norm_eq_abs]
    apply mul_le_mul ha _ (norm_nonneg _) (by linarith)
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_I,one_mul,norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
    have hh := hl 1
    have hi := hl I
    rw [norm_one] at hh
    rw [norm_I] at hi
    linarith
  exact (mul_le_mul_of_nonneg_right hm (by linarith : 0 ≤ 8*A)).trans_eq (by ring)
end Osc
end
end PartAxis

section PartOn
noncomputable section
namespace Osc
open Filter Topology Complex

structure On (S : Set ℂ) (g : ℂ → ℂ) (K : ℝ) : Prop where
  nn : 0 ≤ K
  sup : ∀ z ∈ S, ‖g z‖ ≤ K
  lip : ∀ z ∈ S, ∀ w ∈ S, ‖g z - g w‖ ≤ K * ‖z-w‖

variable {S : Set ℂ} {f g : ℂ → ℂ} {A B : ℝ}

lemma On.weak (h : On S g A) (hB : A ≤ B) : On S g B :=
  ⟨h.nn.trans hB,fun z hs => (h.sup _ hs).trans hB,fun z hz w hw =>
    (h.lip z hz w hw).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))⟩

lemma On.const_mul (h : On S g B) (c : ℂ) :
    On S (fun z => c*g z) (‖c‖*B) := by
  refine ⟨mul_nonneg (norm_nonneg _) h.nn,fun z hz => ?_,fun z hz w hw => ?_⟩
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (h.sup z hz) (norm_nonneg _)
  rw [← mul_sub,norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.lip _ hz _ hw) (norm_nonneg _)

lemma On.conj (h : On S g B) : On S (fun z => starRingEnd ℂ (g z)) B := by
  refine ⟨h.nn, fun z hz => ?_, fun z hz w hw => ?_⟩
  · simpa using h.sup z hz
  rw [← map_sub,Complex.norm_conj]
  exact h.lip z hz w hw

lemma Bnd.paste (hf : Bnd f A) (hg : On S g B) (hs : ∀ z ∉ S, f z = 0) :
    Bnd (fun z => f z * g z) (2*A*B) := by
  have ha := hf.nn
  have hb := hg.nn
  have he (z w : ℂ) (hz : z ∈ S) :
      ‖f z * g z - f w * g w‖ ≤ 2*A*B * ‖z-w‖ := by
    rw [show f z*g z - f w*g w = (f z-f w)*g z + f w*(g z-g w) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    have hl : ‖f w‖ * ‖g z - g w‖ ≤ A * (B * ‖z-w‖) := by
      by_cases hw : w ∈ S
      · exact mul_le_mul (hf.sup _) (hg.lip z hz w hw) (norm_nonneg _) ha
      rw [hs w hw,norm_zero,zero_mul]; positivity
    exact (add_le_add (mul_le_mul (hf.lip z w) (hg.sup z hz)
      (norm_nonneg _) (by positivity)) hl).trans_eq (by ring)
  refine ⟨by positivity,fun z => ?_,fun z w => ?_⟩
  · by_cases hz : z ∈ S
    · rw [norm_mul]
      exact mul_le_mul ((hf.sup z).trans (by linarith)) (hg.sup z hz) (norm_nonneg _) (by positivity)
    rw [hs z hz,zero_mul,norm_zero];positivity
  by_cases hz : z ∈ S
  · exact he z w hz
  by_cases hw : w ∈ S
  · rw [norm_sub_rev,norm_sub_rev z w];exact he w z hw
  rw [hs z hz,hs w hw,zero_mul,zero_mul,sub_zero,norm_zero];positivity

lemma Mild.paste (hf : Mild f A) (hs : tsupport f ⊆ S) (hg : ContDiff ℝ 1 g)
    (hv : On S g B) (hd : On S (barD g) B) :
    Mild (fun z => f z*g z) (4*A*B) := by
  have h₀ : ∀ z ∉ S, f z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport (mt (@hs z) hz)
  have h₁ : ∀ z ∉ S, barD f z = 0 := fun z hz => barD_vanish (mt (@hs z) hz)
  have ha := hf.val.nn
  have hb := hv.nn
  refine ⟨hf.sm.mul hg,(hf.val.paste hv h₀).weak (by nlinarith),?_⟩
  rw [show barD (fun z => f z*g z) = fun z => barD f z*g z + f z*barD g z from
    funext fun z => barD_mul (hf.sm.differentiable one_ne_zero z) (hg.differentiable one_ne_zero z)]
  exact ((hf.bar.paste hv h₁).add (hf.val.paste hd h₀)).weak (by linarith)
end Osc
end
end PartOn
