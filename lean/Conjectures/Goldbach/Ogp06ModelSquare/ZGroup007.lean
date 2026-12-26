import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup005
import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup006

-- Integral
noncomputable section
namespace DM
open Grid Finset DRMeasure DeltaRankin MeasureTheory Filter
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open scoped UpperHalfPlane Classical ENNReal

lemma fdo_real : volume.real ModularGroup.fdo ≤ 2 := by
  rw [measureReal_def]
  simpa using ENNReal.toReal_mono (by norm_num) fdo_vol

lemma split_int {f : ℍ → ℂ} {A B D : ℝ} (ha : 0 ≤ A) (hb : 0 < B) (hd : 0 ≤ D)
    (h : ∀ z ∈ ModularGroup.fdo, ‖f z‖ ≤ D)
    (g : ∀ z ∈ ModularGroup.fdo, z.im ≤ B → ‖f z‖ ≤ A) :
    ‖∫ z in ModularGroup.fdo, f z‖ ≤ A*2 + D/B := by
  let s : Set ℍ := {z | B < z.im}
  have hs : MeasurableSet s := measurableSet_lt measurable_const UpperHalfPlane.continuous_im.measurable
  have hi : Integrable (fun _ => A) (volume.restrict ModularGroup.fdo) :=
    integrableOn_const fdo_fin.ne
  have ht : Integrable (fun _ => D) (volume.restrict ModularGroup.fdo) :=
    integrableOn_const fdo_fin.ne
  refine le_trans (norm_integral_le_of_norm_le (hi.add (ht.indicator hs)) ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_fdo] with z hz
    rw [Pi.add_apply]
    by_cases hmem : z ∈ s
    · rw [Set.indicator_of_mem hmem]
      exact (h z hz).trans (le_add_of_nonneg_left ha)
    rw [Set.indicator_of_notMem hmem,add_zero]
    exact g z hz (not_lt.mp hmem)
  simp only [Pi.add_apply]
  rw [integral_add hi (ht.indicator hs),setIntegral_const,integral_indicator_const D hs,
    measureReal_restrict_apply hs,smul_eq_mul,smul_eq_mul,mul_comm _ A,mul_comm _ D,div_eq_mul_one_div D]
  refine add_le_add (mul_le_mul_of_nonneg_left fdo_real ha) (mul_le_mul_of_nonneg_left ?_ hd)
  rw [measureReal_def,← ENNReal.toReal_ofReal (show 0 ≤ 1/B by positivity)]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (cusp_vol hb)

def strip (n : ℕ) (P : View) (T R : ℝ) := ∫ z in unitHorocycleStrip, seed n P T R z

variable {n : ℕ} [NeZero n] {P Q : View} {T B C H R S : ℝ}

theorem Link.strip_le (e : Link n P Q) (h : Frame n C P) (g : Frame n C Q)
    (ht : 2 ≤ T) (hT : T ≤ B) (hC : C ≤ B) (hH : 1 ≤ H)
    (hr : n * H^2 ≤ R) (hs : n * H^2 ≤ S) :
    ‖strip n P T R - strip n Q T S‖ ≤
      (n:ℝ)^4 * (324 * (64*B^3)^3 / H) * 2 + 66 * (n*C) / B := by
  have hR := lower_length hH hr
  have hS := lower_length hH hs
  have hc := h.positive
  have hb := hc.trans_le hC
  rw [strip,strip,← (h.unfold ht hR).2,← (g.unfold ht hS).2,
    ← integral_sub (h.fold_int ht hR) (g.fold_int ht hS)]
  refine split_int (by positivity) hb (by positivity) (fun z hz => ?_)
    (fun z hz hy => e.fold h g ht hz hT hC hy hH hr hs)
  exact (norm_sub_le ..).trans ((add_le_add (h.fold_le ht hR hz)
    (g.fold_le ht hS hz)).trans_eq (by ring))

end DM
end

-- Kernel
noncomputable section
namespace DM
open MeasureTheory Filter

def kernel (T a y : ℝ) := (y ^ 2)⁻¹ * (a * tent T (a/y))
def density (T : ℝ) := ∫ y in Set.Ioi (0:ℝ), kernel T 1 y

variable {T a y : ℝ}

lemma kernel_nonneg (T y : ℝ) (ha : 0 < a) : 0 ≤ kernel T a y :=
  mul_nonneg (by positivity) (mul_nonneg ha.le (tent_pos _ _))

lemma kernel_window (ht : 2 ≤ T) (_ha : 0 < a) (hy : 0 < y) (hne : kernel T a y ≠ 0) :
    y ∈ Set.Icc (a/2) (2*a) ∧ |a/y - 1| ≤ 1/T := by
  have he : tent T (a/y) ≠ 0 := fun h => hne (by simp [kernel,h])
  obtain ⟨hl,hu⟩ := tent_ne ht he
  rw [lt_div_iff₀ hy] at hl
  rw [div_lt_iff₀ hy] at hu
  refine ⟨⟨by linarith,by linarith⟩,?_⟩
  rw [le_div_iff₀' (by linarith : 0 < T)]
  exact le_of_not_gt fun h => he (max_eq_left (by linarith))

lemma kernel_int (ht : 2 ≤ T) (ha : 0 < a) : IntegrableOn (kernel T a) (Set.Ioi 0) := by
  have hc : ContinuousOn (kernel T a) (Set.Icc (a/2) (2*a)) := by
    unfold kernel tent
    have h0 : ∀ x ∈ Set.Icc (a/2) (2*a), x ≠ 0 := fun x hx => ne_of_gt
      ((half_pos ha).trans_le hx.1)
    have h1 : ContinuousOn (fun y : ℝ => (y^2)⁻¹) (Set.Icc (a/2) (2*a)) :=
      (continuousOn_id.pow 2).inv₀ (fun x hx => pow_ne_zero 2 (h0 _ hx))
    have h2 : ContinuousOn (fun y : ℝ => a/y) (Set.Icc (a/2) (2*a)) :=
      continuousOn_const.div continuousOn_id h0
    have he : ContinuousOn (fun y : ℝ => 1-T*|a/y-1|) (Set.Icc (a/2) (2*a)) :=
      continuousOn_const.sub (continuousOn_const.mul (h2.sub continuousOn_const).abs)
    exact h1.mul (continuousOn_const.mul ((continuousOn_const (c := (0:ℝ))).sup he))
  have hi : IntegrableOn (kernel T a) (Set.Icc (a/2) (2*a)) := hc.integrableOn_compact isCompact_Icc
  refine (hi.integrable_indicator measurableSet_Icc).integrableOn.congr_fun ?_ measurableSet_Ioi
  intro y hy
  by_cases hn : kernel T a y = 0
  · simp [Set.indicator,hn]
  exact Set.indicator_of_mem (kernel_window ht ha hy hn).1 _

lemma kernel_value (T : ℝ) (ha : 0 < a) : (∫ y in Set.Ioi (0:ℝ), kernel T a y) = density T := by
  have v := integral_comp_mul_left_Ioi' (kernel T a) 0 ha
  rw [mul_zero,← integral_smul] at v
  rw [← v]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  change 0 < x at hx
  simp only [smul_eq_mul,kernel,one_mul,show a/(a*x) = 1/x by field_simp]
  field_simp

lemma kernel_lower (ht : 2 ≤ T) (h1 : 1 ≤ y) (h2 : y ≤ 1+1/(2*T)) :
    1/8 ≤ kernel T 1 y := by
  have h0 : 0 < T := by linarith
  have hy : 0 < y := by linarith
  have hu : y ≤ 2 := by
    have : 1/(2*T) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith
  have hv : T * |1/y-1| ≤ 1/2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_one hy).mpr h1)),neg_sub]
    have hw : 1-1/y ≤ y-1 := by
      rw [sub_le_iff_le_add,← sub_le_iff_le_add',le_div_iff₀ hy]
      nlinarith [sq_nonneg (y-1)]
    refine (mul_le_mul_of_nonneg_left hw h0.le).trans ?_
    rw [← le_div_iff₀' h0,div_div]
    linarith
  rw [kernel,one_mul,show (1:ℝ)/8 = 1/4 * (1/2) by norm_num]
  refine mul_le_mul ?_ (le_trans ?_ (le_max_right _ _)) (by norm_num) (by positivity)
  · rw [← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  linarith

lemma density_lower (ht : 2 ≤ T) : 1 / (16*T) ≤ density T := by
  have hT : 0 < T := by linarith
  let s := Set.Icc (1:ℝ) (1+1/(2*T))
  have hm : MeasurableSet s := measurableSet_Icc
  have hs : s ⊆ Set.Ioi (0:ℝ) := fun _ t => zero_lt_one.trans_le t.1
  have hi : IntegrableOn (fun _ => (1/8:ℝ)) s :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  have h : ∀ᵐ y ∂volume.restrict (Set.Ioi 0), s.indicator (fun _ => (1/8:ℝ)) y ≤ kernel T 1 y := by
    refine Eventually.of_forall fun y => ?_
    by_cases hy : y ∈ s
    · rw [Set.indicator_of_mem hy]; exact kernel_lower ht hy.1 hy.2
    rw [Set.indicator_of_notMem hy]
    exact kernel_nonneg _ _ one_pos
  refine le_trans ?_ (integral_mono_ae (hi.integrable_indicator hm).integrableOn
    (kernel_int ht one_pos) h)
  rw [integral_indicator_const _ hm,measureReal_restrict_apply hm,Set.inter_eq_self_of_subset_left hs,
    Real.volume_real_Icc,add_sub_cancel_left,max_eq_left (by positivity),smul_eq_mul]
  exact le_of_eq (by ring)

end DM
end

-- Axis
noncomputable section
namespace DM
open Grid Finset DRMeasure DeltaRankin MeasureTheory Filter
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open scoped UpperHalfPlane Classical

def axis (n : ℕ) (P : View) (y : ℝ) :=
  ∫ x in (0:ℝ)..1, sweep n P (upperHalfPlaneAt (x,y))

def Smooth (n : ℕ) (D : ℝ) (P : View) : Prop :=
  0 ≤ D ∧ ∀ a y : ℝ, 0 < a → 0 < y → y ∈ Set.Icc (a/2) (2*a) →
    ‖axis n P y - axis n P a‖ ≤ D * |a/y-1|

lemma integral_at (P : View) (n : ℕ) (T R : ℝ) {y : ℝ} (hy : 0 < y) :
    (∫ x in Set.Ico (0:ℝ) 1,
      ((y^2)⁻¹:ℝ) • seed n P T R (upperHalfPlaneAt (x,y))) =
        kernel T (cut R) y • axis n P y := by
  rw [axis,intervalIntegral.integral_of_le zero_le_one,← integral_Ico_eq_integral_Ioc,
    ← integral_smul]
  exact setIntegral_congr_fun measurableSet_Ico fun x _ => by
    rw [seed,upperHalfPlaneAt_im (p := (x,y)) hy,smul_smul,kernel]

lemma axis_int {n : ℕ} {T R : ℝ} {P : View}
    (hi : IntegrableOn (seed n P T R) unitHorocycleStrip) :
    IntegrableOn (fun y => kernel T (cut R) y • axis n P y) (Set.Ioi (0:ℝ)) ∧
    strip n P T R = ∫ y in Set.Ioi (0:ℝ), kernel T (cut R) y • axis n P y := by
  have h := (integrableOn_iff_euclid measurableSet_strip _).mp hi
  rw [image_strip,IntegrableOn,Measure.volume_eq_prod,← Measure.prod_restrict] at h
  refine ⟨IntegrableOn.congr_fun h.integral_prod_right (fun y hy => integral_at P n T R hy) measurableSet_Ioi, ?_⟩
  rw [strip,integral_strip_eq hi]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  dsimp only
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Ico_eq_integral_Ioc,← integral_smul]
  exact integral_at P n T R hy

variable {n : ℕ} {P Q : View} {T B C D H R S : ℝ}

lemma approx_axis (h : Frame n C P) (g : Smooth n D P) (ht : 2 ≤ T) (hr : 1 ≤ R) :
    ‖strip n P T R - density T • axis n P (cut R)‖ ≤ density T * (D/T) := by
  have hr' := cut_pos (zero_lt_one.trans_le hr)
  obtain ⟨hi,e⟩ := axis_int (h.unfold ht hr).1
  have hs := kernel_int ht hr'
  rw [e,← kernel_value T hr', ← integral_smul_const,
    ← integral_sub hi (hs.smul_const (axis n P (cut R))),← integral_mul_const]
  refine norm_integral_le_of_norm_le (hs.mul_const (D/T)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  by_cases he : kernel T (cut R) y = 0
  · rw [he,zero_smul,zero_smul,sub_zero,norm_zero,zero_mul]
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (kernel_nonneg T y hr')]
  obtain ⟨h1,h2⟩ := kernel_window ht hr' hy he
  refine mul_le_mul_of_nonneg_left ((g.2 _ _ hr' hy h1).trans ?_) (kernel_nonneg _ _ hr')
  rw [div_eq_mul_one_div D]
  exact mul_le_mul_of_nonneg_left h2 g.1

lemma dpos (ht : 2 ≤ T) : 0 < density T :=
  lt_of_lt_of_le (by positivity) (density_lower ht)

lemma Link.axis_le [NeZero n] (e : Link n P Q) (h : Frame n C P) (k : Frame n C Q)
    (hP : Smooth n D P) (hQ : Smooth n D Q)
    (ht : 2 ≤ T) (hT : T ≤ B) (hC : C ≤ B) (hH : 1 ≤ H)
    (hr : n * H^2 ≤ R) (hs : n * H^2 ≤ S) :
    ‖axis n P (cut R) - axis n Q (cut S)‖ ≤ 2*(D/T) + 16*T*
      ((n:ℝ)^4 * (324 * (64*B^3)^3 / H) * 2 + 66 * (n*C) / B) := by
  let E := (n:ℝ)^4 * (324 * (64*B^3)^3 / H) * 2 + 66 * (n*C) / B
  have h0 := dpos ht
  have hT' : 0 < T := by linarith
  have hB := hT'.trans_le hT
  have hc := h.positive
  have hE : 0 ≤ E := by unfold E; positivity
  have hm : E ≤ density T * (16*T*E) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (density_lower ht) (by positivity : 0 ≤ 16*T*E))
    field_simp
    exact le_rfl
  apply le_of_mul_le_mul_left _ h0
  conv_lhs => rw [← Real.norm_of_nonneg h0.le, ← norm_smul, smul_sub]
  have a := approx_axis h hP ht (lower_length hH hr)
  have b := approx_axis k hQ ht (lower_length hH hs)
  rw [norm_sub_rev] at a
  refine (norm_sub_le_norm_sub_add_norm_sub _ (strip n P T R) _).trans
    ((add_le_add a ((norm_sub_le_norm_sub_add_norm_sub _ (strip n Q T S) _).trans
      (add_le_add ((e.strip_le h k ht hT hC hH hr hs).trans hm) b))).trans_eq ?_)
  unfold E
  ring

end DM
end

-- Mean
noncomputable section
namespace DM
open MeasureTheory Filter Topology
open scoped UpperHalfPlane Classical

def expense : ℝ := 2+16*(324*64^3*2+66)
def radius (A : ℝ) := (((A^7)^5)^6)⁻¹
def avg (n : ℕ) (P : View) := limUnder (𝓝[>] (0:ℝ)) (axis n P)

lemma expense_pos : 0 < expense := by unfold expense; positivity

lemma radius_pos {A : ℝ} (ha : 0 < A) : 0 < radius A := by unfold radius; positivity

lemma choose_cut {n : ℕ} {A x : ℝ} (h : 2 ≤ A) (hn : (n:ℝ) ≤ A) (hx : 0 < x)
    (hu : x ≤ radius A) : ∃ R : ℝ, n * (A^52)^2 ≤ R ∧ x = cut R := by
  have ha : 0 < A := by linarith
  refine ⟨Real.sqrt x⁻¹,?_,?_⟩
  · apply Real.le_sqrt_of_sq_le
    have he : ((A^7)^5)^6 ≤ x⁻¹ := by
      have hh := inv_anti₀ hx hu
      rw [radius,inv_inv] at hh
      exact hh
    refine le_trans ?_ he
    rw [show ((A^7)^5)^6 = (A*(A^52)^2)^2 by ring]
    gcongr
  · rw [cut,Real.sq_sqrt (by positivity),inv_inv]

variable {n : ℕ} [NeZero n] {P Q : View} {C D A x y : ℝ}

theorem Link.bound (e : Link n P Q) (h : Frame n C P) (k : Frame n C Q)
    (hP : Smooth n D P) (hQ : Smooth n D Q) (ha : 2 ≤ A)
    (hc : C ≤ A) (hd : D ≤ A) (hn : (n:ℝ) ≤ A)
    (hx : 0 < x) (hu : x ≤ radius A) (hy : 0 < y) (hv : y ≤ radius A) :
    ‖axis n P x - axis n Q y‖ ≤ expense/A := by
  obtain ⟨R,hr,rfl⟩ := choose_cut ha hn hx hu
  obtain ⟨S,hs,rfl⟩ := choose_cut ha hn hy hv
  have hA : 1 ≤ A := by linarith
  have hp := h.positive
  have hT : 2 ≤ A^2 := ha.trans (le_self_pow₀ hA (by decide))
  have hb : A^2 ≤ A^5 := pow_le_pow_right₀ hA (by decide)
  refine (e.axis_le h k hP hQ hT hb (hc.trans (le_self_pow₀ hA (by decide)))
    (one_le_pow₀ hA) hr hs).trans ?_
  calc
    _ ≤ 2*(A/A^2) + 16*A^2*(A^4*(324*(64*(A^5)^3)^3/A^52)*2+66*(A*A)/A^5) := by gcongr
    _ = expense / A := by
      have h0 : A ≠ 0 := by linarith
      unfold expense
      field_simp

lemma parameter (n : ℕ) (C D : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ A : ℝ, 2 ≤ A ∧ C ≤ A ∧ D ≤ A ∧ (n:ℝ) ≤ A ∧ expense/A < ε := by
  obtain ⟨A,ha,hc,hd,hn,he'⟩ := ((eventually_ge_atTop (2:ℝ)).and ((eventually_ge_atTop C).and
    ((eventually_ge_atTop D).and ((eventually_ge_atTop (n:ℝ)).and
      (eventually_gt_atTop (expense/ε)))))).exists
  exact ⟨A,ha,hc,hd,hn,(div_lt_iff₀' (by linarith : 0 < A)).mpr ((div_lt_iff₀ he).mp he')⟩

theorem Frame.limit (h : Frame n C P) (g : Smooth n D P) :
    Tendsto (axis n P) (𝓝[>] (0:ℝ)) (𝓝 (avg n P)) := by
  have h1 : Cauchy (map (axis n P) (𝓝[>] (0:ℝ))) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance,fun ε he => ?_⟩
    obtain ⟨A,ha,hc,hd,hn,he'⟩ := parameter n C D he
    refine ⟨axis n P '' Set.Ioc 0 (radius A), image_mem_map
      (Ioc_mem_nhdsGT (radius_pos (show 0 < A by linarith))),?_⟩
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [dist_eq_norm]
    exact ((Link.refl n P).bound h h g g ha hc hd hn hx.1 hx.2 hy.1 hy.2).trans_lt he'
  obtain ⟨a,ha⟩ := CompleteSpace.complete h1
  have he : Tendsto (axis n P) (𝓝[>] (0:ℝ)) (𝓝 a) := ha
  rwa [avg,he.limUnder_eq]

lemma Frame.rate (h : Frame n C P) (g : Smooth n D P) (ha : 2 ≤ A)
    (hc : C ≤ A) (hd : D ≤ A) (hn : (n:ℝ) ≤ A)
    (hx : 0 < x) (hu : x ≤ radius A) :
    ‖axis n P x - avg n P‖ ≤ expense/A := by
  refine le_of_tendsto (tendsto_const_nhds.sub (h.limit g)).norm ?_
  filter_upwards [Ioc_mem_nhdsGT (radius_pos (show 0 < A by linarith))] with y hy
    using (Link.refl n P).bound h h g g ha hc hd hn hx hu hy.1 hy.2

lemma Link.avg_eq (e : Link n P Q) (h : Frame n C P) (k : Frame n C Q)
    (hP : Smooth n D P) (hQ : Smooth n D Q) :
    avg n P = avg n Q := by
  have h1 : Tendsto (fun t => axis n P t - axis n Q t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    obtain ⟨A,ha,hc,hd,hn,he'⟩ := parameter n C D he
    filter_upwards [Ioc_mem_nhdsGT (radius_pos (show 0 < A by linarith))] with x hx
    rw [dist_zero_right]
    exact (e.bound h k hP hQ ha hc hd hn hx.1 hx.2 hx.1 hx.2).trans_lt he'
  exact sub_eq_zero.mp (tendsto_nhds_unique ((h.limit hP).sub (k.limit hQ)) h1)

end DM
end

-- Chart
noncomputable section
namespace DM
open UpperHalfPlane
open scoped UpperHalfPlane ComplexConjugate

def slope (v : ℂ) := (1+v)/(1-v)

def beam (z : ℍ) (v : ℂ) : ℂ := z.re + (z.im:ℂ)*Complex.I*slope v

variable {r : ℝ} {u v : ℂ}

lemma one_sub_ne (h : ‖v‖ < 1) : 1-v ≠ 0 := by
  intro he
  rw [← sub_eq_zero.mp he,norm_one] at h
  exact lt_irrefl _ h

lemma slope_den (h : ‖v‖ ≤ 1-r) : r ≤ ‖(1:ℂ)-v‖ := by
  have hi := norm_sub_norm_le (1:ℂ) v
  rw [norm_one] at hi
  linarith

lemma slope_num (h : ‖v‖ ≤ 1) : ‖(1:ℂ)+v‖ ≤ 2 :=
  (norm_add_le _ _).trans (by rw [norm_one]; linarith)

lemma slope_bound (hr : 0 < r) (h : ‖v‖ ≤ 1-r) : ‖slope v‖ ≤ 2/r := by
  rw [slope,norm_div]
  exact div_le_div₀ (by norm_num) (slope_num (by linarith)) hr (slope_den h)

lemma slope_re (v : ℂ) : (slope v).re = (1-‖v‖^2)/‖1-v‖^2 := by
  simp only [slope,Complex.div_re,Complex.normSq_eq_norm_sq,Complex.add_re,
    Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
  rw [← Complex.normSq_eq_norm_sq v,Complex.normSq_apply]
  ring

lemma slope_low (hr : 0 < r) (h : ‖v‖ ≤ 1-r) : r/4 ≤ (slope v).re := by
  have hv : ‖v‖ < 1 := by linarith
  have hn : ‖1-v‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  rw [slope_re]
  exact div_le_div₀ (by nlinarith [norm_nonneg v]) (by nlinarith [norm_nonneg v])
    (pow_pos (hr.trans_le (slope_den h)) 2) (by nlinarith [norm_nonneg (1-v)])

lemma beam_alt (z : ℍ) (h : ‖v‖ < 1) :
    beam z v = ((z:ℂ)-v*conj (z:ℂ))/(1-v) := by
  have e : (z:ℂ) = z.re + z.im * Complex.I := (Complex.re_add_im z).symm
  unfold beam slope
  conv_rhs => rw [e]
  rw [map_add,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,Complex.conj_I]
  have he := one_sub_ne h
  field_simp
  ring

lemma beam_im (z : ℍ) (v : ℂ) : (beam z v).im = z.im * (slope v).re := by
  simp [beam]

lemma beam_pos (z : ℍ) (h : ‖v‖ < 1) : 0 < (beam z v).im := by
  rw [beam_im]
  exact mul_pos z.im_pos (lt_of_lt_of_le (by linarith) (slope_low
    (show 0 < 1-‖v‖ by linarith) (by linarith : ‖v‖ ≤ 1-(1-‖v‖))))

lemma beam_zero (z : ℍ) : beam z 0 = z := by simp [beam_alt z (v := 0) (by simp)]

end DM
end

-- Action
noncomputable section
namespace DM
open UpperHalfPlane
open scoped UpperHalfPlane ComplexConjugate

def beamAt (z : ℍ) {v : ℂ} (h : ‖v‖ < 1) : ℍ := ⟨beam z v,beam_pos z h⟩

def top (g : SL) (z : ℍ) := (g 0 0:ℂ)*z + (g 0 1:ℂ)

lemma image_eq (g : SL) (z : ℍ) : ((g • z : ℍ):ℂ) = top g z / denom g z := by
  rw [coe_specialLinearGroup_apply,ModularGroup.denom_apply,top]
  simp only [algebraMap_int_eq,Int.coe_castRingHom,Complex.ofReal_intCast]

variable {v : ℂ}

lemma beamAt_lin (c d : ℤ) (z : ℍ) (h : ‖v‖ < 1) :
    (c:ℂ)*beamAt z h + d = (((c:ℂ)*z + d) - v*conj ((c:ℂ)*z + d))/(1-v) := by
  rw [beamAt,coe_mk,beam_alt z h,map_add,map_mul,map_intCast,map_intCast]
  have he := one_sub_ne h
  field_simp
  ring

lemma angle_mem (g : SL) (z : ℍ) (h : ‖v‖ < 1) : ‖angle g z * v‖ < 1 := by
  rwa [norm_mul,angle_norm,one_mul]

lemma beamAt_den (g : SL) (z : ℍ) (h : ‖v‖ < 1) :
    denom g (beamAt z (angle_mem g z h)) = denom g z * (1-v) / (1-angle g z * v) := by
  rw [ModularGroup.denom_apply,beamAt_lin,← ModularGroup.denom_apply]
  congr 1
  conv_lhs => rw [mul_right_comm _ v,angle,turn,div_mul_cancel₀ _ (by
    simp only [ne_eq,map_eq_zero]; exact denom_ne_zero g z)]
  ring

lemma beamAt_action (g : SL) (z : ℍ) (h : ‖v‖ < 1) :
    beam (g • z) v = ((g • beamAt z (angle_mem g z h) : ℍ):ℂ) := by
  have he := denom_ne_zero g z
  have he' : conj (denom g z) ≠ 0 := by simpa only [ne_eq,map_eq_zero] using he
  have e1 := one_sub_ne h
  have e2 := one_sub_ne (angle_mem g z h)
  rw [beam_alt _ h,image_eq,image_eq,beamAt_den _ _ h,map_div₀]
  have ht : top g (beamAt z (angle_mem g z h)) =
      (top g z - angle g z * v * conj (top g z))/(1-angle g z*v) :=
    beamAt_lin _ _ _ _
  rw [ht,div_div_div_cancel_right₀ e2,angle,turn]
  field_simp

def Adapted (n k : ℕ) (F : ℂ → ℂ) : Prop :=
  ∀ g, label n g = 1 → ∀ z : ℍ, F (g • z : ℍ) = (denom g z)^k * F z

def pair (k : ℕ) (F G : ℂ → ℂ) (z : ℍ) (v : ℂ) :=
  ((z.im:ℂ)/(1-v))^k * F (beam z v) * conj (G z)

variable {n k : ℕ} {F G : ℂ → ℂ}

lemma pair_zero (k : ℕ) (F G : ℂ → ℂ) (z : ℍ) :
    pair k F G z 0 = (z.im:ℂ)^k * F z * conj (G z) := by simp [pair,beam_zero]

lemma pair_action (hF : Adapted n k F) (hG : Adapted n k G) (g : SL)
    (hg : label n g = 1) (z : ℍ) (h : ‖v‖ < 1) :
    pair k F G (g • z) v = pair k F G z (angle g z * v) := by
  rw [pair,beamAt_action g z h,hF g hg,hG g hg,beamAt_den _ _ h,map_mul,map_pow,
    ModularGroup.im_smul_eq_div_normSq,Complex.ofReal_div,← Complex.mul_conj,pair]
  change _ * (_ * F (beam z (angle g z*v))) * _ = _
  have hp : (↑z.im / (denom g z * conj (denom g z)) / (1-v)) *
      (denom g z * (1-v) / (1-angle g z*v)) * conj (denom g z) =
      (z.im:ℂ) / (1-angle g z*v) := by
    have he := denom_ne_zero g z
    have he' : conj (denom g z) ≠ 0 := by simpa only [ne_eq,map_eq_zero] using he
    have hn := one_sub_ne h
    field_simp
  rw [← hp,mul_pow,mul_pow]
  ring

end DM
end
