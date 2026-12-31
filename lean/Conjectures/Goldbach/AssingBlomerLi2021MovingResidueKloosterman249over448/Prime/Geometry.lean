import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.Prime.Frame
-- SPDX-License-Identifier: Apache-2.0

/-! ### RowStrip -/

/-! Rectangular support of the lower row and boundedness of the full frame. -/

noncomputable section
namespace MovingPlane
open MeasureTheory Set
open scoped Classical

structure Strip where
  P : ℝ
  W : ℝ
  hp : 0 < P
  hw : 0 < W

namespace Strip
variable (U : Strip)

def area := U.P*U.W
def cover := 2*U.P+U.W+16/U.P
lemma area_pos : 0 < U.area := mul_pos U.hp U.hw
lemma cover_pos : 0 < U.cover := by have := U.hp; have := U.hw; unfold cover; positivity

def stock (i : Bool) (x : Row) : Prop :=
  U.P ≤ lead i x ∧ lead i x ≤ 2*U.P ∧ |side i x| ≤ U.W

def safe (i : Bool) (g : Chart) : Prop :=
  U.stock i g.2 ∧ disc g ∈ Set.Icc 1 16 ∧ slope i g ∈ Set.Ico 0 1

structure Good (i : Bool) (F : Amplitude) (K : ℝ) : Prop where
  meas : Measurable (Function.uncurry F)
  bound : ∀ t x, ‖F t x‖ ≤ K
  active : ∀ t x, F t x ≠ 0 → U.stock i t ∧ x ∈ Set.Icc 1 16

variable {U} {i : Bool} {g : Chart} {F : Amplitude} {K B : ℝ}

lemma stock.pos {x : Row} (h : U.stock i x) : 0 < lead i x := U.hp.trans_le h.1

lemma Good.nn (hf : U.Good i F K) : 0 ≤ K := (norm_nonneg _).trans (hf.bound 0 0)

lemma Good.axis (hf : U.Good i F K) : OnAxis i F :=
  fun t x hn => (hf.active t x hn).1.pos.ne'

lemma Good.safe {m : ℤ} (hf : U.Good i F K) (h : mode i m F g ≠ 0) : U.safe i g := by
  obtain ⟨hx,h⟩ := mode_active h
  exact ⟨(hf.active _ _ h).1,(hf.active _ _ h).2,hx⟩

lemma side_wedge (i : Bool) (x y : Row) :
    |lead i x * side i y - side i x * lead i y| = |wedge x y| := by
  cases i
  · simp [lead,side,wedge,abs_sub_comm]
  · simp [lead,side,wedge]

lemma side_bound (h : U.safe i g) : |side i g.1| ≤ U.W+16/U.P := by
  have hp := h.1.pos
  have hs : |slope i g| ≤ 1 := (abs_of_nonneg h.2.2.1).le.trans h.2.2.2.le
  have he : |slope i g * side i g.2 - side i g.1| = disc g / lead i g.2 := by
    rw [slope,div_mul_eq_mul_div,div_sub' hp.ne',abs_div,abs_of_pos hp]
    rw [mul_comm (lead i g.2),side_wedge,←disc,abs_of_nonneg (zero_le_one.trans h.2.1.1)]
  have hc : |slope i g * side i g.2| ≤ U.W := by
    rw [abs_mul]
    exact (mul_le_mul hs h.1.2.2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hd : |slope i g * side i g.2 - side i g.1| ≤ 16/U.P :=
    he.le.trans (div_le_div₀ (by norm_num) h.2.1.2 U.hp h.1.1)
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp hd).2,(abs_le.mp hc).1],
    by linarith only [(abs_le.mp hd).1,(abs_le.mp hc).2]⟩

lemma safe.norm_le (h : U.safe i g) : ‖g‖ ≤ U.cover := by
  have hp := U.hp
  have hw := U.hw
  have hv : 0 < 16/U.P := by positivity
  have hs : |lead i g.1| ≤ 2*U.P := by
    have he : lead i g.1 = slope i g * lead i g.2 := (div_mul_cancel₀ _ h.1.pos.ne').symm
    rw [he,abs_mul,abs_of_nonneg h.2.2.1,abs_of_pos h.1.pos]
    exact (mul_le_mul h.2.2.2.le h.1.2.1 h.1.pos.le zero_le_one).trans_eq (one_mul _)
  rw [cover,Prod.norm_def,lead_norm i,lead_norm i,abs_of_pos h.1.pos,max_le_iff,max_le_iff,max_le_iff]
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith only [hp,hw,hv,hs,h.1.2.1,h.1.2.2,side_bound h]

lemma Good.regular (hf : U.Good i F K) (m : ℤ) : Regular (mode i m F) := by
  refine ⟨?_,K,hf.nn,fun g => ?_⟩
  · have hh : Measurable (fun g : Chart => F g.2 (disc g)) :=
      hf.meas.comp (measurable_snd.prodMk continuous_disc.measurable)
    exact Measurable.ite ((slope_meas i) measurableSet_Ico)
      (hh.mul (osc_cont.measurable.comp (measurable_const.mul (slope_meas i)))) measurable_const
  unfold mode
  split
  · rw [norm_mul,osc_norm,mul_one]
    exact hf.bound .. 
  rw [norm_zero]
  exact hf.nn

lemma Good.packet (hf : U.Good i F K) (hB : U.cover ≤ B) (m : ℤ) (L : Level) (t : ZMod L.k) :
    Packet (L.window t B) (mode i m F) := by
  refine ⟨hf.regular m,fun g hg => by_contra fun he => ?_⟩
  have h := hf.safe he
  exact hg ⟨h.norm_le.trans hB,h.2.1.1⟩

end Strip
end MovingPlane
end

/-! ### RowMetric -/

/-! Lebesgue measure in the slope and determinant coordinates. -/

noncomputable section
namespace MovingPlane
open MeasureTheory LinearMap
open scoped ENNReal

def orient (i : Bool) (z : Row) : Row := (lead i z,side i z)

theorem m_orient (i : Bool) : MeasurePreserving (orient i) := by
  cases i
  · exact Measure.measurePreserving_swap
  · exact MeasurePreserving.id _

def skew (a : ℝ) (z : Row) := (z.1,a*z.1+z.2)

lemma m_skew (a : ℝ) : MeasurePreserving (skew a) := by
  have hm : Measurable (skew a) := by unfold skew; fun_prop
  refine ⟨hm,Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hm hs]
  change (volume.prod volume) _ = (volume.prod volume) s
  rw [Measure.prod_apply (hm hs),Measure.prod_apply hs]
  refine lintegral_congr fun x => ?_
  have he : Prod.mk x ⁻¹' ((skew a) ⁻¹' s) =
      (fun y : ℝ => a*x + y) ⁻¹' (Prod.mk x ⁻¹' s) := by
    ext y; simp [skew]
  rw [he,measure_preimage_add]

lemma m_diag {a b : ℝ} (h : |a*b|=1) :
    MeasurePreserving (fun z : Row => (a*z.1,b*z.2)) := by
  let f := (LinearMap.mulLeft ℝ a).prodMap (LinearMap.mulLeft ℝ b)
  have hd : |LinearMap.det f|=1 := by rw [show f = _ from rfl,LinearMap.det_prodMap]; simpa using h
  have hn : LinearMap.det f ≠ 0 := fun he => by simp [he] at hd
  refine ⟨by fun_prop,?_⟩
  change Measure.map f volume = volume
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hn,abs_inv,hd]
  simp

def pivot (i : Bool) (t z : Row) : Row := (slope i (z,t),wedge z t)

theorem m_pivot {i : Bool} {t : Row} (h : lead i t ≠ 0) :
    MeasurePreserving (pivot i t) := by
  let a := lead i t
  let d : ℝ := if i then -1 else 1
  have ha : a ≠ 0 := h
  have hd : |a⁻¹*(d*a)|=1 := by
    rw [mul_left_comm,inv_mul_cancel₀ ha,mul_one]
    cases i <;> norm_num [d]
  have he : pivot i t = skew (-d*a*side i t) ∘
      (fun z : Row => (a⁻¹*z.1,(d*a)*z.2)) ∘ orient i := by
    funext z
    cases i
    · change t.2 ≠ 0 at h
      ext <;> simp [pivot,slope,orient,lead,side,skew,a,d,wedge] <;> field_simp; ring
    · change t.1 ≠ 0 at h
      ext <;> simp [pivot,slope,orient,lead,side,skew,a,d,wedge] <;> field_simp; ring
  rw [he]
  exact (m_skew _).comp ((m_diag hd).comp (m_orient i))

lemma m_pivot_integral {i : Bool} {t : Row} (h : lead i t ≠ 0)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Row → E)
    (hf : AEStronglyMeasurable f) :
    (∫ z, f (pivot i t z)) = ∫ z, f z := by
  have hp := m_pivot h
  have hm : AEStronglyMeasurable f (volume.map (pivot i t)) := by rwa [hp.map_eq]
  exact (integral_map hp.measurable.aemeasurable hm).symm.trans (by rw [hp.map_eq])

end MovingPlane
end

/-! ### RowFourier -/

/-! Orthogonality over the slope interval. -/

noncomputable section
namespace MovingPlane
open MeasureTheory Finset
open scoped Classical ComplexConjugate

lemma osc_orth (n : ℤ) :
    (∫ x in Set.Ico (0:ℝ) 1, osc (n*x)) = if n=0 then 1 else 0 := by
  by_cases hn : n = 0
  · simp [hn,osc_zero,Real.volume_real_Ico]
  rw [ite_eq_right hn,integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  have he (x : ℝ) : osc (n*x) = Complex.exp ((n:ℂ) * (2*Real.pi*Complex.I)*x) := by
    rw [osc,Complex.ofReal_mul,Complex.ofReal_intCast]
    ring_nf
  simp_rw [he]
  have hz : (n:ℂ)*(2*Real.pi*Complex.I) ≠ 0 := by
    exact mul_ne_zero (by exact_mod_cast hn) (mul_ne_zero
      (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
  rw [integral_exp_mul_complex hz]
  simp [Complex.exp_int_mul_two_pi_mul_I]

def pulse (S : Finset ℕ) (ν : ℕ → ℤ) (a : ℕ → ℂ) (x : ℝ) :=
  ∑ j ∈ S, a j * osc (-(ν j:ℝ)*x)

lemma pulse_sq (S : Finset ℕ) (ν : ℕ → ℤ) (a : ℕ → ℂ) (x : ℝ) :
    (↑(‖pulse S ν a x‖ ^ 2) : ℂ) =
      ∑ j ∈ S, ∑ k ∈ S, (a j * conj (a k))*osc (↑(ν k-ν j:ℤ)*x) := by
  rw [Complex.ofReal_pow,← Complex.mul_conj',pulse,map_sum,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [map_mul,osc_conj,show (↑(ν k-ν j:ℤ):ℝ)*x = -(ν j:ℝ)*x + -(-(ν k:ℝ)*x) by push_cast; ring,
    osc_add]
  ring

theorem pulse_energy (S : Finset ℕ) {ν : ℕ → ℤ} (hν : Set.InjOn ν S) (a : ℕ → ℂ) :
    (∫ x in Set.Ico (0:ℝ) 1, ‖pulse S ν a x‖ ^ 2) = ∑ j ∈ S, ‖a j‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [←integral_complex_ofReal,Complex.ofReal_sum]
  simp_rw [pulse_sq]
  have hi (j k : ℕ) : Integrable
      (fun x : ℝ => (a j * conj (a k))*osc (↑(ν k-ν j:ℤ)*x))
      (volume.restrict (Set.Ico 0 1)) := by
    have hc : Continuous (fun x : ℝ => (a j * conj (a k))*osc (↑(ν k-ν j:ℤ)*x)) := by unfold osc; fun_prop
    exact (hc.integrableOn_Icc (a:=0) (b:=1)).mono_set Set.Ico_subset_Icc_self
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => hi j k))]
  refine sum_congr rfl fun j hj => ?_
  rw [integral_finsetSum _ (fun k _ => hi j k),sum_eq_single_of_mem j hj]
  · rw [integral_const_mul,osc_orth,ite_eq_left (sub_self _),mul_one,
      Complex.mul_conj',Complex.ofReal_pow]
  · intro k hk h
    rw [integral_const_mul,osc_orth,ite_eq_right (sub_ne_zero.mpr (fun he => h (hν hk hj he))),mul_zero]

end MovingPlane
end

/-! ### RowRectangle -/

/-! Upper bounds by a rectangle after slicing, with no integrability preconditions. -/

noncomputable section
namespace MovingPlane
open MeasureTheory Set
open scoped Classical ENNReal

lemma rect_le {α : Type*} [MeasureSpace α] {f : α → ℝ}
    (hf : 0 ≤ f) {s : Set α} (hs : MeasurableSet s) (ht : volume s ≠ ⊤)
    {A : ℝ} (ha : 0 ≤ A) (h : ∀ x, f x ≠ 0 → x ∈ s ∧ f x ≤ A) :
    (∫ x, f x) ≤ volume.real s * A := by
  rw [← show (∫ x, s.indicator (fun _ => A) x) = volume.real s * A by rw [integral_indicator_const A hs,smul_eq_mul]]
  apply integral_mono_of_nonneg (.of_forall hf) ((integrableOn_const ht).integrable_indicator hs)
  apply Filter.Eventually.of_forall
  intro x
  by_cases hx : f x = 0
  · rw [hx]
    exact indicator_nonneg (fun _ _ => ha) _
  rw [indicator_of_mem (h x hx).1]
  exact (h x hx).2

lemma box_le {f : Row → ℝ} (hf : 0 ≤ f) {a b c d A : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (ha : 0 ≤ A) (h : ∀ x, f x ≠ 0 → x.1 ∈ Icc a b ∧ x.2 ∈ Icc c d ∧ f x ≤ A) :
    (∫ x, f x) ≤ (b-a)*(d-c)*A := by
  have he : volume.real ((Icc a b) ×ˢ (Icc c d)) = (b-a)*(d-c) := by
    change (volume.prod volume).real _ = _
    rw [measureReal_prod_prod, Real.volume_real_Icc_of_le hab, Real.volume_real_Icc_of_le hcd]
  rw [←he]
  apply rect_le hf (measurableSet_Icc.prod measurableSet_Icc) _ ha
  · exact fun x hx => ⟨⟨(h x hx).1,(h x hx).2.1⟩,(h x hx).2.2⟩
  exact ((isCompact_Icc.prod isCompact_Icc).measure_lt_top).ne

lemma sliced_le {α β : Type*} [MeasureSpace α] [SFinite (volume : Measure α)]
    [MeasureSpace β] [SFinite (volume : Measure β)]
    {f : α × β → ℝ} (hf : 0 ≤ f) {s : Set β} (hs : MeasurableSet s)
    (ht : volume s ≠ ⊤) {A : ℝ} (ha : 0 ≤ A) (hsup : ∀ y, f y ≠ 0 → y.2 ∈ s)
    (h : ∀ t ∈ s, (∫ x, f (x,t)) ≤ A) :
    (∫ y, f y) ≤ volume.real s * A := by
  by_cases hi : Integrable f
  · change Integrable f (volume.prod volume) at hi
    change (∫ y, f y ∂(volume.prod volume)) ≤ _
    rw [integral_prod_symm f hi]
    refine rect_le (fun t => integral_nonneg fun x => hf (x,t)) hs ht ha ?_
    intro t he
    have ht' : t ∈ s := by
      by_contra hen
      apply he
      exact (integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x =>
        by_contra fun hx => hen (hsup (x,t) hx)))
    exact ⟨ht',h t ht'⟩
  rw [integral_undef hi]
  exact mul_nonneg measureReal_nonneg ha

namespace Strip

def patch (U : Strip) (i : Bool) : Set Row := {t | U.stock i t}

variable (U : Strip) (i : Bool)

lemma patch_eq : U.patch i = orient i ⁻¹' (Icc U.P (2*U.P) ×ˢ Icc (-U.W) U.W) := by
  ext x
  simp only [patch,mem_ofPred,stock,abs_le,mem_preimage,mem_prod,mem_Icc,orient,and_assoc]

lemma patch_meas : MeasurableSet (U.patch i) := by
  rw [patch_eq]
  exact (m_orient i).measurable (measurableSet_Icc.prod measurableSet_Icc)

lemma patch_fin : volume (U.patch i) ≠ ⊤ := by
  rw [patch_eq,(m_orient i).measure_preimage (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet]
  exact ((isCompact_Icc.prod isCompact_Icc).measure_lt_top).ne

lemma patch_volume : volume.real (U.patch i) = 2*U.area := by
  rw [patch_eq,(m_orient i).measureReal_preimage
    (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet]
  change (volume.prod volume).real _ = _
  rw [measureReal_prod_prod,Real.volume_real_Icc_of_le (by linarith [U.hp]),
    Real.volume_real_Icc_of_le (by linarith [U.hw]),area]
  ring

end Strip
end MovingPlane
end

/-! ### RowBatch -/

/-! Diagonal mass of a finite sum of Fourier modes with measurable amplitudes. -/

noncomputable section
namespace MovingPlane
open MeasureTheory Finset
open scoped Classical ComplexConjugate

structure Batch (U : Strip) (i : Bool) where
  S : Finset ℕ
  ν : ℕ → ℤ
  F : ℕ → Amplitude
  K : ℕ → ℝ
  inj : Set.InjOn ν S
  good : ∀ n ∈ S, U.Good i (F n) (K n)

namespace Batch

variable {U : Strip} {i : Bool} (a : Batch U i)

def signal (g : Chart) := ∑ n ∈ a.S, mode i (a.ν n) (a.F n) g
def power := ∑ n ∈ a.S, a.K n ^ 2
lemma nn : 0 ≤ a.power := sum_nonneg fun _ _ => sq_nonneg _

lemma active {g : Chart} (h : a.signal g ≠ 0) : U.safe i g := by
  obtain ⟨n,hn,he⟩ := exists_ne_zero_of_sum_ne_zero h
  exact (a.good n hn).safe he

lemma regular : Regular a.signal := Regular.sum _
  (fun n => mode i (a.ν n) (a.F n)) (fun n hn => (a.good n hn).regular _)

lemma packet {B : ℝ} (hB : U.cover ≤ B) (L : Level) (t : ZMod L.k) :
    Packet (L.window t B) a.signal := by
  refine ⟨a.regular, fun g hg => by_contra fun he => ?_⟩
  have h := a.active he
  exact hg ⟨h.norm_le.trans hB,h.2.1.1⟩

def trace (t : Row) (y : Row) := (Set.Ico (0:ℝ) 1).indicator
  (pulse a.S a.ν (fun n => a.F n t y.2)) y.1

lemma trace_meas (t : Row) : Measurable (a.trace t) := by
  have he : a.trace t = (Prod.fst ⁻¹' (Set.Ico 0 1)).indicator
      (fun y : Row => ∑ n ∈ a.S, a.F n t y.2 * osc (-(a.ν n:ℝ)*y.1)) := by
    ext y
    simp [trace,Set.indicator,pulse]
  rw [he]
  refine Measurable.indicator (Finset.measurable_sum _ (fun n hn => ?_))
    (measurable_fst measurableSet_Ico)
  exact ((a.good n hn).meas.comp (measurable_const.prodMk measurable_snd)).mul
    (osc_cont.measurable.comp (measurable_const.mul measurable_fst))

lemma trace_eq (z t : Row) : a.trace t (pivot i t z) = a.signal (z,t) := by
  by_cases h : slope i (z,t) ∈ Set.Ico 0 1
  · simp [trace,pivot,h,pulse,signal,mode,disc]
  · simp [trace,pivot,h,signal,mode]

lemma trace_small {t y : Row} (h : a.trace t y ≠ 0) : y.2 ∈ Set.Icc 1 16 := by
  unfold trace at h
  rw [Set.indicator] at h
  split at h
  · obtain ⟨n,hn,h⟩ := exists_ne_zero_of_sum_ne_zero h
    exact ((a.good n hn).active _ _ (left_ne_zero_of_mul h)).2
  contradiction

lemma trace_bound (t : Row) (x : ℝ) :
    (∫ s : ℝ, ‖a.trace t (s,x)‖ ^ 2) ≤ a.power := by
  have he (s : ℝ) : ‖a.trace t (s,x)‖ ^ 2 = (Set.Ico (0:ℝ) 1).indicator
      (fun s => ‖pulse a.S a.ν (fun n => a.F n t x) s‖ ^ 2) s := by
    by_cases h : s ∈ Set.Ico (0:ℝ) 1 <;> simp [trace,h]
  simp_rw [he]
  rw [integral_indicator measurableSet_Ico,pulse_energy _ a.inj]
  exact sum_le_sum fun n hn => pow_le_pow_left₀ (norm_nonneg _) ((a.good n hn).bound ..) _

theorem line_mass {t : Row} (ht : U.stock i t) :
    (∫ z, ‖a.signal (z,t)‖ ^ 2) ≤ 15*a.power := by
  simp_rw [←trace_eq]
  have hh : AEStronglyMeasurable (fun y => ‖a.trace t y‖ ^ 2) :=
    ((a.trace_meas t).norm.pow_const 2).aestronglyMeasurable
  rw [m_pivot_integral ht.pos.ne' _ hh]
  have he : volume.real (Set.Icc (1:ℝ) 16) = 15 := by
    rw [Real.volume_real_Icc_of_le (by norm_num)]; norm_num
  rw [←he]
  refine sliced_le (fun _ => sq_nonneg _) measurableSet_Icc isCompact_Icc.measure_lt_top.ne
    a.nn (fun y hy => a.trace_small (t:=t) ?_) fun x _ => a.trace_bound t x
  exact fun hz => hy (by simp [hz])

theorem mass : (∫ g, ‖a.signal g‖ ^ 2) ≤ 30*U.area*a.power := by
  rw [show 30*U.area*a.power = volume.real (U.patch i) * (15*a.power) by
    rw [U.patch_volume]; ring]
  refine sliced_le (fun _ => sq_nonneg _) (U.patch_meas i) (U.patch_fin i)
    (mul_nonneg (by norm_num) a.nn) (fun g hg => ?_) fun t ht => a.line_mass ht
  exact (a.active (fun he => hg (by simp [he]))).1

end Batch
end MovingPlane
end

/-! ### RowSliceMass -/

/-! For a fixed positive denominator the determinant condition cuts out a
rectangle of area at most 30 c in the other row. -/

noncomputable section
namespace MovingPlane

open MeasureTheory Set
open scoped Classical ComplexConjugate

namespace Strip
variable {U : Strip} {i : Bool} {t z : Row}

lemma ratio (ht : U.stock i t) (hz : U.stock i z) :
    slope i (z,t) ∈ Icc 0 2 :=
  ⟨div_nonneg hz.pos.le ht.pos.le,
    (div_le_iff₀ ht.pos).mpr <| hz.2.1.trans <| by gcongr; exact ht.1⟩

theorem slice_mass (ht : U.stock i t) {c A : ℝ} (hc : 0 < c) (ha : 0 ≤ A)
    {f : Row → ℝ} (hf : 0 ≤ f) (h : ∀ z, f z ≠ 0 →
      U.stock i z ∧ wedge z t / c ∈ Icc 1 16 ∧ f z ≤ A) :
    (∫ z, f z) ≤ 30*c*A := by
  let s := Icc (0:ℝ) 2 ×ˢ Icc c (16*c)
  have hs : MeasurableSet s := measurableSet_Icc.prod measurableSet_Icc
  have hp := m_pivot ht.pos.ne'
  have hv : volume.real (pivot i t ⁻¹' s) = 30*c := by
    rw [hp.measureReal_preimage hs.nullMeasurableSet]
    change (volume.prod volume).real (Icc (0:ℝ) 2 ×ˢ Icc c (16*c)) = _
    rw [measureReal_prod_prod,Real.volume_real_Icc_of_le (by norm_num),
      Real.volume_real_Icc_of_le (by linarith)]
    ring
  rw [←hv]
  refine rect_le hf (hp.measurable hs) ?_ ha ?_
  · rw [hp.measure_preimage hs.nullMeasurableSet]
    exact (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  intro z hz
  obtain ⟨hu,⟨hx,hy⟩,hk⟩ := h z hz
  exact ⟨⟨ratio ht hu,(one_le_div hc).mp hx,(div_le_iff₀ hc).mp hy⟩,hk⟩

lemma wedge_small (hz : U.stock i z) (ht : U.stock i t) :
    |wedge z t| ≤ 4*U.area := by
  rw [←side_wedge i]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos hz.pos,abs_of_pos ht.pos]
  calc
    _ ≤ 2*U.P * U.W + U.W * (2*U.P) := add_le_add
      (mul_le_mul hz.2.1 ht.2.2 (abs_nonneg _) (by linarith [U.hp]))
      (mul_le_mul hz.2.2 ht.2.1 ht.pos.le U.hw.le)
    _ = _ := by rw [area]; ring

lemma self_small {g : Chart} (hg : U.safe i g) {p : Motion} (hh : U.safe i (p.move g)) :
    |p.c| ≤ 4*U.area := by
  calc
    _ ≤ |p.c| * disc g := le_mul_of_one_le_right (abs_nonneg _) hg.2.1.1
    _ = |wedge (p.move g).2 g.2| := by
      rw [←Motion.c_times_disc,abs_mul,abs_of_nonneg (zero_le_one.trans hg.2.1.1)]
    _ ≤ _ := wedge_small hh.1 hg.1

end Strip

namespace Column

variable (J : Column) {U : Strip} {i : Bool} {F H : Amplitude} {K L : ℝ}

theorem smooth_mass (hf : U.Good i F K) (hh : U.Good i H L) (m n : ℤ) :
    ‖∫ y, J.smooth i i m n F H y‖ ≤ 60*U.area*J.c*(K*L) := by
  have hn (y : Chart) : ‖J.smooth i i m n F H y‖ =
      ‖F y.2 (J.index y)‖*‖H y.1 (J.index y)‖ := by
    rw [smooth,norm_mul,norm_mul,Complex.norm_conj,osc_norm,mul_one]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp_rw [hn]
  rw [show 60*U.area*J.c*(K*L) = volume.real (U.patch i) * (30*J.c*(K*L)) by
    rw [U.patch_volume]; ring]
  have hp := mul_nonneg hf.nn hh.nn
  refine sliced_le (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (U.patch_meas _) (U.patch_fin _) (mul_nonneg (mul_nonneg (by norm_num) J.cp.le) hp) ?_ ?_
  · exact fun y h => (hf.active _ _ (norm_ne_zero_iff.mp (left_ne_zero_of_mul h))).1
  intro t ht
  refine Strip.slice_mass ht J.cp hp (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_
  intro z hz
  have hz' := hh.active _ _ (norm_ne_zero_iff.mp (right_ne_zero_of_mul hz))
  exact ⟨hz'.1,hz'.2,mul_le_mul (hf.bound ..) (hh.bound ..) (norm_nonneg _) hf.nn⟩

end Column
end MovingPlane
end

/-! ### RowCount -/

/-! Counting matrices carrying a frame to the same strip. -/

noncomputable section
namespace MovingPlane.Level
open Finset Motion
open scoped Classical

variable {L : Level} {i : Bool} {p p' : Motion} {g : Chart} {U : Strip}

lemma zero_c (hp : p ∈ L.straight) (hc : p.c=0) (hg : U.safe i g)
    (hy : U.safe i (p.move g)) : p = 1 := by
  obtain ⟨a,b,c,d,h,_⟩ := hp
  have he := straight_det h
  obtain ⟨ha,hb,hc',hd⟩ := (straight_coord ..).mp h
  have hc'' : c=0 := by exact_mod_cast hc'.symm.trans hc
  rw [hc'',mul_zero,sub_zero] at he
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [Int.cast_one] at ha hd
    have hu : slope i (p.move g) = slope i g + (b:ℝ) := by
      simp only [slope,move,lead_linear,ha,hb,hc,hd,zero_mul,one_mul,zero_add]
      rw [add_div,mul_div_cancel_right₀ _ hg.1.pos.ne']
    have hf := Int.floor_eq_zero_iff.mpr hy.2.2
    rw [hu,Int.floor_add_intCast,Int.floor_eq_zero_iff.mpr hg.2.2,zero_add] at hf
    apply Motion.ext <;> simp [one_a,one_b,one_c,one_d,ha,hb,hc,hd,hf]
  have hx := hy.1.pos
  simp only [move,lead_linear,hc,hd,zero_mul,zero_add,Int.cast_neg,Int.cast_one,neg_one_mul] at hx
  exact False.elim (not_lt_of_ge hg.1.pos.le (neg_pos.mp hx))

def code (L : Level) (i : Bool) (g : Chart) (p : Motion) : ℤ × ℤ :=
  (⌊p.c / L.q⌋,⌊slope i ((p.move g).2,g.2)⌋)

lemma code_c (hp : p ∈ L.straight) : ((L.code i g p).1:ℝ) = p.c / L.q := by
  obtain ⟨a,b,c,d,h,⟨l,rfl⟩,_⟩ := hp
  have hq : (L.q:ℝ) ≠ 0 := by exact_mod_cast L.qp.ne'
  simp [code,((straight_coord ..).mp h).2.2.1,mul_div_cancel_left₀ _ hq]

lemma code_d (hp : p ∈ L.straight) (hg : U.safe i g) :
    ((L.code i g p).2:ℝ) = ⌊p.c * slope i g⌋ + p.d := by
  obtain ⟨a,b,c,d,h,_⟩ := hp
  have hd := ((straight_coord ..).mp h).2.2.2
  simp only [code,slope,move,lead_linear,hd,add_div,mul_div_cancel_right₀ _ hg.1.pos.ne',
    mul_div_assoc,Int.floor_add_intCast,Int.cast_add]

lemma code_inj (hp : p ∈ L.straight) (hh : p' ∈ L.straight) (hg : U.safe i g)
    (hy : U.safe i (p.move g)) (hz : U.safe i (p'.move g))
    (he : L.code i g p = L.code i g p') : p = p' := by
  have hq : (L.q:ℝ) ≠ 0 := by exact_mod_cast L.qp.ne'
  have hc : p.c = p'.c := by
    apply (div_left_inj₀ hq).mp
    rw [←code_c (i:=i) (g:=g) hp,he,code_c hh]
  have hd : p.d = p'.d := by
    have h := code_d hp hg
    rw [he,code_d hh hg,hc] at h
    exact (add_left_cancel h).symm
  apply mul_inv_eq_one.mp
  apply zero_c (straight_mul hp (straight_inv hh)) _ hz
  · simpa [move_mul] using hy
  rw [mul_c,inv_a,inv_c,hc,hd]
  ring

def codes (L : Level) (U : Strip) : Finset (ℤ × ℤ) :=
  Icc (-⌊4*U.area / L.q⌋) ⌊4*U.area / L.q⌋ ×ˢ Icc 0 2

lemma code_mem (hp : p ∈ L.straight) (hg : U.safe i g)
    (hy : U.safe i (p.move g)) : L.code i g p ∈ L.codes U := by
  have h : |((L.code i g p).1:ℝ)| ≤ 4*U.area / L.q := by
    rw [code_c hp,abs_div,abs_of_nonneg (Nat.cast_nonneg L.q : (0:ℝ) ≤ L.q)]
    exact div_le_div_of_nonneg_right (Strip.self_small hg hy) (Nat.cast_nonneg _)
  have h' : |(L.code i g p).1| ≤ ⌊4*U.area / L.q⌋ :=
    Int.le_floor.mpr (by simpa only [Int.cast_abs] using h)
  have hr := Strip.ratio hg.1 hy.1
  refine mem_product.mpr ⟨mem_Icc.mpr (abs_le.mp h'),mem_Icc.mpr ?_⟩
  simp only [code]
  exact ⟨Int.floor_nonneg.mpr hr.1,(Int.floor_mono hr.2).trans (by norm_num)⟩

lemma count_straight (hg : U.safe i g) (S : Finset Motion)
    (h : ∀ p ∈ S, p ∈ L.straight ∧ U.safe i (p.move g)) :
    (S.card:ℝ) ≤ (1+8*U.area/L.q)*3 := by
  have hcard : S.card ≤ (L.codes U).card :=
    card_le_card_of_injOn (L.code i g) (fun p hp => code_mem (h p hp).1 hg (h p hp).2)
      (fun p hp q hq => code_inj (h p hp).1 (h q hq).1 hg (h p hp).2 (h q hq).2)
  refine (Nat.cast_le.mpr hcard).trans ?_
  rw [codes,card_product,Int.card_Icc,Int.card_Icc,Nat.cast_mul]
  have hn := Int.floor_nonneg.mpr (show 0 ≤ 4*U.area/L.q by have := U.area_pos; positivity)
  rw [←Int.cast_natCast (R:=ℝ) (_-_:ℤ).toNat,Int.toNat_of_nonneg (by omega)]
  norm_num
  rw [show 8*U.area/L.q = 2*(4*U.area/L.q) by ring]
  linarith only [Int.floor_le (4*U.area/L.q)]

end MovingPlane.Level
end

/-! ### RowOverlap -/

/-! A multiplicity bound for the absolute diagonal. -/

noncomputable section
namespace MovingPlane.Room
open MeasureTheory Finset
open scoped Classical ComplexConjugate

variable {G : ChartGroup} {E : Room G} {f : Chart → ℂ}

def square (f : Chart → ℂ) (g : Chart) := f g * conj (f g)
lemma square_pack (hf : Packet E f) : Packet E (square f) := hf.mul hf.toRegular.star

variable (E) in
def fieldMass (k i : Bool) (f : Chart → ℂ) (g : Chart) :=
  E.weight k g * ∑ p ∈ E.active k i, ‖f (p.move g)‖^2

variable (E) in
lemma fieldMass_coe (k i : Bool) (f : Chart → ℂ) (g : Chart) :
    (E.fieldMass k i f g : ℂ) = E.share k g * E.orbit k i (square f) g := by
  simp only [fieldMass,Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_pow,
    share,orbit,square,Complex.mul_conj']

lemma fieldMass_int (hf : Packet E f) (k i : Bool) : Integrable (E.fieldMass k i f) := by
  have hh := ((E.packet_share k).mul (E.regular_orbit k i (square_pack hf).toRegular)).int
  simp_rw [←fieldMass_coe] at hh
  simpa using hh.re

lemma integral_mass (hf : Packet E f) (i : Bool) :
    (∑ k : Bool, ∫ g, E.fieldMass k i f g) = ∫ g, ‖f g‖^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,←integral_complex_ofReal]
  simp_rw [←integral_complex_ofReal,fieldMass_coe,reverse (E.packet_share _) (square_pack hf)]
  rw [←integral_finsetSum _ (fun k _ =>
    ((square_pack hf).mul (E.regular_orbit i k (E.packet_share k).toRegular)).int)]
  refine integral_congr_ae (.of_forall fun g => ?_)
  dsimp only
  rw [←mul_sum,square,Complex.mul_conj',Complex.ofReal_pow]
  by_cases hg : g ∈ E.box
  · rw [E.share_total i hg,mul_one]
  simp [hf.outside g hg]

variable (E) in
def hitsOf (k i : Bool) (f : Chart → ℂ) (g : Chart) :=
  (E.active k i).filter (fun p => f (p.move g) ≠ 0)

theorem multiplicity (hf : Packet E f) {i : Bool} {D : ℝ}
    (hD : ∀ k g, ((E.hitsOf k i f g).card : ℝ) ≤ D) :
    ‖E.corr i i f f‖ ≤ D * ∫ g, ‖f g‖^2 := by
  rw [diagonal hf,←integral_mass hf i,mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [←integral_const_mul]
  refine integral_mono (energy_int hf ..) ((fieldMass_int hf ..).const_mul _) fun g => ?_
  rw [energy,pair_norm,←sq,fieldMass,mul_left_comm D]
  refine mul_le_mul_of_nonneg_left ?_ (E.weight_nn ..)
  let S := E.hitsOf k i f g
  have he : E.orbit k i f g = ∑ p ∈ S, f (p.move g) :=
    (sum_filter_of_ne (fun _ _ h => h)).symm
  rw [he]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2).trans ?_
  refine (sq_sum_le_card_mul_sum_sq (s:=S) (f:=fun p => ‖f (p.move g)‖)).trans ?_
  exact mul_le_mul (hD k g)
    (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => sq_nonneg _))
    (sum_nonneg (fun _ _ => sq_nonneg _)) ((Nat.cast_nonneg _).trans (hD k g))

end MovingPlane.Room
end

/-! ### RowTrivial -/

/-! A uniform diagonal estimate for arbitrary distinct integral frequencies. -/

noncomputable section
namespace MovingPlane.Batch
open MeasureTheory Finset
open scoped Classical

variable {U : Strip} {i : Bool} (a : Batch U i)

lemma hit_bound (L : Level) (t : ZMod L.k) (B : ℝ) (j : Bool) (g : Chart) :
    (((L.window t B).hitsOf j i a.signal g).card : ℝ) ≤ (1+8*U.area/L.q)*3 := by
  let E := L.window t B
  let S := E.hitsOf j i a.signal g
  have hp (p : Motion) (h : p ∈ S) :
      p ∈ (L.relation t).link j i ∧ U.safe i (p.move g) := by
    obtain ⟨h,h'⟩ := mem_filter.mp h
    exact ⟨(E.mem_active.mp h).1,a.active h'⟩
  change (S.card:ℝ) ≤ _
  rcases S.eq_empty_or_nonempty with h|⟨p,hp'⟩
  · rw [h,card_empty,Nat.cast_zero]
    have := U.area_pos
    positivity
  let T := S.image (fun q => q*p⁻¹)
  have he : S.card = T.card := (card_image_of_injective S (mul_left_injective p⁻¹)).symm
  rw [he]
  refine Level.count_straight (L:=L) (hp p hp').2 T ?_
  intro z hz
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hz
  rw [←Level.straight_at t i,Motion.move_mul,Motion.inv_move]
  exact ⟨(L.relation t).comp (hp q hq).1 ((L.relation t).inv (hp p hp').1),(hp q hq).2⟩

theorem trivial (L : Level) (t : ZMod L.k) {B : ℝ} (hB : U.cover ≤ B) :
    ‖(L.window t B).corr i i a.signal a.signal‖ ≤
    720*U.area*(1+U.area/L.q)*a.power := by
  have ha := U.area_pos
  refine (Room.multiplicity (a.packet hB L t) (a.hit_bound L t B)).trans ?_
  refine (mul_le_mul_of_nonneg_left a.mass (by positivity)).trans ?_
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ a.nn
  rw [mul_div_assoc]
  linarith only [ha]

end MovingPlane.Batch
end

/-! ### RowExpand -/

/-! Bilinear expansion of the contribution at a fixed lower left entry. -/

noncomputable section
namespace MovingPlane.Batch
open Finset MeasureTheory
open scoped Classical ComplexConjugate

variable {U V : Strip} {i j : Bool} (a : Batch U i) (b : Batch V j)

def term (m : ℕ) := mode i (a.ν m) (a.F m)

theorem expand (L : Level) (t : ZMod L.k) {B : ℝ} (ha : U.cover ≤ B) (w : ℝ) :
    (L.window t B).slice i j w a.signal b.signal =
    ∑ m ∈ a.S, ∑ n ∈ b.S, (L.window t B).slice i j w (a.term m) (b.term n) := by
  have he (g : Chart) (p : Motion) : a.signal g * conj (b.signal (p.move g)) =
      ∑ m ∈ a.S, ∑ n ∈ b.S, a.term m g * conj (b.term n (p.move g)) := by
    simp only [signal,term,map_sum,sum_mul,mul_sum]
    exact sum_comm
  have hi (p : Motion) (m : ℕ) (hm : m ∈ a.S) (n : ℕ) (hn : n ∈ b.S) : Integrable
      (fun g => a.term m g * conj (b.term n (p.move g))) :=
    (((a.good m hm).packet ha _ L t).mul (((b.good n hn).regular _).comp p).star).int
  simp only [Room.slice,he]
  rw [sum_comm (s:=a.S)]
  calc
    _ = ∑ p ∈ (L.window t B).fibre i j w, ∑ m ∈ a.S, ∑ n ∈ b.S,
        ∫ g, a.term m g * conj (b.term n (p.move g)) := by
      refine sum_congr rfl fun p _ => ?_
      rw [integral_finsetSum _ fun m hm => integrable_finsetSum _ (hi p m hm)]
      exact sum_congr rfl fun m hm => integral_finsetSum _ (hi p m hm)
    _ = _ := by
      simp_rw [sum_comm (s:=a.S) (t:=b.S)]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm

theorem formula (L : Level) (t : ZMod L.k) {B : ℝ} (ha : U.cover ≤ B) (hb : V.cover ≤ B)
    {J : Column} (hJ : J.Identifies (L.relation t) i j) :
    (L.window t B).slice i j J.c a.signal b.signal =
    ∑ m ∈ a.S, ∑ n ∈ b.S, (((J.c^2)⁻¹:ℝ):ℂ) *
      (J.kloosterman (a.ν m) (b.ν n) * ∫ y, J.smooth i j (a.ν m) (b.ν n) (a.F m) (b.F n) y) := by
  rw [expand a b L t ha]
  refine sum_congr rfl fun m hm => sum_congr rfl fun n hn => ?_
  exact Column.slice_eq hJ (a.good m hm).axis (b.good n hn).axis
    ((a.good m hm).packet ha _ L t) ((b.good n hn).packet hb _ L t)

end MovingPlane.Batch
end

/-! ### RowCut -/

/-! Exact decomposition by lower left entry up to the support cutoffs. -/

noncomputable section
namespace MovingPlane.Room
open MeasureTheory Finset Motion
open scoped Classical ComplexConjugate

variable {G : ChartGroup} {E : Room G} {i j : Bool} {f h : Chart → ℂ}

lemma cut (hf : Packet E f) (hh : Regular h) (S : Finset ℝ)
    (hs : ∀ p ∈ G.link i j, ∀ g, f g ≠ 0 → h (p.move g) ≠ 0 → p.c ∈ S) :
    E.corr i j f h = ∑ w ∈ S, E.slice i j w f h := by
  rw [corr_eq hf hh]
  simp only [slice,fibre,sum_filter]
  rw [sum_comm (s:=S)]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_ite_eq]
  by_cases he : p.c ∈ S
  · rw [ite_eq_left he]
  rw [ite_eq_right he]
  apply integral_eq_zero_of_ae
  refine Filter.Eventually.of_forall fun g => ?_
  dsimp only [Pi.zero_apply]
  by_cases hf : f g = 0
  · rw [hf,zero_mul]
  have hz : h (p.move g) = 0 := by_contra fun hh =>
    he (hs p (E.mem_active.mp hp).1 g hf hh)
  rw [hz,map_zero,mul_zero]

lemma neg_slice (E : Room G) (i j : Bool) (f h : Chart → ℂ) (w : ℝ) :
    E.slice j i (-w) h f = conj (E.slice i j w f h) := by
  rw [slice,slice,map_sum]
  have hm {k l : Bool} {p : Motion} {a b : ℝ} (he : -a=b)
      (hp : p ∈ E.fibre k l a) : p⁻¹ ∈ E.fibre l k b :=
    mem_filter.mpr ⟨inv_active (mem_filter.mp hp).1,by rw [inv_c,(mem_filter.mp hp).2,he]⟩
  refine sum_nbij' (fun p => p⁻¹) (fun p => p⁻¹) (fun _ hp => hm (neg_neg _) hp)
    (fun _ hp => hm rfl hp) (fun _ _ => inv_inv _) (fun _ _ => inv_inv _) ?_
  intro p _
  rw [←integral_conj]
  conv_rhs => rw [←p.invariant]
  simp only [map_mul,starRingEnd_self_apply,inv_move,mul_comm]

lemma zero_slice (E : Room G) (i : Bool) (f : Chart → ℂ)
    (h : ∀ p ∈ G.link i i, p.c = 0 → ∀ g, f g ≠ 0 → f (p.move g) ≠ 0 → p = 1) :
    ‖E.slice i i 0 f f‖ ≤ ∫ g, ‖f g‖^2 := by
  have hx (p : Motion) (hp : p ∈ E.fibre i i 0) (he : p ≠ 1) :
      (∫ g, f g * conj (f (p.move g))) = 0 := by
    apply integral_eq_zero_of_ae
    refine Filter.Eventually.of_forall fun g => ?_
    dsimp only [Pi.zero_apply]
    obtain ⟨hp,hc⟩ := mem_filter.mp hp
    by_cases hf : f g = 0
    · rw [hf,zero_mul]
    have hz : f (p.move g) = 0 := by_contra fun hh =>
      he (h p (E.mem_active.mp hp).1 hc g hf hh)
    rw [hz,map_zero,mul_zero]
  rw [slice]
  by_cases ho : (1:Motion) ∈ E.fibre i i 0
  · rw [sum_eq_single_of_mem 1 ho hx]
    apply (norm_integral_le_integral_norm _).trans
    simp only [norm_mul,Complex.norm_conj,move_one,sq,le_refl]
  rw [sum_eq_zero (fun p hp => hx p hp (fun he => ho (he ▸ hp))),norm_zero]
  exact integral_nonneg fun _ => sq_nonneg _

end MovingPlane.Room
end

/-! ### RowPositive -/

/-! Reduction of the diagonal to positive multiples of the level. -/

noncomputable section
namespace MovingPlane
open Finset MeasureTheory
open scoped Classical ComplexConjugate

namespace Level

variable (L : Level) (U : Strip)

def depth := 4*U.area/L.q
def rows := Icc 1 ⌊L.depth U⌋₊
def size (v : ℕ) : ℝ := (↑(L.q*v:ℕ):ℝ)
def widths := (L.rows U).image L.size

lemma depth_pos : 0 < L.depth U := by
  have := L.qp
  have := U.area_pos
  unfold depth
  positivity

lemma widths_pos {x : ℝ} (hx : x ∈ L.widths U) : 0 < x := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  exact Nat.cast_pos.mpr (Nat.mul_pos L.qp (mem_Icc.mp hv).1)

lemma size_injective : Function.Injective L.size :=
  fun _ _ h => Nat.eq_of_mul_eq_mul_left L.qp (Nat.cast_injective h)

lemma row_small {v : ℕ} (hv : v ∈ L.rows U) : L.size v ≤ 4*U.area := by
  have hp : 0 < (L.q:ℝ) := by exact_mod_cast L.qp
  have h : (v:ℝ) ≤ L.depth U :=
    (Nat.cast_le.mpr (mem_Icc.mp hv).2).trans (Nat.floor_le (L.depth_pos U).le)
  rw [size,Nat.cast_mul,mul_comm]
  exact (le_div_iff₀ hp).mp h

lemma width_mem {p : Motion} (hp : p ∈ L.straight) (hs : |p.c| ≤ 4*U.area)
    (hn : p.c ≠ 0) : |p.c| ∈ L.widths U := by
  obtain ⟨a,b,c,d,h,⟨v,rfl⟩,_⟩ := hp
  have he : |p.c| = L.size v.natAbs := by
    rw [size,((straight_coord ..).mp h).2.2.1,Int.cast_mul,Int.cast_natCast,
      abs_mul,abs_of_nonneg (Nat.cast_nonneg _),Nat.cast_mul,Nat.cast_natAbs,Int.cast_abs]
  rw [he] at hs ⊢
  apply mem_image_of_mem
  apply mem_Icc.mpr
  constructor
  · have hz : v ≠ 0 := fun hz => hn (by rw [((straight_coord ..).mp h).2.2.1,hz]; simp)
    exact Int.natAbs_pos.mpr hz
  rw [size,Nat.cast_mul,mul_comm] at hs
  exact Nat.le_floor ((le_div_iff₀ (by exact_mod_cast L.qp : (0:ℝ)<L.q)).mpr hs)

end Level

namespace Batch
variable {U : Strip} {i : Bool} (a : Batch U i) (L : Level) (t : ZMod L.k) {B : ℝ}

theorem positive (hB : U.cover ≤ B) :
    ‖(L.window t B).corr i i a.signal a.signal‖ ≤ 30*U.area*a.power +
      2*∑ v ∈ L.rows U, ‖(L.window t B).slice i i (L.size v) a.signal a.signal‖ := by
  let E := L.window t B
  let Z := L.widths U
  let Y := Z.image Neg.neg
  have hy (x : ℝ) (hx : x ∈ Y) : x < 0 := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact neg_neg_of_pos (L.widths_pos U hz)
  have hd : Disjoint Z Y := disjoint_left.mpr fun x hx hx' =>
    (L.widths_pos U hx).not_ge (hy x hx').le
  have hz : (0:ℝ) ∉ Z ∪ Y := by
    intro h
    rcases mem_union.mp h with h|h
    · exact (lt_irrefl _) (L.widths_pos U h)
    exact (lt_irrefl _) (hy 0 h)
  have h₀ : ‖E.slice i i 0 a.signal a.signal‖ ≤ 30*U.area*a.power := by
    refine (Room.zero_slice E i _ ?_).trans a.mass
    rw [Level.straight_at]
    exact fun _ hp hc _ hf hh => Level.zero_c hp hc (a.active hf) (a.active hh)
  rw [Room.cut (a.packet hB L t) a.regular (insert 0 (Z ∪ Y))]
  · refine (norm_sum_le ..).trans ?_
    rw [sum_insert hz,sum_union hd]
    refine add_le_add h₀ ?_
    rw [show Y=Z.image Neg.neg from rfl,sum_image neg_injective.injOn]
    simp_rw [Room.neg_slice,Complex.norm_conj]
    rw [←two_mul,show Z = (L.rows U).image L.size from rfl,sum_image L.size_injective.injOn]
  rw [Level.straight_at]
  intro p hp g hf hh
  by_cases hc : p.c=0
  · exact mem_insert.mpr (.inl hc)
  have hv := L.width_mem U hp (Strip.self_small (a.active hf) (a.active hh)) hc
  refine mem_insert.mpr (.inr (mem_union.mpr ?_))
  rcases lt_or_gt_of_ne hc with h|h
  · exact Or.inr (mem_image.mpr ⟨|p.c|,hv,by rw [abs_of_neg h,neg_neg]⟩)
  exact Or.inl (by rwa [abs_of_pos h] at hv)

end Batch
end MovingPlane
end
