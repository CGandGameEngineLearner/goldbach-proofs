import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z45Increase
import Conjectures.TriangleLogSaving.Bh02.BeurlRegular

section PartAdjust
noncomputable section
namespace Shape.Fill
open Finset BH04
open scoped Classical
variable {C α : ℝ} {K j n : ℕ} {f : AF}

def bill (C : ℝ) (K : ℕ) := C*Real.exp (∑ i ∈ range K, toll (slot i))
def finalBill (C : ℝ) := C*Real.exp (fixedB^2)
lemma bill_pos (hc : 0 < C) (K : ℕ) : 0 < bill C K := mul_pos hc (Real.exp_pos _)
lemma bill_bound (hc : 0 < C) (K : ℕ) : bill C K ≤ finalBill C :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (toll_sum _)) hc.le
lemma bill_step (hc : 0 < C) (K : ℕ) : payB (slot K) (bill C K) ≤ bill C (K+1) := by
  have he : bill C (K+1) = bill C K * Real.exp (toll (slot K)) := by
    rw [bill,bill,sum_range_succ,Real.exp_add,mul_assoc]
  rw [he,payB,div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (exp_toll (slot_ok K)) (bill_pos hc K).le
lemma bill_incr (hc : 0 < C) (K : ℕ) : bill C K ≤ bill C (K+1) := by
  apply le_trans _ (bill_step hc K)
  have hh := pay_eq (slot_ok K) (bill C K)
  linarith [mul_pos (pay_pos (slot_ok K) (bill_pos hc K)) (decay_pos (slot_ok K))]

lemma adjust_control (h : Control α C f) (K : ℕ) :
    Control (ramp α K) (bill C K) (adjusted α K f) := by
  have hc := h.pos.trans_le h.le
  induction K with
  | zero => simpa [ramp,bill,adjusted,changes,pool] using h
  | succ K ih =>
    rw [ramp];split
    · rename_i hu
      rw [adjust_in (show applySlot α K from hu)]
      exact (ih.insert (slot_ok K)).weaken (bill_step hc K)
    · rename_i hu
      rw [adjusted,inactive (show ¬applySlot α K from hu)]
      exact ih.weaken (bill_incr hc K)

lemma final_control (h : Control α C f) (K : ℕ) :
    Control (ramp α K) (finalBill C) (adjusted α K f) :=
  (adjust_control h K).weaken (bill_bound (h.pos.trans_le h.le) K)

def addSet (R : ℕ → Bool) (α : ℝ) (n : ℕ) : Bool :=
  decide (R n = true ∨ n = 7 ∨ ∃ j, applySlot α j ∧ slot j = n)
def switched (R : ℕ → Bool) (α : ℝ) (K : ℕ) := pool α K ∪ insert 7 (sectionAt R K)

lemma pool_info {α : ℝ} (hn : n ∈ pool α K) : 8 ≤ n ∧ 4 ∣ n := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp hn
  exact ⟨slot_big _,slot_div _⟩

lemma switch_low (R : ℕ → Bool) (α : ℝ) {N K : ℕ} (hn : n ≤ N) (hk : N ≤ K) :
    n ∈ switched R α K ↔ 2 ≤ n ∧ addSet R α n = true := by
  rw [switched,mem_union,mem_insert,mem_section,addSet,decide_eq_true_eq]
  constructor
  · rintro (h|rfl|⟨h1,_,hh⟩)
    · have h2 := (pool_info h).1
      obtain ⟨j,hj,he⟩ := mem_image.mp h
      exact ⟨by omega,.inr (.inr ⟨j,(mem_filter.mp hj).2,he⟩)⟩
    · exact ⟨by decide,.inr (.inl rfl)⟩
    · exact ⟨h1,.inl hh⟩
  · rintro ⟨hh,hr|hr|⟨j,hj,he⟩⟩
    · exact .inr (.inr ⟨hh,hn.trans hk,hr⟩)
    · exact .inr (.inl hr)
    · exact .inl (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr
        ((slot_gt j).trans_le (he.trans_le (hn.trans hk))),hj⟩,he⟩)
end Shape.Fill
end
end PartAdjust

section PartAdjustedLimit
noncomputable section
namespace Shape.Fill
open Finset BH04 Filter
open scoped Classical Topology
variable {C α : ℝ} {K N n : ℕ} {f : AF} {a : Plan} {R : ℕ → Bool}

lemma switched_valid (R : ℕ → Bool) (α : ℝ) (K : ℕ) :
    ∀ n ∈ switched R α K, 2 ≤ n := by
  intro n h
  rcases mem_union.mp h with hh|hh
  · linarith [(pool_info hh).1]
  rcases mem_insert.mp hh with he|he
  · omega
  exact (mem_section.mp he).1

lemma separated (hv : ∀ n, R n = true → eligible n) (α : ℝ) (K : ℕ) :
    Disjoint (pool α K) (insert 7 (sectionAt R K)) := by
  rw [disjoint_left]
  intro n hn hh
  obtain ⟨h1,h4⟩ := pool_info hn
  rcases mem_insert.mp hh with rfl|he
  · omega
  exact (hv n (mem_section.mp he).2.2).2 h4

lemma switched_eq (hv : ∀ n, R n = true → eligible n) (α : ℝ) (K : ℕ) :
    changes (switched R α K) = adjusted α K (muAF 7 * changes (sectionAt R K)) := by
  have h7 : 7 ∉ sectionAt R K := by
    intro he
    have hh := (hv 7 (mem_section.mp he).2.2).1
    omega
  rw [switched,changes,prod_union (separated hv α K),prod_insert h7,changeAF,
    ite_eq_left (by decide : Nat.Prime 7)]
  rfl

lemma switch_agree (hv : ∀ n, R n = true → eligible n) (α : ℝ) (hk : N ≤ K) :
    Agree N (quotient (addSet R α)) (adjusted α K (muAF 7 * quotient R)) := by
  have he : Agree N (changes (switched R α K)) (changes (sectionAt (addSet R α) N)) := by
    refine changes_subset ?_ (switched_valid R α K) ?_
    · intro n hn
      obtain ⟨h1,h2,h3⟩ := mem_section.mp hn
      exact (switch_low R α h2 hk).mpr ⟨h1,h3⟩
    · intro n hn hle
      have hh := (switch_low R α hle hk).mp hn
      exact mem_section.mpr ⟨hh.1,hle,hh.2⟩
  rw [switched_eq hv] at he
  exact ((he.trans (local_quotient _ _)).symm).trans
    ((Agree.refl _ (changes (pool α K))).mul
      ((Agree.refl _ (muAF 7)).mul ((local_quotient R K).mono hk)))

lemma bound_limit (hv : ∀ n, R n = true → eligible n) (hα : 3/4 ≤ α) (h1 : α ≤ 1)
    (h : Control α C (muAF 7 * quotient R)) (b : Bool) (x : ℝ) (hx : 0 ≤ x) :
    |devAF b (quotient (addSet R α)) 1 x| ≤ finalBill C*x^thetaB := by
  let g := quotient (addSet R α)
  have ht : Tendsto (fun k => |devAF b g (ramp α k) x|) atTop (𝓝 |devAF b g 1 x|) := by
    cases b
    · exact (tendsto_const_nhds.sub ((ramp_lim hα h1).mul_const x)).abs
    · exact tendsto_const_nhds
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop ⌊x⌋₊] with k hk
  have he := switch_agree hv α hk
  have he' : valueAF b g x = valueAF b (adjusted α k (muAF 7 * quotient R)) x := by
    cases b
    · exact he.floor le_rfl
    · exact he.scan _ le_rfl
  rw [devAF,he']
  exact (final_control h k).bound b x hx

theorem normalize (h : Initial a C R) (hc : 0 < C) :
    ∃ (R' : ℕ → Bool) (D : ℝ), 0 < D ∧ (∀ n, R n = true → R' n = true) ∧
      ∀ b x, 0 ≤ x → |devAF b (quotient R') 1 x| ≤ D*x^thetaB := by
  have ⟨hs,ht⟩ := slope_bounds _ (quotient_one R) h.small_one
  have hm := (h.test.control hc h.summable (by linarith)).delete_seven
  refine ⟨addSet R (slopeAF (quotient R)*(1-1/7)),finalBill (2*(3*C+slopeAF (quotient R))),
    mul_pos (hm.pos.trans_le hm.le) (Real.exp_pos _),fun n hn => ?_,?_⟩
  · simp [addSet,hn]
  exact bound_limit h.valid (by linarith) (by linarith) hm
end Shape.Fill
end
end PartAdjustedLimit

section PartSystem
noncomputable section
namespace Shape
open Finset BH04
open scoped Classical

def generators (R : ℕ → Bool) (n : ℕ) : Bool :=
  if R n then !(decide n.Prime) else decide n.Prime
def cAF (f : AF) (n : ℕ) := (f n:ℂ)
def Law (R : ℕ → Bool) (D : ℝ) :=
  0 < D ∧ ∀ b x, 0 ≤ x → |devAF b (quotient R) 1 x| ≤ D*x^thetaB

lemma conv_generators (R : ℕ → Bool) (N : ℕ) :
    dConv (generators R) N = changes (sectionAt R N) := by
  rw [dConv,changes,sectionAt,prod_filter]
  refine prod_congr rfl fun n _ => ?_
  by_cases hp : n.Prime <;> cases h : R n <;> simp [generators,dFactorAF,changeAF,hp,h]

lemma count_generators (R : ℕ → Bool) (x : ℝ) : A (generators R) x = floorAF (quotient R) ⌊x⌋₊ := by
  rw [A_eq_sum_floor (generators R) (X:=⌊x⌋₊) (h:=quotient R)
    (fun n hn => by rw [conv_generators,local_quotient R _ n (mem_Icc.mp hn).2])
    (Nat.lt_floor_add_one x)]
  simp only [floorAF,Nat.floor_div_natCast]

lemma generator_coeff (R : ℕ → Bool) :
    (fun n => (d (generators R) n:ℂ)) = LSeries.convolution 1 (cAF (quotient R)) := by
  rw [LSeries.convolution_def]
  funext n
  have he := d_eq_zeta_mul_dConv (generators R) (X:=n) le_rfl
  rw [conv_generators,((Agree.refl n (ArithmeticFunction.zeta : AF)).mul
    (local_quotient R n)) n le_rfl,ArithmeticFunction.mul_apply] at he
  have hh := congrArg (fun r : ℝ => (r:ℂ)) he
  simp only [Complex.ofReal_natCast,Complex.ofReal_sum,Complex.ofReal_mul] at hh
  rw [hh]
  refine sum_congr rfl fun p hp => ?_
  have h0 : p.1 ≠ 0 := by
    obtain ⟨hu,hv⟩ := Nat.mem_divisorsAntidiagonal.mp hp
    intro h;exact hv (by rw [←hu,h,zero_mul])
  simp [ArithmeticFunction.zeta_apply,h0,cAF]

variable {R : ℕ → Bool} {D x : ℝ}
namespace Law
lemma count (h : Law R D) (x : ℝ) (hx : 1 ≤ x) :
    |A (generators R) x - x| ≤ D*x^thetaB := by
  rw [count_generators]
  simpa [devAF,valueAF] using h.2 false x (zero_le_one.trans hx)
lemma prefix_bound (h : Law R D) (x : ℝ) (hx : 0 ≤ x) :
    |∑ i ∈ Icc 1 ⌊x⌋₊, quotient R i| ≤ D*x^thetaB := by
  simpa [devAF,valueAF,scan_prefix] using h.2 true x hx

lemma regularity (h : Law R D) :
    regular (generators R) thetaB D ∧
    ∀ s : ℂ, 1 < s.re → F (generators R) s = (s-1)*LSeries (fun n => (d (generators R) n:ℂ)) s :=
  Bh02Proof.regularBeurl_of_count_bound _ thetaB_pos (by linarith [thetaB_lt]) h.1 h.count
end Law
end Shape
end
end PartSystem

section PartMellin
/-!
We apply the half-line Mellin argument of Bh02.BeurlRegular (9ad853923)
to the signed quotient coefficients, without dividing at any zeros.
-/
noncomputable section
namespace Shape
open BH04 Filter Set MeasureTheory
open scoped Classical Topology Asymptotics

def partialQ (R : ℕ → Bool) (t : ℝ) :=
  ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, cAF (quotient R) k
def cutQ (R : ℕ → Bool) := (Ioi (1:ℝ)).indicator (partialQ R)
def extension (R : ℕ → Bool) (s : ℂ) := s * mellin (cutQ R) (-s)
def strip := {s : ℂ | thetaB < s.re}
lemma open_strip : IsOpen strip := isOpen_lt continuous_const Complex.continuous_re

namespace Law
variable {R : ℕ → Bool} {D : ℝ}
lemma partial_bound (h : Law R D) (t : ℝ) (ht : 0 ≤ t) :
    ‖partialQ R t‖ ≤ D*t^thetaB := by
  rw [partialQ,show cAF (quotient R) = (fun n => (quotient R n:ℂ)) from rfl,
    ← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs]
  exact h.prefix_bound t ht

lemma ext_an (h : Law R D) : AnalyticOnNhd ℂ (extension R) strip := by
  have hm : Measurable (cutQ R) :=
    ((measurable_of_countable (f := fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, cAF (quotient R) k)).comp
      (measurable_id'.nat_floor : Measurable fun t : ℝ => ⌊t⌋₊)).indicator measurableSet_Ioi
  have hb : ∀ t : ℝ, ‖cutQ R t‖ ≤ D * max 1 t ^ thetaB := by
    intro t
    by_cases ht : t ∈ Ioi (1:ℝ)
    · rw [cutQ,indicator_of_mem ht,max_eq_right (le_of_lt ht)]
      exact h.partial_bound t (zero_le_one.trans (le_of_lt ht))
    rw [cutQ,indicator_of_notMem ht,norm_zero]
    exact mul_nonneg h.1.le (Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _)
  have hloc : LocallyIntegrable (cutQ R) volume := fun t =>
    ⟨Metric.ball t 1, Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one),
      (((continuous_const.mul ((continuous_const.max continuous_id).rpow_const
        fun _ => Or.inr thetaB_pos.le)).continuousOn.integrableOn_compact
        (isCompact_closedBall t 1)).mono_set Metric.ball_subset_closedBall).mono'
        hm.aestronglyMeasurable.restrict (Eventually.of_forall hb)⟩
  apply DifferentiableOn.analyticOnNhd _ open_strip
  intro z hz
  have d : DifferentiableAt ℂ (mellin (cutQ R)) (-z) := by
    refine mellin_differentiableAt_of_isBigO_rpow (a := -thetaB) (b := (-z).re - 1)
      (hloc.locallyIntegrableOn _) ?_ (by simp; linarith [show thetaB < z.re from hz]) ?_ (by linarith)
    · refine Asymptotics.IsBigO.of_bound D ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have := hb x
      rw [max_eq_right hx] at this
      simpa [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) thetaB)] using this
    · refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with x hx
      have hi : x ∉ Ioi (1 : ℝ) := not_lt.mpr (le_of_lt hx)
      simp [cutQ, hi]
  exact (differentiableAt_id.mul (d.comp z differentiableAt_id.neg)).differentiableWithinAt
end Law
end Shape
end
end PartMellin

section PartMellinSeries
noncomputable section
namespace Shape.Law
open BH04 Filter Set MeasureTheory
open scoped Classical Topology Asymptotics
variable {R : ℕ → Bool} {D : ℝ} {s : ℂ}

lemma prior (h : Law R D) (n : ℕ) :
    ‖∑ i ∈ Finset.Icc 1 n, cAF (quotient R) i‖ ≤ D*(n:ℝ)^thetaB := by
  simpa only [partialQ,Nat.floor_natCast] using h.partial_bound n n.cast_nonneg

lemma series (h : Law R D) (hs : 2 < s.re) : LSeriesSummable (cAF (quotient R)) s := by
  refine LSeriesSummable_of_le_const_mul_rpow hs ⟨2*D,fun n hn => ?_⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hm : 1 ≤ (m.succ:ℝ) := by exact_mod_cast Nat.succ_pos m
  have he := (Real.rpow_le_rpow_of_exponent_le hm (show thetaB ≤ 1 by linarith [thetaB_lt])).trans_eq
    (Real.rpow_one _)
  have he' := (Real.rpow_le_rpow (Nat.cast_nonneg m) (Nat.cast_le.mpr (Nat.le_succ m)) thetaB_pos.le).trans he
  have a := (h.prior m.succ).trans (mul_le_mul_of_nonneg_left he h.1.le)
  have b := (h.prior m).trans (mul_le_mul_of_nonneg_left he' h.1.le)
  rw [Finset.sum_Icc_succ_top (Nat.succ_pos _)] at a
  have t := (norm_sub_le _ _).trans (add_le_add a b)
  rw [add_sub_cancel_left] at t
  rw [show (2:ℝ)-1 = 1 by norm_num,Real.rpow_one]
  exact t.trans_eq (by ring)

lemma series_eq (h : Law R D) (hs : 2 < s.re) :
    LSeries (cAF (quotient R)) s = extension R s := by
  have ho : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, cAF (quotient R) k) =O[atTop]
      fun n : ℕ => (n:ℝ)^thetaB := by
    apply Asymptotics.IsBigO.of_bound D
    refine Eventually.of_forall fun n => ?_
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg n.cast_nonneg thetaB)] using h.prior n
  rw [LSeries_eq_mul_integral _ thetaB_pos.le (by linarith [thetaB_lt]) (h.series hs) ho,extension,mellin]
  have e : (fun x : ℝ => (x:ℂ)^(-s-1) • cutQ R x) = (Ioi (1:ℝ)).indicator
      (fun x => partialQ R x * (x:ℂ) ^ (-(s+1))) := by
    funext x
    by_cases hx : x ∈ Ioi (1:ℝ) <;> simp [cutQ,hx,mul_comm,show -(s+1) = -s-1 by ring]
  rw [e,setIntegral_indicator measurableSet_Ioi,Ioi_inter_Ioi,max_eq_right zero_le_one]
  rfl
end Shape.Law
end
end PartMellinSeries

section PartCover
noncomputable section
namespace Shape.Law
open BH04 Filter
open scoped Classical Topology
variable {R : ℕ → Bool} {D : ℝ}

lemma identity (h : Law R D) : Set.EqOn (F (generators R)) (Z * extension R) strip := by
  have hf : AnalyticOnNhd ℂ (F (generators R)) strip := fun s hs =>
    (h.regularity.1.2.2.2 s hs).2.1
  have hz : AnalyticOnNhd ℂ Z strip := fun s hs => (h.regularity.1.2.2.2 s hs).2.2
  apply hf.eqOn_of_preconnected_of_eventuallyEq (hz.mul h.ext_an) (convex_halfSpace_re_gt _).isPreconnected
    (show (3:ℂ) ∈ strip by change thetaB < (3:ℂ).re;norm_num;linarith [thetaB_lt])
  have h2 : {z:ℂ | 2 < z.re} ∈ 𝓝 (3:ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  filter_upwards [h2] with s hs
  change 2 < s.re at hs
  have hs' : 1 < s.re := by linarith
  have hne : s ≠ 1 := by intro he; rw [he,Complex.one_re] at hs';exact (lt_irrefl _ hs')
  rw [Z,ite_eq_right hne,h.regularity.2 s hs',generator_coeff,
    LSeries_convolution' (LSeriesSummable_one_iff.mpr hs') (h.series hs),
    LSeries_one_eq_riemannZeta hs',h.series_eq hs,mul_assoc]

theorem covers (h : Law R D) (s : ℂ) (hs : thetaB < s.re) :
    analyticOrderAt Z s ≤ analyticOrderAt (F (generators R)) s := by
  have he : F (generators R) =ᶠ[𝓝 s] Z * extension R :=
    h.identity.eventuallyEq.filter_mono (le_principal_iff.mpr (open_strip.mem_nhds hs))
  rw [analyticOrderAt_congr he,analyticOrderAt_mul (h.regularity.1.2.2.2 s hs).2.2 (h.ext_an s hs)]
  exact le_self_add
end Shape.Law
end
end PartCover

section PartGrowth
noncomputable section
namespace Shape
open Quarter BH04 Finset
open scoped Classical
variable {K k : ℕ} {R : ℕ → Bool} {ω : Pick K}

lemma Stage.removed (h : Stage k ω) (hR : ∀ n ∈ marks ω, R n = true) :
    mass false ω * blockL K ≤ TV (generators R) (9*K^2) := by
  let s := (univ : Finset ↥(Q1Set K)).filter fun q => ω (.inr q) = true
  have he : mass false ω = ∑ _p ∈ s, (1:ℝ) := by rw [mass_down];exact (sum_filter ..).symm
  have hp (p : ↥(Q1Set K)) (hs : p ∈ s) : R p.val = true :=
    hR p.val (mem_image.mpr ⟨.inr p,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hs).2⟩,rfl⟩)
  have hr (n : ℕ) (hn : n ∈ s.image Subtype.val) :
      n.Prime ∧ n ≤ 9*K^2 ∧ generators R n = false := by
    obtain ⟨p,hp',rfl⟩ := mem_image.mp hn
    have ht : p.val.Prime := prime_inr p
    exact ⟨ht,(m_range (K:=K) (.inr p)).2,by simp [generators,ht,hp p hp']⟩
  apply le_trans _ (TV_ge_of_removed_primes _ _ _ hr)
  rw [he,sum_mul,sum_image (fun p _ q _ h => Subtype.ext h)]
  refine sum_le_sum fun p _ => ?_
  rw [one_mul]
  exact Real.log_le_log (aBox_bounds h.hK).hN_pos (Nat.cast_le.mpr (m_range (K:=K) (.inr p)).1)

lemma Stage.growth (h : Stage k ω) (hR : ∀ n ∈ marks ω, R n = true) :
    (k+1:ℝ)*K/8 ≤ TV (generators R) (9*K^2) := by
  have hm := h.hq.hM_lo
  rw [N_half] at hm
  have hp := h.toScale.Lpos
  change ((k+1:ℕ):ℝ)*K/(2*blockL K) ≤ (MBlk K k:ℝ) at hm
  rw [div_le_iff₀ (by positivity)] at hm
  push_cast at hm
  refine le_trans ?_ (h.removed hR)
  linarith only [hm,mul_le_mul_of_nonneg_right h.down hp.le]

theorem tall (a : Plan) (hr : ∀ k n, n ∈ marks (a.block k).ω → R n = true) (B : ℝ) :
    ∃ N : ℕ, 2 ≤ N ∧ B * Real.sqrt N < TV (generators R) N := by
  obtain ⟨k,hk⟩ := exists_nat_gt (24*B)
  let b := a.block k
  have hp := (aBox_bounds b.h.hK).hK_pos
  have ht : 100 ≤ b.K^2 := N_ge b.h.hK
  refine ⟨9*b.K^2,by omega,lt_of_lt_of_le ?_ (b.h.growth (hr k))⟩
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Real.sqrt_mul (by norm_num),
    Real.sqrt_sq hp.le,show Real.sqrt 9 = 3 by norm_num]
  nlinarith only [mul_lt_mul_of_pos_right hk hp,hp]
end Shape
end
end PartGrowth

section PartObstruction
noncomputable section
namespace Shape
open BH04
open scoped Classical

theorem counterexample (hRH : RiemannHypothesis) :
    ∃ (P : ℕ → Bool) (D : ℝ), regular P thetaB D ∧
      (∀ s : ℂ, thetaB < s.re → analyticOrderAt Z s ≤ analyticOrderAt (F P) s) ∧
      ∀ B : ℝ, ∃ N : ℕ, 2 ≤ N ∧ B * Real.sqrt N < TV P N := by
  let a := Plan.build hRH
  obtain ⟨C,R,hC,h⟩ := a.start hRH
  obtain ⟨R',D,hD,hkeep,hctrl⟩ := Fill.normalize h hC
  have law : Law R' D := ⟨hD,hctrl⟩
  exact ⟨_,_,law.regularity.1,law.covers,tall a (fun k n hn => hkeep n (h.forced k n hn))⟩
end Shape
end
end PartObstruction
