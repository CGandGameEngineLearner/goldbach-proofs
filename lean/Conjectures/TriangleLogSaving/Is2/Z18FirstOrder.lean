import Conjectures.TriangleLogSaving.Is2.Z17PriceTest
import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z46Adjust

section PartFirstOrder
noncomputable section
namespace Extend
open Shape Finset BH04
open scoped Classical
variable {m n K : ℕ} {s : Finset ℕ} {R : ℕ → Bool}
lemma quiet_scan (hm : 1 ≤ m) (hs : ∀ n ∈ s, 2 ≤ n ∧ m < n) :
    scanAF true (changes s) m = 1 := by
  have hh : Agree m (changes s) (changes ∅) :=
    changes_subset (empty_subset s) (fun i hi => (hs i hi).1)
      (fun i hi hu => False.elim (not_lt.mpr hu (hs i hi).2))
  rw [hh.scan _ le_rfl,changes,prod_empty,scan_one,answer_true hm]

lemma single_scan (hm : 1 ≤ m) (hs : ∀ n ∈ s, 2 ≤ n ∧ n ≤ m)
    (hc : ∀ i ∈ s, ∀ j ∈ s, m < i*j) :
    scanAF true (changes s) m = 1 + ∑ n ∈ s, direction n := by
  induction s using Finset.induction_on with
  | empty => rw [changes,prod_empty,scan_one,answer_true hm,sum_empty,add_zero]
  | @insert i s hi ih =>
    have hh := hs i (mem_insert_self ..)
    have ht : 1 ≤ m/i := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using hh.2)
    have hu (j) (hj : j ∈ insert i s) : 2 ≤ j ∧ m/i < j :=
      ⟨(hs _ hj).1,(Nat.div_lt_iff_lt_mul (by omega)).mpr
        (by rw [mul_comm];exact hc i (mem_insert_self ..) j hj)⟩
    have hh' := ih (fun j hj => hs j (mem_insert_of_mem hj)) (fun j hj k hk =>
      hc j (mem_insert_of_mem hj) k (mem_insert_of_mem hk))
    have hr : changes (insert i s) = changeAF i * changes s := prod_insert hi
    rw [sum_insert hi,direction]
    by_cases hp : i.Prime
    · rw [hr,changeAF,ite_eq_left hp,scan_remove _ hh.1,
        quiet_scan ht (fun j hj => hu j (mem_insert_of_mem hj)),hh',ite_eq_left hp]
      ring
    have he := scan_remove true hh.1 (changes (insert i s)) m
    have eq : muAF i * changes (insert i s) = changes s := by
      rw [hr,changeAF,ite_eq_right hp,←mul_assoc,muAF_mul_geoAF hh.1,one_mul]
    rw [eq,quiet_scan ht hu] at he
    rw [ite_eq_right hp]
    linarith

namespace Stack
variable (h : Stack K R)
include h
lemma single {x : ℝ} (hx : 1 ≤ x) (hu : x < Real.exp (1.5*blockL K)) :
    scanAF true (quotient R) ⌊x⌋₊ = 1 + ∑ n ∈ sectionAt R ⌊x⌋₊, direction n := by
  have hm := Nat.floor_le (zero_le_one.trans hx)
  have ht (i) (hi : i ∈ sectionAt R ⌊x⌋₊) := (h.info i (mem_section.mp hi).2.2).2
  rw [←(local_quotient R ⌊x⌋₊).scan _ le_rfl]
  apply single_scan (Nat.le_floor (by simpa using hx))
    (fun i hi => ⟨(mem_section.mp hi).1,(mem_section.mp hi).2.1⟩)
  intro i hi j hj
  have hp : (0:ℝ) < i := by exact_mod_cast (show 0 < i from lt_of_lt_of_le (by decide) (mem_section.mp hi).1)
  have hq : (0:ℝ) < j := by exact_mod_cast (show 0 < j from lt_of_lt_of_le (by decide) (mem_section.mp hj).1)
  apply Nat.cast_lt (α:=ℝ) |>.mp
  rw [Nat.cast_mul,←Real.exp_log hp,←Real.exp_log hq,←Real.exp_add]
  exact hm.trans_lt (hu.trans_le (Real.exp_le_exp.mpr (by
    linarith [h.ready.vast,h.ready.toScale.bounds.2,ht i hi,ht j hj])))
end Stack
end Extend
end
end PartFirstOrder

section PartSigned
noncomputable section
namespace Extend
open Shape Quarter Finset BH04
open scoped Classical
variable {K n : ℕ} {x : ℝ} {R : ℕ → Bool}

def onset (K : ℕ) := Real.exp (blockL K+1)
def before (R : ℕ → Bool) (x : ℝ) := scanAF true (quotient R) ⌊x⌋₊
def jumpMass (K : ℕ) (x : ℝ) := if onset K < x then supply K else 0

lemma Strong.onset_one (h : Strong K) : 1 ≤ onset K :=
  Real.one_le_exp_iff.mpr (by linarith [h.vast])
lemma rise_le (hx : 1 ≤ x) (hn : 2 ≤ n) (hu : (n:ℝ) ≤ x) :
    1 ≤ x^(0.45:ℝ) * light n := by
  have hp : 0 < x := by linarith
  have hm := Real.log_le_log (by positivity) hu
  rw [light,Real.rpow_def_of_pos hp,←Real.exp_add,Real.one_le_exp_iff]
  linarith [Real.log_nonneg hx]

lemma sign_le (hx : 1 ≤ x) (hn : 2 ≤ n) (hu : (n:ℝ) ≤ x) (K : ℕ) (R : ℕ → Bool) :
    direction n + (if n ∈ early K R then 1 else 0) ≤ x^(0.45:ℝ)*increase n := by
  by_cases hp : n.Prime
  · rw [direction,ite_eq_left hp,increase,ite_eq_left hp,mul_zero];split <;> norm_num
  have hh : n ∉ early K R := fun h => hp (in_yard.mp (mem_filter.mp h).1).2
  rw [direction,ite_eq_right hp,increase,ite_eq_right hp,ite_eq_right hh,add_zero]
  exact rise_le hx hn hu

lemma jump_count (K : ℕ) (R : ℕ → Bool) (x : ℝ) (hc : supply K ≤ (early K R).card) :
    jumpMass K x ≤ ∑ n ∈ sectionAt R ⌊x⌋₊, if n ∈ early K R then (1:ℝ) else 0 := by
  rw [jumpMass,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  split
  · rename_i hs
    apply hc.trans
    apply Nat.cast_le.mpr
    apply card_le_card
    intro i hi
    obtain ⟨hy,hr⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_section.mpr ⟨(in_yard.mp hy).2.two_le,
      Nat.le_floor ((yard_upper hy).trans hs.le),hr⟩,hi⟩
  positivity

lemma Strong.after_range (h : Strong K) (hl : Real.exp (1.5*blockL K) ≤ x) :
    capital K * x^thetaB ≤ x^(0.45:ℝ) ∧ supply K ≤ x^(0.45:ℝ) := by
  have hp := (Real.exp_pos _).trans_le hl
  have ht := (Real.le_log_iff_exp_le hp).mpr hl
  have hv : 0 ≤ Real.log x := by linarith [h.vast]
  rw [capital,supply,Real.rpow_def_of_pos hp,Real.rpow_def_of_pos hp,
    ←Real.exp_add,Real.exp_le_exp,Real.exp_le_exp,yieldRate,chip]
  constructor
  · linarith [mul_le_mul_of_nonneg_left thetaB_lt.le hv]
  linarith [h.vast]

namespace Stack
variable (h : Stack K R)
include h
lemma before_abs (hx : 1 ≤ x) : |before R x| ≤ capital K * x^thetaB := by
  apply (h.test true _ (Nat.le_floor (by simpa using hx : ((1:ℕ):ℝ) ≤ x))).trans
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
    (Nat.floor_le (zero_le_one.trans hx)) thetaB_pos.le) (capital_pos ..).le

lemma sign (hx : 1 ≤ x) : before R x + jumpMass K x ≤ 2*x^(0.45:ℝ) := by
  rcases lt_or_ge x (Real.exp (1.5*blockL K)) with hu|hu
  · have hh := sum_le_sum (s:=sectionAt R ⌊x⌋₊) fun i hi => sign_le hx (mem_section.mp hi).1
      ((Nat.cast_le.mpr (mem_section.mp hi).2.1).trans (Nat.floor_le (zero_le_one.trans hx))) K R
    rw [sum_add_distrib,←mul_sum] at hh
    rw [before,h.single hx hu]
    linarith only [hh,jump_count K R x h.first,Real.one_le_rpow hx (by norm_num : (0:ℝ) ≤ 0.45),
      mul_le_mul_of_nonneg_left (h.added ⌊x⌋₊) (Real.rpow_nonneg (by linarith : 0 ≤ x) (0.45:ℝ))]
  obtain ⟨h1,h2⟩ := h.ready.toStrong.after_range hu
  have hh := (le_abs_self _).trans (h.before_abs hx)
  unfold jumpMass;split <;> linarith [supply_pos K]
end Stack
end Extend
end
end PartSigned

section PartRealMellin
noncomputable section
namespace Extend
open Shape BH04 Set MeasureTheory Filter
open scoped Classical Topology

def weightAF (f : AF) (x : ℝ) := scanAF true f ⌊x⌋₊ * x^(-beta-1)
def value (f : AF) := ∫ x, weightAF f x
def tail (C x : ℝ) := C * x^(thetaB + (-beta-1))
def Slow (C : ℝ) (f : AF) := ∀ x : ℝ, 1 ≤ x → |scanAF true f ⌊x⌋₊| ≤ C * x^thetaB

lemma beta_pos : 0 < beta := by linarith [beta_above]
lemma beta_one : beta < 1 := by linarith [beta_below,alpha_lt]
lemma beta_theta : thetaB < beta := by linarith [thetaB_lt,beta_above]
lemma tail_int (C : ℝ) : IntegrableOn (tail C) (Ici 1) :=
  ((integrableOn_Ioi_rpow_of_lt (by linarith [beta_theta] : thetaB + (-beta-1) < -1)
    (by norm_num : (0:ℝ) < 1)).congr_set_ae Ioi_ae_eq_Ici.symm).const_mul C
lemma weightAF_meas (f : AF) : Measurable (weightAF f) :=
  ((measurable_of_countable (f:=scanAF true f)).comp
    (measurable_id'.nat_floor : Measurable fun t : ℝ => ⌊t⌋₊)).mul (by fun_prop : Measurable fun x : ℝ => x^(-beta-1))
lemma weightAF_zero (f : AF) (x : ℝ) (hx : x < 1) : weightAF f x = 0 := by
  rw [weightAF,Nat.floor_eq_zero.mpr hx,scan_zero,zero_mul]
lemma value_set (f : AF) : value f = ∫ x in Ici 1, weightAF f x :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => weightAF_zero _ _
    (lt_of_not_ge hx)).symm
variable {C α : ℝ} {f : AF} {R : ℕ → Bool} {K : ℕ}
lemma slow_control (h : Control α C f) : Slow C f := by
  intro x hx
  simpa [devAF,valueAF] using h.bound true x (zero_le_one.trans hx)
lemma slow_law (h : Law R C) : Slow C (quotient R) := by
  intro x hx
  simpa [devAF,valueAF] using h.2 true x (zero_le_one.trans hx)
lemma Stack.slow (h : Stack K R) : Slow (capital K) (quotient R) := fun _ hx => h.before_abs hx
lemma Slow.bound (h : Slow C f) {x : ℝ} (hx : 1 ≤ x) : ‖weightAF f x‖ ≤ tail C x := by
  have hp := zero_lt_one.trans_le hx
  rw [weightAF,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hp _),tail,
    Real.rpow_add hp,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (h x hx) (by positivity)
lemma Slow.int (h : Slow C f) : Integrable (weightAF f) := by
  have hi : IntegrableOn (weightAF f) (Ici 1) := (tail_int C).mono'
    (weightAF_meas f).aestronglyMeasurable.restrict
    (by filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx;exact h.bound hx)
  exact hi.integrable_of_forall_notMem_eq_zero fun x hx => weightAF_zero _ _ (lt_of_not_ge hx)
end Extend
end
end PartRealMellin

section PartSignValue
noncomputable section
namespace Extend
open Shape Quarter BH04 Set MeasureTheory Filter
open scoped Classical Topology
variable {K : ℕ} {R : ℕ → Bool}

def income (K : ℕ) := (Ioi (onset K)).indicator fun x => supply K * x^(-beta-1)
def ceiling (x : ℝ) := 2*x^(0.45+(-beta-1))
lemma income_int (K : ℕ) : Integrable (income K) :=
  (integrable_indicator_iff measurableSet_Ioi).mpr
    ((integrableOn_Ioi_rpow_of_lt (by linarith [beta_pos] : -beta-1 < -1) (Real.exp_pos _)).const_mul _)
lemma ceiling_int : IntegrableOn ceiling (Ici 1) :=
  ((integrableOn_Ioi_rpow_of_lt (by linarith [beta_above] : 0.45+(-beta-1) < -1)
    (by norm_num : (0:ℝ) < 1)).congr_set_ae Ioi_ae_eq_Ici.symm).const_mul _

lemma ceiling_bound : (∫ x in Ici 1, ceiling x) ≤ 40 := by
  unfold ceiling
  rw [integral_Ici_eq_integral_Ioi,integral_const_mul,
    integral_Ioi_rpow_of_lt (by linarith [beta_above]) (by norm_num),Real.one_rpow,
    ←mul_div_assoc,div_le_iff_of_neg (by linarith [beta_above])]
  linarith [beta_above]

lemma income_value (h : Strong K) :
    (∫ x in Ici 1, income K x) = supply K * onset K ^ (-beta) / beta := by
  have hu : ∀ x ∉ Ici (1:ℝ), income K x = 0 := fun x hx =>
    indicator_of_notMem (fun hz => hx (h.onset_one.trans (le_of_lt hz))) _
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hu,income,integral_indicator measurableSet_Ioi,
    integral_const_mul,integral_Ioi_rpow_of_lt (by linarith [beta_pos]) (show 0 < onset K from Real.exp_pos _),sub_add_cancel]
  ring
lemma income_large (h : Strong K) : 100 ≤ (∫ x in Ici 1, income K x) := by
  rw [income_value h,le_div_iff₀ beta_pos,supply,onset,
    Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,←Real.exp_add]
  apply le_trans _ (Real.add_one_le_exp _)
  unfold beta yieldRate chip;linarith [h.vast]

lemma Stack.point (h : Stack K R) {x : ℝ} (hx : 1 ≤ x) :
    weightAF (quotient R) x + income K x ≤ ceiling x := by
  have he : income K x = jumpMass K x * x^(-beta-1) := by
    unfold income jumpMass
    by_cases hm : onset K < x <;> simp [hm]
  have hp := zero_lt_one.trans_le hx
  rw [he,weightAF,←add_mul,ceiling,Real.rpow_add hp,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.sign hx) (by positivity)
theorem Stack.negative (h : Stack K R) : value (quotient R) < 0 := by
  have ht := income_int K
  have hi := h.slow.int
  have hs : (∫ x in Ici 1, weightAF (quotient R) x + income K x) ≤ ∫ x in Ici 1, ceiling x :=
    setIntegral_mono_on (hi.add ht).integrableOn ceiling_int measurableSet_Ici fun _ hx => h.point hx
  rw [integral_add hi.integrableOn ht.integrableOn,←value_set] at hs
  linarith only [hs,ceiling_bound,income_large h.ready.toStrong]
end Extend
end
end PartSignValue

section PartScale
noncomputable section
namespace Extend
open Shape BH04 Set MeasureTheory Filter
open scoped Classical Topology
variable {f : AF} {n : ℕ} {C : ℝ}

lemma scale_weight (hn : 2 ≤ n) (f : AF) (x : ℝ) :
    weightAF (muAF n * f) x = weightAF f x - (n:ℝ)^(-beta-1) * weightAF f (x/n) := by
  have hn0 : 0 < (n:ℝ) := by positivity
  rcases le_or_gt 0 x with hx|hx
  · rw [weightAF,weightAF,weightAF,scan_remove true hn,Nat.floor_div_natCast,
      sub_mul,Real.div_rpow hx hn0.le]
    field_simp
  · rw [weightAF_zero _ _ (hx.trans zero_lt_one),weightAF_zero _ _ (hx.trans zero_lt_one),
      weightAF_zero _ _ ((div_neg_of_neg_of_pos hx hn0).trans zero_lt_one),mul_zero,sub_zero]

lemma Slow.remove (h : Slow C f) (hn : 2 ≤ n) :
    value (muAF n * f) = (1 - (n:ℝ)^(-beta))*value f := by
  have hn0 : 0 < (n:ℝ) := by positivity
  simp_rw [value,scale_weight hn]
  rw [integral_sub h.int ((h.int.comp_div hn0.ne').const_mul _),integral_const_mul,
    Measure.integral_comp_div,abs_of_pos hn0,smul_eq_mul,Real.rpow_sub hn0,Real.rpow_one]
  field_simp
lemma factor_pos (hn : 2 ≤ n) : 0 < 1-(n:ℝ)^(-beta) :=
  sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hn) (neg_neg_of_pos beta_pos))
lemma added_neg (h : Slow C (geoAF n * f)) (hn : 2 ≤ n) (hf : value f < 0) :
    value (geoAF n * f) ≤ value f := by
  have he := h.remove hn
  rw [←mul_assoc,muAF_mul_geoAF hn,one_mul] at he
  have hu : value (geoAF n * f) < 0 := neg_of_mul_neg_right (he ▸ hf) (factor_pos hn).le
  linarith only [he,mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (n:ℝ)^(-beta) by positivity) hu.le]
end Extend
end
end PartScale

section PartBalance
noncomputable section
namespace Extend
open Shape Shape.Fill Quarter BH04 Set MeasureTheory Filter
open scoped Classical Topology
variable {R : ℕ → Bool} {f : AF} {a C : ℝ} {K : ℕ}

lemma adjusted_value (h : Control a C f) (hf : value f < 0) (k : ℕ) :
    value (adjusted a k f) ≤ value f := by
  induction k with
  | zero => simp [adjusted,changes,pool]
  | succ k ih =>
    by_cases hm : applySlot a k
    · have hc := slow_control (final_control h (k+1))
      rw [adjust_in hm] at hc ⊢
      exact (added_neg hc (slot_ok k) (ih.trans_lt hf)).trans ih
    · rw [adjusted,inactive hm]
      exact ih

lemma normalized_neg (hv : ∀ n, R n = true → eligible n)
    (h : Control a C (muAF 7 * quotient R)) (hf : value (muAF 7 * quotient R) < 0) :
    value (quotient (addSet R a)) < 0 := by
  let g := fun k => adjusted a k (muAF 7 * quotient R)
  have ht : Tendsto (fun k => value (g k)) atTop (𝓝 (value (quotient (addSet R a)))) := by
    simp_rw [value_set]
    refine tendsto_integral_of_dominated_convergence (tail (finalBill C))
      (fun k => (weightAF_meas (g k)).aestronglyMeasurable.restrict)
      (tail_int _) (fun k => ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
      exact (slow_control (final_control h k)).bound hx
    · apply Eventually.of_forall
      intro x
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop ⌊x⌋₊] with k hk
      exact congrArg (fun t => t * x^(-beta-1)) ((switch_agree hv a hk).scan true le_rfl)
  exact (le_of_tendsto ht (Eventually.of_forall (adjusted_value h hf))).trans_lt hf

theorem Stack.normalize (h : Stack K R) :
    ∃ (R' : ℕ → Bool) (D : ℝ), Law R' D ∧ value (quotient R') < 0 := by
  have ⟨hs,ht⟩ := slope_bounds _ (quotient_one R) h.small_one
  have hm := (h.test.control (capital_pos K) h.summable (by linarith)).delete_seven
  have hf : value (muAF 7 * quotient R) < 0 := by
    rw [h.slow.remove (by decide : 2 ≤ 7)]
    exact mul_neg_of_pos_of_neg (factor_pos (by decide : 2 ≤ 7)) h.negative
  exact ⟨_,_,⟨mul_pos (hm.pos.trans_le hm.le) (Real.exp_pos _),
    bound_limit h.valid (by linarith) (by linarith) hm⟩,normalized_neg h.valid hm hf⟩
end Extend
end
end PartBalance
