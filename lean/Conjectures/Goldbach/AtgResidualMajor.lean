import Conjectures.Goldbach.AtgResidualMajor.Arcs
-- SPDX-License-Identifier: Apache-2.0

noncomputable section
namespace Residual
open Finset Real Filter MeasureTheory AtgWheel RestoreArc MovingArc

def cutoff (n : ℕ) (β : ℝ) :=
  ((Icc 1 (Q n)).filter (fun q : ℕ => (q:ℝ)*|β| ≤ rad n)).sup id

variable {n q m : ℕ} {β : ℝ}
theorem cutoff_iff (hq : 1 ≤ q) :
    q ≤ cutoff n β ↔ q ≤ Q n ∧ (q:ℝ)*|β| ≤ rad n := by
  rw [cutoff,Finset.le_sup_iff (show ⊥ < q from hq)]
  constructor
  · rintro ⟨r,hr,hqr⟩
    obtain ⟨hr',hb⟩ := mem_filter.mp hr
    exact ⟨le_trans hqr (mem_Icc.mp hr').2,
      le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hqr) (abs_nonneg _)) hb⟩
  · exact fun hh => ⟨q,mem_filter.mpr ⟨mem_Icc.mpr ⟨hq,hh.1⟩,hh.2⟩,le_rfl⟩

theorem active_cutoff (n : ℕ) (β : ℝ) :
    activeSet (cutoff n β) = (activeSet (Q n)).filter (fun q : ℕ => (q:ℝ)*|β| ≤ rad n) := by
  ext q
  rw [mem_filter,mem_active,mem_active]
  by_cases hq : 1 ≤ q
  · rw [cutoff_iff hq]; tauto
  · tauto

theorem centered (n : ℕ) (β : ℝ) :
    combine n patch β = fullTail (cutoff n β) n * density n β := by
  rw [combine,fullTail,active_cutoff,sum_mul,sum_filter]
  refine sum_congr rfl fun q _ => ?_
  split
  · rename_i h
    have hβ : β ∈ stripe n q := h
    simp only [patch,Set.indicator_of_mem hβ,contribution,← sum_mul,← sum_div,quarterTerm,quarter]
  · rename_i h
    exact sum_eq_zero fun a _ => Set.indicator_of_notMem (show β ∉ stripe n q from h) _

theorem density_nonneg (n : ℕ) (β : ℝ) : 0 ≤ density n β := sq_nonneg _

theorem density_ii (n : ℕ) (a b : ℝ) : IntervalIntegrable (density n) volume a b := by
  apply Continuous.intervalIntegrable
  unfold density abelK abelE
  fun_prop

theorem density_int (h : Size n) :
    (∫ β in -rad n..rad n, density n β) ≤ n := by
  have hh := kernel_int (n-1) (1/2)
  rw [intervalIntegral.integral_comp_sub_right (fun t => ‖abelK (n-1) t‖^2) (1/2)] at hh
  refine (intervalIntegral.integral_mono_interval
    (show (0:ℝ)-1/2 ≤ -rad n by linarith only [small_rad h])
    (neg_le_self (rad_nonneg n)) (show rad n ≤ 1-1/2 by linarith only [small_rad h])
    (Eventually.of_forall (density_nonneg n)) (density_ii n _ _)).trans ?_
  exact hh.le.trans (Nat.cast_le.mpr (Nat.sub_le _ _))

def outerCost (m n : ℕ) := (m:ℝ)^2*(8*m/rad n)^2

theorem outer_nonneg (m n : ℕ) : 0 ≤ outerCost m n := by unfold outerCost; positivity

theorem rad_pos (h : Size n) : 0 < rad n := div_pos (pow_pos h.lpos _) h.posR

theorem outer_bound (h : Size n) (hb : β ∈ Set.Icc (-rad n) (rad n))
    (hm : 1 ≤ m) (hQ : m ≤ Q n) (hk : cutoff n β < m) :
    |fullTail (cutoff n β) n * density n β| ≤ outerCost m n := by
  have hh : rad n < (m:ℝ)*|β| := lt_of_not_ge fun hi =>
    (not_le.mpr hk) ((cutoff_iff hm).mpr ⟨hQ,hi⟩)
  have hb' : |β| < 1/2 := (abs_le.mpr hb).trans_lt (by linarith only [small_rad h])
  have h1 := k_decay (show 1 ≤ n-1 by have := h.big; omega) hb'
  have h2 : ‖abelK (n-1) β‖ ≤ 8*m/rad n := by
    rw [le_div_iff₀ (rad_pos h)]
    exact (mul_le_mul_of_nonneg_left hh.le (norm_nonneg _)).trans
      (by linarith only [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg m)])
  rw [abs_mul,abs_of_nonneg (density_nonneg _ _)]
  exact mul_le_mul ((abs_full _ _).trans (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.cast_le.mpr hk.le) 2)) (pow_le_pow_left₀ (norm_nonneg _) h2 2)
    (density_nonneg _ _) (sq_nonneg _)

theorem centered_low (h : Size n) (he : Even n) (hm : 1 ≤ m) (hQ : m ≤ Q n)
    (hl : ∀ y ≥ m, ∀ k : ℕ, Even k → -(796/10000:ℝ) ≤ fullTail y k)
    (hb : β ∈ Set.Icc (-rad n) (rad n)) :
    -(796/10000:ℝ) * density n β - outerCost m n ≤ combine n patch β := by
  rw [centered]
  rcases lt_or_ge (cutoff n β) m with hk|hk
  · have hh := (abs_le.mp (outer_bound h hb hm hQ hk)).1
    linarith only [hh,density_nonneg n β]
  · exact (sub_le_self _ (outer_nonneg m n)).trans
      (mul_le_mul_of_nonneg_right (hl _ hk _ he) (density_nonneg _ _))

end Residual
end

noncomputable section
namespace Residual
open Finset Real Filter MeasureTheory AtgWheel RestoreArc MovingArc TypeTwoDiagonal
variable {n m : ℕ}

theorem expense_nn (n : ℕ) : 0 ≤ expense n := by unfold expense allowance; positivity

theorem volume_cover (n : ℕ) : unitMeasure.real (major n) ≤ 4*L n^2*rad n := by
  rw [← arcs_eq]
  refine (cover (s := Icc 1 (Q n)) (fun q hq => (mem_Icc.mp hq).1)
    (fun q a => arclet q a (rad n)) (rad_nonneg n)
    (fun q hq a => arclet_measure (mem_Icc.mp hq).1 a (rad_nonneg n))).trans ?_
  rw [Nat.card_Icc,Nat.add_sub_cancel]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (qle n) (by norm_num)) (rad_nonneg n)

theorem expense_bound (h : Size n) :
    (∫ t in r₀ n..(1/4:ℝ), lossBudget n t) ≤ (n:ℝ)/10000 := by
  have h0 : 0 ≤ r₀ n := by unfold r₀; positivity
  have ha : Set.Ioc (r₀ n) (1/4:ℝ) ∩ major n ⊆ major n ∩ Set.Ioc (0:ℝ) 1 := by
    rw [Set.inter_comm]
    exact Set.inter_subset_inter_right _ (Set.Ioc_subset_Ioc h0 (by norm_num))
  have hf : volume (major n ∩ Set.Ioc (0:ℝ) 1) ≠ ⊤ :=
    ((measure_mono Set.inter_subset_right).trans_lt measure_Ioc_lt_top).ne
  have hv := volume_cover n
  rw [unitMeasure,measureReal_restrict_apply (major_meas n)] at hv
  rw [intervalIntegral.integral_of_le (origin_le h),lossBudget,
    setIntegral_indicator (major_meas n),setIntegral_const,smul_eq_mul]
  refine (mul_le_mul_of_nonneg_right ((measureReal_mono ha hf).trans hv) (expense_nn n)).trans ?_
  have hl := h.lpos
  have hn := h.posR
  have hh : 1120000 ≤ L n^8 := le_trans (by norm_num : (1120000:ℝ) ≤ 20^8)
    (pow_le_pow_left₀ (by norm_num) h.more 8)
  unfold rad expense allowance
  field_simp
  linarith only [hh]

theorem outer_int (h : Size n) (hc : 1280000*(m:ℝ)^4 ≤ L n^2) :
    (∫ _ in -rad n..rad n, outerCost m n) ≤ (n:ℝ)/10000 := by
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_neg_eq_add,← two_mul,outerCost]
  have hl := h.lpos
  have hn := h.posR
  unfold rad
  field_simp
  linarith only [hc]

theorem centered_int (h : Size n) (he : Even n) (hm : 1 ≤ m) (hQ : m ≤ Q n)
    (hl : ∀ y ≥ m, ∀ k : ℕ, Even k → -(796/10000:ℝ) ≤ fullTail y k)
    (hc : 1280000*(m:ℝ)^4 ≤ L n^2) :
    -(797/10000:ℝ)*n ≤ ∫ β in -rad n..rad n, combine n patch β := by
  have ha := (density_ii n (-rad n) (rad n)).const_mul (-(796/10000:ℝ))
  have hb : IntervalIntegrable (fun _ => outerCost m n) volume (-rad n) (rad n) :=
    continuous_const.intervalIntegrable _ _
  refine le_trans ?_ (intervalIntegral.integral_mono_on (neg_le_self (rad_nonneg n))
    (ha.sub hb) (combine_ii n patch_ii _ _) (fun _ ht => centered_low h he hm hQ hl ht))
  rw [intervalIntegral.integral_sub ha hb,intervalIntegral.integral_const_mul]
  linarith only [outer_int h hc,density_int h]

theorem residual_int (h : Size n) (hap : WideAp n) (he : Even n) (hm : 1 ≤ m) (hQ : m ≤ Q n)
    (hl : ∀ y ≥ m, ∀ k : ℕ, Even k → -(796/10000:ℝ) ≤ fullTail y k)
    (hc : 1280000*(m:ℝ)^4 ≤ L n^2) :
    -(8/100:ℝ)*n ≤ ∫ t in r₀ n..(1/4:ℝ), (major n).indicator (J n err err) t := by
  have ha := combine_ii n tilted_ii (r₀ n) (1/4)
  have hb : IntervalIntegrable (lossBudget n) volume (r₀ n) (1/4) :=
    ind_ii (continuous_const.intervalIntegrable _ _) (major_meas _)
  have hi := ind_ii ((AtgWheel.cont n err err).intervalIntegrable (r₀ n) (1/4)) (major_meas n)
  refine le_trans ?_ (intervalIntegral.integral_mono_on (origin_le h) (ha.sub hb) hi
    (fun _ ht => major_low h hap ht))
  rw [intervalIntegral.integral_sub ha hb,combine_eq h]
  linarith only [centered_int h he hm hQ hl hc,expense_bound h,h.posR]

end Residual
end

noncomputable section
namespace Residual
open Finset Real Filter MeasureTheory AtgWheel RestoreArc MovingArc

theorem arc_diff (n : ℕ) :
    arc n err err - (∫ t in r₀ n..(1/4:ℝ), minorJ n err t) =
    ∫ t in r₀ n..(1/4:ℝ), (major n).indicator (J n err err) t := by
  have hi : IntervalIntegrable (J n err err) volume (r₀ n) (1/4) := (AtgWheel.cont n err err).intervalIntegrable (r₀ n) (1/4)
  rw [arc,minorJ_eq,← intervalIntegral.integral_sub hi (ind_ii hi (major_meas n).compl)]
  apply intervalIntegral.integral_congr
  intro t _
  by_cases ht : t ∈ major n <;> simp [ht]

theorem finished : ∀ᶠ n : ℕ in atTop, Even n →
    -(8/100:ℝ)*n ≤ arc n err err - (∫ t in r₀ n..(1/4:ℝ), minorJ n err t) := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp (full_lower.and (eventually_ge_atTop 1))
  have ht := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  have hl : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp ht
  filter_upwards [eventually_size,eventually_wide,hl.eventually_ge_atTop (m:ℝ),
    hl.eventually_ge_atTop (1280000*(m:ℝ)^4)] with n h hap h1 h2 he
  have hp : L n ≤ L n^2 := le_self_pow₀ (by linarith [h.more]) (by decide)
  rw [arc_diff]
  exact residual_int h hap he (hm m le_rfl).2 (Nat.le_floor (h1.trans hp))
    (fun y hy => (hm y hy).1) (h2.trans hp)

end Residual

open Residual Filter in
theorem Conjectures.Goldbach.AtgResidualMajor : (by
  classical
  let Ev (pred : ℕ → Prop) := ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → pred n
  let l (n : ℕ) := Real.log n
  let pr (x : ℕ) := if x.Prime then l x else 0
  let model (x : ℕ) : ℝ := if Nat.Coprime x 30 then 15/4 else 0
  let err (x : ℕ) := pr x - model x
  let wave (n : ℕ) (f : ℕ → ℝ) (t : ℝ) : ℂ :=
    ∑ x ∈ Finset.Icc 3 (n-3), (f x:ℂ) * Complex.exp (2*Real.pi*Complex.I*x*t)
  let J (n : ℕ) (f g : ℕ → ℝ) (t : ℝ) :=
    (wave n f t * wave n g t * Complex.exp (-2*Real.pi*Complex.I*n*t)).re
  let r₀ (n : ℕ) : ℝ := 1/(6*(n:ℝ))
  let arc (n : ℕ) (f g : ℕ → ℝ) := ∫ t in r₀ n..(1/4:ℝ), J n f g t
  let major (n : ℕ) (t : ℝ) := ∃ q ∈ Finset.Icc 1 (⌊l n ^ 2⌋₊), ∃ b ∈ Finset.range (q+1),
    |q*t - (b:ℝ)| ≤ l n ^ 2 / n
  let minor (n : ℕ) (t : ℝ) := @ite ℝ (major n t) (Classical.propDecidable _) 0 (J n err err t)
  let cutArc (n : ℕ) := ∫ t in r₀ n..(1/4:ℝ), minor n t
  exact Ev fun n => -(8/100:ℝ)*n ≤ arc n err err - cutArc n) := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.mp finished
  refine ⟨max 40003 N,le_max_left _ _,?_⟩
  intro n hn he
  exact hN n ((le_max_right _ _).trans hn) he
end
