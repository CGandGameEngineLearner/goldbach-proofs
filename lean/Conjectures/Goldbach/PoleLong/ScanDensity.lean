import Conjectures.Goldbach.PoleLong.ScanCubic

/-! Count exact failures below an arbitrary cutoff and then restrict to
the first N positive even integers. The density statement has no analytic
number theory premise beyond the project dependencies. -/
noncomputable section
namespace HeckeShadow.Scan
open Finset Filter
open scoped Classical Topology

def initial (N : ℕ) := (range N).filter fun n => ¬ GoalAt n

def allCost := constant / Real.log 2

theorem constant_pos : 0 < constant := by unfold constant; positivity
theorem allCost_pos : 0 < allCost :=
  div_pos constant_pos (Real.log_pos (by norm_num))

theorem quartic_step {x y : ℝ} (hy : 0 ≤ y) (hx : Real.log 2 + y ≤ x) :
    allCost * y^4 + constant * x^3 ≤ allCost * x^4 := by
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hm : y ≤ x := by linarith
  have hp : 0 ≤ x := hy.trans hm
  have hh : y^4 ≤ y*x^3 := by
    rw [show y^4 = y*y^3 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hm _) hy
  have he : constant = allCost * Real.log 2 := (div_mul_cancel₀ constant hl.ne').symm
  rw [he,mul_assoc,← mul_add]
  apply mul_le_mul_of_nonneg_left _ allCost_pos.le
  linarith [mul_le_mul_of_nonneg_right hx (pow_nonneg hp 3)]

theorem halve (N : ℕ) :
    (initial N).card ≤ (initial (N/2)).card + (failures (N/2)).card := by
  have hs : initial N ⊆ initial (N/2) ∪ failures (N/2) := by
    intro n hn
    obtain ⟨h,hg⟩ := mem_filter.mp hn
    have h' := mem_range.mp h
    rcases lt_or_ge n (N/2) with hm|hm
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr hm,hg⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hm,by omega⟩,hg⟩)
  exact (card_le_card hs).trans (card_union_le _ _)

theorem failures_quartic (N : ℕ) :
    ((initial N).card:ℝ) ≤ 186 + allCost * Real.log N ^ 4 := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    by_cases hn : N ≤ 186
    · have hu : (initial N).card ≤ 186 :=
        (card_le_card (filter_subset _ _)).trans (by rwa [card_range])
      exact (show ((initial N).card:ℝ) ≤ 186 by exact_mod_cast hu).trans
        (le_add_of_nonneg_right (mul_nonneg allCost_pos.le (by positivity)))
    have hl : 93 ≤ N/2 := by omega
    have ht := ih (N/2) (by omega)
    have h₁ : 0 < ((N/2:ℕ):ℝ) := by exact_mod_cast (show 0 < N/2 by omega)
    have h₂ : 2*((N/2:ℕ):ℝ) ≤ N := by exact_mod_cast (show 2*(N/2) ≤ N by omega)
    have hm := Real.log_le_log (by positivity) h₂
    have hz : 0 ≤ Real.log (2*((N/2:ℕ):ℝ)) := by
      exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*(N/2) by omega))
    have hd := (failures_cubic hl).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hm 3) constant_pos.le)
    rw [Real.log_mul (by norm_num) h₁.ne'] at hm
    have hq := quartic_step (Real.log_natCast_nonneg _) hm
    have hhalf := Nat.cast_le (α:=ℝ) |>.mpr (halve N)
    rw [Nat.cast_add] at hhalf
    linarith

def missed (N : ℕ) := (Icc 1 N).filter fun m => ¬ GoalAt (2*m)
def good (N : ℕ) := (Icc 1 N).filter fun m => GoalAt (2*m)

theorem missed_card (N : ℕ) :
    ((missed N).card:ℝ) ≤ 186 + allCost * Real.log (4*N)^4 := by
  have hs : (missed N).image (fun m => 2*m) ⊆ initial (4*N) := by
    intro n hn
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
    obtain ⟨hb,he⟩ := mem_filter.mp hm
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hb
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),he⟩
  have hu := card_le_card hs
  rw [card_image_of_injective _ (by intro a b h; dsimp at h; omega)] at hu
  simpa using (Nat.cast_le (α:=ℝ) |>.mpr hu).trans (failures_quartic (4*N))

theorem missed_density :
    Tendsto (fun N : ℕ => ((missed N).card:ℝ)/N) atTop (𝓝 0) := by
  have hx : Tendsto (fun N : ℕ => 4*(N:ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (by norm_num)
  have hr := ((isLittleO_log_rpow_rpow_atTop (↑(4:ℕ)) (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero).comp hx
  have ht : Tendsto (fun N : ℕ => Real.log (4*N)^4/(4*(N:ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.rpow_natCast, Real.rpow_one] using hr
  have ha : Tendsto (fun N : ℕ => (186:ℝ)/N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hb : Tendsto (fun N : ℕ => (186:ℝ)/N + (4*allCost)*(Real.log (4*N)^4/(4*(N:ℝ))))
      atTop (𝓝 0) := by simpa using ha.add (ht.const_mul (4*allCost))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall fun N => by positivity) ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  refine (div_le_div_of_nonneg_right (missed_card N) (Nat.cast_nonneg _)).trans_eq ?_
  field_simp

theorem density_one :
    Tendsto (fun N : ℕ => ((good N).card:ℝ)/N) atTop (𝓝 1) := by
  have ht : Tendsto (fun N : ℕ => 1-((missed N).card:ℝ)/N) atTop (𝓝 1) := by
    simpa using missed_density.const_sub 1
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  have he : (good N).card + (missed N).card = N := by
    unfold good missed
    rw [card_filter_add_card_filter_not,Nat.card_Icc]
    omega
  rw [one_sub_div (by positivity : (N:ℝ) ≠ 0)]
  exact congrArg (· / (N:ℝ)) (sub_eq_of_eq_add (by exact_mod_cast he.symm))

end HeckeShadow.Scan
