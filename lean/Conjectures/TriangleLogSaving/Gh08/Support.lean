import Conjectures.TriangleLogSaving.Gh08.Defs

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace AreaH

open scoped Topology

theorem small : ∀ᶠ x : ℕ in atTop, 100 ≤ x ∧ margin x ≤ 1/100 := by
  have h : Tendsto margin atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 100, h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/100))]
    with x hx he using ⟨hx, he.le⟩

theorem outside {x p : ℕ} {η : ℝ} {hi : Bool} (he : |η| ≤ 1/100)
    (hp : p ∈ layer x (leftE hi + η) (rightE hi - η)) :
    0 < p ∧ lv x p ∈ Set.Icc (3/10:ℝ) (13/25) ∧ lv x p ≤ 1/2 + |η| := by
  obtain ⟨h,ha,hb⟩ := mem_filter.mp hp
  refine ⟨(mem_filter.mp h).2.pos, ?_⟩
  have hh := abs_le.mp he
  have hn := neg_le_abs η
  cases hi <;> norm_num [leftE, rightE, Set.mem_Icc] at ha hb ⊢ <;>
    refine ⟨⟨?_,?_⟩,?_⟩ <;> linarith

theorem inside {x p r : ℕ} {η : ℝ} (he : |η| ≤ 1/100) (hp : 0 < p)
    (ha : lv x p ∈ Set.Icc (3/10:ℝ) (13/25)) (hr : r ∈ splitP x p η) :
    0 < p*r ∧ lv x (p*r)=lv x p+lv x r ∧ lv x (p*r) ≤ 9/10 := by
  obtain ⟨h,_,hb⟩ := mem_filter.mp hr
  have hr' := (mem_filter.mp h).2.pos
  have ht : lv x (p*r)=lv x p+lv x r := by
    unfold lv
    rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity), add_div]
  refine ⟨by positivity, ht, ?_⟩
  obtain ⟨_,htop⟩ := ha
  linarith only [ht,htop,hb,(abs_le.mp he).1]

theorem big_y (c : ℝ) : ∀ᶠ x : ℕ in atTop, ∀ H : ℕ, 0 < H → lv x H ≤ 9/10 →
    c ≤ (x:ℝ)/H := by
  have ht : Tendsto (fun x : ℕ => Real.log x) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, ht.eventually (eventually_ge_atTop (10*Real.log c))]
    with x hx hc H hH hl
  have hx' : (1:ℝ) < x := by exact_mod_cast (by omega : 1 < x)
  rcases le_or_gt c 0 with h|h
  · exact h.trans (by positivity)
  apply (Real.log_le_log_iff h (by positivity)).mp
  rw [Real.log_div (by positivity) (by positivity)]
  change 10*Real.log c ≤ Real.log x at hc
  linarith [(div_le_iff₀ (Real.log_pos hx')).mp hl]

theorem convert_box (x H : ℕ) (hx : 100 ≤ x) (hh : 0 < H) :
    kern x H * (1-lv x H) =
      (8/3)*((box x H).card * (Real.log x / (x:ℝ)) * (Real.log ((x:ℝ)/H) / ((x:ℝ)/H))) := by
  have hx' : (1:ℝ) < x := by exact_mod_cast (by omega : 1 < x)
  have hl := Real.log_pos hx'
  unfold kern rate lv
  rw [Real.log_div (by positivity) (by positivity)]
  field_simp

end AreaH
