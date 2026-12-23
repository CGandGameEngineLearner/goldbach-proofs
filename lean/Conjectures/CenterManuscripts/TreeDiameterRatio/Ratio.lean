import Conjectures.CenterManuscripts.TreeDiameterRatio.Counts
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/- Mathematics from Ziyu Neroli, The parity of the diameter of unlabelled trees, Dec 2026. -/

open Filter Topology Finset

namespace TreeRatio

private theorem cancel {x y z u a b t B e : ℝ}
    (hb : 0 < b) (hs : a + b ≤ 1)
    (ht : 0 < t) (hta : t ≤ a) (htb : t ≤ b)
    (hy : |y| ≤ B) (hz : |z| ≤ B) (hu : |u| ≤ B)
    (h : |x + a*y + b*z| ≤ (1-a-b)*B + e)
    (h' : |y + a*z + b*u| ≤ (1-a-b)*B + e) :
    |x| ≤ (1 - 2*t*a)*B + (1+t)*e := by
  have hta' : 0 ≤ a-t := sub_nonneg.mpr hta
  have htb' : 0 ≤ b-t*a := sub_nonneg.mpr
    ((mul_le_of_le_one_right ht.le (by linarith : a ≤ 1)).trans htb)
  have htu : 0 ≤ t*b := mul_nonneg ht.le hb.le
  obtain ⟨h1,h2⟩ := abs_le.mp h
  obtain ⟨h3,h4⟩ := abs_le.mp h'
  obtain ⟨y1,y2⟩ := abs_le.mp hy
  obtain ⟨z1,z2⟩ := abs_le.mp hz
  obtain ⟨u1,u2⟩ := abs_le.mp hu
  rw [abs_le]
  constructor
  · linarith only [h1, mul_le_mul_of_nonneg_left h4 ht.le,
      mul_le_mul_of_nonneg_left y2 hta', mul_le_mul_of_nonneg_left z2 htb',
      mul_le_mul_of_nonneg_left u1 htu]
  · linarith only [h2, mul_le_mul_of_nonneg_left h3 ht.le,
      mul_le_mul_of_nonneg_left y1 hta', mul_le_mul_of_nonneg_left z1 htb',
      mul_le_mul_of_nonneg_left u2 htu]

theorem balance {x : ℕ → ℝ} {a b : ℝ}
    (hx : ∀ n, |x n| ≤ 1) (ha : 0 < a) (hb : 0 < b) (hs : a+b ≤ 1)
    (hr : ∀ B : ℝ, 0 ≤ B → (∀ᶠ n in atTop, |x n| ≤ B) →
      ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop,
        |x n + a*x (n-1) + b*x (n-2)| ≤ (1-a-b)*B + e) :
    Tendsto x atTop (𝓝 0) := by
  let L := limsup (fun n => |x n|) atTop
  have hu : atTop.IsBoundedUnder (· ≤ ·) (fun n => |x n|) :=
    ⟨1, eventually_map.mpr (.of_forall hx)⟩
  have hl : 0 ≤ L := le_limsup_of_le hu fun _ h => by
    obtain ⟨n, hn⟩ := h.exists
    exact (abs_nonneg _).trans hn
  let t := min a b
  have ht : 0 < t := lt_min ha hb
  have hta : t ≤ a := min_le_left _ _
  have htb : t ≤ b := min_le_right _ _
  have hL : L ≤ 0 := by
    by_contra! hpos
    let e := t*a*L/2
    have he : 0 < e := by unfold e; positivity
    have heB : ∀ᶠ n in atTop, |x n| ≤ L+e :=
      (eventually_lt_of_limsup_lt (show L < L+e by linarith) hu).mono fun _ h => h.le
    have h := hr (L+e) (by linarith) heB e he
    have hlim : L ≤ (1 - 2*t*a)*(L+e) + (1+t)*e := by
      apply limsup_le_of_le (isCoboundedUnder_le_of_le _ (fun n => abs_nonneg (x n)))
      filter_upwards [h, (tendsto_sub_atTop_nat 1).eventually h,
        (tendsto_sub_atTop_nat 1).eventually heB, (tendsto_sub_atTop_nat 2).eventually heB,
        (tendsto_sub_atTop_nat 3).eventually heB] with n h0 h1 hy hz hu'
      simp only [Nat.sub_sub] at h1
      exact cancel hb hs ht hta htb hy hz hu' h0 h1
    have hte := mul_le_mul_of_nonneg_right (show t ≤ 1 by linarith) he.le
    have htae := mul_nonneg (mul_nonneg ht.le ha.le) he.le
    have heq : 2*e = t*a*L := by unfold e; ring
    linarith
  rw [Metric.tendsto_nhds]
  intro e he
  simp only [Real.dist_eq, sub_zero]
  exact eventually_lt_of_limsup_lt (hL.trans_lt he) hu

theorem finite_balance {x w : ℕ → ℝ}
    (hx : ∀ n, |x n| ≤ 1) (hw : ∀ i, 0 ≤ w i) (ha : 0 < w 0) (hb : 0 < w 1)
    (hm : ∀ K, (∑ i ∈ range K, w i) ≤ 1)
    (hr : ∀ e : ℝ, 0 < e → ∃ K : ℕ, ∀ᶠ n in atTop,
      |x n + ∑ i ∈ range (K+2), w i * x (n-(i+1))| ≤ e) :
    Tendsto x atTop (𝓝 0) := by
  have hs := hm 2
  rw [sum_range_succ, sum_range_one] at hs
  refine balance hx ha hb hs ?_
  intro B hB heB e he
  obtain ⟨K, hk⟩ := hr e he
  have htail : (∑ i ∈ range K, w (i+1+1)) ≤ 1-w 0-w 1 := by
    have := hm (K+2)
    rw [sum_range_succ', sum_range_succ'] at this
    linarith
  have hall : ∀ᶠ n in atTop, ∀ i ∈ range K, |x (n-(i+1+1+1))| ≤ B :=
    (eventually_all_finset _).mpr fun i _ => (tendsto_sub_atTop_nat _).eventually heB
  filter_upwards [hk, hall] with n hn hv
  rw [sum_range_succ', sum_range_succ'] at hn
  have hu : |∑ i ∈ range K, w (i+1+1) * x (n-(i+1+1+1))| ≤ (1-w 0-w 1)*B := by
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right htail hB))
    rw [sum_mul]
    apply sum_le_sum
    intro i hi
    rw [abs_mul, abs_of_nonneg (hw _)]
    exact mul_le_mul_of_nonneg_left (hv i hi) (hw _)
  rw [abs_le] at hn hu ⊢
  constructor <;> linarith

noncomputable def diff (n : ℕ) : ℝ :=
  ((count n 1 : ℝ) - count n 0) / ((count n 1 : ℝ) + count n 0)

theorem diff_bound (n : ℕ) : |diff n| ≤ 1 := by
  unfold diff
  rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ count n 1 + (count n 0 : ℝ) by positivity)]
  apply div_le_one_of_le₀ _ (by positivity)
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (count n 0),
    Nat.cast_nonneg (α := ℝ) (count n 1)]

theorem ratio_of_diff (hd : Tendsto diff atTop (𝓝 0)) :
    Tendsto (fun n => (count n 0 : ℝ) / count n 1) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hd
  have g := (tendsto_const_nhds (x := (1 : ℝ))).add hd
  have f := h.div g (by norm_num)
  simp only [sub_zero, add_zero, div_one] at f
  apply f.congr'
  filter_upwards [positive] with n hn
  have hb : (0 : ℝ) < count n 1 := by exact_mod_cast hn
  have hs : (0 : ℝ) < (count n 1 : ℝ) + count n 0 := by positivity
  change (1 - diff n) / (1 + diff n) = _
  have hp : 0 < 1 + diff n := by
    unfold diff
    rw [add_comm, ← neg_lt_iff_pos_add, lt_div_iff₀ hs]
    linarith
  unfold diff at *
  rw [div_eq_div_iff hp.ne' hb.ne']
  field_simp
  ring

noncomputable def total (n : ℕ) : ℝ := (count n 1 : ℝ) + count n 0

noncomputable def share (n : ℕ) : ℝ := (count n 1 : ℝ) / total n

theorem total_pos : ∀ᶠ n in atTop, 0 < total n := by
  filter_upwards [positive] with n hn
  unfold total
  positivity

theorem share_bound (n : ℕ) : 0 ≤ share n ∧ share n ≤ 1 := by
  unfold share total
  exact ⟨by positivity, div_le_one_of_le₀ (le_add_of_nonneg_right (by positivity)) (by positivity)⟩

theorem diff_share : ∀ᶠ n in atTop, diff n = 2*share n-1 := by
  filter_upwards [total_pos] with n hn
  change ((count n 1 : ℝ) - count n 0) / total n = 2*((count n 1 : ℝ) / total n)-1
  field_simp
  unfold total
  ring

theorem from_share {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) (ha : 0 < w 0) (hb : 0 < w 1)
    (hm : ∀ K, (∑ i ∈ range K, w i) ≤ 1)
    (hr : ∀ e : ℝ, 0 < e → ∃ K : ℕ, 1-e ≤ ∑ i ∈ range (K+2), w i ∧
      ∀ᶠ n in atTop, |share n + (∑ i ∈ range (K+2), w i * share (n-(i+1))) - 1| ≤ e) :
    Tendsto (fun n => (count n 0 : ℝ) / count n 1) atTop (𝓝 1) := by
  apply ratio_of_diff
  refine finite_balance diff_bound hw ha hb hm ?_
  intro e he
  obtain ⟨K, hK, hk⟩ := hr (e/3) (by positivity)
  refine ⟨K, ?_⟩
  have hall : ∀ᶠ n in atTop, ∀ i ∈ range (K+2), diff (n-(i+1)) = 2*share (n-(i+1))-1 :=
    (eventually_all_finset _).mpr fun i _ => (tendsto_sub_atTop_nat _).eventually diff_share
  filter_upwards [hk, hall, diff_share] with n hn hv hx
  have hsum : (∑ i ∈ range (K+2), w i * diff (n-(i+1))) =
      2 * (∑ i ∈ range (K+2), w i * share (n-(i+1))) - ∑ i ∈ range (K+2), w i := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [hv i hi]
    ring
  rw [hx, hsum, abs_le]
  rw [abs_le] at hn
  have := hm (K+2)
  constructor <;> linarith

end TreeRatio
