import Conjectures.EdgePublic.TothConditionalHistoryPath.KBound

namespace Path765
open RefreshPath Finset Filter
open TothMixing (d1)
noncomputable section

def preD (m : ℕ) (x y : Y) := ∑ i ∈ range m, |x i - y i|
def van (m : ℕ) (y : Y) := ∀ i, m ≤ i → y i = 0
def scl (a : ℝ) (y : Y) : Y := fun i => a * y i

lemma sum_preD {x y : Y} (hx : Summable x) (hy : Summable y)
    (hn : ∀ i, 0 ≤ x i) {m : ℕ} (hv : van m y) :
    preD m x y + ∑' i, x (i+m) = d1 x y := by
  have ht : (fun i => |x (i+m) - y (i+m)|) = fun i => x (i+m) := by
    funext i
    rw [hv _ (by omega), sub_zero, abs_of_nonneg (hn _)]
  rw [← ht]
  exact (hx.sub hy).abs.sum_add_tsum_nat_add m

lemma preD_nonneg (m : ℕ) (x y : Y) : 0 ≤ preD m x y :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma preD_mono {m n : ℕ} (h : m ≤ n) (x y : Y) : preD m x y ≤ preD n x y :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => abs_nonneg _)

lemma clip_raw {a : ℝ} {x y : Y} (ha : 0 < a)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (m : ℕ) :
    a * preD m (prob a x) (prob a y) + |remp a x m - remp a y m| ≤ 2 * preD m x y := by
  induction m with
  | zero => simp [preD, remp]
  | succ m ih =>
    have step (z : Y) (hz : 0 ≤ z m) :
        remp a z (m+1) = max 0 (remp a z m - z m) := by
      unfold remp
      rw [sum_range_succ]
      grind
    have hu : a * |prob a x m - prob a y m| +
          |remp a x (m+1) - remp a y (m+1)| ≤
        2 * |x m - y m| + |remp a x m - remp a y m| := by
      rw [step x (hx m), step y (hy m)]
      change a * |min (x m) (remp a x m)/a - min (y m) (remp a y m)/a| + _ ≤ _
      rw [← sub_div,abs_div,abs_of_pos ha,mul_div_cancel₀ _ ha.ne']
      generalize remp a x m = R
      generalize remp a y m = S
      grind
    unfold preD at *
    rw [sum_range_succ,sum_range_succ]
    linarith only [hu,ih]

lemma prob_lip {a : ℝ} {x y : Y} (ha : 0 < a) (ha' : a ≤ 1) (hx : State x) (hy : State y) :
    a * d1 (prob a x) (prob a y) ≤ 2 * d1 x y := by
  have hs := ((prob_state ha ha' hx).2.2.summable.sub (prob_state ha ha' hy).2.2.summable).abs
  have ht := (hx.2.2.summable.sub hy.2.2.summable).abs
  refine le_of_tendsto_of_tendsto' (hs.hasSum.tendsto_sum_nat.const_mul a)
    (ht.hasSum.tendsto_sum_nat.const_mul 2) ?_
  intro m
  exact (le_add_of_nonneg_right (abs_nonneg _)).trans (clip_raw ha hx.2.1 hy.2.1 m)

lemma prob_small {a : ℝ} {x y : Y} (ha : 0 < a) (ha' : a ≤ 1) (hx : State x) (hy : State y)
    {m : ℕ} (hv : van m y) :
    a * d1 (prob a x) y ≤ 2 * preD m x (scl a y) := by
  have hpy : prob a (scl a y) = y := by
    funext i
    have h := mul_le_mul_of_nonneg_left (sum_bound hy.2.1 hy.2.2 (range (i+1))) ha.le
    rw [sum_range_succ,mul_one,mul_add] at h
    unfold prob scl
    rw [← mul_sum, min_eq_left ((show a * y i ≤ a - a * ∑ j ∈ range i, y j by
      linarith).trans (le_max_right _ _)),mul_div_cancel_left₀ _ ha.ne']
  have hsum : ∑ i ∈ range m, y i = 1 := by
    rw [← hy.2.2.tsum_eq]
    exact (tsum_eq_sum fun i hi => hv i (by simpa using hi)).symm
  have hrem : remp a (scl a y) m = 0 := by simp [remp,scl,← mul_sum,hsum]
  have hb := clip_raw ha hx.2.1 (y:=scl a y) (fun i => mul_nonneg ha.le (hy.2.1 i)) m
  rw [hpy,hrem,sub_zero,abs_of_nonneg (show 0 ≤ remp a x m from le_max_left _ _)] at hb
  have hp := prob_state ha ha' hx
  rw [← sum_preD hp.2.2.summable hy.2.2.summable hp.2.1 hv,mul_add]
  have hh := hp.2.2.summable.sum_add_tsum_nat_add m
  rw [hp.2.2.tsum_eq,prob_sum ha hx] at hh
  field_simp [ha.ne'] at hh
  linarith

end
end Path765
