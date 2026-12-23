import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/- Mathematics from Ziyu Neroli, The parity of the diameter of unlabelled trees, Dec 2026. -/

open Filter Topology Finset

namespace TreeRatio

theorem mass_bound {q : ℕ → ℝ} {s : ℝ} (hq : ∀ i, 0 ≤ q i)
    (hs : Tendsto (fun n => ∑ i ∈ range n, q i) atTop (𝓝 s)) (k : ℕ) :
    ∑ i ∈ range k, q i ≤ s := by
  apply ge_of_tendsto hs
  filter_upwards [eventually_ge_atTop k] with n hn
  exact sum_le_sum_of_subset_of_nonneg (range_mono hn) fun i _ _ => hq i

theorem renewal {q v : ℕ → ℝ} {s : ℝ}
    (hq : ∀ i, 0 ≤ q i)
    (hs : Tendsto (fun n => ∑ i ∈ range n, q i) atTop (𝓝 s))
    (hlt : s < 1)
    (hv : ∀ n, v n + ∑ i ∈ range n, q i * v (n-(i+1)) = 1) :
    Tendsto v atTop (𝓝 (1/(1+s))) := by
  have hm := mass_bound hq hs
  have h0 : 0 ≤ s := by simpa using hm 0
  let c := 1/(1+s)
  have hc : 0 ≤ c := by unfold c; positivity
  have hc1 : c ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
  have hcs : c + s*c = 1 := by
    unfold c
    have : 0 < 1+s := by linarith
    field_simp
  have hvb (n : ℕ) : 0 ≤ v n ∧ v n ≤ 1 := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have lo : 0 ≤ ∑ i ∈ range n, q i * v (n-(i+1)) := by
        refine sum_nonneg fun i hi => mul_nonneg (hq i) (ih _ ?_).1
        have := mem_range.mp hi
        omega
      have hi : ∑ i ∈ range n, q i * v (n-(i+1)) ≤ ∑ i ∈ range n, q i := by
        refine sum_le_sum fun i hi => mul_le_of_le_one_right (hq i) (ih _ ?_).2
        have := mem_range.mp hi
        omega
      constructor <;> linarith [hv n, hm n]
  let f := fun n => |v n - c|
  let L := limsup f atTop
  have hbound : atTop.IsBoundedUnder (· ≤ ·) f := by
    refine ⟨1, eventually_map.mpr (.of_forall fun n => ?_)⟩
    change |v n - c| ≤ 1
    rw [abs_le]
    constructor <;> linarith [hvb n]
  have hL : 0 ≤ L := le_limsup_of_le hbound fun _ h => by
    obtain ⟨n, hn⟩ := h.exists
    exact (abs_nonneg _).trans hn
  have hzero : L ≤ 0 := by
    by_contra! hp
    let e := (1-s)*L/3
    have he : 0 < e := by unfold e; exact div_pos (mul_pos (by linarith) hp) (by norm_num)
    obtain ⟨K, hK⟩ := (hs.eventually (lt_mem_nhds (show s-e < s by linarith))).exists
    change s-e < ∑ i ∈ range K, q i at hK
    have hlarge : ∀ᶠ n in atTop, f n < L+e :=
      eventually_lt_of_limsup_lt (show L < L+e by linarith) hbound
    have hall : ∀ᶠ n in atTop, ∀ i ∈ range K, f (n-(i+1)) < L+e :=
      (eventually_all_finset _).mpr fun i _ => (tendsto_sub_atTop_nat _).eventually hlarge
    have hlim : L ≤ s*(L+e)+e := by
      apply limsup_le_of_le (isCoboundedUnder_le_of_le _ (fun n => abs_nonneg (v n - c)))
      filter_upwards [hall, eventually_ge_atTop K] with n hn hKn
      let t := fun i => q i * v (n-(i+1))
      have sub : range K ⊆ range n := range_mono hKn
      have hrest : 0 ≤ ∑ i ∈ range n \ range K, t i := by
        exact sum_nonneg fun i _ => mul_nonneg (hq i) (hvb _).1
      have hrest' : ∑ i ∈ range n \ range K, t i ≤ s - ∑ i ∈ range K, q i := by
        rw [le_sub_iff_add_le]
        refine le_trans (b := (∑ i ∈ range n \ range K, q i) + ∑ i ∈ range K, q i)
          (add_le_add_left ?_ _) ?_
        · exact sum_le_sum fun i _ => mul_le_of_le_one_right (hq i) (hvb _).2
        · rw [sum_sdiff sub]
          exact hm n
      have hshort : |(∑ i ∈ range K, t i) - (∑ i ∈ range K, q i)*c| ≤ s*(L+e) := by
        rw [sum_mul, ← sum_sub_distrib]
        refine (abs_sum_le_sum_abs _ _).trans
          (le_trans ?_ (mul_le_mul_of_nonneg_right (hm K) (by linarith : 0 ≤ L+e)))
        rw [sum_mul]
        refine sum_le_sum fun i hi => ?_
        unfold t
        rw [← mul_sub, abs_mul, abs_of_nonneg (hq _)]
        exact mul_le_mul_of_nonneg_left (hn i hi).le (hq i)
      have eq : v n + ((∑ i ∈ range n \ range K, t i) + ∑ i ∈ range K, t i) = 1 := by
        rw [sum_sdiff sub]
        exact hv n
      have low := mul_le_mul_of_nonneg_right (hm K) hc
      have high := mul_le_of_le_one_right (sub_nonneg.mpr (hm K)) hc1
      change |v n - c| ≤ _
      rw [abs_le] at hshort ⊢
      constructor <;> linarith
    have hse := mul_le_of_le_one_left he.le hlt.le
    have heq : 3*e = (1-s)*L := by unfold e; ring
    linarith
  rw [Metric.tendsto_nhds]
  intro e he
  simp only [Real.dist_eq]
  exact eventually_lt_of_limsup_lt (hzero.trans_lt he) hbound

end TreeRatio
