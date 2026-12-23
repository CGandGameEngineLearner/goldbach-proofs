import Conjectures.CenterManuscripts.TreeDiameterRatio.Bounds
import Conjectures.CenterManuscripts.TreeDiameterRatio.Ratio
import Conjectures.CenterManuscripts.TreeDiameterRatio.Renewal
import Mathlib.Algebra.BigOperators.Field

/- Mathematics from Ziyu Neroli, The parity of the diameter of unlabelled trees, Dec 2026. -/

open Filter Topology Finset

namespace TreeRatio
noncomputable section

theorem squeeze_share {w : ℕ → ℝ} {A E : ℕ → ℕ → ℝ} {C : ℝ}
    (hw : ∀ i, 0 ≤ w i) (ha : 0 < w 0) (hb : 0 < w 1)
    (hm : Tendsto (fun K => ∑ i ∈ range K, w i) atTop (𝓝 1))
    (hc : 0 ≤ C) (he : ∀ n i, 0 ≤ E n i)
    (hz : Tendsto (fun n => ∑ i ∈ range n, E n i) atTop (𝓝 0))
    (hu : ∀ᶠ n in atTop, ∀ i ∈ range n, A n i ≤ C*w i + E n i)
    (hl : ∀ K, ∀ᶠ n in atTop, share n + ∑ i ∈ range K, A n i ≤ 1)
    (hr : ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, 1 ≤ share n + (∑ i ∈ range n, A n i) + e)
    (hf : ∀ i, Tendsto (fun n => A n i - w i * share (n-(i+1))) atTop (𝓝 0)) :
    Tendsto (fun n => (count n 0 : ℝ) / count n 1) atTop (𝓝 1) := by
  have ht := mass_bound hw hm
  apply from_share hw ha hb ht
  intro e hpos
  have he4 : 0 < e/4 := by linarith
  have hc' : Tendsto (fun K => C*(1-∑ i ∈ range K, w i)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hm)
  obtain ⟨k,hk,hk',h2⟩ := ((hm.eventually (lt_mem_nhds (show 1-e < 1 by linarith))).and
    ((hc'.eventually (gt_mem_nhds he4)).and (eventually_ge_atTop 2))).exists
  obtain ⟨K,rfl⟩ : ∃ K, k = K+2 := ⟨k-2,by omega⟩
  refine ⟨K,le_of_lt hk,?_⟩
  let S := range (K+2)
  have htend : Tendsto (fun n => ∑ i ∈ S, (A n i - w i * share (n-(i+1)))) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum S (fun i _ => hf i)
  filter_upwards [hu,hl (K+2),hr _ he4,hz.eventually (gt_mem_nhds he4),
    (Metric.tendsto_nhds.mp htend) _ he4, eventually_ge_atTop (K+2)] with n hn hl' hr' hz' hf' hK
  have hsub : S ⊆ range n := range_mono hK
  have rem : (∑ i ∈ range n \ S, A n i) ≤ C*(1-∑ i ∈ S, w i) + e/4 := by
    refine le_trans (sum_le_sum fun i hi => hn i (mem_sdiff.mp hi).1) ?_
    rw [sum_add_distrib, ← mul_sum]
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ hc
      rw [le_sub_iff_add_le, sum_sdiff hsub]
      exact ht n
    · exact (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun i _ _ => he n i)).trans hz'.le
  change C*(1-∑ i ∈ S, w i) < e/4 at hk'
  change dist (∑ i ∈ S, (A n i - w i * share (n-(i+1)))) 0 < e/4 at hf'
  rw [sum_sub_distrib,Real.dist_eq,sub_zero,abs_lt] at hf'
  have hsum := sum_sdiff hsub (f := A n)
  change share n + (∑ i ∈ S, A n i) ≤ 1 at hl'
  change |share n + (∑ i ∈ S, w i * share (n-(i+1))) - 1| ≤ e
  rw [abs_le]
  constructor <;> linarith

def weight (ρ : ℝ) (i : ℕ) : ℝ := rn (i+1) * ρ^(i+1)

def raw (H : ℕ → ℕ) (n i : ℕ) : ℝ :=
  (rn (i+1) : ℝ) * longOdd (n-(i+1)) (H n) / total n

theorem raw_lower (H : ℕ → ℕ) (hh : Tendsto H atTop atTop) (K : ℕ) :
    ∀ᶠ n in atTop, share n + ∑ i ∈ range K, raw H n i ≤ 1 := by
  filter_upwards [hh.eventually (eventually_ge_atTop K), eventually_ge_atTop K,
    total_pos] with n hK hn hp
  unfold share raw
  rw [← sum_div, ← add_div, div_le_iff₀ hp, one_mul]
  unfold total
  apply add_le_add_right
  exact_mod_cast lower_count hK hn

theorem raw_upper (H : ℕ → ℕ) (hs : Tendsto (fun n => (small n (H n) : ℝ) / total n)
    atTop (𝓝 0)) (e : ℝ) (he : 0 < e) :
    ∀ᶠ n in atTop, 1 ≤ share n + (∑ i ∈ range n, raw H n i) + e := by
  filter_upwards [hs.eventually (gt_mem_nhds he), total_pos] with n hn hp
  refine le_trans ?_ (add_le_add_right hn.le _)
  unfold share raw
  rw [← sum_div, ← add_div, ← add_div, le_div_iff₀ hp, one_mul, add_assoc]
  unfold total
  apply add_le_add_right
  rw [add_comm]
  exact_mod_cast upper_count n (H n)

theorem raw_shift (H : ℕ → ℕ) (ρ : ℝ) (i : ℕ)
    (hr : Tendsto (fun n => total (n-(i+1))/total n) atTop (𝓝 (ρ^(i+1))))
    (hs : Tendsto (fun n => (small (n-(i+1)) (2*H n) : ℝ) / total n) atTop (𝓝 0)) :
    Tendsto (fun n => raw H n i - weight ρ i * share (n-(i+1))) atTop (𝓝 0) := by
  have ht := (hr.sub_const (ρ^(i+1))).abs.add hs
  have hu := ht.const_mul (rn (i+1) : ℝ)
  simp only [sub_self, abs_zero, zero_add, mul_zero] at hu
  refine Metric.tendsto_nhds.mpr fun e he => ?_
  filter_upwards [hu.eventually (gt_mem_nhds he),total_pos,
    (tendsto_sub_atTop_nat (i+1)).eventually total_pos] with n hn hp hq
  let m := n-(i+1)
  change 0 < total m at hq
  rw [Real.dist_eq,sub_zero]
  refine lt_of_le_of_lt ?_ hn
  have eq : raw H n i - weight ρ i * share m =
      (rn (i+1) : ℝ) * ((total m / total n - ρ^(i+1)) * share m -
        ((count m 1 : ℝ) - longOdd m (H n)) / total n) := by
    change (rn (i+1) : ℝ) * longOdd m (H n) / total n - _ = _
    unfold weight share
    field_simp
    ring
  change |raw H n i - weight ρ i * share m| ≤ _
  rw [eq, abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonneg (share_bound m).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (share_bound m).2
  · have hl : (longOdd m (H n) : ℝ) ≤ count m 1 := by exact_mod_cast long_le m (H n)
    rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hl) hp.le)]
    apply div_le_div_of_nonneg_right _ hp.le
    rw [sub_le_iff_le_add,add_comm]
    exact_mod_cast long_lower m (H n)

theorem rn_pos_of_tree (r : Root) : 0 < rn (order r) := by
  apply Nat.card_pos_iff.mpr
  exact ⟨⟨⟨r,rfl⟩⟩,(finite_order _).to_subtype⟩

theorem ratio_of_estimates {ρ C : ℝ} {H : ℕ → ℕ} {E : ℕ → ℕ → ℝ}
    (hp : 0 < ρ) (hc : 0 ≤ C) (he : ∀ n i, 0 ≤ E n i)
    (hm : Tendsto (fun K => ∑ i ∈ range K, weight ρ i) atTop (𝓝 1))
    (hh : Tendsto H atTop atTop)
    (hr : ∀ k : ℕ, Tendsto (fun n => total (n-k)/total n) atTop (𝓝 (ρ^k)))
    (hs : ∀ k : ℕ, Tendsto (fun n => (small (n-k) (2*H n) : ℝ) / total n) atTop (𝓝 0))
    (hz : Tendsto (fun n => ∑ i ∈ range n, E n i) atTop (𝓝 0))
    (hu : ∀ᶠ n in atTop, ∀ i ∈ range n, raw H n i ≤ C*weight ρ i + E n i) :
    Tendsto (fun n => (count n 0 : ℝ) / count n 1) atTop (𝓝 1) ∧
      (∀ᶠ n in atTop, 0 < count n 1) := by
  have ha := rn_pos_of_tree leaf
  rw [leaf_order] at ha
  have hb := rn_pos_of_tree (sprout leaf leaf)
  rw [sprout_order,leaf_order] at hb
  have hs' : Tendsto (fun n => (small n (H n) : ℝ) / total n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hs 0) ?_ ?_
    · filter_upwards [total_pos] with n hn
      exact div_nonneg (Nat.cast_nonneg _) hn.le
    · filter_upwards [total_pos] with n hn
      apply div_le_div_of_nonneg_right _ hn.le
      rw [Nat.cast_le,Nat.sub_zero]
      have : Finite (rooted n (· ≤ 2*H n)) := (finite_rooted _ _).to_subtype
      exact Nat.card_le_card_of_injective (fun x : rooted n (· ≤ H n) =>
        (⟨x.val,x.property.1,show height x.val ≤ 2*H n by
          have h : height x.val ≤ H n := x.property.2
          omega⟩ : rooted n (· ≤ 2*H n))) (fun _ _ h => Subtype.ext (Subtype.mk.inj h))
  refine ⟨squeeze_share (fun i => by unfold weight; positivity) ?_ ?_ hm hc he hz hu
    (raw_lower H hh) (raw_upper H hs') (fun i => raw_shift H ρ i (hr _) (hs _)), positive⟩
  · unfold weight
    exact mul_pos (by exact_mod_cast ha) (pow_pos hp _)
  · unfold weight
    exact mul_pos (by exact_mod_cast hb) (pow_pos hp _)

end
end TreeRatio
