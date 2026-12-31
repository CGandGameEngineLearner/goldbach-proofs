import Conjectures.EdgePublic.TothConditionalHistoryPath.InitialRank
namespace Path765
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Finset Equiv SymSplitMergeArcs

def topK {d l : ℕ} (k : ℕ) (σ : Perm (X d l)) := ∑ i ∈ range k, ranks d l σ i

theorem topBound {d l : ℕ} (k : ℕ) (σ : Perm (X d l)) : |topK k σ| ≤ 1 := by
  have h := (rank_state σ).2
  unfold topK
  rw [abs_of_nonneg (sum_nonneg fun i _ => h.1 i)]
  exact RefreshPath.sum_bound h.1 h.2 _

theorem topCut {d l : ℕ} (k n : ℕ) (σ : Perm (X d l)) :
    topK k σ ≤ (k:ℝ) * ((n:ℝ) / V d l) +
      (1 / (V d l:ℝ)) * ∑ x, if n < len d l σ x then (1:ℝ) else 0 := by
  let f (x : ℝ) := max 0 (x - (n:ℝ) / V d l)
  let m := realSizes σ
  have hv : (0:ℝ) < V d l := Nat.cast_pos.mpr (V_pos d l)
  have hprefix : topK k σ ≤ (k:ℝ)*((n:ℝ)/V d l)+∑ i ∈ range k, f (descRank m i) := by
    unfold topK
    have hr : (k:ℝ)*((n:ℝ)/V d l) = ∑ _i ∈ range k, ((n:ℝ)/V d l) := by
      rw [sum_const,card_range,nsmul_eq_mul]
    rw [hr, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [ranksReal]
    dsimp only [f,m]
    linarith [le_max_right 0 (descRank (realSizes σ) i - (n:ℝ) / V d l)]
  refine hprefix.trans (add_le_add le_rfl ?_)
  have hle : ∑ i ∈ range k, f (descRank m i) ≤ (m.map f).sum := by
    rw [← descSum]
    refine le_of_eq_of_le (a := ∑ i ∈ range k, f (descRank m i))
      (b := ∑ i ∈ range (min k m.card), f (descRank m i)) ?_ ?_
    · symm
      refine sum_subset (range_mono (min_le_left _ _)) fun i hi hni => ?_
      have hwi : m.card ≤ i := by simp only [mem_range] at hi hni; omega
      have hr : descRank m i = 0 := by
        unfold descRank
        rw [List.getD_eq_default _ _ (by simpa using hwi)]
      rw [hr]
      exact max_eq_left (sub_nonpos.mpr (by positivity))
    · exact sum_le_sum_of_subset_of_nonneg (range_mono (min_le_right _ _))
        fun i _ _ => le_max_left _ _
  refine hle.trans ?_
  have hc := cycleSumReal σ (fun j => if n < j then (1:ℝ) else 0)
  rw [← hc,mul_sum]
  dsimp only [m, realSizes]
  rw [Multiset.map_map]
  change ∑ C ∈ cyclesOfX σ, f ((C.card:ℝ)/V d l) ≤ _
  refine sum_le_sum fun C _ => ?_
  dsimp only [f]
  split_ifs with hn
  · apply max_le (by positivity)
    rw [mul_one, one_div_mul_eq_div]
    exact sub_le_self _ (by positivity)
  rw [mul_zero, mul_zero]
  exact max_le le_rfl (sub_nonpos.mpr
    (div_le_div_of_nonneg_right (by exact_mod_cast not_lt.mp hn) hv.le))

theorem topAvg {d l : ℕ} (k n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    avg d l a (topK k) ≤ (k:ℝ) * ((n:ℝ) / V d l) + pLong d l n a := by
  have hpt (x : X d l) : avg d l a (fun σ => if n < len d l σ x then (1:ℝ) else 0) =
      pLong d l n a := by
    unfold pLong
    rw [← avg_translate d l a x (fun σ => if n < len d l σ x then (1:ℝ) else 0)]
    congr 1
    ext σ
    have h := len_conj d l σ (Equiv.addRight x) 0
    simp only [Equiv.coe_addRight,zero_add] at h
    rw [h]
  have hv : (0:ℝ) < V d l := Nat.cast_pos.mpr (V_pos d l)
  have H := avg_mono d l a ha _ _ (topCut (d:=d) (l:=l) k n)
  rw [avg_add, avg_const, avg_mul_const, avg_sum] at H
  simp_rw [hpt] at H
  rwa [sum_const, card_univ, card_X, nsmul_eq_mul, ← mul_assoc,
    one_div_mul_cancel hv.ne', one_mul] at H

theorem budgetTop {d l : ℕ} (hd : 3 ≤ d) {k : ℕ} (hk : 16 ≤ k)
    (hs : Real.sqrt (k:ℝ) ≤ (Z_fn (V d l:ℝ)) ^ (chi_exp d)) :
    (k:ℝ) * ((Nat.floor (Real.sqrt (V d l:ℝ)):ℝ) / V d l) ≤
      11 / Real.sqrt (k:ℝ) := by
  let v : ℝ := V d l
  have hv : 1 ≤ v := by dsimp only [v];exact_mod_cast (show 1 ≤ V d l from V_pos d l)
  have hv0 : 0 < v := by linarith
  have hk16 : (16:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  have hsk : 1 < Real.sqrt (k:ℝ) := by
    nlinarith [Real.sq_sqrt hk0.le, Real.sqrt_nonneg (k:ℝ)]
  have hχ : chi_exp d ≤ 1/2 := by
    unfold chi_exp
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hz : 1 ≤ Z_fn v := by
    by_contra! h
    exact (not_lt.mpr ((Real.rpow_le_one (Z_fn_pos hv0.le).le h.le
      (chi_exp_pos hd).le))) (hsk.trans_le hs)
  have hkl : (k:ℝ) ≤ Real.log (Real.exp 1 + v) := by
    have H := hs.trans (Real.rpow_le_rpow_of_exponent_le hz hχ)
    rw [← Real.sqrt_eq_rpow] at H
    exact (Real.sqrt_le_sqrt_iff (by linarith : 0 ≤ Z_fn v)).mp H |>.trans (Z_fn_le_log hv0.le)
  have hk3 : (k:ℝ)^3 ≤ 108*v := by
    have h := log_le_rpow_div (x := Real.exp 1 + v) (by positivity)
      (by norm_num : (0:ℝ) < 1/3)
    refine (pow_le_pow_left₀ hk0.le (hkl.trans h) 3).trans ?_
    rw [div_pow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ Real.exp 1 + v)]
    norm_num
    linarith [Real.exp_one_lt_d9]
  have hprod : (k:ℝ) * Real.sqrt (k:ℝ) ≤ 11 * Real.sqrt v := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt hk0.le, Real.sq_sqrt hv0.le]
    linarith
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (Nat.floor_le (Real.sqrt_nonneg v)) hv0.le) hk0.le).trans ?_
  rw [← mul_div_assoc, div_le_div_iff₀ hv0 (Real.sqrt_pos.mpr hk0)]
  nlinarith [mul_le_mul_of_nonneg_right hprod (Real.sqrt_nonneg v), Real.sq_sqrt hv0.le]

end
end Path765
