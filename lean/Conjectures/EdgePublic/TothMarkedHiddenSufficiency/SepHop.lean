import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowCouplingPrep

namespace Hide801
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Filter Finset Topology

variable {d l h R K a n : ℕ}

def HopClear (R K : ℕ) (e : Fin h → E d l) (n : ℕ) (w : Fin n → E d l) : Prop :=
  ∀ i, ∀ z : X d l, torusDist d (l+3) (e i).1 z < R →
    hopCount ((List.finRange n).map w) z < K

def hopLoss (d R K : ℕ) (β : ℝ) :=
  ((2 * R + 1 : ℕ) : ℝ) ^ d * Real.exp (2 * (d : ℝ) * β) / (2 : ℝ) ^ K

lemma hop_bad_le (e : Fin h → E d l) (R K : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    seqAvg d l β (fun n w => if HopClear R K e n w then (0:ℝ) else 1) ≤
      (h:ℝ) * hopLoss d R K β := by
  let A (i : Fin h) := univ.filter fun z : X d l => torusDist d (l+3) (e i).1 z ≤ R
  let B := univ.biUnion A
  let f (z : X d l) (n : ℕ) (w : Fin n → E d l) :=
    if K ≤ hopCount ((List.finRange n).map w) z then (1:ℝ) else 0
  have hn (z n w) : 0 ≤ f z n w := by unfold f; split <;> norm_num
  have hb (z n w) : f z n w ≤ 1 := by unfold f; split <;> norm_num
  have hc : (B.card : ℝ) ≤ (h:ℝ) * ((2 * R + 1 : ℕ) : ℝ) ^ d := by
    have h' : B.card ≤ h * (2 * R + 1) ^ d :=
      calc
        _ ≤ ∑ i, (A i).card := card_biUnion_le
        _ ≤ ∑ _i : Fin h, (2 * R + 1) ^ d := sum_le_sum fun i _ => card_dist_le d l R (e i).1
        _ = _ := by simp
    exact_mod_cast h'
  calc
    _ ≤ seqAvg d l β (fun n w => ∑ z ∈ B, f z n w) := by
      refine seqAvg_le_seqAvg d l hβ (B := max 1 (B.card:ℝ)) (by positivity)
        (fun _ _ => by split <;> simp) (fun n w => ?_) (fun n w => ?_)
      · rw [abs_of_nonneg (sum_nonneg fun z _ => hn z n w)]
        exact (sum_le_sum (s := B) (fun z _ => hb z n w)).trans (by simp)
      split
      · exact sum_nonneg fun z _ => hn z n w
      · rename_i hbad
        unfold HopClear at hbad
        push Not at hbad
        obtain ⟨i,z,hz,hk⟩ := hbad
        have hz' : z ∈ B := mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,hz.le⟩⟩
        exact le_trans (by simp [f,hk]) (single_le_sum (fun z _ => hn z n w) hz')
    _ = ∑ z ∈ B, seqAvg d l β (f z) :=
      BoxReconnectQ25.seqAvg_sum β B f zero_le_one fun z _ n w =>
        (abs_of_nonneg (hn z n w)).le.trans (hb z n w)
    _ ≤ ∑ _z ∈ B, Real.exp (2 * (d : ℝ) * β) / (2 : ℝ) ^ K :=
      sum_le_sum fun z _ => prob_hopCount_ge_le hβ z K
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by unfold hopLoss; ring)

lemma hop_edge_iff {e : Fin h → E d l} {w : Fin n → E d l}
    (hfit : 1 + (a+1)*K < R) (hc : HopClear R K e n w) (i : Fin h) :
    isEffEdge d l a (net d l n w) (e i) ↔
      isEffBallList d l a (e i) (subseqIn (edgeBall d l R (e i).1) n w) := by
  have ht := isEffEdge_iff_isEffBallList_of_hopCount (e i) ((List.finRange n).map w) hfit (hc i)
  rw [show (((List.finRange n).map w).map (step d l)).prod = net d l n w by
    unfold net; rw [List.map_map]; rfl] at ht
  exact ht

lemma hop_short {e : Fin h → E d l} {w : Fin n → E d l}
    (hfit : 1 + (a+1)*K < R) (hc : HopClear R K e n w) (i : Fin h)
    (x : X d l) (hx : torusDist d (l+3) (e i).1 x ≤ 1) {s : ℕ} (hs : s ≤ a) :
    torusDist d (l+3) (e i).1 ((net d l n w : X d l → X d l)^[s] x) < R := by
  have ht : ∀ t ≤ s,
      torusDist d (l+3) (e i).1 ((net d l n w : X d l → X d l)^[t] x) ≤ 1 + t*K := by
    intro t hts
    induction t with
    | zero => simpa using hx
    | succ t ih =>
      let z := (net d l n w : X d l → X d l)^[t] x
      have hz : torusDist d (l+3) (e i).1 z ≤ 1+t*K := ih (by omega)
      have hz' := Nat.mul_le_mul_right K (show t ≤ a+1 by omega)
      have hh := hc i z (by omega)
      have hhop : torusDist d (l+3) z (net d l n w z) ≤ hopCount ((List.finRange n).map w) z := by
        simpa only [net,List.map_map,Function.comp_def] using
          torusDist_prod_le_hopCount ((List.finRange n).map w) z
      rw [Function.iterate_succ_apply',Nat.succ_mul]
      exact (torusDist_triangle d (l+3) (e i).1 z (net d l n w z)).trans (by omega)
  exact (ht s le_rfl).trans_lt ((Nat.add_le_add_left
    (Nat.mul_le_mul_right K (show s ≤ a+1 by omega)) 1).trans_lt hfit)

end
end Hide801
