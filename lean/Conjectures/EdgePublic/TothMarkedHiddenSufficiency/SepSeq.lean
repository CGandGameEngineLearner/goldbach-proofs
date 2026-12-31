import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.SepHop
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.MGroup5

namespace Hide801
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Filter Finset Topology Mark783

variable {d l h R K a n k r m : ℕ} {β : ℝ}

lemma sep_seq {R K : ℕ} (hβ : 0 ≤ β) (e : Fin h → E d l)
    (F : Perm (X d l) → ℝ) (G : ∀ n, (Fin n → E d l) → ℝ)
    (Z : Perm (X d l) → ℝ)
    (hf : ∀ σ, |F σ| ≤ 1) (hg : ∀ n w, |G n w| ≤ 1) (hz : ∀ σ, 0 ≤ Z σ)
    (hp : ∀ n w, HopClear R K e n w → |F (net d l n w) - G n w| ≤ Z (net d l n w)) :
    |avg d l β F - seqAvg d l β G| ≤
      2 * ((h:ℝ) * hopLoss d R K β) + avg d l β Z := by
  let P (n : ℕ) (w : Fin n → E d l) := if HopClear R K e n w then (0:ℝ) else 1
  let U (n : ℕ) (w : Fin n → E d l) := 2*P n w + Z (net d l n w)
  let C : ℝ := ∑ σ, Z σ
  have hc : 0 ≤ C := sum_nonneg fun σ _ => hz σ
  have hzc (σ) : Z σ ≤ C := single_le_sum (fun σ _ => hz σ) (mem_univ _)
  have hb (n w) : |2 * P n w| ≤ 2 := by unfold P; split <;> norm_num
  have hu (n w) : |U n w| ≤ 2+C := (abs_add_le _ _).trans
    (add_le_add (hb n w) ((abs_of_nonneg (hz _)).le.trans (hzc _)))
  have hh (n w) : |F (net d l n w) - G n w| ≤ U n w := by
    unfold U P
    split
    · simpa only [mul_zero,zero_add] using hp n w ‹_›
    · rw [mul_one]
      exact (abs_sub _ _).trans (by linarith [hf (net d l n w), hg n w, hz (net d l n w)])
  have hx : |avg d l β F - seqAvg d l β G| ≤ seqAvg d l β U := by
    rw [avg_eq_seqAvg]
    have aux (A B : ∀ n, (Fin n → E d l) → ℝ) (ha : ∀ n w, |A n w| ≤ 1)
        (hb : ∀ n w, |B n w| ≤ 1) (hle : ∀ n w, |A n w-B n w| ≤ U n w) :
        seqAvg d l β A - seqAvg d l β B ≤ seqAvg d l β U := by
      rw [← seqAvg_sub d l β zero_le_one ha hb]
      refine seqAvg_le_seqAvg d l hβ (B := 2+C) (by positivity) (fun n w => ?_)
        hu (fun n w => (le_abs_self _).trans (hle n w))
      exact (hle n w).trans ((le_abs_self _).trans (hu n w))
    apply abs_le.mpr
    refine ⟨?_, aux _ _ (fun _ _ => hf _) hg hh⟩
    have he := aux G (fun n w => F (net d l n w)) hg (fun _ _ => hf _)
      (fun n w => by rw [abs_sub_comm]; exact hh n w)
    linarith only [he]
  refine hx.trans ?_
  unfold U
  rw [seqAvg_add d l β (B := 2+C) (by positivity)
    (fun n w => (hb n w).trans (le_add_of_nonneg_right hc))
    (fun _ _ => (abs_of_nonneg (hz _)).le.trans ((hzc _).trans
      (le_add_of_nonneg_left (by norm_num)))), seqAvg_mul_const, avg_eq_seqAvg d l β Z]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (hop_bad_le e R K hβ) (by norm_num)) _

lemma sep_sat (σ : Perm (X d l)) (T : Fin k → X d l) (hT : Function.Injective T)
    (x : X d l) : segWeightAt σ T hT x ≤ size σ T hT := by
  unfold segWeightAt
  by_cases hx : ∃ j, x ∈ inArc σ T hT j
  · obtain ⟨j,hj⟩ := hx
    rw [sum_eq_single_of_mem j (mem_univ _) (fun i _ hi => ite_eq_right
      (fun h => disjoint_left.mp (inArc_disjoint σ T hT hi) h hj)),ite_eq_left hj]
    exact Real.le_sqrt_of_sq_le (single_le_sum (fun _ _ => sq_nonneg _) (mem_univ j))
  push Not at hx
  simp only [hx, ↓reduceIte, sum_const_zero]
  exact Real.sqrt_nonneg _

lemma sep_fail {root : Fin r → X d l} {σ : Perm (X d l)} {T : Fin (k_param d l) → X d l}
    (hT : Function.Injective T) (ha : a ≤ a_loc l)
    (hn : ⌊(V d l:ℝ) / scale (k_param d l)⌋₊ ≤ n) (hf : ¬ Safe root a σ T) :
    2 ≤ cost root a n m 0 2 (eta_L d l β) β σ T hT := by
  apply le_add_of_nonneg_of_le (add_nonneg (loss_nn le_rfl (by norm_num) _ _ _) (by positivity))
  apply le_mul_of_one_le_right (by norm_num)
  unfold Safe at hf
  rcases not_and_or.mp hf with h|h
  · push Not at h
    obtain ⟨i,t,ht,hit⟩ := h
    have := scale_pos d l
    exact le_add_of_le_of_nonneg (pin_one i (ht.trans ha) hit) (add_nonneg
      (med_nn _ _ _ _) (by unfold maxUncut size; positivity))
  push Not at h
  obtain ⟨i,hi,hc⟩ := h
  exact le_add_of_nonneg_of_le (pin_nn _ _ _) (tail_large hT (scale_pos d l) hn i hi hc)

end
end Hide801
