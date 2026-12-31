import Conjectures.EdgePublic.TothHiddenClockThreshold.MarkLimits
import Conjectures.EdgePublic.TothHiddenClockThreshold.MarkSafe
namespace Mark783
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Filter Finset Topology

variable {d l r k : ℕ} {β η : ℝ}

def med (root : Fin r → X d l) (s m : ℕ) (σ : Perm (X d l)) :=
  ∑ i : Fin r, ∑ j : Fin r,
    if hasFirstHit d l σ (root i) (root j) s m then (1:ℝ) else 0

lemma med_nn (root : Fin r → X d l) (s m : ℕ) (σ : Perm (X d l)) :
    0 ≤ med root s m σ := by
  unfold med
  exact sum_nonneg fun i _ => sum_nonneg fun j _ => by split <;> norm_num

lemma med_one {root : Fin r → X d l} {s m : ℕ} {σ : Perm (X d l)}
    (i : Fin r) (hs : s < gap root σ i) (hm : gap root σ i ≤ m) :
    1 ≤ med root s m σ := by
  obtain ⟨-, -, ⟨j,hj⟩,hmin⟩ := gap_spec root σ i
  have h : hasFirstHit d l σ (root i) (root j) s m :=
    ⟨_,hs.le,hm,hj,fun t ht ht' => hmin t ht ht' j⟩
  unfold med
  refine le_trans ?_ (single_le_sum (fun a _ => sum_nonneg fun b _ => by positivity) (mem_univ i))
  refine le_trans ?_ (single_le_sum (fun a _ => by positivity) (mem_univ j))
  rw [ite_eq_left h]

lemma med_zero (h : HitSmall d β) (root : ∀ l, Fin r → X d l)
    {s m : ℕ → ℕ} (hs : Tendsto s atTop atTop) (hle : ∀ l, s l ≤ m l)
    (hm : Tendsto (fun l => (m l:ℝ) / V d l) atTop (𝓝 0)) :
    Tendsto (fun l => avg d l β (med (root l) (s l) (m l))) atTop (𝓝 0) := by
  unfold med
  simp only [avg_sum]
  have hx (i j : Fin r) := h s m hs hle hm (fun l => root l i) (fun l => root l j)
  simpa only [sum_const_zero] using tendsto_finsetSum univ
    (fun i _ => tendsto_finsetSum univ fun j _ => hx i j)

lemma floor_ratio {b : ℕ → ℝ} (hb : ∀ l, 0 < b l) (hb' : Tendsto b atTop atTop) (d : ℕ) :
    Tendsto (fun l => (⌊(V d l:ℝ) / b l⌋₊:ℝ) / V d l) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hb') (fun l => by positivity) ?_
  intro l
  rw [div_le_iff₀ (volP d l), div_mul_eq_mul_div, one_mul]
  exact Nat.floor_le (div_nonneg (volP d l).le (hb l).le)

lemma eta_zero (hd : 3 ≤ d) (h : HitSmall d β)
    (hη : Tendsto (fun l => avg d l β
      (fun σ => if l+3 ≤ len d l σ 0 then (1:ℝ) else 0)) atTop (𝓝 η)) :
    Tendsto (fun l => eta_L d l β) atTop (𝓝 η) := by
  let m (l : ℕ) := ⌊Real.sqrt (V d l:ℝ)⌋₊
  have hle (l : ℕ) : l+3 ≤ m l := by
    apply Nat.le_floor
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast (Nat.pow_le_pow_right (show 0 < l+3 by omega) (by omega : 2 ≤ d))
  have hm : Tendsto (fun l => (m l:ℝ)/V d l) atTop (𝓝 0) := by
    have hh := floor_ratio (fun l => Real.sqrt_pos.mpr (volP d l))
      (Real.tendsto_sqrt_atTop.comp (volInf hd)) d
    apply hh.congr
    intro l
    have ht := Real.sqrt_pos.mpr (volP d l)
    have he : (V d l:ℝ) / Real.sqrt (V d l:ℝ) = Real.sqrt (V d l:ℝ) :=
      (div_eq_iff ht.ne').mpr (Real.mul_self_sqrt (volP d l).le).symm
    change (⌊(V d l:ℝ) / Real.sqrt (V d l:ℝ)⌋₊:ℝ) / V d l = _
    rw [he]
  have ht := h (fun l => l+3) m (tendsto_add_atTop_nat 3) hle hm (fun _ => 0) (fun _ => 0)
  have hh := hη.sub ht
  rw [sub_zero] at hh
  apply hh.congr
  intro l
  unfold eta_L pLong
  rw [← avg_sub]
  congr 1
  funext σ
  rw [hasFirstHit_self_iff _ _ (by omega)]
  have hml := hle l
  unfold m at hml ⊢
  split_ifs <;> first | (norm_num; done) | (exfalso; omega)

end
end Mark783
