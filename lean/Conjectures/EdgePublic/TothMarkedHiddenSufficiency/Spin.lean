import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.Rot
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.InsLaw

namespace Hide801
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Filter Finset Topology

variable {d l : ℕ} {β s : ℝ} {L : Bells d l}
def spin (β s : ℝ) (L : Bells d l) : Bells d l :=
  ((L.filter (fun p => decide (s < p.2))) ++
    (L.filter (fun p => decide (p.2 ≤ s)))).map (fun p => (p.1,rot β s p.2))

private lemma spin_split (s : ℝ) (hL : valid β L) :
    L = L.filter (fun p => decide (p.2 ≤ s)) ++ L.filter (fun p => decide (s < p.2)) := by
  induction L with
  | nil => simp
  | cons p L ih =>
    obtain ⟨hp,hl⟩ := List.pairwise_cons.mp hL.2
    by_cases hs : p.2 ≤ s
    · have he := ih ⟨fun _ h => hL.1 _ (List.mem_cons_of_mem _ h),hl⟩
      simpa only [List.filter_cons,decide_eq_true hs,decide_eq_false (not_lt.mpr hs),
        Bool.false_eq_true, ↓reduceIte, List.cons_append,List.cons.injEq,true_and] using he
    · have hgt (q) (hq : q ∈ L) := (lt_of_not_ge hs).trans (hp q hq)
      have h1 : L.filter (fun p => decide (p.2 ≤ s)) = [] :=
        List.filter_eq_nil_iff.mpr fun q hq h => (not_le.mpr (hgt q hq)) (of_decide_eq_true h)
      have h2 : L.filter (fun p => decide (s < p.2)) = L :=
        List.filter_eq_self.mpr fun q hq => decide_eq_true (hgt q hq)
      simp [hs,lt_of_not_ge hs,h1,h2]

lemma spin_valid (hs : 0 ≤ s) (hs' : s ≤ β) (hL : valid β L) :
    valid β (spin β s L) := by
  constructor
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    apply rot_mem hs hs' (hL.1 q _)
    rcases List.mem_append.mp hq with h|h <;> exact (List.mem_filter.mp h).1
  unfold spin
  rw [List.pairwise_map,List.pairwise_append]
  refine ⟨?_,?_,?_⟩
  · refine List.Pairwise.imp_of_mem ?_ (hL.2.filter _)
    intro x y hx hy h
    have hx' := of_decide_eq_true (List.mem_filter.mp hx).2
    have hy' := of_decide_eq_true (List.mem_filter.mp hy).2
    simpa only [rot,hx',hy',↓reduceIte,sub_lt_sub_iff_right] using h
  · refine List.Pairwise.imp_of_mem ?_ (hL.2.filter _)
    intro x y hx hy h
    have hx' := of_decide_eq_true (List.mem_filter.mp hx).2
    have hy' := of_decide_eq_true (List.mem_filter.mp hy).2
    simpa only [rot,not_lt.mpr hx',not_lt.mpr hy',↓reduceIte,sub_lt_sub_iff_right,add_lt_add_iff_right] using h
  · intro x hx y hy
    obtain ⟨hxl,hx'⟩ := List.mem_filter.mp hx
    obtain ⟨hyl,hy'⟩ := List.mem_filter.mp hy
    have hxt := (hL.1 x hxl).2
    have hyt := (hL.1 y hyl).1
    simp only [rot,of_decide_eq_true hx',not_lt.mpr (of_decide_eq_true hy'),↓reduceIte]
    linarith

lemma spin_cnt (s : ℝ) (hL : valid β L) (z : E d l) (A : Set ℝ) :
    cnt (spin β s L) z A = cnt L z (Set.Ioc 0 β ∩ rot β s ⁻¹' A) := by
  let u (p : E d l × ℝ) := decide (p.1 = z ∧ rot β s p.2 ∈ A)
  have he : cnt L z (Set.Ioc 0 β ∩ rot β s ⁻¹' A) = (L.filter u).length := by
    unfold cnt
    congr 1
    apply List.filter_congr
    intro p hp
    simp only [Set.mem_inter_iff,Set.mem_preimage,hL.1 _ hp,true_and,u]
  rw [he]
  unfold spin cnt
  rw [List.filter_map,List.length_map,List.filter_append,List.length_append]
  conv_rhs => rw [spin_split s hL,List.filter_append,List.length_append,add_comm]
  rfl

lemma spin_ranks (s : ℝ) (hL : valid β L) :
    ranks d l (term (spin β s L)) = ranks d l (term L) := by
  unfold term spin
  conv_rhs => rw [spin_split s hL]
  simp only [List.map_map, Function.comp_def, List.map_append, List.reverse_append, List.prod_append]
  exact ranks_mul_comm _ _ _ _

end
end Hide801
