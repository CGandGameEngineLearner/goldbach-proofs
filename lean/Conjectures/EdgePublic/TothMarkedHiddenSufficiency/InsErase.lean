import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.InsLaw
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowGoodEventQ31

namespace Hide801
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel BallDecouplingQ31 WindowCouplingQ31
open MeasureTheory Filter Topology Finset Equiv
open scoped Classical
noncomputable section


variable {d l : ℕ} {W : Type} {β r : ℝ}
open WindowGoodEventQ31

def starEdges (z : E d l) : Finset (E d l) :=
  (univ.filter fun e => edgeTouches z.1 e = true) ∪
    (univ.filter fun e => edgeTouches (edgeEnd2 z) e = true)

lemma star_card (z : E d l) : (starEdges z).card ≤ 4*d := by
  unfold starEdges
  exact (card_union_le _ _).trans ((Nat.add_le_add
    (card_edgeTouches_le _) (card_edgeTouches_le _)).trans (by omega))

lemma star_comm {z u : E d l} (hu : u ∉ starEdges z) :
    step d l z * step d l u = step d l u * step d l z := by
  simp only [starEdges,mem_union,mem_filter,mem_univ,true_and,edgeTouches,
    decide_eq_true_eq,not_or] at hu
  exact step_comm_of_disj_ends hu.1.1 hu.1.2 hu.2.1 hu.2.2

def dropSet (z : E d l) (C : Set ℝ) (u : E d l) :=
  if u = z then C else ∅

def trim (z : E d l) (C : Set ℝ) (L : Bells d l) : Bells d l :=
  L.filter (fun p => decide ¬ (p.1 = z ∧ p.2 ∈ C))

lemma trim_valid (z : E d l) (C : Set ℝ) {L : Bells d l} (h : valid β L) :
    valid β (trim z C L) :=
  ⟨fun p hp => h.1 p (List.mem_filter.mp hp).1,h.2.filter _⟩

lemma trim_cnt (z : E d l) (C : Set ℝ) (L : Bells d l) (u : E d l) (A : Set ℝ) :
    cnt (trim z C L) u A = cnt L u (A \ dropSet z C u) := by
  unfold cnt trim
  rw [List.filter_filter]
  apply congrArg List.length
  apply congrArg (fun f => L.filter f)
  funext p
  by_cases h : p.1 = u
  · by_cases hu : u = z <;> simp [h,dropSet,hu]
  · simp [h]

lemma cnt_zero {L : Bells d l} {z : E d l} {C : Set ℝ} :
    cnt L z C = 0 ↔ ∀ p ∈ L, ¬(p.1 = z ∧ p.2 ∈ C) := by
  simp [cnt,List.filter_eq_nil_iff]

lemma cnt_cons (p : E d l × ℝ) (L : Bells d l) (z : E d l) (C : Set ℝ) :
    cnt (p::L) z C = if p.1 = z ∧ p.2 ∈ C then cnt L z C + 1 else cnt L z C := by
  split <;> rename_i h <;> simp [cnt,h]

lemma term_cons (p : E d l × ℝ) (L : Bells d l) :
    term (p::L) = term L * step d l p.1 := by simp [term]

lemma trim_zero {L : Bells d l} {z : E d l} {C : Set ℝ} (hc : cnt L z C = 0) :
    trim z C L = L := by
  unfold trim
  exact List.filter_eq_self.mpr fun p hp => decide_eq_true (cnt_zero.mp hc p hp)

def quiet (z : E d l) (r : ℝ) (C : Set ℝ) (L : Bells d l) :=
  ∀ u ∈ starEdges z, cnt L u (Set.Ioc 0 r \ dropSet z C u) = 0

lemma trim_one {z : E d l} {C : Set ℝ} (hC : C ⊆ Set.Ioc 0 r) {L : Bells d l}
    (hL : valid β L) (hq : quiet z r C L) (hc : cnt L z C = 1) :
    term L = term (trim z C L) * step d l z := by
  induction L with
  | nil => simp [cnt] at hc
  | cons p L ih =>
    have hV : valid β L := ⟨fun q h => hL.1 q (List.mem_cons_of_mem _ h),
      (List.pairwise_cons.mp hL.2).2⟩
    rw [cnt_cons] at hc
    split at hc
    next h =>
      have htr : trim z C (p::L) = L := by
        have ht : trim z C (p::L) = trim z C L := by simp [trim,h]
        exact ht.trans (trim_zero (by omega))
      rw [term_cons,htr,h.1]
    next h =>
      have hq' : quiet z r C L := by
        intro u hu
        have hx := hq u hu
        rw [cnt_cons] at hx
        split at hx <;> omega
      have hp : p.1 ∉ starEdges z := by
        intro hu
        have hn : ¬cnt L z C = 0 := by omega
        rw [cnt_zero] at hn
        push Not at hn
        obtain ⟨q,hqL,_,hqC⟩ := hn
        have ht := (List.pairwise_cons.mp hL.2).1 q hqL
        have hpr : p.2 ∈ Set.Ioc 0 r :=
          ⟨(hL.1 p (List.mem_cons_self ..)).1,ht.le.trans (hC hqC).2⟩
        have hpC : p.2 ∉ dropSet z C p.1 := by
          by_cases he : p.1 = z
          · simpa [dropSet,he] using (show p.2 ∉ C from fun hh => h ⟨he,hh⟩)
          · simp [dropSet,he]
        exact cnt_zero.mp (hq _ hu) p (List.mem_cons_self ..) ⟨rfl,hpr,hpC⟩
      have htr : trim z C (p::L) = p::trim z C L := by
        unfold trim
        exact List.filter_cons_of_pos (decide_eq_true h)
      rw [term_cons,htr,term_cons,ih hV hq' hc,mul_assoc,star_comm hp,mul_assoc]

variable [MeasurableSpace W]

lemma dropSet_meas {C : Set ℝ} (hC : MeasurableSet C) (z u : E d l) :
    MeasurableSet (dropSet z C u) := by
  unfold dropSet
  split <;> simp [hC]

lemma trim_read {L : W → Bells d l} (hm : Readable L) {C : Set ℝ} (hC : MeasurableSet C)
    (z : E d l) : Readable (fun w => trim z C (L w)) := by
  intro u A hA
  simp only [trim_cnt]
  exact hm _ _ (hA.diff (dropSet_meas hC z u))

end
end Hide801
