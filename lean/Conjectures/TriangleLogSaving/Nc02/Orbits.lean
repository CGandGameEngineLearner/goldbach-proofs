import Mathlib
import Conjectures.TriangleLogSaving.Nc02.Detector

namespace MenuRank
open Finset Extra LiftGraph LiftFrame
open OnePoint (moving bounded)
open ProjectionRows (eye six nine)
open JRSeven (D)
open PrefixRank (supp)
noncomputable section
open scoped Classical
variable {e : ℕ} {m d : ℕ → ℝ}

lemma orthogonal (q : Fin 9) (h : eye (pick q).x d = 0) (p : Fin 5) :
    ∑ i ∈ I, (column5 q i p : ℝ) * OnePoint.val d i = 0 := by
  by_cases f : p = 4
  · subst p
    have hp := ProjectionRows.eval_probe (pick_mem q) d
    rw [h,mul_zero] at hp
    change ∑ i ∈ range (175+1), ((pick q).val i:ℝ) * OnePoint.val d i = 0
    rw [sum_range_succ, (show OnePoint.val d 175 = 0 by simp [OnePoint.val]),mul_zero,add_zero]
    refine Eq.trans (sum_congr rfl fun i hi => ?_) hp
    rw [OnePoint.val,ite_eq_right (mem_range.mp hi).ne]
  have eq (i) : column5 q i p = vec i p := by
    fin_cases p <;> simp [column5] at *
  simp_rw [eq]
  exact OnePoint.earlier d p f

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem four (h : Data e m d) {i j k l : ℕ}
    (ij : i < j) (jk : j < k) (kl : k < l)
    (shape : moving e d = {i,j,k,l}) (q : Fin 9)
    (valid : 0 < (Balance.ticket i j k l).1) :
    eye (pick q).x d ≠ 0 := by
  intro hz
  have he : e ∈ I := mem_range.mpr (show e < 176 from h.valid.trans (by decide))
  have out : e ∉ moving e d := fun a => (OnePoint.mv a).2.1 rfl
  have hl : l < 175 := by
    obtain ⟨hi,_,ne,_⟩ := OnePoint.mv (show l ∈ moving e d by rw [shape];simp)
    have : l < 176 := mem_range.mp hi
    omega
  have nz : OnePoint.val d i ≠ 0 :=
    (mem_filter.mp (show i ∈ moving e d by rw [shape];simp)).2
  have ok := verified (i := i) (j := j) (k := k) (l := l)
    (by omega) (by omega) (by omega) hl valid q
  have rk : vol (column5 q i) (column5 q j) (column5 q k) (column5 q l)
      (column5 q e) ≠ 0 := by
    apply rule ok h.valid
    rw [shape] at out
    have := h.valid
    simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,
      decide_eq_true_eq,pos,mem_insert,mem_singleton] at out ⊢
    omega
  apply nz
  refine (independent rk (x := OnePoint.val d i) (y := OnePoint.val d j) (z := OnePoint.val d k)
    (t := OnePoint.val d l) (u := OnePoint.val d e) ?_).1
  intro p
  have eq : ∑ a ∈ insert e (moving e d), (column5 q a p : ℝ) * OnePoint.val d a = 0 := by
    refine Eq.trans (sum_subset (insert_subset he (bounded e d)) ?_) (orthogonal q hz p)
    intro a ha off
    have z : OnePoint.val d a = 0 := by
      by_contra z
      have ne : a ≠ e := fun r => off (mem_insert.mpr (.inl r))
      exact off (mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨ne,ha⟩,z⟩))
    rw [z,mul_zero]
  rw [sum_insert out,shape,sum_insert (by simp;omega),sum_insert (by simp;omega),
    sum_insert (by simp;omega),sum_singleton] at eq
  linear_combination eq


lemma orbits (h : Data e m d) (hn : Distinct d) :
    (∀ x ∈ six, eye x d ≠ 0) ∨ (∀ x ∈ nine, eye x d ≠ 0) := by
  by_cases small : (moving e d).card ≤ 3
  · rw [erase_eq] at small
    obtain ⟨_,hs⟩ := PrefixRank.winner PrefixRank.certified (original h) (LiftFrame.nonempty hn) small
    have move : score d 60 ≠ 0 := (mem_filter.mp (show 60 ∈ supp d by rw [hs];decide)).2
    have a : SingletonCuts.Z.filter (fun x => eye x d ≠ 0) = six :=
      ProjectionRows.predict (i := 60) (j := 121) (k := 143) (l := 0) (d := d)
        ⟨⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,
          by decide,by decide,by decide⟩,by decide,by decide,by decide,by decide⟩
        (by rw [hs];decide) move ProjectionRows.initial_cert.1
    exact .inl (fun x hx => (mem_filter.mp (a.symm ▸ hx :
      x ∈ SingletonCuts.Z.filter (fun y => eye y d ≠ 0))).2)
  have fam := representative h hn (untied h hn)
  have sub : moving e d ⊆ range PrefixRank.N := by
    rw [erase_eq]
    exact (erase_subset ..).trans (filter_subset ..)
  have graph (i) (hi : i ∈ moving e d) (j) (hj : j ∈ moving e d) (lt : i < j) :
      adjacent i j = true := by
    obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp (fam.hits i hi j hj)
    exact decide_eq_true ⟨lt,fun eq => lt.ne (fam.sep hi hj eq),PrefixRank.by_common hx hy⟩
  have size : 4 ≤ (moving e d).card := by omega
  obtain ⟨i,j,k,l,ij,jk,kl,shape,res⟩ := four_rows sub graph size
  unfold cert at res
  rcases Bool.or_eq_true_iff.mp res with ok|bad
  · right
    intro x hx
    obtain ⟨q,rfl⟩ := MenuRank.cover x hx
    exact four h ij jk kl shape q (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2 :
      Balance.valid (Balance.ticket i j k l) {i,j,k,l}).1
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp bad
  exact (exclude h size ij jk kl shape (by rw [shape];exact of_decide_eq_true a) b).elim

end
end MenuRank
