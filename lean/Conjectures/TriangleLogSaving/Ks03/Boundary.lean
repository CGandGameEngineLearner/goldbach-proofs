import Mathlib
import Conjectures.TriangleLogSaving.Ks03.Graph
import Conjectures.TriangleLogSaving.Ks03.Closure
import Conjectures.TriangleLogSaving.Ks03.Nested

namespace LiftFrame
open Finset Extra LiftGraph
open JRSeven (D)
open OnePoint (moving bounded val)
open InteriorRank (checkRow joined5 column5 last5 probe rule row_relation carry)
noncomputable section
open scoped Classical
variable {e : ℕ} {m d : ℕ → ℝ}

lemma incidence (G : Finset ℕ) (m : ℕ → ℝ) :
    (∑ x ∈ D,(countHits G x:ℝ) * m x) = ∑ i ∈ G, ∑ x ∈ R i,m x := by
  simp only [R,sum_filter]
  rw [sum_comm (s := G) (t := D)]
  refine sum_congr rfl fun x _ => ?_
  change _ = ∑ i ∈ G, if (rb i).testBit x then m x else 0
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rfl

set_option maxRecDepth 12288 in
lemma boundary (h : Data e m d) (size : 4 ≤ (moving e d).card)
    (bad : thin (moving e d)) : d 15 = 0 := by
  let G := moving e d
  have pos : 15 ∈ D := by decide
  by_contra nz
  have hy : 0 < m 15 := (mem_filter.mp (h.liveD (mem_filter.mpr ⟨pos,nz⟩))).2
  have lt : (∑ x ∈ D, (countHits G x : ℝ)*m x) < ∑ x ∈ D, 2*m x :=
    sum_lt_sum (fun x hx => mul_le_mul_of_nonneg_right (by exact_mod_cast bad.2 x hx)
      (h.mass.nn x hx)) ⟨15,pos,mul_lt_mul_of_pos_right (by exact_mod_cast bad.1) hy⟩
  have eq : 2 * (∑ x ∈ D,(countHits G x : ℝ) * m x) =
      (G.card:ℝ) * ∑ x ∈ D,m x := by
    rw [incidence,mul_sum]
    refine Eq.trans (sum_congr rfl (g := fun _ => ∑ x ∈ D,m x) (fun i hi => h.halves i hi)) ?_
    rw [sum_const,nsmul_eq_mul]
  have ge := mul_le_mul_of_nonneg_right (show (4:ℝ) ≤ G.card by exact_mod_cast size)
    (mass_pos h.mass).le
  rw [← mul_sum] at lt
  linarith only [eq,lt,ge]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
lemma exclude (h : Data e m d) (size : 4 ≤ (moving e d).card)
    {i j k l : ℕ} (ij : i < j) (jk : j < k) (kl : k < l)
    (shape : moving e d = {i,j,k,l}) (bad : thin (moving e d))
    (ok : checkRow i j k l false false false 11 = true) : False := by
  have hz : carry 11 d := .inr (boundary h size bad)
  have he : e ∈ I := mem_range.mpr (show e < 176 from h.valid.trans (by decide))
  have out : e ∉ moving e d := fun a => (OnePoint.mv a).2.1 rfl
  have hl : l < 175 := by
    obtain ⟨hi,_,ne,_⟩ := OnePoint.mv (show l ∈ moving e d by rw [shape];simp)
    have : l < 176 := mem_range.mp hi
    omega
  have nz : (OnePoint.val d i) ≠ 0 :=
    (mem_filter.mp (show i ∈ moving e d by rw [shape];simp)).2
  have rk : vol (column5 11 i) (column5 11 j) (column5 11 k) (column5 11 l)
      (column5 11 e) ≠ 0 := by
    have b := rule ok h.valid (by
      have ne : pos 175 ≠ pos e := by unfold pos; have := h.valid; omega
      have o : e ∉ bundle i false ∪ bundle j false ∪ bundle k false ∪ stub l := by
        rw [shape] at out
        simp [bundle,stub,show l ≠ 176 by omega] at *
        tauto
      simpa only [Nat.testBit_or,Bool.or_eq_true,token_ok,seal_ok,Nat.testBit_two_pow,
        decide_eq_true_eq,ne,or_false,mem_union] using o)
    simpa only [vol,joined5,last5,ite_eq_right (by omega : l ≠ 176),Bool.false_eq_true,↓reduceIte]
      using b
  apply nz
  refine (independent rk (x := OnePoint.val d i) (y := OnePoint.val d j) (z := OnePoint.val d k)
    (t := OnePoint.val d l) (u := OnePoint.val d e) ?_).1
  intro p
  have eq : ∑ a ∈ insert e (moving e d), (column5 11 a p : ℝ) * OnePoint.val d a = 0 := by
    refine Eq.trans (sum_subset (insert_subset he (bounded e d)) ?_) (row_relation hz p)
    intro a ha off
    have z : OnePoint.val d a = 0 := by
      by_contra z
      have ne : a ≠ e := fun r => off (mem_insert.mpr (.inl r))
      exact off (mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨ne,ha⟩,z⟩))
    rw [z,mul_zero]
  rw [sum_insert out,shape,sum_insert (by simp;omega),sum_insert (by simp;omega),
    sum_insert (by simp;omega),sum_singleton] at eq
  linear_combination eq

lemma usable (h : Data e m d) (hn : Distinct d) :
    LiftFan.test (moving e d) = true ∧ Balance.Positive (moving e d) := by
  by_cases small : (moving e d).card ≤ 3
  · rw [first h hn small]
    exact ⟨by decide +kernel,Balance.initial⟩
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
  · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    rw [shape]
    exact ⟨a,Balance.good (of_decide_eq_true b) (shape ▸ fam.rows)⟩
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp bad
  exact (exclude h size ij jk kl shape (by rw [shape];exact of_decide_eq_true a) b).elim

end
end LiftFrame
