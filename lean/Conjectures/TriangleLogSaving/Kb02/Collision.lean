import Conjectures.TriangleLogSaving.Kb02.Winds
import Conjectures.TriangleLogSaving.Kb02.Bundles
import Conjectures.TriangleLogSaving.Kb02.Disjoint
import Conjectures.TriangleLogSaving.Kb02.Dual
/- SPDX-License-Identifier: Apache-2.0
Adapted from alkaid910's Jr06 in goldbach-proofs. The design, supports
and group labelling here pertain to the modified supports of Kb02. -/
namespace Extra
open Finset
open JRSeven (D)

noncomputable section
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
lemma collision : Collider := by
  intro e m d he h pairs
  obtain ⟨W,fam,i,hi,j,hj,k,hk,t,ij,jk,ft,coverW⟩ := (rep_fam (act_in e d) pairs).pad
  let b := paired (active e d)
  let X := bundle i (b i)
  let Y := bundle j (b j)
  let Z := bundle k (b k)
  let U := X ∪ Y ∪ Z ∪ stub t
  have sub : U ⊆ I := union_subset (union_subset (union_subset (bsub (fam.rows hi) _)
    (bsub (fam.rows hj) _)) (bsub (fam.rows hk) _)) ft.sub
  have cov : active e d ⊆ U := by
    intro r hr
    obtain ⟨v,hv,ha⟩ := cover hr
    rcases mem_union.mp (coverW hv) with hv'|hv'
    · simp only [mem_insert,mem_singleton] at hv'
      apply mem_union_left
      rcases hv' with rfl|rfl|rfl
      · exact mem_union_left _ (mem_union_left _ ha)
      · exact mem_union_left _ (mem_union_right _ ha)
      · exact mem_union_right _ ha
    · rw [ft.lone _ hv'] at ha
      exact mem_union_right _ ha
  have size : U.card ≤ 7 := by
    have ss : (stub t).card ≤ 1 := by unfold stub;split <;> simp
    exact (card_union_le _ _).trans (add_le_add ((card_union_le _ _).trans (add_le_add
      ((card_union_le _ _).trans (add_le_add (bsize ..) (bsize ..))) (bsize ..))) ss)
  obtain ⟨r,hr,out,only⟩ := outside size he
  have off (a) (ha : a ∈ I) (hu : a ∉ U) (hne : a ≠ r) : score d a = 0 :=
    by_contra fun hz => hu (cov (mem_filter.mpr ⟨mem_erase.mpr ⟨only a ha hu hne,ha⟩,hz⟩))
  have hb (a) (ht : b a = true) : 28 ≤ a ∧ label a < 28 :=
    ⟨(of_decide_eq_true ht).2.1,(of_decide_eq_true ht).2.2.1⟩
  have rk := nonsing (fam.rows hi) (fam.rows hj) (fam.rows hk) ij jk
    (fam.hits _ hi _ hj) (fam.hits _ hi _ hk) (fam.hits _ hj _ hk) (hb i) (hb j) (hb k) ft hr out
  have zero : equation (bv i (b i)) (bv j (b j)) (bv k (b k)) (fourth t) (vec r)
      (score d i) (score d j) (score d k) (weight4 t d) (score d r) := by
    intro l
    have ht : ∑ a ∈ insert r U, (vec a l : ℝ)*score d a = 0 := by
      rw [sum_subset (insert_subset hr sub) (by
        intro a ha hn
        rw [off a ha (fun hu => hn (mem_insert_of_mem hu)) (fun e => hn (mem_insert.mpr (.inl e))),
          mul_zero])]
      exact annihilate d l
    have xy : Disjoint X Y := bdisj ij _ _
    have yz : Disjoint (X ∪ Y) Z := disjoint_union_left.mpr
      ⟨bdisj (ij.trans jk) _ _,bdisj jk _ _⟩
    have zz : Disjoint (X ∪ Y ∪ Z) (stub t) := disjoint_union_left.mpr
      ⟨disjoint_union_left.mpr ⟨ft.away (ij.trans jk).le _,ft.away jk.le _⟩,ft.away le_rfl _⟩
    rw [sum_insert out,sum_union zz,sum4,sum_union yz,sum_union xy] at ht
    unfold X Y Z b at ht
    rw [bsum h,bsum h,bsum h] at ht
    rw [add_comm]
    exact ht
  obtain ⟨a1,a2,a3,a4,a5⟩ := independent rk zero
  apply from_zero
  intro a ha
  by_cases hq : a ∈ U
  · rcases mem_union.mp hq with hs|hs
    · rcases mem_union.mp hs with hu|hu
      · rcases mem_union.mp hu with hf|hf
        · exact (bconst h hf).trans a1
        · exact (bconst h hf).trans a2
      · exact (bconst h hu).trans a3
    · exact (score4 hs).trans a4
  rcases eq_or_ne a r with rfl|ne
  · exact a5
  exact off a ha hq ne
end
end Extra
