import Conjectures.TriangleLogSaving.Ou04.Cover
import Conjectures.TriangleLogSaving.Ou04.Gale
import Conjectures.TriangleLogSaving.Ou04.Rank

namespace Seven
open Finset

def Pos (m : ℕ → ℝ) := ∀ x ∈ D, 0 < m x

private theorem strict_sub {m : ℕ → ℝ} (hm : Pos m) {S T : Finset ℕ}
    (st : S ⊆ T) (td : T ⊆ D) (hne : S ≠ T) : ∑ x ∈ S, m x < ∑ x ∈ T, m x := by
  have hs : (T \ S).Nonempty := sdiff_nonempty.mpr fun ts => hne (Subset.antisymm st ts)
  have h : 0 < ∑ x ∈ T \ S, m x := sum_pos (fun x hx => hm x (td (mem_sdiff.mp hx).1)) hs
  rw [← sum_sdiff st]
  exact lt_add_of_pos_left _ h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem small_rows : ∀ i ∈ I, (row i).card ≤ 29 := by decide +kernel

set_option maxRecDepth 8192 in
theorem cross {m : ℕ → ℝ} (hm : Pos m) {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I)
    (zi : lin m i = 0) (zj : lin m j = 0) : compatible i j := by
  unfold compatible
  by_cases eq : i = j
  · exact Or.inl eq
  right
  have ne : row i ≠ row j := fun h => eq (inj hi hj h)
  rw [lin_eq m hi] at zi
  rw [lin_eq m hj] at zj
  refine ⟨?_,fun s => ?_,fun s => ?_⟩
  · by_contra e
    have ds : Disjoint (row i) (row j) :=
      disjoint_left.mpr fun x h1 h2 => e ⟨x,mem_inter.mpr ⟨h1,h2⟩⟩
    have su := union_subset (row_sub i hi) (row_sub j hj)
    have ns : row i ∪ row j ≠ D := by
      intro e'
      have h := card_union_of_disjoint ds
      rw [e'] at h
      have hd : D.card = 171 := card_range _
      have h1 := small_rows i hi
      have h2 := small_rows j hj
      omega
    have hlt := strict_sub hm su (Subset.refl D) ns
    rw [sum_union ds] at hlt
    linarith
  · linarith [strict_sub hm s (row_sub j hj) ne]
  · linarith [strict_sub hm s (row_sub i hi) ne.symm]

theorem at_most_three {m : ℕ → ℝ} (hm : Pos m) (F : Finset ℕ) (sub : F ⊆ I)
    (z : ∀ i ∈ F, lin m i = 0) : F.card ≤ 3 := by
  obtain ⟨k,_,hf⟩ := Cover.cover_index F sub
    (fun i hi j hj => cross hm (sub hi) (sub hj) (z i hi) (z j hj))
  exact le_trans (card_le_card hf) (Cover.front_bound (Cover.frame k))

theorem lift_four {m : ℕ → ℝ} (hm : Pos m)
    {F : Finset (Finset ℕ)} (sub : F ⊆ I.image row)
    (z : ∀ i ∈ I, row i ∈ F → lin m i = 0) : F.card ≤ 3 := by
  let J := I.filter fun i => row i ∈ F
  have h : F ⊆ J.image row := by
    intro C hC
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (sub hC)
    exact mem_image_of_mem row (mem_filter.mpr ⟨hi,hC⟩)
  exact le_trans (card_le_card h) (le_trans card_image_le
    (at_most_three hm J (filter_subset _ _) fun i hi =>
        z i (mem_filter.mp hi).1 (mem_filter.mp hi).2))

theorem recover_pos (pass : ∀ k < 3471, Gale.eval (Cover.frame k) = true)
    {e : ℕ} (he : e ∈ I) (w v : ℕ → ℝ) (hw : Pos w) (hv : Pos v)
    (sq : ∀ i ∈ I.erase e, (lin w i)^2 = (lin v i)^2) : ∀ x ∈ D, w x = v x := by
  classical
  have hm : Pos (w+v) := fun x hx => add_pos (hw x hx) (hv x hx)
  have gm : good (w+v) := by
    refine ⟨fun x hx => (hm x hx).le,?_⟩
    rw [filter_true_of_mem (fun x hx => hm x hx)]
    exact le_trans (by decide : 3 ≤ 171) (card_range 171).ge
  have scene : Scene e (w+v) (w-v) := by
    refine ⟨gm,fun x hx _ => hm x hx,?_⟩
    intro i hi hn
    have ht := sq _ hi
    have ui := (mem_erase.mp hi).2
    rw [lin_eq _ ui,lin_eq _ ui] at ht
    rw [lin_eq _ ui] at hn ⊢
    simp only [Pi.sub_apply,sum_sub_distrib,Pi.add_apply,sum_add_distrib] at hn ⊢
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht with ht|ht
    · exact (hn (by linarith)).elim
    linarith
  obtain ⟨k,hk,s⟩ := Cover.cover_index (active e (w-v)) (fun _ h => active_label h)
    (fun _ hi _ hj => cross hm (active_label hi) (active_label hj)
      (scene.bisects hi) (scene.bisects hj))
  have hsub := Subset.trans s (Cover.front_sub (Cover.frame k))
  have hz := full_rank (Gale.projected he scene hsub (Cover.frame_valid hk) (pass k hk))
  intro x hx
  exact sub_eq_zero.mp (hz x hx)

end Seven
