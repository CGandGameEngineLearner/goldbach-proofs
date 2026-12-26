import Conjectures.TriangleLogSaving.Pb03.P3Bridge
import Conjectures.TriangleLogSaving.Pb03.PCCover
import Conjectures.TriangleLogSaving.Pb03.PCGale
import Conjectures.TriangleLogSaving.Pb03.PCChecked

/- Adapted for PB03 from rrnadesuwa's Ou04,
   goldbach-proofs ff81ac94af31a1074557311bac1b6604cc735c2a, Apache-2.0.
   We use new incidence and linear certificates and handle four-row cliques. -/
namespace PCFixed
open Finset

def Pos (m : ℕ → ℝ) := ∀ x ∈ D, 0 < m x

private theorem strict_sub {m : ℕ → ℝ} (hm : Pos m) {S T : Finset ℕ}
    (st : S ⊆ T) (td : T ⊆ D) (hne : S ≠ T) : ∑ x ∈ S, m x < ∑ x ∈ T, m x := by
  have hs : (T \ S).Nonempty := sdiff_nonempty.mpr fun ts => hne (Subset.antisymm st ts)
  have h : 0 < ∑ x ∈ T \ S, m x := sum_pos (fun x hx => hm x (td (mem_sdiff.mp hx).1)) hs
  rw [← sum_sdiff st]
  exact lt_add_of_pos_left _ h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem small_rows : ∀ i ∈ I, (row i).card ≤ 56 := by decide +kernel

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

theorem recover_pos (hg : F.fullRank (F.B ∪ P3.H)) (pass : ∀ k < 4230, Gale.eval (Cover.frame k) = true)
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
  have hz := full_rank hg (Gale.projected he scene hsub (Cover.frame_valid hk) (pass k hk))
  intro x hx
  exact sub_eq_zero.mp (hz x hx)

theorem stable (hg : F.fullRank (F.B ∪ P3.H)) : P3.safe P3.pos (F.B ∪ P3.H) := by
  rw [table_eq]
  intro C hc w v hw hv sq
  obtain ⟨e,he,rfl⟩ := mem_image.mp hc
  apply recover_pos hg Gale.tested he w v hw hv
  intro i hi
  obtain ⟨hne,him⟩ := mem_erase.mp hi
  exact sq (row i) (mem_erase.mpr
    ⟨fun h => hne (inj him he h), mem_image_of_mem _ him⟩)

end PCFixed
