import Conjectures.TriangleLogSaving.Nx04.Positive
import Conjectures.TriangleLogSaving.Nx04.Graph
import Conjectures.TriangleLogSaving.Nx04.Tape
import Conjectures.TriangleLogSaving.Nx04.Hit

namespace XFour
open Finset

lemma lower (passes : ∀ i ∈ I, root i) (w v : ℕ → ℝ)
    (hw : ∀ x ∈ D, 0 < w x) (hv : ∀ x ∈ D, 0 < v x)
    (eq : ∀ i ∈ I, sc w (r i)^2 = sc v (r i)^2)
    (hn : ¬ ∀ x ∈ D, w x = v x) :
    56 ≤ (D.filter fun x => w x ≠ v x).card := by
  classical
  let d := w-v
  let T := I.filter fun i => sc d (r i) ≠ 0
  have ti : T ⊆ I := filter_subset ..
  have te : T.Nonempty := by
    by_contra empty
    have hd : ∀ i ∈ I, sc d (r i) = 0 :=
      fun i hi => by_contra fun p => empty ⟨i,mem_filter.mpr ⟨hi,p⟩⟩
    exact hn fun x hx => sub_eq_zero.mp (inject d hd x hx)
  have pos : ∀ x ∈ D, 0 < (w+v) x := fun x hx => add_pos (hw x hx) (hv x hx)
  have active (i : ℕ) (hi : i ∈ T) :=
    middle w v (ti hi) (eq i (ti hi)) (mem_filter.mp hi).2
  obtain ⟨i,hi,j,hij,k,hjk,ij,jk,hj,hk,sub⟩ :=
    extend ti te (fun i a j b lt => closeRows _ pos (ti a) (ti b) lt (active i a) (active j b))
  have nz : ∃ x ∈ D, d x ≠ 0 := by
    by_contra! h
    exact hn fun x hx => sub_eq_zero.mp (h x hx)
  have h := far d i j k hi hj hk ij jk
    (fun t ht nt => sub (mem_filter.mpr ⟨ht,nt⟩)) nz (passes i hi j hij k hjk)
  refine distance _ i j k ?_
  intro p hp
  obtain ⟨a,b⟩ := (matchOK i j k).2.1 p hp
  rcases h p hp with ha|hb
  · exact Or.inl (mem_filter.mpr ⟨a,fun h => ha (sub_eq_zero.mpr h)⟩)
  · exact Or.inr (mem_filter.mpr ⟨b,fun h => hb (sub_eq_zero.mpr h)⟩)

set_option maxRecDepth 16384 in
lemma result (passes : ∀ i ∈ I, root i) :
    (∀ w v : ℕ → ℝ, ((∀ x ∈ D, 0 < w x) ∧ (∀ x ∈ D, 0 < v x) ∧
      (∀ i ∈ I, sc w (tapeRow i)^2 = sc v (tapeRow i)^2) ∧
      ¬ (∀ x ∈ D, w x = v x)) → 56 ≤ (D.filter fun x => w x ≠ v x).card) ∧
    ∃ w v : ℕ → ℝ, ((∀ x ∈ D, 0 < w x) ∧ (∀ x ∈ D, 0 < v x) ∧
      (∀ i ∈ I, sc w (tapeRow i)^2 = sc v (tapeRow i)^2) ∧
      ¬ (∀ x ∈ D, w x = v x)) ∧ (D.filter fun x => w x ≠ v x).card = 56 := by
  constructor
  · rintro w v ⟨hw,hv,ha,hn⟩
    refine lower passes w v hw hv ?_ hn
    intro i hi
    rw [← tapeOK i hi]
    exact ha i hi
  · obtain ⟨w,v,hw,hv,ha,hd⟩ := hit
    refine ⟨w,v,⟨hw,hv,?_,?_⟩,hd⟩
    · intro i hi
      rw [tapeOK i hi]
      exact ha i hi
    · intro h
      have empty : (D.filter fun x => w x ≠ v x) = ∅ :=
        eq_empty_of_forall_notMem fun x hx => (mem_filter.mp hx).2 (h x (mem_filter.mp hx).1)
      rw [empty,card_empty] at hd
      exact (by decide : (0 : ℕ) ≠ 56) hd

end XFour
