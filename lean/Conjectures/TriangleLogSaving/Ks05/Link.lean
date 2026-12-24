import Conjectures.TriangleLogSaving.Ks05.Tape
import Conjectures.TriangleLogSaving.Ks05.Recover
import Conjectures.TriangleLogSaving.Ks05.Pairs
import Conjectures.TriangleLogSaving.Ks05.Sweep
namespace KSN
open Finset KAO

def orig := fun i : ℕ =>
  if i = 28 then ({42, 60, 81} : Finset ℕ) else
  if i = 29 then ({2, 25, 63} : Finset ℕ) else
  if i = 30 then ({3, 28, 64} : Finset ℕ) else
  if i = 31 then ({7, 30, 69} : Finset ℕ) else
  if i = 33 then ({9, 32, 73} : Finset ℕ) else
  if i = 35 then ({8, 51, 77} : Finset ℕ) else
  if i = 52 then ({40, 49, 108} : Finset ℕ) else
  if i = 75 then ({31, 48, 140} : Finset ℕ) else
  if i = 78 then ({0, 23, 150} : Finset ℕ) else
  row i


lemma original (i : ℕ) (hi : i ∈ J) : orig i = r i := by
  have e : i < 175 := mem_range.mp hi
  have t := tapeOK i (memBase hi)
  rw [ite_eq_right (ne_of_lt e)] at t
  rw [← t]
  unfold orig b
  rw [ite_eq_right (ne_of_lt e)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 50000000 in
lemma distinct : ∀ i ∈ J, r i ≠ patch ∧ ∀ j ∈ J, i ≠ j → r i ≠ r j := by decide +kernel

lemma notOld : patch ∉ J.image orig := by
  intro h
  obtain ⟨i,hi,e⟩ := mem_image.mp h
  exact (distinct i hi).1 ((original i hi).symm.trans e)

lemma survives (E : Finset ℕ) (he : E ∈ insert patch (J.image orig)) :
    ∃ e : ℕ, (∀ i ∈ J, i ≠ e → r i ∈ (insert patch (J.image orig)).erase E) ∧
             (e ∈ J → patch ∈ (insert patch (J.image orig)).erase E) := by
  have row (i : ℕ) (hi : i ∈ J) : r i ∈ insert patch (J.image orig) :=
    mem_insert_of_mem (mem_image.mpr ⟨i,hi,original i hi⟩)
  rcases mem_insert.mp he with eq|old
  · subst E
    exact ⟨175,fun i hi _ => mem_erase.mpr ⟨(distinct i hi).1,row i hi⟩,
      fun h => absurd h (by decide)⟩
  obtain ⟨e,h,e0⟩ := mem_image.mp old
  have er : E = r e := e0.symm.trans (original e h)
  rw [er]
  exact ⟨e,fun i hi ne => mem_erase.mpr ⟨(distinct i hi).2 e h ne,row i hi⟩,
    fun _ => mem_erase.mpr ⟨(distinct e h).1.symm,mem_insert_self _ _⟩⟩

lemma resilient (root : ∀ i ∈ I, goodRoot i = true) (emp : valid [] = true)
    (E : Finset ℕ) (he : E ∈ insert patch (J.image orig))
    (w v : ℕ → ℝ) (hw : Good w) (hv : Good v)
    (hg : ∀ U ∈ (insert patch (J.image orig)).erase E, sc w U ^ 2 = sc v U ^ 2) :
    ∀ i ∈ D, w i = v i := by
  obtain ⟨e,hr,hp⟩ := survives E he
  exact recover root emp pairDone sweepDone e w v hw hv
    (fun i hi ne => hg _ (hr i hi ne)) (fun he => hg _ (hp he))
end KSN
