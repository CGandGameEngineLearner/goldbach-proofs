import Conjectures.TriangleLogSaving.Ks01.Tape
import Conjectures.TriangleLogSaving.Ks01.Recover
import Conjectures.TriangleLogSaving.Ks01.Pairs
import Conjectures.TriangleLogSaving.Ks01.Sweep
import Conjectures.TriangleLogSaving.Ks01.Bad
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

def works (x : ℕ) : Prop :=
  ∀ e ∈ J, ∀ w v : ℕ → ℝ, Good w → Good v →
    (∀ i ∈ J.erase e, sc w (orig i)^2 = sc v (orig i)^2) →
    sc w {x}^2 = sc v {x}^2 → ∀ i ∈ D, w i = v i

open scoped Classical in
lemma main (root : ∀ i ∈ I, goodRoot i = true) (emp : valid [] = true) :
    Z0.filter works = ({13,95,154} : Finset ℕ) := by
  ext x
  rw [mem_filter]
  constructor
  · rintro ⟨hx,h⟩
    apply KSN.excludeOther x hx
    intro w v hw hv ha
    apply h 85 (by decide) w v hw hv
    intro i hi
    rw [original i (mem_erase.mp hi).2]
    exact ha i hi
  intro hx
  refine ⟨(show ({13,95,154} : Finset ℕ) ⊆ Z0 by decide) hx,?_⟩
  intro e he w v hw hv ha hs
  have mem : ∃ j : Fin 3, x = point j.castSucc := by
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with h|h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  obtain ⟨j,hj⟩ := mem
  rw [hj] at hs
  refine recover root emp pairDone sweepDone e he w v hw hv ?_ j hs
  intro i hi ne
  rw [← original i hi]
  exact ha i (mem_erase.mpr ⟨ne,hi⟩)
end KSN
