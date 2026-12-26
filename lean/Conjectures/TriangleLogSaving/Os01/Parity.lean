import Conjectures.TriangleLogSaving.Os01.Sound
import Conjectures.TriangleLogSaving.Os01.Stripe

namespace OS01
open Finset OL.Law
open scoped Classical

def oddIDs : Finset ℕ := {1,3,5,7,9,11,13,15}
def highIDs : Finset ℕ := {1,5,11,15}

lemma dot_even {W : Finset ℕ} (hW : W ∈ laws) (C : Finset ℕ) :
    dot (mark C) (mark W) = false ↔ Even (C ∩ W).card :=
  dot_spec (mem_powerset.mp (mem_filter.mp hW).1)
    (fun x _ => mem_mark C x) (fun x _ => mem_mark W x)

lemma odd_test {W : Finset ℕ} (hW : W ∈ laws) :
    Odd (W ∩ r 30).card ↔ dot (OL.R 30) (mark W) = true := by
  rw [inter_comm, ← Nat.not_even_iff_odd, ← dot_even hW,Lower.mark_row (by decide : 30 ∈ I)]
  cases dot (OL.R 30) (mark W) <;> decide

lemma pick_odd : ∀ i ∈ range 16,
    dot (OL.R 30) (stripe i) = true →
      i ∈ oddIDs ∧ ((stripe i).testBit 12 = true ↔ i ∈ highIDs) := by
  decide +kernel

private lemma markDelta (X Y : Finset ℕ) :
    mark ((X \ Y) ∪ (Y \ X)) = mark X ^^^ mark Y := by
  apply Nat.eq_of_testBit_eq
  intro x
  apply Bool.eq_iff_iff.mpr
  rw [mem_mark,mem_union,mem_sdiff,mem_sdiff,Nat.testBit_xor,← mem_mark,← mem_mark]
  cases (mark X).testBit x <;> cases (mark Y).testBit x <;> decide

def high (F : Finset (Finset ℕ)) := ∃ W ∈ F, Odd (W ∩ r 30).card ∧ 12 ∈ W
def mid (F : Finset (Finset ℕ)) := ∃ W ∈ F, Odd (W ∩ r 30).card

lemma avoid {F : Finset (Finset ℕ)} (sub : F ⊆ laws)
    (cl : ∀ X ∈ F, ∀ Y ∈ F, (X \ Y) ∪ (Y \ X) ∈ F)
    (h : ¬high F) (m : mid F) : ∀ Y ∈ F, 12 ∉ Y := by
  obtain ⟨X,hX,ho⟩ := m
  have hx : 12 ∉ X := fun a => h ⟨X,hX,ho,a⟩
  intro Y hY hy
  have hn : ¬Odd (Y ∩ r 30).card := fun e => h ⟨Y,hY,e,hy⟩
  have he := Bool.eq_false_iff.mpr (mt (odd_test (sub hY)).mpr hn)
  have hz := cl X hX Y hY
  refine h ⟨_,hz,(odd_test (sub hz)).mpr ?_,mem_union_right _ (mem_sdiff.mpr ⟨hy,hx⟩)⟩
  have comm (a b : ℕ) : dot a b = dot b a := by unfold dot; rw [Nat.and_comm]
  rw [markDelta,comm,dot_add,comm (mark X),comm (mark Y),(odd_test (sub hX)).mp ho,he]
  rfl

end OS01
