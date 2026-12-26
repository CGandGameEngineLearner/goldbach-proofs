import Mathlib
import Conjectures.TriangleLogSaving.Oi02.Blocks

namespace Orchard.Seeds
open Finset Book

def compareMask (a b : ℕ) : Bool := below a b || below b a || apart a b
def fitsHere (h u : ℕ) : Bool :=
  decide (u < 2^171) && below u (rowCode h) &&
    (children h).all fun j => compareMask u (rowCode j)

theorem decode_fit (rows : ∀ i ∈ I, r i = cells (rowCode i)) (h : ℕ) (hp : h ∈ P)
    (u : ℕ) (chk : fitsHere h u) : u < 2^171 ∧ nested h (cells u) := by
  simp only [fitsHere,compareMask,Bool.and_eq_true,decide_eq_true_eq,below_iff,List.all_eq_true,
    Bool.or_eq_true, apart_iff] at chk
  refine ⟨chk.1.1,by rw [rows h (par_sub hp)]; exact chk.1.2,?_⟩
  intro j hj
  rw [rows j (mem_sdiff.mp (child_in h hp j (List.mem_toFinset.mpr hj))).1]
  exact or_assoc.mp (chk.2 j hj)

def verified (h : ℕ) : Bool := (listAll h).all (fitsHere h)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 200000000 in
theorem local_check : (List.range 26).all verified = true := by decide +kernel

theorem in_parent (rows : ∀ i ∈ I, r i = cells (rowCode i)) {u : ℕ} (hu : u ∈ localCodes) :
    u < 2^171 ∧ ∃ h ∈ P, nested h (cells u) := by
  obtain ⟨h,hp,mu⟩ := List.mem_flatMap.mp hu
  have test : verified h = true := List.all_eq_true.mp local_check _ hp
  have hp' : h ∈ P := mem_range.mpr (List.mem_range.mp hp)
  obtain ⟨small,res⟩ := decode_fit rows h hp' u (List.all_eq_true.mp test u mu)
  exact ⟨small,h,hp',res⟩
end Orchard.Seeds
