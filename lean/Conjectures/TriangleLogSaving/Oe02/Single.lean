import Conjectures.TriangleLogSaving.Oe02.SingleKernel

/-! The eight classes F are determined by the three coordinate masks
C 1, C 2 and C 4. Fixing these masks preserves each intersection size. -/
namespace OE
open Finset JG13KPrime

lemma relabel_and (f : ℕ → ℕ) (z w : ℕ) :
    relabel f (z &&& w) = relabel f z &&& relabel f w := by
  apply Nat.eq_of_testBit_eq
  intro x
  rw [Nat.testBit_and]
  by_cases h : x ∈ D
  · rw [relabel_inside _ _ h,relabel_inside _ _ h,relabel_inside _ _ h,Nat.testBit_and]
  · rw [relabel_outside _ _ h,relabel_outside _ _ h,relabel_outside _ _ h]
    rfl

namespace Single

lemma relabel_full {f : ℕ → ℕ} (hf : bij f) :
    relabel f (2^171-1) = 2^171-1 := by
  apply Nat.eq_of_testBit_eq
  intro x
  rw [Nat.testBit_two_pow_sub_one]
  by_cases hx : x ∈ D
  · have h' : idx0 (f x) < 171 := mem_range.mp ((indexed hf).mapsTo hx)
    rw [relabel_inside f _ hx,Nat.testBit_two_pow_sub_one,decide_eq_true h',
      decide_eq_true (show x < 171 from mem_range.mp hx)]
  · rw [relabel_outside _ _ hx,decide_eq_false (show ¬x < 171 from fun h => hx (mem_range.mpr h))]

def chooseSide (u : ℕ) (b : Bool) : ℕ := if b then u else u ^^^ (2^171-1)

lemma relabel_side {f : ℕ → ℕ} (hf : bij f)
    (hc : ∀ i < 8, relabel f (T (i*2)) = C i) {j : ℕ} (hj : j < 8) (b : Bool) :
    relabel f (chooseSide (C j) b) = chooseSide (C j) b := by
  have h : relabel f (C j) = C j := hc j hj
  unfold chooseSide
  split
  · exact h
  · rw [relabel_xor,h,relabel_full hf]

lemma classes (i : ℕ) (hi : i < 8) :
    F i = chooseSide (C 1) (i.testBit 0) &&& chooseSide (C 2) (i.testBit 1) &&&
      chooseSide (C 4) (i.testBit 2) := by
  have he : rangeAll 8 (fun i => F i ==
      (chooseSide (C 1) (i.testBit 0) &&& chooseSide (C 2) (i.testBit 1) &&&
        chooseSide (C 4) (i.testBit 2))) = true := by decide +kernel
  exact eq_of_beq ((rangeAll_eq_true_iff _ _).mp he _ hi)

lemma fixed_class {f : ℕ → ℕ} (hf : bij f)
    (hc : ∀ i < 8, relabel f (T (i*2)) = C i) (i : ℕ) (hi : i < 8) :
    relabel f (F i) = F i := by
  rw [classes i hi,relabel_and,relabel_and,relabel_side hf hc (j := 1) (by decide),
    relabel_side hf hc (j := 2) (by decide),relabel_side hf hc (j := 4) (by decide)]

end Single

theorem fixedCounts {f : ℕ → ℕ} (hf : bij f)
    (hc : ∀ i < 8, relabel f (T (i*2)) = C i) :
    ∀ i < 8, wt (relabel f (T 1) &&& F i) = wt (T 1 &&& F i) := by
  intro i hi
  have he := relabel_weight hf (T 1 &&& F i)
  rw [relabel_and,Single.fixed_class hf hc i hi] at he
  exact he

end OE
