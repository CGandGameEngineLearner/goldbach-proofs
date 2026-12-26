import Conjectures.TriangleLogSaving.Ol04.Masks
import Conjectures.TriangleLogSaving.Ol04.Check

namespace OL.Verify
open Finset

def fits (f : ℕ → ℕ) (p : ℕ) := ∀ i ∈ L, f i ∈ branch p i

theorem fitting {f : ℕ → ℕ} (hs : shape f) :
    fits f 0 ∧ ∃ p ∈ [1,2,3,4,5], fits f p := by
  refine ⟨hs.1, ?_⟩
  have he : f 22 = 105 ∨ f 22 = 151 := by
    simpa [allowed] using hs.1 22 (by decide)
  rcases he with he|he
  · rcases hs.2.2 he with ha|ha|ha|ha
    · refine ⟨2,by decide,fun i hi => ?_⟩
      by_cases h : i = 22
      · subst i; simp [branch,he]
      by_cases h' : i = 44
      · subst i; simp [branch, ha]
      simpa [branch,h,h'] using hs.1 i hi
    · refine ⟨3,by decide,fun i hi => ?_⟩
      by_cases h : i = 22
      · subst i; simp [branch,he]
      by_cases h' : i = 96
      · subst i; simp [branch, ha]
      simpa [branch,h,h'] using hs.1 i hi
    · refine ⟨4,by decide,fun i hi => ?_⟩
      by_cases h : i = 22
      · subst i; simp [branch,he]
      by_cases h' : i = 102
      · subst i; simp [branch, ha]
      simpa [branch,h,h'] using hs.1 i hi
    · refine ⟨5,by decide,fun i hi => ?_⟩
      by_cases h : i = 22
      · subst i; simp [branch,he]
      by_cases h' : i = 122
      · subst i; simp [branch, ha]
      simpa [branch,h,h'] using hs.1 i hi
  · refine ⟨1,by decide,fun i hi => ?_⟩
    by_cases h : i = 22
    · subst i; simp [branch,he]
    by_cases h' : i = 21
    · subst i; simp [branch,hs.2.1 he]
    simpa [branch,h,h'] using hs.1 i hi

theorem dom_bit {x : ℕ} (hx : x ∈ D) : domain.testBit x = true := by
  have h : x < 171 := mem_range.mp hx
  simp only [domain,Nat.testBit_two_pow_sub_one,decide_eq_true_eq,h]

theorem all_bit {x v : ℕ} {l : List ℕ} (hv : v ∈ l) (h : (interWords l).testBit x = true) :
    v.testBit x = true := by
  induction l with
  | nil => simp at hv
  | cons a as ih =>
    simp only [interWords,Nat.testBit_and,Bool.and_eq_true] at h
    rcases List.mem_cons.mp hv with rfl|hm
    · exact h.1
    · exact ih hm h.2

theorem exists_bit {x v : ℕ} {l : List ℕ} (hv : v ∈ l) (h : v.testBit x = true) :
    (unionWords l).testBit x = true := by
  induction l with
  | nil => simp at hv
  | cons a as ih =>
    simp only [unionWords,Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp hv with rfl|hm
    · exact .inl h
    · exact .inr (ih hm)

theorem sepWord_iff {m x y : ℕ} {U : Finset ℕ} (hy : y ∈ D)
    (hx' : m.testBit x = true ↔ x ∈ U) (hy' : m.testBit y = true ↔ y ∈ U) :
    (sepWord x m).testBit y = true ↔ sep U x y := by
  unfold sepWord sep
  rw [← hx', ← hy']
  cases hb : m.testBit x <;> simp [Nat.testBit_xor,dom_bit hy]

theorem moving : ∀ i ∈ I, changing.testBit i = true ↔ i ∈ L := by decide +kernel

theorem RR_eq {i a x : ℕ} (hi : i ∈ I) (hx : x ∈ D) :
    (RR i a).testBit x = true ↔ x ∈ insert a (r i) := by
  simp only [RR,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,R_eq i hi x hx,mem_insert]
  simp [or_comm, eq_comm]

variable {f : ℕ → ℕ} {p : ℕ} (hf : fits f p)
include hf

theorem force_sep {i x y : ℕ} (hi : i ∈ I) (hx : x ∈ D) (hy : y ∈ D)
    (h : (force p x i).testBit y = true) : sep (row f i) x y := by
  unfold force at h
  unfold row
  simp only [moving i hi] at h
  by_cases hL : i ∈ L
  · rw [ite_eq_left hL] at h ⊢
    exact (sepWord_iff hy (RR_eq (a := f i) hi hx) (RR_eq hi hy)).mp
      (all_bit (List.mem_map_of_mem (f := fun a => sepWord x (RR i a)) (hf i hL)) h)
  · rw [ite_eq_right hL] at h ⊢
    exact (sepWord_iff hy (R_eq i hi x hx) (R_eq i hi y hy)).mp h

theorem avoid_sep {i z t : ℕ} (hi : i ∈ I) (hz : z ∈ D) (ht : t ∈ D)
    (h : (avoid p z i).testBit t = true) : ¬ sep (row f i) z t := by
  unfold avoid at h
  unfold row
  simp only [moving i hi] at h
  by_cases hL : i ∈ L
  · rw [ite_eq_left hL] at h ⊢
    have u : (domain ^^^ sepWord z (RR i (f i))).testBit t = true :=
      all_bit (List.mem_map_of_mem (f := fun a => domain ^^^ sepWord z (RR i a)) (hf i hL)) h
    rw [← sepWord_iff ht (RR_eq (a := f i) hi hz) (RR_eq hi ht)]
    simpa [Nat.testBit_xor,dom_bit ht] using u
  · rw [ite_eq_right hL] at h ⊢
    rw [← sepWord_iff ht (R_eq i hi z hz) (R_eq i hi t ht)]
    simpa [Nat.testBit_xor,dom_bit ht] using h

theorem poss_bit {i z : ℕ} (hi : i ∈ I) (hz : z ∈ D)
    (h : z ∈ row f i) : (possible p i).testBit z = true := by
  unfold possible
  unfold row at h
  simp only [moving i hi]
  by_cases hL : i ∈ L
  · rw [ite_eq_left hL] at h ⊢
    exact exists_bit (List.mem_map_of_mem (f := RR i) (hf i hL)) ((RR_eq hi hz).mpr h)
  · rw [ite_eq_right hL] at h ⊢
    exact (R_eq i hi z hz).mpr h
end OL.Verify
