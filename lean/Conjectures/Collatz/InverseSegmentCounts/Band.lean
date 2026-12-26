import Conjectures.Collatz.InverseSegmentCounts.Segments

namespace ISEG
open Finset Branch26
open scoped Classical

theorem interval (m : ℕ → ℕ) (j x : ℕ) :
    ((Ico (size m j) (size m (j+1))).filter (fun t => X t x % 2 = 1)).card =
      count m j x := by
  rw [size_step]
  symm
  unfold count W O
  refine card_bij (fun i _ => size m j + i) ?_ ?_ ?_
  · intro i hi
    obtain ⟨hi,hw⟩ := mem_filter.mp hi
    rw [mem_filter,(compose _ _ _).1]
    exact ⟨mem_Ico.mpr ⟨Nat.le_add_right _ _,Nat.add_lt_add_left (mem_range.mp hi) _⟩,hw⟩
  · intro i _ l _ he
    exact Nat.add_left_cancel he
  · intro t ht
    obtain ⟨ht,hw⟩ := mem_filter.mp ht
    obtain ⟨h1,h2⟩ := mem_Ico.mp ht
    refine ⟨t-size m j,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,by omega⟩
    rwa [← (compose _ _ _).1,Nat.add_sub_of_le h1]

theorem band_of {n x k y : ℕ} (hx : X n x = y) (hw : W n x = k)
    (hl : 3^k < y) (hu : y < 2*3^k) :
    x ∈ Ico (2^n) (2^(n+1)) := by
  have he : X n x / 3^(W n x) = x / 2^n := FourthLift.quotient n x
  rw [hx,hw] at he
  have h1 : 1 ≤ x / 2^n := by
    rw [← he,Nat.le_div_iff_mul_le (by positivity),one_mul]
    exact hl.le
  have h2 : x / 2^n < 2 := by
    rw [← he,Nat.div_lt_iff_lt_mul (by positivity)]
    exact hu
  rw [Nat.le_div_iff_mul_le (by positivity),one_mul] at h1
  rw [Nat.div_lt_iff_lt_mul (by positivity)] at h2
  exact mem_Ico.mpr ⟨h1,by rw [pow_succ'];exact h2⟩

theorem band_eq (d : ℕ) (m h : ℕ → ℕ) (y : ℕ)
    (hl : 3^(size h d) < y) (hu : y < 2*3^(size h d)) :
    ((Ico (2^(size m d)) (2^(size m d+1))).filter (fun x => X (size m d) x = y ∧
      ∀ j < d, ((Ico (size m j) (size m (j+1))).filter
        (fun t => X t x % 2 = 1)).card = h j)) = family m h d y := by
  ext x
  rw [mem_filter,mem_family]
  simp only [interval]
  constructor
  · exact fun hh => ⟨lt_of_lt_of_le (by positivity) (mem_Ico.mp hh.1).1,hh.2⟩
  · exact fun hh => ⟨band_of hh.2.1 (weight hh.2.2) hl hu,hh.2⟩

end ISEG
