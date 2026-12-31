import Conjectures.TriangleLogSaving.Gv01.VNormalize
import Conjectures.TriangleLogSaving.Gv01.GPrime

namespace GV01
open Finset
namespace Norm

lemma edge_orientation {x y a b : ℕ → ℕ} (hx0 : x 0 = 1) (hy0 : y 0 = 1)
    (ha0 : a 0 = 1) (hb0 : b 0 = 1)
    (hx : ∀ i : ℕ, 0 < i → i ≤ 9 → x i = 0)
    (hy : ∀ i : ℕ, 0 < i → i < 9 → y i = 0) (hy9 : y 9 = 1)
    (hc : ∀ k < 1999986, (∑ j ∈ range (k+1), x j * y (k-j)) =
      ∑ j ∈ range (k+1), a j * b (k-j)) :
    (∀ i < 10, a i = x i ∧ b i = y i) ∨ (∀ i < 10, b i = x i ∧ a i = y i) := by
  have hs (k : ℕ) (hk : 0 < k) (hk' : k ≤ 9)
      (hp : ∀ i < k, a i = x i ∧ b i = y i) : x k + y k = a k + b k := by
    have he := local_conv (t := 0) hp hk (hc (k+0) (by omega))
    rw [show 0+1 = (1:ℕ) from rfl, sum_range_one, sum_range_one] at he
    simp [hx0,hy0] at he
    omega
  have hp (i : ℕ) (hi : i < 9) : a i = x i ∧ b i = y i := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_cases hz : i = 0
      · subst i
        omega
      have := hs i (by omega) (by omega) (fun j hj => ih j hj (by omega))
      have := hx i (by omega) (by omega)
      have := hy i (by omega) hi
      omega
  have := hs 9 (by omega) (by omega) hp
  have := hx 9 (by omega) le_rfl
  by_cases h : a 9 = 0
  · left
    intro i hi
    by_cases h' : i = 9
    · subst i
      omega
    · exact hp i (by omega)
  · right
    intro i hi
    by_cases h' : i = 9
    · subst i
      omega
    by_cases hz : i = 0
    · subst i
      omega
    have := hp i (by omega)
    have := hx i (by omega) (by omega)
    have := hy i (by omega) (by omega)
    omega

lemma recover {x y a b : ℕ → ℕ} (hx0 : x 0 = 1) (hy0 : y 0 = 1)
    (ha0 : a 0 = 1) (hb0 : b 0 = 1)
    (hx : ∀ i : ℕ, 0 < i → i ≤ 9 → x i = 0)
    (hy : ∀ i : ℕ, 0 < i → i < 9 → y i = 0) (hy9 : y 9 = 1)
    (hc : ∀ k < 1999986, (∑ j ∈ range (k+1), x j * y (k-j)) =
      ∑ j ∈ range (k+1), a j * b (k-j))
    (ha : ∀ i, a i ≤ 1) (hb : ∀ i, b i ≤ 1)
    (hu : ∀ f g : ℕ → ℕ, (∀ i, f i ≤ 1) → (∀ i, g i ≤ 1) →
      (∀ i < 10, f i = x i ∧ g i = y i) →
      (∀ k < 1999986, (∑ j ∈ range (k+1), x j * y (k-j)) =
        ∑ j ∈ range (k+1), f j * g (k-j)) →
      ∀ i < 1999986, f i = x i ∧ g i = y i) :
    (∀ i < 1999986, a i = x i ∧ b i = y i) ∨
      (∀ i < 1999986, b i = x i ∧ a i = y i) := by
  rcases edge_orientation hx0 hy0 ha0 hb0 hx hy hy9 hc with hp|hp
  · exact Or.inl (hu _ _ ha hb hp hc)
  right
  refine hu _ _ hb ha hp ?_
  intro k hk
  rw [hc k hk, ← sum_range_reflect (fun i => b i * a (k-i)) (k+1)]
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.mp hj
  rw [show k+1-1-j=k-j by omega,show k-(k-j)=j by omega,mul_comm]

lemma cong_of_incl {C : Finset ℕ} (hc : C.card = B.card) (a s : ℤ)
    (hs : s = 1 ∨ s = -1) (h : ∀ y ∈ B, ∃ z ∈ C, a+s*(y:ℤ) = (z:ℤ)) :
    cong B C := by
  let f : ℕ → ℤ := fun y => a+s*(y:ℤ)
  have hf : Function.Injective f := by
    intro i j he
    rcases hs with rfl|rfl <;> simp [f] at he <;> omega
  have hg : Function.Injective (fun y : ℕ => (y:ℤ)) := by
    intro i j he
    exact Int.ofNat_inj.mp he
  have he : B.image f = C.image (fun z : ℕ => (z:ℤ)) := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro t ht
      obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
      obtain ⟨z,hz,hf'⟩ := h y hy
      exact mem_image.mpr ⟨z,hz,hf'.symm⟩
    · rw [card_image_of_injective _ hf, card_image_of_injective _ hg, hc]
  refine ⟨a,s,hs,fun x => ?_⟩
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact h y hy
  · rintro ⟨z,hz,rfl⟩
    have hz' : (z:ℤ) ∈ B.image f := by rw [he]; exact mem_image.mpr ⟨z,hz,rfl⟩
    obtain ⟨y,hy,hy'⟩ := mem_image.mp hz'
    exact ⟨y,hy,hy'.symm⟩

lemma split_B {x : ℕ} (h : x ∈ B) :
    ∃ i < 1999986, x = 8000001+2*i ∨ x = 8000001+7999942-2*i := by
  have := endpoints.2.2 x h
  have := b_odd h
  by_cases ht : x < 11999972
  · exact ⟨(x-8000001)/2, by omega, .inl (by omega)⟩
  · exact ⟨(15999943-x)/2, by omega, .inr (by omega)⟩

lemma cong_of_bits {C : Finset ℕ} (hc : C.card = B.card) {l : ℕ}
    (h : (∀ i < 1999986, right C l i = right B 8000001 i ∧ left C l i = left B 8000001 i) ∨
      (∀ i < 1999986, left C l i = right B 8000001 i ∧ right C l i = left B 8000001 i)) :
      cong B C := by
  simp only [left, right] at h
  rcases h with h|h
  · apply cong_of_incl hc (l-8000001:ℤ) 1 (.inl rfl)
    intro y hy
    obtain ⟨i,hi,rfl|rfl⟩ := split_B hy
    · exact ⟨l+2*i, bit_one.mp ((h i hi).2.trans (bit_one.mpr hy)), by omega⟩
    · exact ⟨l+7999942-2*i, bit_one.mp ((h i hi).1.trans (bit_one.mpr hy)), by omega⟩
  · apply cong_of_incl hc (l+15999943:ℤ) (-1) (.inr rfl)
    intro y hy
    obtain ⟨i,hi,rfl|rfl⟩ := split_B hy
    · refine ⟨l+7999942-2*i, bit_one.mp ((h i hi).2.trans (bit_one.mpr hy)), ?_⟩
      simp only [neg_one_mul]
      omega
    · refine ⟨l+2*i, bit_one.mp ((h i hi).1.trans (bit_one.mpr hy)), ?_⟩
      simp only [neg_one_mul]
      omega

end Norm
open Norm

theorem normalized (hu : ∀ x y a b : ℕ → ℕ, (∀ i, x i ≤ 1) → (∀ i, y i ≤ 1) →
    (∀ i, a i ≤ 1) → (∀ i, b i ≤ 1) →
    (∀ i < 1999986, xBits.testBit i = true ↔ x i = 1) →
    (∀ i < 1999986, yBits.testBit i = true ↔ y i = 1) →
    (∀ i < 10, a i = x i ∧ b i = y i) →
    (∀ k < 1999986, (∑ j ∈ range (k+1), x j * y (k-j)) =
      ∑ j ∈ range (k+1), a j * b (k-j)) →
    ∀ i < 1999986, a i = x i ∧ b i = y i) : rigid 3999972 := by
  intro C hsub hcard hr
  obtain ⟨l,h⟩ := spanC hsub hr
  apply cong_of_bits hcard (l := l)
  apply recover
  · exact bit_one.mpr spanB.hi
  · exact bit_one.mpr spanB.lo
  · exact bit_one.mpr h.hi
  · exact bit_one.mpr h.lo
  · intro i hi hu'
    have he := edge_right (x := 8000001+7999942-2*i) (by omega) (by omega)
    have hn : 8000001+7999942-2*i ∉ B := fun hm => by have := he.mp hm; omega
    rw [right, bit, ite_eq_right hn]
  · intro i hi hu'
    have he := edge_left (x := 8000001+2*i) (by omega) (by omega)
    have hn : 8000001+2*i ∉ B := fun hm => by have := he.mp hm; omega
    rw [left, bit, ite_eq_right hn]
  · exact bit_one.mpr ((edge_left (by omega) (by omega)).mpr (Or.inr rfl))
  · intro k hk
    rw [convR spanB _ hk, convR h _ hk, hr _ (by rw [mem_Icc,n]; omega)]
  · exact fun i => bit_le _ _
  · exact fun i => bit_le _ _
  · intro a b ha hb
    refine hu _ _ a b (fun _ => bit_le _ _) (fun _ => bit_le _ _) ha hb ?_ ?_
    · intro i hi
      rw [xBits_test _ hi, right, bit_one, mem_B, and_iff_right (by omega),
        show 32000000-(8000001+7999942-2*i) = 16000057+2*i by omega]
    · intro i hi
      rw [yBits_test _ hi, left, bit_one, mem_B, and_iff_right (by omega),
        show 32000000-(8000001+2*i) = 23999999-2*i by omega]

end GV01

