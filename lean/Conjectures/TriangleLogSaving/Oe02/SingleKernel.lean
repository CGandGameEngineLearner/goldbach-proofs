import Conjectures.TriangleLogSaving.Oe02.Bridge
import Conjectures.TriangleLogSaving.Oe02.ModelData
import Conjectures.TriangleLogSaving.Oe02.PopProof

/-!
A syndrome image of size at most two leaves at least eight labels
in the kernel. Their images fill C. The word of weight 84 singles out
label 2, and two weights per label then determine the entire embedding.
-/
namespace OE
open Finset JG13KPrime

namespace Single

variable {U Y : ℕ → ℕ} {S : Finset ℕ}

lemma kernel_large (h : Model U Y S)
    (h1 : ∀ i < 16, ∀ j < 16, Y i ≠ 0 → Y j ≠ 0 → Y i = Y j) :
    8 ≤ ((range 16).filter (fun i => Y i = 0)).card := by
  let K := (range 16).filter fun i => Y i = 0
  let N := (range 16).filter fun i => Y i ≠ 0
  have hs : K.card + N.card = 16 :=
    (card_filter_add_card_filter_not (s := range 16) (fun i => Y i = 0)).trans (card_range _)
  have hm : N.card ≤ K.card := by
    rcases N.eq_empty_or_nonempty with he|⟨j,hj⟩
    · simp [he]
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    have hl : j < 16 := mem_range.mp hj
    refine card_le_card_of_injOn (fun i => i ^^^ j) ?_ ?_
    · intro i hi
      obtain ⟨hi,hi'⟩ := mem_filter.mp hi
      have hu : i < 16 := mem_range.mp hi
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.xor_lt_two_pow (n := 4) hu hl),?_⟩
      rw [h.yxor _ hu _ hl, h1 i hu j hl hi' hj',Nat.xor_self]
    · exact fun _ _ _ _ e => Nat.xor_left_inj.mp e
  change 8 ≤ K.card
  omega

lemma kernel_image (h : Model U Y S)
    (h1 : ∀ i < 16, ∀ j < 16, Y i ≠ 0 → Y j ≠ 0 → Y i = Y j) :
    ((range 16).filter (fun i => Y i = 0)).image U = (range 8).image C := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨hi,hz⟩ := mem_filter.mp hi
    have hs : ([] : List ℕ).toFinset = support (Y i) := by simp [hz,support]
    obtain ⟨c,hc,he⟩ := (h.lift i (mem_range.mp hi) [] (by simp) hs).1
    exact mem_image.mpr ⟨c,mem_range.mpr hc,by simpa [fold] using he.symm⟩
  · rw [card_image_of_injOn (f := U) (by
      intro i hi j hj he
      exact h.inj i (mem_range.mp (mem_filter.mp hi).1)
        j (mem_range.mp (mem_filter.mp hj).1) he)]
    exact card_image_le.trans ((card_range _).le.trans (kernel_large h h1))

lemma weight_two {i : ℕ} (hi : i < 16) (he : wt (T i) = wt (T 2)) : i = 2 := by
  have hh : rangeAll 16 (fun j => decide (pop (T j) = pop (T 2) → j = 2)) = true := by
    decide +kernel
  exact of_decide_eq_true ((rangeAll_eq_true_iff _ _).mp hh i hi)
    (by simpa only [pop_eq] using he)

lemma weight_pair {i j : ℕ} (hi : i < 16) (hj : j < 16)
    (ha : wt (T i) = wt (T j)) (hb : wt (T (i ^^^ 2)) = wt (T (j ^^^ 2))) : i = j := by
  have hh : rangeAll 16 (fun v => rangeAll 16 fun w => decide
      (pop (T v) = pop (T w) → pop (T (v ^^^ 2)) = pop (T (w ^^^ 2)) → v = w)) =
      true := by decide +kernel
  have he := of_decide_eq_true ((rangeAll_eq_true_iff _ _).mp
    ((rangeAll_eq_true_iff _ _).mp hh i hi) j hj)
  simp only [pop_eq] at he
  exact he ha hb

lemma index_of_fixed_two (h : Profile U) (h2 : U 2 = T 2)
    {i j : ℕ} (hi : i < 16) (hj : j < 16) (he : U i = T j) : i = j := by
  apply weight_pair hi hj
  · rw [← h.weight i hi,he]
  · have hi' : i ^^^ 2 < 16 := Nat.xor_lt_two_pow (n := 4) hi (by decide)
    rw [← h.weight _ hi', h.xor i hi 2 (by decide), he, h2, (T_bits j hj 2 (by decide)).1]

end Single

theorem fixC {U Y : ℕ → ℕ} {S : Finset ℕ} (h : Model U Y S)
    (h1 : ∀ i < 16, ∀ j < 16, Y i ≠ 0 → Y j ≠ 0 → Y i = Y j) :
    ∀ i < 8, U (i*2) = C i := by
  have hc : ∀ i < 8, ∃ k < 16, U k = T (i*2) := by
    intro i hi
    have hm := mem_image_of_mem C (mem_range.mpr hi)
    rw [←Single.kernel_image h h1] at hm
    obtain ⟨k,hk,he⟩ := mem_image.mp hm
    exact ⟨k,mem_range.mp (mem_filter.mp hk).1,he⟩
  have h2 : U 2 = T 2 := by
    obtain ⟨k,hk,he⟩ := hc 1 (by decide)
    have e := Single.weight_two hk (by rw [←h.weight _ hk]; exact congrArg wt he)
    subst k
    exact he
  intro i hi
  obtain ⟨k,hk,he⟩ := hc i hi
  have e := Single.index_of_fixed_two h.toProfile h2 hk (by omega) he
  rw [←e]
  exact he

end OE
