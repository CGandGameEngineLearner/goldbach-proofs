import Conjectures.TriangleLogSaving.Oe02.ModelLift
import Conjectures.TriangleLogSaving.Oe02.Single
import Conjectures.TriangleLogSaving.Oe03.Base

namespace O3
open OE Finset JG13KPrime

theorem model_of {U : ℕ → ℕ} {S : Finset ℕ} (p : Profile U) (s : S ⊆ I) (hs : S.card ≤ 6)
    (h : Supported U S) : ∃ Y : ℕ → ℕ, Model U Y S := by
  refine ⟨fun i => rowMask (U i), p, fun i _ => rowMask_bound _, ?_, s, hs, ?_, ?_⟩
  · intro i hi j hj
    rw [p.xor i hi j hj, rowMask_xor]
  · intro i hi j hj
    obtain ⟨hj, hb⟩ := mem_filter.mp hj
    have hp := ((rowMask_bit (U i) j).mp hb).2
    by_contra hn
    rw [h i hi j hj hn] at hp
    exact zero_ne_one hp
  · intro i hi l hl he
    refine ⟨rowMask_lift (p.bound i hi) hl he, rowMask_ep ?_ hl he⟩
    rw [dig_wt, p.weight i hi, ← dig_wt]
    exact Bridge.even hi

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
    exact mem_image.mpr ⟨c,mem_range.mpr hc,by simpa [OE.fold] using he.symm⟩
  · rw [card_image_of_injOn (f := U) (by
      intro i hi j hj he
      exact h.inj i (mem_range.mp (mem_filter.mp hi).1)
        j (mem_range.mp (mem_filter.mp hj).1) he)]
    exact card_image_le.trans ((card_range _).le.trans (kernel_large h h1))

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
    have e := OE.Single.weight_two hk (by rw [←h.weight _ hk]; exact congrArg wt he)
    subst k
    exact he
  intro i hi
  obtain ⟨k,hk,he⟩ := hc i hi
  have e := OE.Single.index_of_fixed_two h.toProfile h2 hk (by omega) he
  rw [←e]
  exact he

end O3
