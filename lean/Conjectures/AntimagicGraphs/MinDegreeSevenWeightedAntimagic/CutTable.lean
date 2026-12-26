import Conjectures.AntimagicGraphs.MinDegreeSevenWeightedAntimagic.CutRound

namespace WAM.CutRound
open Finset

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- Round a table of twelfths, preserving integral column sums and staying
within eleven twelfths of every row sum. Cells of mass zero stay empty. -/
lemma roundTable (u : X → Y → ℕ) (hu : ∀ x y, u x y ≤ 12)
    (k : ℕ) (hk : ∀ y, ∑ x, u x y = 12 * k) :
    ∃ T : Y → Finset X, (∀ y, (T y).card = k) ∧
      (∀ y, ∀ x ∈ T y, 0 < u x y) ∧
      ∀ x, let n := (univ.filter (fun y => x ∈ T y)).card
           let m := ∑ y, u x y
           12 * n ≤ m + 11 ∧ m ≤ 12 * n + 11 := by
  let w : X × Y → X ⊕ Y → ℕ := fun e i =>
    match i with
    | .inl x => if e.1 = x then u e.1 e.2 else 0
    | .inr y => if e.2 = y then 12 - u e.1 e.2 else 0
  have hw : ∀ e, ∑ i, w e i = 12 := by
    rintro ⟨x, y⟩
    rw [Fintype.sum_sum_type]
    simp [w, Nat.add_sub_of_le (hu x y)]
  obtain ⟨F, hF, hround⟩ := allocate w hw
  let T := fun y => univ.filter (fun x => F (x, y) = Sum.inl x)
  have hdom : ∀ x y, F (x, y) = Sum.inl x ∨ F (x, y) = Sum.inr y := by
    intro x y
    have hp := hF (x, y)
    cases he : F (x, y) with
    | inl z =>
      rw [he] at hp
      by_cases hx : x = z
      · simp [hx]
      · simp [w, hx] at hp
    | inr z =>
      rw [he] at hp
      by_cases hy : y = z
      · simp [hy]
      · simp [w, hy] at hp
  refine ⟨T, ?_, ?_, ?_⟩
  · intro y
    let U := univ.filter (fun x => x ∉ T y)
    have hs : (T y).card + U.card = (univ : Finset X).card := by
      simpa [U] using card_filter_add_card_filter_not (s := univ) (fun x => x ∈ T y)
    have hn : (univ.filter (fun e => F e = Sum.inr y)).card = U.card := by
      unfold U
      rw [card_filter, card_filter, Fintype.sum_prod_type]
      apply sum_congr rfl
      intro x _
      rw [sum_eq_single y]
      · rcases hdom x y with h | h <;> simp [T, h]
      · intro z _ hz
        rcases hdom x z with h | h <;> simp [h, hz]
      · simp
    have hm : (∑ e, w e (Sum.inr y)) + 12 * k = 12 * (univ : Finset X).card := by
      rw [Fintype.sum_prod_type, ← hk y, ← sum_add_distrib]
      calc
        _ = ∑ _ : X, 12 := by
          apply sum_congr rfl
          intro x _
          simp [w, Nat.sub_add_cancel (hu x y)]
        _ = _ := by simp [Nat.mul_comm]
    have hr := hround (Sum.inr y)
    dsimp only at hr
    rw [hn] at hr
    omega
  · intro y x hx
    have h := hF (x, y)
    rw [(mem_filter.mp hx).2] at h
    simpa [w] using h
  · intro x
    have hn : (univ.filter (fun e => F e = Sum.inl x)).card =
        (univ.filter (fun y => x ∈ T y)).card := by
      rw [card_filter, card_filter, Fintype.sum_prod_type, sum_comm]
      apply sum_congr rfl
      intro y _
      rw [sum_eq_single x]
      · simp [T]
      · intro z _ hz
        rcases hdom z y with h | h <;> simp [h, hz]
      · simp
    have hm : (∑ e, w e (Sum.inl x)) = ∑ y, u x y := by
      rw [Fintype.sum_prod_type, sum_comm]
      apply sum_congr rfl
      intro y _
      simp [w]
    have hr := hround (Sum.inl x)
    dsimp only at hr
    rw [hn, hm] at hr
    exact hr

end WAM.CutRound
