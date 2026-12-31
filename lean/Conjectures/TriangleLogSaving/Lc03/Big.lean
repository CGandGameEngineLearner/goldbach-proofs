import Conjectures.TriangleLogSaving.Lc03.Shadow

open Finset
namespace BoolLC

private theorem bigRepresent {α ι : Type} [DecidableEq α] (P N : Finset α) (C : Finset ι)
    (x y : ι → Finset α)
    (hp : ∀ i ∈ C, x i ⊆ P) (hn : ∀ i ∈ C, y i ⊆ N)
    (hl : ∀ i ∈ C, ∀ j ∈ C, (y i ∩ y j).card ≤ (x i ∩ x j).card)
    (t : ℕ) :
    ∃ (D : Finset (Finset α)) (b : Finset α → Finset α),
      D ⊆ N.powersetCard t ∧ (∀ A ∈ D, b A ∈ P.powersetCard t) ∧
      Set.InjOn b D ∧ (∀ A ∈ D, ∀ B ∈ D, (A ∩ B).card ≤ (b A ∩ b B).card) ∧
      ∀ i ∈ C, (x i).card = t → (y i).card = t → ∃ A ∈ D, b A = x i := by
  classical
  let Z := (C.filter fun i => (x i).card = t ∧ (y i).card = t).image x
  have hZ : ∀ X ∈ Z, ∃ A : Finset α, ∃ i ∈ C, x i = X ∧ y i = A ∧
      X.card = t ∧ A.card = t := by
    intro X hX
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hX
    obtain ⟨hi, hx, hy⟩ := mem_filter.mp hi
    exact ⟨y i, i, hi, rfl, rfl, hx, hy⟩
  choose! f hf using hZ
  have hfi : Set.InjOn f Z := by
    intro X hX Y hY he
    obtain ⟨i, hi, hix, hiy, hx, ha⟩ := hf X hX
    obtain ⟨j, hj, hjx, hjy, hy, _⟩ := hf Y hY
    have hh := hl i hi j hj
    rw [hix, hjx, hiy, hjy, ← he, inter_self, ha] at hh
    exact (eq_of_subset_of_card_le inter_subset_left (hx.le.trans hh)).symm.trans
      (eq_of_subset_of_card_le inter_subset_right (hy.le.trans hh))
  let D := Z.image f
  have hD : ∀ A ∈ D, ∃ X ∈ Z, f X = A := fun _ h => mem_image.mp h
  choose! b hb using hD
  have rep : ∀ A ∈ D, ∃ i ∈ C, x i = b A ∧ y i = A ∧ (b A).card = t ∧ A.card = t := by
    intro A hA
    obtain ⟨hX, he⟩ := hb A hA
    simpa only [he] using hf (b A) hX
  refine ⟨D, b, ?_, ?_, ?_, ?_, ?_⟩
  · intro A hA
    obtain ⟨i, hi, _, rfl, _, h⟩ := rep A hA
    exact mem_powersetCard.mpr ⟨hn i hi, h⟩
  · intro A hA
    obtain ⟨i, hi, he, _, h, _⟩ := rep A hA
    exact mem_powersetCard.mpr ⟨he ▸ hp i hi, h⟩
  · intro A hA B hB he
    exact (hb A hA).2.symm.trans ((congrArg f he).trans (hb B hB).2)
  · intro A hA B hB
    obtain ⟨i, hi, hix, hiy, _⟩ := rep A hA
    obtain ⟨j, hj, hjx, hjy, _⟩ := rep B hB
    simpa only [hix, hiy, hjx, hjy] using hl i hi j hj
  · intro i hi hx hy
    have hm : x i ∈ Z := mem_image_of_mem x (mem_filter.mpr ⟨hi, hx, hy⟩)
    have he : f (x i) ∈ D := mem_image_of_mem f hm
    exact ⟨_, he, hfi (hb _ he).1 hm (hb _ he).2⟩

private theorem bigSum (n d : ℕ) :
    (∑ t ∈ range (n+1), (d * n.choose t + n.choose (t+1))) + 1 =
      (d+1) * 2^n := by
  have h := sum_range_succ' (fun t => n.choose t) (n+1)
  rw [sum_range_succ, Nat.sum_range_choose, Nat.choose_eq_zero_of_lt (by omega : n < n+1),
    Nat.add_zero, Nat.choose_zero_right] at h
  rw [sum_add_distrib, ← mul_sum, Nat.sum_range_choose, add_assoc, ← h, add_mul, one_mul]

theorem big_case {α ι : Type} [DecidableEq α] [DecidableEq ι] (P N : Finset α) (C : Finset ι)
    (x y : ι → Finset α)
    (hp : ∀ i ∈ C, x i ⊆ P) (hn : ∀ i ∈ C, y i ⊆ N)
    (hi : ∀ i ∈ C, ∀ j ∈ C, x i = x j → y i = y j → i = j)
    (hc : ∀ i ∈ C, ∀ j ∈ C, ∃ k ∈ C, x k = x i ∩ x j ∧ y k = y i ∩ y j)
    (hw : ∀ i ∈ C, (x i).card = (y i).card ∨ (x i).card = (y i).card + 1)
    (hd : N.card + 4 ≤ P.card) (hs : N.card ≤ 9) :
    C.card + 1 ≤ (P.card - N.card + 2) * 2 ^ N.card := by
  classical
  have bounds (i) (h : i ∈ C) (j) (g : j ∈ C) :
      (y i ∩ y j).card ≤ (x i ∩ x j).card ∧
      (x i ∩ x j).card ≤ (y i ∩ y j).card + 1 := by
    obtain ⟨k, hk, e, f⟩ := hc i h j g
    rw [← e, ← f]
    have := hw k hk
    omega
  let E := C.filter fun i => ∃ k ∈ C, y k = y i ∧ x k ⊂ x i
  have rest : (C \ E).card ≤ 2 ^ N.card := by
    rw [← card_powerset]
    apply card_le_card_of_injOn y
    · intro i h
      exact mem_powerset.mpr (hn i (mem_sdiff.mp h).1)
    · intro i h j g e
      obtain ⟨h, hiE⟩ := mem_sdiff.mp h
      obtain ⟨g, hjE⟩ := mem_sdiff.mp g
      obtain ⟨k, hk, ex, ey⟩ := hc i h j g
      rw [e, inter_self] at ey
      have a : x k ⊆ x i := ex.symm ▸ inter_subset_left
      have b : x k ⊆ x j := ex.symm ▸ inter_subset_right
      have c : x i ⊆ x k := by
        by_contra q
        exact hiE (mem_filter.mpr ⟨h, k, hk, ey.trans e.symm, a, q⟩)
      have d : x j ⊆ x k := by
        by_contra q
        exact hjE (mem_filter.mpr ⟨g, k, hk, ey, b, q⟩)
      exact hi i h j g (Subset.antisymm (c.trans b) (d.trans a)) e
  have extra (i) (h : i ∈ E) :
      (x i).card = (y i).card + 1 ∧
      ∃ k ∈ C, (x k).card = (y i).card ∧ (y k).card = (y i).card ∧ x k ⊆ x i := by
    obtain ⟨hiC, k, hk, e, s⟩ := mem_filter.mp h
    have a := hw k hk
    rw [e] at a
    have b := hw i hiC
    have c := card_lt_card s
    exact ⟨by omega, k, hk, by omega, congrArg card e, s.1⟩
  have hx : Set.InjOn x E := by
    intro i h j g e
    have a := (extra i h).1
    have b := (extra j g).1
    have u := (mem_filter.mp h).1
    have v := (mem_filter.mp g).1
    have q := (bounds i u j v).2
    rw [e, inter_self] at q
    rw [e] at a
    exact hi i u j v e ((eq_of_subset_of_card_le inter_subset_left (by omega :
      (y i).card ≤ (y i ∩ y j).card)).symm.trans
      (eq_of_subset_of_card_le inter_subset_right (by omega)))
  let n := N.card
  let d := P.card - N.card
  have level : ∀ t ∈ range (n+1), (E.filter fun i => (y i).card = t).card ≤
      d * n.choose t + n.choose (t+1) := by
    intro t ht
    obtain ⟨D, b, hD, hb, hbi, hbc, rep⟩ :=
      bigRepresent P N C x y hp hn (fun i h j g => (bounds i h j g).1) t
    refine le_trans ?_ (shadow P N t D b hD hb hbi hbc
      (Nat.le_of_lt_succ (mem_range.mp ht)) hd hs)
    apply card_le_card_of_injOn x
    · intro i h
      obtain ⟨h, et⟩ := mem_filter.mp h
      obtain ⟨e, k, hk, a, c, s⟩ := extra i h
      obtain ⟨A, hA, ea⟩ := rep k hk (a.trans et) (c.trans et)
      exact mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨hp i (mem_filter.mp h).1, by omega⟩, A, hA, ea.symm ▸ s⟩
    · exact fun _ h _ g => hx (mem_filter.mp h).1 (mem_filter.mp g).1
  have hh : Set.MapsTo (fun i => (y i).card) E (range (n+1)) := by
    intro i h
    exact mem_range.mpr (Nat.lt_succ_of_le (card_le_card (hn i (mem_filter.mp h).1)))
  have es : E.card + 1 ≤ (d+1)*2^n := by
    rw [card_eq_sum_card_fiberwise hh, ← bigSum]
    exact Nat.add_le_add_right (sum_le_sum level) 1
  change C.card + 1 ≤ (d+2)*2^n
  have ce := card_sdiff_add_card_eq_card (show E ⊆ C from filter_subset _ _)
  rw [show d+2 = (d+1)+1 by rfl, add_mul (d+1), one_mul]
  change (C \ E).card ≤ 2^n at rest
  omega

end BoolLC
