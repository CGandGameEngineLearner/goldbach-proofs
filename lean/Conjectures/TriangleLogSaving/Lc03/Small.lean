import Mathlib

open Finset
namespace BoolLC

private theorem sumCompl {α : Type} [DecidableEq α] (R : Finset α) (F : Finset α → ℕ) :
    ∑ W ∈ R.powerset, F (R \ W) = ∑ W ∈ R.powerset, F W := by
  refine sum_bij' (fun W _ => R \ W) (fun W _ => R \ W)
    (fun _ _ => mem_powerset.mpr sdiff_subset) (fun _ _ => mem_powerset.mpr sdiff_subset)
    (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h))
    (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h)) (fun _ _ => rfl)

private theorem sumBound {α : Type} [DecidableEq α] (R : Finset α) (F : Finset α → ℕ)
    (M d : ℕ) (hd : d = 2 ∨ d = 3) (hr : d ≤ R.card)
    (hf : ∀ W ∈ R.powerset, F W ≤ M)
    (hh : ∀ W ∈ R.powerset, 2 ≤ W.card → 2 * F W ≤ M)
    (hz : ∀ W ∈ R.powerset, R.card + 1 < W.card + d → F W = 0) :
    2 * (∑ W ∈ R.powerset, F W) ≤
      2 ^ R.card * M + (if d = 2 then R.card * M else 0) := by
  let b := fun W : Finset α => if W.card ≤ 1 then M else 0
  let c := fun W : Finset α => if d = 2 ∧ W.card = 1 then M else 0
  have aux (W : Finset α) (h : W ∈ R.powerset) :
      2 * F W + b (R \ W) ≤ M + b W + c (R \ W) := by
    have hle := hf W h
    have hhalf := hh W h
    have hzero := hz W h
    have hs := card_le_card (mem_powerset.mp h)
    unfold b c
    rw [card_sdiff_of_subset (mem_powerset.mp h)]
    split_ifs <;> omega
  have s := sum_le_sum aux
  rw [sum_add_distrib, ← mul_sum, sumCompl R b, sum_add_distrib,
    sum_add_distrib, sumCompl R c, sum_const, smul_eq_mul, card_powerset] at s
  have e : ∑ W ∈ R.powerset, c W = if d = 2 then R.card * M else 0 := by
    by_cases he : d = 2
    · simp only [c, he, true_and, ite_true, ← sum_filter]
      have eq : R.powerset.filter (fun W => W.card = 1) = powersetCard 1 R := by
        ext W
        simp [mem_powersetCard]
      rw [eq, sum_const, smul_eq_mul, card_powersetCard, Nat.choose_one_right]
    · simp [c, he]
  rw [e] at s
  omega

private theorem numeric (a r q d n : ℕ) (hd : d = 2 ∨ d = 3) (hr : d ≤ r)
    (he : r + q = n + d)
    (h : 2 * a ≤ 2 ^ r * 2 ^ q + (if d = 2 then r * 2 ^ q else 0)) :
    a ≤ (d + 1) * 2 ^ n := by
  have eq : 2 ^ r * 2 ^ q = 2 ^ n * (2 : ℕ) ^ d := by rw [← pow_add, he, pow_add]
  rcases hd with hd | hd <;> subst d
  · have hpow : 2 * r ≤ 2 ^ r := by
      have hlt : r - 1 < 2 ^ (r - 1) := Nat.lt_two_pow_self
      calc
        _ ≤ 2 * 2 ^ (r - 1) := by omega
        _ = _ := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ r)]
    have hu := Nat.mul_le_mul_right (2 ^ q) hpow
    rw [mul_assoc, eq] at hu
    rw [eq, ite_eq_left rfl] at h
    omega
  · rw [eq, ite_eq_right (by decide : (3 : ℕ) ≠ 2)] at h
    omega

variable {α ι : Type} [DecidableEq α] [DecidableEq ι]

private theorem fiberSize (D : Finset (Finset α)) (R Q W : Finset α)
    (h : ∀ X ∈ D, X ⊆ R ∪ Q) :
    (D.filter (fun X => X ∩ R = W)).card ≤ 2 ^ Q.card := by
  rw [← card_powerset]
  refine card_le_card_of_injOn (fun X => X ∩ Q)
    (fun X _ => mem_powerset.mpr inter_subset_right) ?_
  intro X hX Y hY eq
  obtain ⟨hx, hx'⟩ := mem_filter.mp hX
  obtain ⟨hy, hy'⟩ := mem_filter.mp hY
  have ax := h X hx
  have ay := h Y hy
  change X ∩ Q = Y ∩ Q at eq
  ext z
  have er := Finset.ext_iff.mp (hx'.trans hy'.symm) z
  have es := Finset.ext_iff.mp eq z
  grind

private theorem fiberHalf (D : Finset (Finset α)) (R Q W : Finset α)
    (h : ∀ X ∈ D, X ⊆ R ∪ Q) (t : α) (ht : t ∈ Q)
    (hf : ∀ X ∈ D, X ∩ R = W → t ∈ X) :
    2 * (D.filter (fun X => X ∩ R = W)).card ≤ 2 ^ Q.card := by
  have e : 2 ^ Q.card = 2 * (Q.erase t).powerset.card := by
    rw [card_powerset, mul_comm, ← pow_succ, card_erase_add_one ht]
  rw [e]
  apply Nat.mul_le_mul_left
  refine card_le_card_of_injOn (fun X => X ∩ Q.erase t)
    (fun X _ => mem_powerset.mpr inter_subset_right) ?_
  intro X hX Y hY eq
  obtain ⟨hx, hx'⟩ := mem_filter.mp hX
  obtain ⟨hy, hy'⟩ := mem_filter.mp hY
  have ax := h X hx
  have ay := h Y hy
  have tx := hf X hx hx'
  have ty := hf Y hy hy'
  change X ∩ Q.erase t = Y ∩ Q.erase t at eq
  ext z
  have er := Finset.ext_iff.mp (hx'.trans hy'.symm) z
  have es := Finset.ext_iff.mp eq z
  grind

omit [DecidableEq ι] in
private theorem fixedCoord (N : Finset α) (C : Finset ι) (x y : ι → Finset α)
    (hn : ∀ i ∈ C, y i ⊆ N)
    (hc : ∀ i ∈ C, ∀ j ∈ C, ∃ k ∈ C, x k = x i ∩ x j ∧ y k = y i ∩ y j)
    (hw : ∀ i ∈ C, (x i).card = (y i).card ∨ (x i).card = (y i).card + 1)
    (g : α → α) (hg : ∀ i ∈ C, ∀ t ∈ y i, g t ∈ x i)
    (W : Finset α) (hW : 2 ≤ W.card) (h : ∃ i ∈ C, W ⊆ x i) :
    ∃ t ∈ N.image g, ∀ i ∈ C, W ⊆ x i → t ∈ x i := by
  obtain ⟨j, hj, hjw⟩ := h
  have hne : (C.filter (fun i => W ⊆ x i)).Nonempty := ⟨j, mem_filter.mpr ⟨hj, hjw⟩⟩
  obtain ⟨i, hi, hmin⟩ := exists_min_image _ (fun i => (x i).card) hne
  obtain ⟨hic, hiw⟩ := mem_filter.mp hi
  have hpos : 0 < (y i).card := by
    have := card_le_card hiw
    have := hw i hic
    omega
  obtain ⟨a, ha⟩ := card_pos.mp hpos
  refine ⟨g a, mem_image_of_mem g (hn i hic ha), ?_⟩
  intro b hb hbw
  obtain ⟨k, hk, he, -⟩ := hc i hic b hb
  have hm := hmin k (mem_filter.mpr ⟨hk, he.symm ▸ subset_inter hiw hbw⟩)
  have heq := eq_of_subset_of_card_le (show x k ⊆ x i by rw [he]; exact inter_subset_left) hm
  exact (mem_inter.mp (show g a ∈ x i ∩ x b by rw [← he, heq]; exact hg i hic a ha)).2

private theorem room (P N X Y : Finset α) (g : α → α) (hy : Y ⊆ N)
    (hx : X.card ≤ Y.card + 1) (hg : Y.image g ⊆ X) :
    (X ∩ (P \ N.image g)).card + (N.image g).card ≤ N.card + 1 := by
  have h1 : N.image g ⊆ Y.image g ∪ (N \ Y).image g := by
    intro t ht
    obtain ⟨a, ha, rfl⟩ := mem_image.mp ht
    by_cases he : a ∈ Y
    · exact mem_union_left _ (mem_image_of_mem _ he)
    · exact mem_union_right _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨ha, he⟩))
  have e1 := (card_le_card h1).trans (card_union_le _ _)
  have e2 : ((N \ Y).image g).card ≤ N.card - Y.card :=
    card_image_le.trans (card_sdiff_of_subset hy).le
  have h2 : X ∩ (P \ N.image g) ∪ Y.image g ⊆ X := union_subset inter_subset_left hg
  have e3 := card_le_card h2
  have dis : Disjoint (X ∩ (P \ N.image g)) (Y.image g) := by
    exact disjoint_left.mpr fun _ ha hb =>
      (mem_sdiff.mp (mem_inter.mp ha).2).2 (image_mono g hy hb)
  rw [card_union_of_disjoint dis] at e3
  have := card_le_card hy
  omega

omit [DecidableEq ι] in
private theorem familyBound (P N : Finset α) (C : Finset ι)
    (x y : ι → Finset α)
    (hp : ∀ i ∈ C, x i ⊆ P) (hn : ∀ i ∈ C, y i ⊆ N)
    (hc : ∀ i ∈ C, ∀ j ∈ C, ∃ k ∈ C, x k = x i ∩ x j ∧ y k = y i ∩ y j)
    (hw : ∀ i ∈ C, (x i).card = (y i).card ∨ (x i).card = (y i).card + 1)
    (hd : P.card = N.card + 2 ∨ P.card = N.card + 3)
    (g : α → α) (hg : ∀ i ∈ C, ∀ t ∈ y i, g t ∈ x i) (hm : ∀ t ∈ N, g t ∈ P)
    (D : Finset (Finset α)) (hD : ∀ X ∈ D, X = ∅ ∨ ∃ i ∈ C, x i = X) :
    D.card ≤ (P.card - N.card + 1) * 2 ^ N.card := by
  let Q := N.image g
  let R := P \ Q
  let d := P.card - N.card
  have hq : Q ⊆ P := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
    exact hm b hb
  have hqn : Q.card ≤ N.card := card_image_le
  have hr : R.card = P.card - Q.card := card_sdiff_of_subset hq
  have hd' : d = 2 ∨ d = 3 := by unfold d; omega
  have hrd : d ≤ R.card := by unfold d; omega
  have he : R.card + Q.card = N.card + d := by unfold d; omega
  have sub (X) (hX : X ∈ D) : X ⊆ R ∪ Q := by
    have e : R ∪ Q = P := sdiff_union_of_subset hq
    rw [e]
    rcases hD X hX with rfl | ⟨i, hi, rfl⟩
    · exact empty_subset _
    · exact hp i hi
  let F := fun W => (D.filter (fun X => X ∩ R = W)).card
  have s : ∑ W ∈ R.powerset, F W = D.card := by
    unfold F
    rw [sum_card_fiberwise_eq_card_filter D R.powerset (fun X => X ∩ R),
      filter_true_of_mem (fun X _ => mem_powerset.mpr inter_subset_right)]
  rw [← s]
  apply numeric _ R.card Q.card d _ hd' hrd he
  refine sumBound R F _ d hd' hrd (fun W _ => fiberSize D R Q W sub) ?_ ?_
  · intro W _ hw2
    by_cases hnz : F W = 0
    · rw [hnz, mul_zero]; exact Nat.zero_le _
    have hex (X) (hX : X ∈ D) (hx : X ∩ R = W) : ∃ i ∈ C, x i = X := by
      rcases hD X hX with rfl | h
      · simp only [empty_inter] at hx
        rw [← hx, card_empty] at hw2
        omega
      · exact h
    obtain ⟨X, hX⟩ := card_pos.mp (Nat.pos_of_ne_zero hnz)
    obtain ⟨hX, hx⟩ := mem_filter.mp hX
    obtain ⟨i, hi, rfl⟩ := hex X hX hx
    obtain ⟨t, ht, hfix⟩ := fixedCoord N C x y hn hc hw g hg W hw2
      ⟨i, hi, by rw [← hx]; exact inter_subset_left⟩
    apply fiberHalf D R Q W sub t ht
    intro Y hY hy
    obtain ⟨j, hj, rfl⟩ := hex Y hY hy
    exact hfix j hj (by rw [← hy]; exact inter_subset_left)
  · intro W _ hw'
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro X hX
    obtain ⟨hX, hx⟩ := mem_filter.mp hX
    rcases hD X hX with rfl | ⟨i, hi, rfl⟩
    · rw [← hx, empty_inter, card_empty] at hw'
      omega
    · have hl := hw i hi
      have e : (x i ∩ R).card + Q.card ≤ N.card + 1 := by
        apply room P N (x i) (y i) g (hn i hi) (by omega)
        intro t ht
        obtain ⟨a, ha, rfl⟩ := mem_image.mp ht
        exact hg i hi a ha
      rw [hx] at e
      omega

theorem small_case {α ι : Type} [DecidableEq α] [DecidableEq ι] (P N : Finset α) (C : Finset ι)
    (x y : ι → Finset α)
    (hp : ∀ i ∈ C, x i ⊆ P) (hn : ∀ i ∈ C, y i ⊆ N)
    (hi : ∀ i ∈ C, ∀ j ∈ C, x i = x j → y i = y j → i = j)
    (hc : ∀ i ∈ C, ∀ j ∈ C, ∃ k ∈ C, x k = x i ∩ x j ∧ y k = y i ∩ y j)
    (hw : ∀ i ∈ C, (x i).card = (y i).card ∨ (x i).card = (y i).card + 1)
    (hd : P.card = N.card + 2 ∨ P.card = N.card + 3)
    (g : α → α) (hg : ∀ i ∈ C, ∀ t ∈ y i, g t ∈ x i) (hm : ∀ t ∈ N, g t ∈ P) :
    C.card + 1 ≤ (P.card - N.card + 2) * 2 ^ N.card := by
  let Z := C.filter fun i => (x i).card = (y i).card
  let B := C.filter fun i => ¬ (x i).card = (y i).card
  have splitC : Z.card + B.card = C.card := card_filter_add_card_filter_not (fun i => (x i).card = (y i).card)
  have hz : Z.card ≤ 2 ^ N.card := by
    rw [← card_powerset]
    refine card_le_card_of_injOn y (fun i h => mem_powerset.mpr (hn i (mem_filter.mp h).1)) ?_
    intro i hi' j hj' e
    obtain ⟨hi', ei⟩ := mem_filter.mp hi'
    obtain ⟨hj', ej⟩ := mem_filter.mp hj'
    obtain ⟨k, hk, hx, hy⟩ := hc i hi' j hj'
    rw [e, inter_self] at hy
    have hl := hw k hk
    rw [hy] at hl
    rw [e] at ei
    have h1 := eq_of_subset_of_card_le (show x k ⊆ x i by rw [hx]; exact inter_subset_left)
      (by omega)
    have h2 := eq_of_subset_of_card_le (show x k ⊆ x j by rw [hx]; exact inter_subset_right)
      (by omega)
    exact hi i hi' j hj' (h1.symm.trans h2) e
  have inj : Set.InjOn x B := by
    intro i hi' j hj' e
    obtain ⟨hi', ei⟩ := mem_filter.mp hi'
    obtain ⟨hj', ej⟩ := mem_filter.mp hj'
    obtain ⟨k, hk, hx, hy⟩ := hc i hi' j hj'
    rw [e, inter_self] at hx
    have hl := hw k hk
    rw [hx] at hl
    have wi := (hw i hi').resolve_left ei
    have wj := (hw j hj').resolve_left ej
    rw [e] at wi
    have h1 := eq_of_subset_of_card_le (show y k ⊆ y i by rw [hy]; exact inter_subset_left)
      (by omega)
    have h2 := eq_of_subset_of_card_le (show y k ⊆ y j by rw [hy]; exact inter_subset_right)
      (by omega)
    exact hi i hi' j hj' e (h1.symm.trans h2)
  have hne : ∅ ∉ B.image x := by
    intro h
    obtain ⟨i, hi', he⟩ := mem_image.mp h
    obtain ⟨hi', ei⟩ := mem_filter.mp hi'
    have hl := (hw i hi').resolve_left ei
    rw [he, card_empty] at hl
    omega
  have hb := familyBound P N C x y hp hn hc hw hd g hg hm (insert ∅ (B.image x)) (by
    intro X hX
    rcases mem_insert.mp hX with h | h
    · exact Or.inl h
    · obtain ⟨i, hi', he⟩ := mem_image.mp h
      exact Or.inr ⟨i, (mem_filter.mp hi').1, he⟩)
  rw [card_insert_of_notMem hne, card_image_of_injOn inj] at hb
  rw [show P.card - N.card + 2 = (P.card - N.card + 1) + 1 by omega, add_mul, one_mul]
  omega

end BoolLC
