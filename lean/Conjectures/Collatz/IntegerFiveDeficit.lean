import Mathlib

namespace Conjectures.Collatz.IntegerFiveDeficitProof

open scoped Classical

private def pos (s : Finset ℕ) (i : ℕ) : ℕ :=
  i + ((Finset.range i) ∩ s).card

private def C (n : ℕ) (s : Finset ℕ) (r : ℕ) : ℕ :=
  ((Finset.range n).filter (fun i => pos s i % 4 = r)).card

private def V (n : ℕ) (s : Finset ℕ) : ℕ :=
  (Finset.range 4).sum (fun r => (C n s r) ^ 2)

private lemma pos_zero (s : Finset ℕ) : pos s 0 = 0 := by
  simp [pos]

private lemma pos_succ (s : Finset ℕ) (i : ℕ) :
    pos s (i + 1) = pos s i + if i ∈ s then 2 else 1 := by
  unfold pos
  have hrange : Finset.range (i + 1) ∩ s =
      if i ∈ s then insert i (Finset.range i ∩ s) else Finset.range i ∩ s := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_range]
    split_ifs with hi
    · simp only [Finset.mem_insert, Finset.mem_inter, Finset.mem_range]
      constructor
      · rintro ⟨hx, hxs⟩
        by_cases hxi : x = i
        · exact Or.inl hxi
        · exact Or.inr ⟨by omega, hxs⟩
      · rintro (rfl | ⟨hx, hxs⟩)
        · exact ⟨by omega, hi⟩
        · exact ⟨by omega, hxs⟩
    · simp only [Finset.mem_inter, Finset.mem_range]
      constructor
      · rintro ⟨hx, hxs⟩
        have hxi : x ≠ i := fun h => hi (h ▸ hxs)
        exact ⟨by omega, hxs⟩
      · rintro ⟨hx, hxs⟩
        exact ⟨by omega, hxs⟩
  rw [hrange]
  split_ifs with hi
  · have hni : i ∉ Finset.range i ∩ s := by simp
    rw [Finset.card_insert_of_notMem hni]
    omega
  · omega

private lemma pos_strictMono (s : Finset ℕ) : StrictMono (pos s) := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  rw [pos_succ]
  split_ifs <;> omega

private lemma pos_end {n : ℕ} {s : Finset ℕ} (hs : s ⊆ Finset.range n) :
    pos s n = n + s.card := by
  unfold pos
  rw [Finset.inter_eq_right.2 hs]

private lemma C_sum (n : ℕ) (s : Finset ℕ) :
    C n s 0 + C n s 1 + C n s 2 + C n s 3 = n := by
  have hpart : (∑ r ∈ Finset.range 4, C n s r) = n := by
    unfold C
    rw [← Finset.card_biUnion]
    · have hunion : (Finset.range 4).biUnion (fun r => (Finset.range n).filter (fun i => pos s i % 4 = r)) =
          Finset.range n := by
        ext i
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        constructor
        · rintro ⟨_, _, hi, _⟩
          exact hi
        · intro hi
          exact ⟨pos s i % 4, Nat.mod_lt _ (by decide), hi, rfl⟩
      rw [hunion, Finset.card_range]
    · intro r1 _ r2 _ hne
      refine Finset.disjoint_left.2 fun i hi1 hi2 => ?_
      have h1 := (Finset.mem_filter.1 hi1).2
      have h2 := (Finset.mem_filter.1 hi2).2
      exact hne (h1.symm.trans h2)
  simpa [Finset.sum_range_succ, add_assoc] using hpart

private lemma V_eq (n : ℕ) (s : Finset ℕ) :
    V n s = (C n s 0) ^ 2 + (C n s 1) ^ 2 + (C n s 2) ^ 2 + (C n s 3) ^ 2 := by
  simp [V, Finset.sum_range_succ, add_assoc]

private lemma C_le_t {t a : ℕ} {s : Finset ℕ}
    (hs : s ⊆ Finset.range (2 * t + a)) (hcard : s.card = 2 * t - a) (ha : a ≤ t)
    (r : ℕ) (hr : r < 4) :
    C (2 * t + a) s r ≤ t := by
  let n := 2 * t + a
  have hpend : pos s n = 4 * t := by
    rw [pos_end hs, hcard]
    omega
  have himg : ((Finset.range n).filter (fun i => pos s i % 4 = r)).image (pos s) ⊆
      (Finset.range t).image (fun k => 4 * k + r) := by
    intro y hy
    rcases Finset.mem_image.1 hy with ⟨i, hi, rfl⟩
    rw [Finset.mem_filter, Finset.mem_range] at hi
    have hlt : pos s i < 4 * t := by
      rw [← hpend]
      exact pos_strictMono s hi.1
    refine Finset.mem_image.2 ⟨pos s i / 4, Finset.mem_range.2 (by omega), ?_⟩
    omega
  calc
    C n s r = (((Finset.range n).filter (fun i => pos s i % 4 = r)).image (pos s)).card :=
      (Finset.card_image_of_injective _ (pos_strictMono s).injective).symm
    _ ≤ ((Finset.range t).image (fun k => 4 * k + r)).card := Finset.card_le_card himg
    _ ≤ (Finset.range t).card := Finset.card_image_le
    _ = t := Finset.card_range t

private lemma quad_sorted_bound {t a m x1 x2 x3 x4 : ℕ}
    (ht : 0 < t) (ha : a ≤ t)
    (h12 : x2 ≤ x1) (h23 : x3 ≤ x2) (h34 : x4 ≤ x3)
    (h1t : x1 ≤ t) (hm : m ≤ x4)
    (hsum : x1 + x2 + x3 + x4 = 2 * t + a) :
    (x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2 + a * m ≤ 2 * t ^ 2 + a ^ 2) ∧
    (x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2 = 2 * t ^ 2 + a ^ 2 → x4 = 0) := by
  have hident :
      (2 * (t : ℤ) ^ 2 + (a : ℤ) ^ 2) -
        ((x1 : ℤ) ^ 2 + (x2 : ℤ) ^ 2 + (x3 : ℤ) ^ 2 + (x4 : ℤ) ^ 2 + (a : ℤ) * (x4 : ℤ)) =
      ((t : ℤ) - (x1 : ℤ)) * (((t : ℤ) - (a : ℤ)) + ((x1 : ℤ) - (x3 : ℤ))) +
      ((t : ℤ) - (x2 : ℤ)) * (((t : ℤ) - (a : ℤ)) + ((x2 : ℤ) - (x3 : ℤ))) +
      (x4 : ℤ) * ((x3 : ℤ) - (x4 : ℤ)) := by
    have hsumZ : (x1 : ℤ) + (x2 : ℤ) + (x3 : ℤ) + (x4 : ℤ) = 2 * (t : ℤ) + (a : ℤ) := by
      exact_mod_cast hsum
    have hx4 : (x4 : ℤ) = 2 * (t : ℤ) + (a : ℤ) - (x1 : ℤ) - (x2 : ℤ) - (x3 : ℤ) := by
      linarith
    rw [hx4]
    ring
  have hnn1 : 0 ≤ ((t : ℤ) - (x1 : ℤ)) * (((t : ℤ) - (a : ℤ)) + ((x1 : ℤ) - (x3 : ℤ))) :=
    mul_nonneg (by omega) (by omega)
  have hnn2 : 0 ≤ ((t : ℤ) - (x2 : ℤ)) * (((t : ℤ) - (a : ℤ)) + ((x2 : ℤ) - (x3 : ℤ))) :=
    mul_nonneg (by omega) (by omega)
  have hnn3 : 0 ≤ (x4 : ℤ) * ((x3 : ℤ) - (x4 : ℤ)) :=
    mul_nonneg (by omega) (by omega)
  have hle_x4 : x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2 + a * x4 ≤ 2 * t ^ 2 + a ^ 2 := by
    have hZ : (x1 : ℤ) ^ 2 + (x2 : ℤ) ^ 2 + (x3 : ℤ) ^ 2 + (x4 : ℤ) ^ 2 + (a : ℤ) * (x4 : ℤ) ≤
        2 * (t : ℤ) ^ 2 + (a : ℤ) ^ 2 := by linarith
    exact_mod_cast hZ
  refine ⟨?_, ?_⟩
  · have : a * m ≤ a * x4 := Nat.mul_le_mul_left a hm
    omega
  · intro heq
    by_cases ha0 : a = 0
    · subst ha0
      push_cast at hident hnn1 hnn2
      have heqZ : (x1 : ℤ) ^ 2 + (x2 : ℤ) ^ 2 + (x3 : ℤ) ^ 2 + (x4 : ℤ) ^ 2 = 2 * (t : ℤ) ^ 2 := by
        exact_mod_cast heq
      have h1 : ((t : ℤ) - (x1 : ℤ)) * (((t : ℤ) - 0) + ((x1 : ℤ) - (x3 : ℤ))) = 0 := by
        linarith
      have h2 : ((t : ℤ) - (x2 : ℤ)) * (((t : ℤ) - 0) + ((x2 : ℤ) - (x3 : ℤ))) = 0 := by
        linarith
      have hx1 : x1 = t := by
        rcases mul_eq_zero.1 h1 with h | h <;> omega
      have hx2 : x2 = t := by
        rcases mul_eq_zero.1 h2 with h | h <;> omega
      omega
    · have : a * x4 = 0 := by omega
      rcases Nat.mul_eq_zero.1 this with h | h
      · exact absurd h ha0
      · exact h

private lemma sort4 (c0 c1 c2 c3 : ℕ) :
    ∃ x1 x2 x3 x4 : ℕ,
      x2 ≤ x1 ∧ x3 ≤ x2 ∧ x4 ≤ x3 ∧
      x1 + x2 + x3 + x4 = c0 + c1 + c2 + c3 ∧
      x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2 = c0 ^ 2 + c1 ^ 2 + c2 ^ 2 + c3 ^ 2 ∧
      (∀ B, c0 ≤ B → c1 ≤ B → c2 ≤ B → c3 ≤ B → x1 ≤ B) ∧
      (∀ m, m ≤ c0 → m ≤ c1 → m ≤ c2 → m ≤ c3 → m ≤ x4) ∧
      (x4 = 0 → c0 = 0 ∨ c1 = 0 ∨ c2 = 0 ∨ c3 = 0) := by
  let a1 := max c0 c1
  let b1 := min c0 c1
  let a2 := max c2 c3
  let b2 := min c2 c3
  let y1 := max a1 a2
  let m1 := min a1 a2
  let m2 := max b1 b2
  let y4 := min b1 b2
  let y2 := max m1 m2
  let y3 := min m1 m2
  refine ⟨y1, y2, y3, y4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [y1, y2, m1, m2, a1, b1, a2, b2]
    omega
  · dsimp [y2, y3]
    exact min_le_max
  · dsimp [y3, y4, m1, m2, a1, b1, a2, b2]
    omega
  · dsimp [y1, y2, y3, y4, m1, m2, a1, b1, a2, b2]
    omega
  · have hpair : ∀ u v : ℕ, (max u v) ^ 2 + (min u v) ^ 2 = u ^ 2 + v ^ 2 := by
      intro u v
      rcases le_total u v with h | h <;> simp [h, add_comm]
    have h1 := hpair c0 c1
    have h2 := hpair c2 c3
    have h3 := hpair a1 a2
    have h4 := hpair b1 b2
    have h5 := hpair m1 m2
    dsimp only [y1, y2, y3, y4, m1, m2, a1, b1, a2, b2] at *
    linarith
  · intro B h0 h1 h2 h3
    dsimp [y1, a1, a2]
    omega
  · intro m h0 h1 h2 h3
    dsimp [y4, b1, b2]
    omega
  · intro h0
    dsimp [y4, b1, b2] at h0
    omega

private lemma jump_over_missing {t a : ℕ} {s : Finset ℕ}
    (hs : s ⊆ Finset.range (2 * t + a)) (hcard : s.card = 2 * t - a) (ha : a ≤ t)
    (y : ℕ) (hy0 : 0 < y) (hylt : y < 4 * t)
    (hmiss : ∀ i < 2 * t + a, pos s i ≠ y) :
    (∃ i < 2 * t + a, pos s i = y - 1) ∧
    (y + 1 < 4 * t → ∃ j < 2 * t + a, pos s j = y + 1) := by
  let n := 2 * t + a
  have hpend : pos s n = 4 * t := by
    rw [pos_end hs, hcard]
    omega
  let S := (Finset.range (n + 1)).filter (fun i => y < pos s i)
  have hSnonempty : S.Nonempty := by
    refine ⟨n, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_⟩⟩
    rw [hpend]
    exact hylt
  let j := S.min' hSnonempty
  have hjmem : j ∈ S := Finset.min'_mem S hSnonempty
  have hjle : j ≤ n := by
    have := Finset.mem_range.1 (Finset.mem_filter.1 hjmem).1
    omega
  have hjgt : y < pos s j := (Finset.mem_filter.1 hjmem).2
  have hjpos : 0 < j := by
    by_contra h0
    have hj0 : j = 0 := by omega
    rw [hj0, pos_zero] at hjgt
    omega
  let i := j - 1
  have hij : j = i + 1 := by omega
  have hilt : i < n := by omega
  have hile : pos s i ≤ y := by
    by_contra hgt
    have hiS : i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by omega⟩
    have := Finset.min'_le S i hiS
    omega
  have hine : pos s i ≠ y := hmiss i hilt
  have hstep : pos s j = pos s i + if i ∈ s then 2 else 1 := by
    rw [hij, pos_succ]
  have hpos_i : pos s i = y - 1 := by
    split_ifs at hstep <;> omega
  have hpos_j : pos s j = y + 1 := by
    split_ifs at hstep <;> omega
  refine ⟨⟨i, hilt, hpos_i⟩, fun hy1 => ?_⟩
  have hjlt : j < n := by
    by_contra hge
    have hjn : j = n := by omega
    rw [hjn, hpend] at hpos_j
    omega
  exact ⟨j, hjlt, hpos_j⟩

private lemma V_eq_of_C_zero {t a : ℕ} {s : Finset ℕ}
    (ht : 0 < t) (ha : a ≤ t)
    (hs : s ⊆ Finset.range (2 * t + a)) (hcard : s.card = 2 * t - a)
    (r : ℕ) (hr : r < 4) (hCr : C (2 * t + a) s r = 0) :
    V (2 * t + a) s = 2 * t ^ 2 + a ^ 2 := by
  let n := 2 * t + a
  change C n s r = 0 at hCr
  change V n s = 2 * t ^ 2 + a ^ 2
  have hmiss_r : ∀ i < n, pos s i % 4 ≠ r := by
    intro i hi heq
    have hmem : i ∈ (Finset.range n).filter (fun i => pos s i % 4 = r) :=
      Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, heq⟩
    have hpos : 0 < C n s r := Finset.card_pos.2 ⟨i, hmem⟩
    omega
  have hr_ne0 : r ≠ 0 := by
    intro hr0
    subst hr0
    have := hmiss_r 0 (by omega)
    rw [pos_zero] at this
    exact this rfl
  have hC_ge_of_hit : ∀ q < 4, (∀ k < t, ∃ i < n, pos s i = 4 * k + q) → C n s q = t := by
    intro q hq hhit
    have hle : C n s q ≤ t := C_le_t hs hcard ha q hq
    have hge : t ≤ C n s q := by
      let f : ℕ → ℕ := fun k =>
        if hk : k < t then Classical.choose (hhit k hk) else 0
      have hf_mem : ∀ k ∈ Finset.range t, f k ∈ (Finset.range n).filter (fun i => pos s i % 4 = q) := by
        intro k hk
        have hkt : k < t := Finset.mem_range.1 hk
        dsimp [f]
        rw [dite_eq_left hkt]
        have hspec := Classical.choose_spec (hhit k hkt)
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨hspec.1, ?_⟩
        rw [hspec.2]
        omega
      have hf_inj : Set.InjOn f (Finset.range t) := by
        intro k1 hk1 k2 hk2 heq
        have hk1t : k1 < t := Finset.mem_range.1 hk1
        have hk2t : k2 < t := Finset.mem_range.1 hk2
        dsimp [f] at heq
        rw [dite_eq_left hk1t, dite_eq_left hk2t] at heq
        have h1 := (Classical.choose_spec (hhit k1 hk1t)).2
        have h2 := (Classical.choose_spec (hhit k2 hk2t)).2
        rw [heq] at h1
        omega
      calc
        t = (Finset.range t).card := (Finset.card_range t).symm
        _ = ((Finset.range t).image f).card := (Finset.card_image_of_injOn hf_inj).symm
        _ ≤ C n s q := by
          refine Finset.card_le_card ?_
          intro x hx
          rcases Finset.mem_image.1 hx with ⟨k, hk, rfl⟩
          exact hf_mem k hk
    omega
  have hsum := C_sum n s
  rw [V_eq]
  have hr_cases : r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hr_cases with rfl | rfl | rfl
  · have hC0 : C n s 0 = t := hC_ge_of_hit 0 (by decide) fun k hk => by
      have hj := (jump_over_missing hs hcard ha (4 * k + 1) (by omega) (by omega)
        (fun i hi heq => hmiss_r i hi (by omega))).1
      simpa using hj
    have hC2 : C n s 2 = t := hC_ge_of_hit 2 (by decide) fun k hk => by
      have hj := (jump_over_missing hs hcard ha (4 * k + 1) (by omega) (by omega)
        (fun i hi heq => hmiss_r i hi (by omega))).2 (by omega)
      simpa using hj
    have hC3 : C n s 3 = a := by omega
    rw [hC0, hCr, hC2, hC3]
    ring
  · have hC1 : C n s 1 = t := hC_ge_of_hit 1 (by decide) fun k hk => by
      have hj := (jump_over_missing hs hcard ha (4 * k + 2) (by omega) (by omega)
        (fun i hi heq => hmiss_r i hi (by omega))).1
      simpa using hj
    have hC3 : C n s 3 = t := hC_ge_of_hit 3 (by decide) fun k hk => by
      have hj := (jump_over_missing hs hcard ha (4 * k + 2) (by omega) (by omega)
        (fun i hi heq => hmiss_r i hi (by omega))).2 (by omega)
      simpa using hj
    have hC0 : C n s 0 = a := by omega
    rw [hC0, hC1, hCr, hC3]
    ring
  · have hC2 : C n s 2 = t := hC_ge_of_hit 2 (by decide) fun k hk => by
      have hj := (jump_over_missing hs hcard ha (4 * k + 3) (by omega) (by omega)
        (fun i hi heq => hmiss_r i hi (by omega))).1
      simpa using hj
    have hC0 : C n s 0 = t := hC_ge_of_hit 0 (by decide) fun k hk => by
      by_cases hk0 : k = 0
      · subst hk0
        exact ⟨0, by omega, by simp [pos_zero]⟩
      · have hj := (jump_over_missing hs hcard ha (4 * (k - 1) + 3) (by omega) (by omega)
          (fun i hi heq => hmiss_r i hi (by omega))).2 (by omega)
        rcases hj with ⟨j, hjlt, hjeq⟩
        exact ⟨j, hjlt, by omega⟩
    have hC1 : C n s 1 = a := by omega
    rw [hC0, hC1, hC2, hCr]
    ring

private lemma exists_attaining (t a : ℕ) (ht : 0 < t) (ha : a ≤ t) :
    ∃ s : Finset ℕ, s ⊆ Finset.range (2 * t + a) ∧ s.card = 2 * t - a ∧
      V (2 * t + a) s = 2 * t ^ 2 + a ^ 2 := by
  let n := 2 * t + a
  let s1 : Finset ℕ := (Finset.range a).image (fun q => 3 * q + 2)
  let s2 : Finset ℕ := Finset.Ico (3 * a) n
  let s : Finset ℕ := s1 ∪ s2
  have hs1_sub : s1 ⊆ Finset.range (3 * a) := by
    intro x hx
    rcases Finset.mem_image.1 hx with ⟨q, hq, rfl⟩
    have := Finset.mem_range.1 hq
    exact Finset.mem_range.2 (by omega)
  have hs_sub : s ⊆ Finset.range n := by
    intro x hx
    rcases Finset.mem_union.1 hx with h1 | h2
    · have := Finset.mem_range.1 (hs1_sub h1)
      exact Finset.mem_range.2 (by omega)
    · have := (Finset.mem_Ico.1 h2).2
      exact Finset.mem_range.2 this
  have hdisj : Disjoint s1 s2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := Finset.mem_range.1 (hs1_sub hx1)
    have h2 := (Finset.mem_Ico.1 hx2).1
    omega
  have hs1_card : s1.card = a := by
    rw [Finset.card_image_of_injective _ (fun q1 q2 h => by omega), Finset.card_range]
  have hs2_card : s2.card = 2 * t - 2 * a := by
    rw [Nat.card_Ico]
    omega
  have hs_card : s.card = 2 * t - a := by
    rw [Finset.card_union_of_disjoint hdisj, hs1_card, hs2_card]
    omega
  have hpos_val : ∀ i ≤ n, pos s i =
      if i ≤ 3 * a then i + i / 3 else 4 * a + 2 * (i - 3 * a) := by
    intro i hi
    induction i with
    | zero =>
      simp [pos_zero]
    | succ i ih =>
      rw [pos_succ, ih (by omega)]
      by_cases hlt : i < 3 * a
      · have hle1 : i ≤ 3 * a := by omega
        have hle2 : i + 1 ≤ 3 * a := by omega
        rw [ite_eq_left hle1, ite_eq_left hle2]
        have hins : i ∈ s ↔ i % 3 = 2 := by
          simp only [s, s1, s2, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_Ico]
          constructor
          · rintro (⟨q, hq, rfl⟩ | ⟨hge, _⟩)
            · omega
            · omega
          · intro hmod
            exact Or.inl ⟨i / 3, by omega, by omega⟩
        split_ifs with his
        · have := hins.1 his
          omega
        · have : i % 3 ≠ 2 := fun hm => his (hins.2 hm)
          omega
      · have his : i ∈ s := by
          exact Finset.mem_union_right s1 (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
        rw [ite_eq_left his]
        by_cases heq : i = 3 * a
        · subst heq
          have hle1 : 3 * a ≤ 3 * a := le_rfl
          have hle2 : ¬ (3 * a + 1 ≤ 3 * a) := by omega
          rw [ite_eq_left hle1, ite_eq_right hle2]
          omega
        · have hle1 : ¬ (i ≤ 3 * a) := by omega
          have hle2 : ¬ (i + 1 ≤ 3 * a) := by omega
          rw [ite_eq_right hle1, ite_eq_right hle2]
          omega
  have hC3 : C n s 3 = 0 := by
    unfold C
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i hi
    have hilt : i < n := Finset.mem_range.1 hi
    rw [hpos_val i (le_of_lt hilt)]
    split_ifs <;> omega
  exact ⟨s, hs_sub, hs_card, V_eq_of_C_zero ht ha hs_sub hs_card 3 (by decide) hC3⟩

private lemma main_theorem :
    ∀ t a : ℕ, 0 < t → a ≤ t →
      let n := 2 * t + a
      let z := 2 * t ^ 2 + a ^ 2
      ((∀ s : Finset ℕ, s ⊆ Finset.range n → s.card = 2 * t - a →
          (∀ m : ℕ, (∀ r : ℕ, r < 4 → m ≤ C n s r) → V n s + a * m ≤ z) ∧
          ((V n s = z) ↔ (∃ r : ℕ, r < 4 ∧ C n s r = 0))) ∧
       (∃ s : Finset ℕ, s ⊆ Finset.range n ∧ s.card = 2 * t - a ∧ V n s = z)) := by
  intro t a ht ha
  dsimp only
  refine ⟨fun s hs hcard => ?_, exists_attaining t a ht ha⟩
  have hc0 := C_le_t hs hcard ha 0 (by decide)
  have hc1 := C_le_t hs hcard ha 1 (by decide)
  have hc2 := C_le_t hs hcard ha 2 (by decide)
  have hc3 := C_le_t hs hcard ha 3 (by decide)
  have hcsum := C_sum (2 * t + a) s
  obtain ⟨x1, x2, x3, x4, h12, h23, h34, hxsum, hxsq, hxmax, hxmin, hx0⟩ :=
    sort4 (C (2 * t + a) s 0) (C (2 * t + a) s 1) (C (2 * t + a) s 2) (C (2 * t + a) s 3)
  have hx1t : x1 ≤ t := hxmax t hc0 hc1 hc2 hc3
  have hxsum' : x1 + x2 + x3 + x4 = 2 * t + a := by omega
  have hVeq : V (2 * t + a) s = x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2 := by
    rw [V_eq, hxsq]
  refine ⟨fun m hm => ?_, ?_⟩
  · have hmx4 : m ≤ x4 := hxmin m (hm 0 (by decide)) (hm 1 (by decide)) (hm 2 (by decide)) (hm 3 (by decide))
    rw [hVeq]
    exact (quad_sorted_bound ht ha h12 h23 h34 hx1t hmx4 hxsum').1
  · constructor
    · intro hVz
      rw [hVeq] at hVz
      have hx40 : x4 = 0 :=
        (quad_sorted_bound ht ha h12 h23 h34 hx1t (Nat.zero_le x4) hxsum').2 hVz
      rcases hx0 hx40 with h0 | h1 | h2 | h3
      · exact ⟨0, by decide, h0⟩
      · exact ⟨1, by decide, h1⟩
      · exact ⟨2, by decide, h2⟩
      · exact ⟨3, by decide, h3⟩
    · rintro ⟨r, hr, hCr⟩
      exact V_eq_of_C_zero ht ha hs hcard r hr hCr

end Conjectures.Collatz.IntegerFiveDeficitProof

theorem Conjectures.Collatz.IntegerFiveDeficit : (by
  classical
  exact (let C : ℕ → Finset ℕ → ℕ → ℕ := fun n s r => ((Finset.range n).filter (fun i => (i + ((Finset.range i) ∩ s).card) % 4 = r)).card; let V : ℕ → Finset ℕ → ℕ := fun n s => (Finset.range 4).sum (fun r => (C n s r) ^ 2); ∀ t a : ℕ, 0 < t → a ≤ t → let n := 2*t+a; let z := 2*t^2+a^2; ((∀ s : Finset ℕ, s ⊆ Finset.range n → s.card = 2*t-a → (∀ m : ℕ, (∀ r : ℕ, r < 4 → m ≤ C n s r) → V n s + a*m ≤ z) ∧ ((V n s = z) ↔ (∃ r : ℕ, r < 4 ∧ C n s r = 0))) ∧ (∃ s : Finset ℕ, s ⊆ Finset.range n ∧ s.card = 2*t-a ∧ V n s = z)))) := by
  classical
  dsimp only
  exact Conjectures.Collatz.IntegerFiveDeficitProof.main_theorem
