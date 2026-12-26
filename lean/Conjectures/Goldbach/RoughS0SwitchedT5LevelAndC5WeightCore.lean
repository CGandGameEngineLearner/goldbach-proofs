import Mathlib

theorem partSwit1 : (∀ (t : ℝ), 1 / 3 ≤ t → t ≤ 1 / 2 →
      let thT5 : ℝ := min (1 - t) ((57 / 32 + 3 * t) / 5)
      (thT5 = if t ≤ 103 / 256 then (57 / 32 + 3 * t) / 5 else 1 - t) ∧
      thT5 < (32 + 34 * t) / 73 ∧
      (103 / 256 ≤ t → t < 1 / 2 → 2 / (1 - t) < 4)) := by
  intro t l h
  dsimp only
  constructor
  · split
    · apply min_eq_right
      linarith
    · apply min_eq_left
      linarith
  constructor
  · exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  · intro _ ht
    rw [div_lt_iff₀ (by linarith : 0 < 1 - t)]
    linarith

theorem partSwit2 : ((let t0 : ℝ := 25 / 352
      (1 + 2 * t0) / 2 = 201 / 352 ∧
      57 / 64 - 9 * t0 / 2 = 201 / 352 ∧
      153 / 256 - 3 * t0 / 8 = 201 / 352) ∧
      (∀ (v : ℝ), 704 / 75 ≤ v → 249 / 448 < (201 / 352 : ℝ) ∧ (201 / 352 : ℝ) ≤ 57 / 64 - 3 / v)) := by
  constructor
  · norm_num
  · intro v hv
    constructor
    · norm_num
    · rw [le_sub_comm, div_le_iff₀ (by linarith : 0 < v)]
      linarith

theorem partSwit3 : (∀ (z uCut y X n : ℕ),
      2 ≤ z → z ≤ uCut → uCut ≤ y → y ^ 2 < n → n ≤ X → X < uCut ^ 4 → X < z * uCut ^ 4 →
      Squarefree n → (∀ p ∈ n.primeFactors, z ≤ p) →
      let P := n.primeFactors
      let cLow : ℕ := (P.filter (fun p => p < uCut)).card
      let w2 : ℝ := if h2 : P.card = 2 then
        if y < P.min' (Finset.card_pos.mp (by omega)) then 1 else 0 else 0
      let w3 : ℝ := if P.card = 3 then
        if 2 ≤ cLow then 0 else if cLow = 1 then (1 / 2 : ℝ) else 1 else 0
      let w4 : ℝ := if P.card = 4 ∧ cLow = 1 then (1 / 2 : ℝ) else 0
      let W : ℝ := (1 - (1 / 2 : ℝ) * (cLow : ℝ)) - w2 - w3 - w4
      (n.Prime → W = 1) ∧
      (P.card = 2 → ((∃ p ∈ P, p ≤ y) → (1 / 2 : ℝ) ≤ W ∧ W ≤ 1) ∧ ((∀ p ∈ P, y < p) → W = 0)) ∧
      (P.card = 3 → W ≤ 0) ∧
      (P.card = 4 → W ≤ 0) ∧
      (5 ≤ P.card → W ≤ 0)) := by
  intro z uCut y X n hz hzu huy hn hX hx _ hsq hall P cLow w2 w3 w4 W
  have hprod : (∏ p ∈ P, p) = n := Nat.prod_primeFactors_of_squarefree hsq
  have hbound (hc : P.card = 2) : cLow ≤ 1 := by
    by_contra! h
    have hh : cLow ≤ P.card := Finset.card_filter_le _ _
    have hh' : (P.filter (fun p => p < uCut)).card = P.card := by omega
    have hl : ∀ p ∈ P, p < uCut := Finset.filter_card_eq hh'
    have hu : (∏ p ∈ P, p) ≤ ∏ _p ∈ P, y := Finset.prod_le_prod fun p hp => (hl p hp).le.trans huy
    rw [hprod, Finset.prod_const, hc] at hu
    omega
  have hlarge : P.card ≤ cLow + 3 := by
    let B := P.filter (fun p => ¬p < uCut)
    have he : cLow + B.card = P.card := Finset.card_filter_add_card_filter_not _
    by_contra! h
    have hb : uCut ^ B.card ≤ ∏ p ∈ B, p := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod fun p hp => le_of_not_gt (Finset.mem_filter.mp hp).2
    have ht : (∏ p ∈ B, p) ≤ ∏ p ∈ P, p :=
      Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) (fun p hp _ => by have := hall p hp; omega)
    rw [hprod] at ht
    exact (not_le_of_gt hx) ((Nat.pow_le_pow_right (show 0 < uCut by omega) (show 4 ≤ B.card by omega)).trans (hb.trans (ht.trans hX)))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hp
    have he : P = {n} := hp.primeFactors
    have hnt : uCut ≤ n := by nlinarith
    simp [W, cLow, w2, w3, w4, he, hnt]
  · intro hc
    have ha : (cLow : ℝ) ≤ 1 := by exact_mod_cast hbound hc
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    dsimp only [W,w2,w3,w4]
    rw [dite_eq_left hc, ite_eq_right (by omega : P.card ≠ 3), ite_eq_right (by omega : ¬(P.card = 4 ∧ cLow = 1))]
    constructor
    · rintro ⟨p,hpm,hpy⟩
      have hy' : ¬y < P.min' hne := not_lt_of_ge ((P.min'_le p hpm).trans hpy)
      simp only [ite_eq_right hy']
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) cLow]
    · intro h
      have h1 := h _ (P.min'_mem hne)
      have he : cLow = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
        fun p hp hlt => not_lt_of_ge (huy.trans (h p hp).le) hlt)
      norm_num [h1,he]
  · intro hc
    have hn2 : P.card ≠ 2 := by omega
    have hn4 : P.card ≠ 4 := by omega
    by_cases h : 2 ≤ cLow
    · have ha : (2 : ℝ) ≤ cLow := by exact_mod_cast h
      simp [W,w2,w3,w4,hc,h]
      linarith
    · rcases (show cLow = 0 ∨ cLow = 1 by omega) with he | he <;> norm_num [W,w2,w3,w4,hc,he]
  · intro hc
    by_cases h : cLow = 1
    · norm_num [W,w2,w3,w4,hc,h]
    · have ha : (2 : ℝ) ≤ cLow := by exact_mod_cast (show 2 ≤ cLow by omega)
      simp [W,w2,w3,w4,hc,h]
      linarith
  · intro hc
    have ha : (2 : ℝ) ≤ cLow := by exact_mod_cast (show 2 ≤ cLow by omega)
    dsimp only [W,w2,w3,w4]
    rw [dite_eq_right (by omega : P.card ≠ 2), ite_eq_right (by omega : P.card ≠ 3), ite_eq_right (by omega : ¬(P.card = 4 ∧ cLow = 1))]
    linarith

theorem Conjectures.Goldbach.RoughS0SwitchedT5LevelAndC5WeightCore : (by
  classical
  exact
    (∀ (t : ℝ), 1 / 3 ≤ t → t ≤ 1 / 2 →
      let thT5 : ℝ := min (1 - t) ((57 / 32 + 3 * t) / 5)
      (thT5 = if t ≤ 103 / 256 then (57 / 32 + 3 * t) / 5 else 1 - t) ∧
      thT5 < (32 + 34 * t) / 73 ∧
      (103 / 256 ≤ t → t < 1 / 2 → 2 / (1 - t) < 4)) ∧
    ((let t0 : ℝ := 25 / 352
      (1 + 2 * t0) / 2 = 201 / 352 ∧
      57 / 64 - 9 * t0 / 2 = 201 / 352 ∧
      153 / 256 - 3 * t0 / 8 = 201 / 352) ∧
      (∀ (v : ℝ), 704 / 75 ≤ v → 249 / 448 < (201 / 352 : ℝ) ∧ (201 / 352 : ℝ) ≤ 57 / 64 - 3 / v)) ∧
    (∀ (z uCut y X n : ℕ),
      2 ≤ z → z ≤ uCut → uCut ≤ y → y ^ 2 < n → n ≤ X → X < uCut ^ 4 → X < z * uCut ^ 4 →
      Squarefree n → (∀ p ∈ n.primeFactors, z ≤ p) →
      let P := n.primeFactors
      let cLow : ℕ := (P.filter (fun p => p < uCut)).card
      let w2 : ℝ := if h2 : P.card = 2 then
        if y < P.min' (Finset.card_pos.mp (by omega)) then 1 else 0 else 0
      let w3 : ℝ := if P.card = 3 then
        if 2 ≤ cLow then 0 else if cLow = 1 then (1 / 2 : ℝ) else 1 else 0
      let w4 : ℝ := if P.card = 4 ∧ cLow = 1 then (1 / 2 : ℝ) else 0
      let W : ℝ := (1 - (1 / 2 : ℝ) * (cLow : ℝ)) - w2 - w3 - w4
      (n.Prime → W = 1) ∧
      (P.card = 2 → ((∃ p ∈ P, p ≤ y) → (1 / 2 : ℝ) ≤ W ∧ W ≤ 1) ∧ ((∀ p ∈ P, y < p) → W = 0)) ∧
      (P.card = 3 → W ≤ 0) ∧
      (P.card = 4 → W ≤ 0) ∧
      (5 ≤ P.card → W ≤ 0))) := by
  exact ⟨partSwit1, partSwit2, partSwit3⟩
