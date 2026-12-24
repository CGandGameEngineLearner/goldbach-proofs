import YesMetaZFC.Logic.Arithmetic.NatPairing

/-! # Neeman 4.6.10 的合成日程

合成先读原第一枝的固定前缀，在切点插入候选四元组。此后仅在已读
第一枝达到下一条迫值见证所需长度时，才读第二枝的下一项。第二坐标
记录已读的第二枝尾部长度。四元组中的第二枝前缀另行保留。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal

universe u

inductive PrikryJoinTurn where
  | left
  | candidate
  | right

def prikryJoinTurn_l (split : Nat) (cut : Nat → Nat) (n : Nat) (cursor : Nat × Nat) :
    PrikryJoinTurn :=
  if n = split then .candidate
  else if split < n ∧ cut cursor.2 ≤ cursor.1 then .right
  else .left

def prikryJoinCursor_l (split : Nat) (cut : Nat → Nat) : Nat → Nat × Nat
  | 0 => (0, 0)
  | n + 1 =>
    let p := prikryJoinCursor_l split cut n
    match prikryJoinTurn_l split cut n p with
    | .left => (p.1 + 1, p.2)
    | .candidate => p
    | .right => (p.1, p.2 + 1)

abbrev prikryJoinTurnAt_l (split : Nat) (cut : Nat → Nat) (n : Nat) : PrikryJoinTurn :=
  prikryJoinTurn_l split cut n (prikryJoinCursor_l split cut n)

abbrev prikryJoinLeft_l (split : Nat) (cut : Nat → Nat) (n : Nat) : Nat :=
  (prikryJoinCursor_l split cut n).1

abbrev prikryJoinRight_l (split : Nat) (cut : Nat → Nat) (n : Nat) : Nat :=
  (prikryJoinCursor_l split cut n).2

variable {split : Nat} {cut : Nat → Nat}

theorem prikry_join_turn_before_l {n : Nat} (hn : n < split) :
    prikryJoinTurnAt_l split cut n = .left := by
  have ne : n ≠ split := by omega
  have notAfter : ¬ split < n := by omega
  simp [prikryJoinTurnAt_l, prikryJoinTurn_l, ne, notAfter]

theorem prikry_join_candidate_l {n : Nat} :
    prikryJoinTurnAt_l split cut n = .candidate ↔ n = split := by
  by_cases h : n = split
  · simp [prikryJoinTurnAt_l, prikryJoinTurn_l, h]
  · by_cases hr : split < n ∧ cut (prikryJoinRight_l split cut n) ≤ prikryJoinLeft_l split cut n
    · simp [prikryJoinTurnAt_l, prikryJoinTurn_l, h, hr]
    · simp [prikryJoinTurnAt_l, prikryJoinTurn_l, h, hr]

theorem prikry_join_right_turn_l {n : Nat} :
    prikryJoinTurnAt_l split cut n = .right ↔
      split < n ∧ cut (prikryJoinRight_l split cut n) ≤ prikryJoinLeft_l split cut n := by
  by_cases h : n = split
  · subst n
    simp [prikryJoinTurnAt_l, prikryJoinTurn_l]
  · by_cases hr : split < n ∧ cut (prikryJoinRight_l split cut n) ≤ prikryJoinLeft_l split cut n
    · simp [prikryJoinTurnAt_l, prikryJoinTurn_l, h, hr]
    · simp [prikryJoinTurnAt_l, prikryJoinTurn_l, h, hr]

theorem prikry_join_left_step_l {n : Nat} (h : prikryJoinTurnAt_l split cut n = .left) :
    prikryJoinCursor_l split cut (n + 1) =
      (prikryJoinLeft_l split cut n + 1, prikryJoinRight_l split cut n) := by
  change (match prikryJoinTurnAt_l split cut n with
    | .left => (prikryJoinLeft_l split cut n + 1, prikryJoinRight_l split cut n)
    | .candidate => prikryJoinCursor_l split cut n
    | .right => (prikryJoinLeft_l split cut n, prikryJoinRight_l split cut n + 1)) = _
  rw [h]

theorem prikry_join_candidate_step_l {n : Nat} (h : prikryJoinTurnAt_l split cut n = .candidate) :
    prikryJoinCursor_l split cut (n + 1) = prikryJoinCursor_l split cut n := by
  change (match prikryJoinTurnAt_l split cut n with
    | .left => (prikryJoinLeft_l split cut n + 1, prikryJoinRight_l split cut n)
    | .candidate => prikryJoinCursor_l split cut n
    | .right => (prikryJoinLeft_l split cut n, prikryJoinRight_l split cut n + 1)) = _
  rw [h]

theorem prikry_join_right_step_l {n : Nat} (h : prikryJoinTurnAt_l split cut n = .right) :
    prikryJoinCursor_l split cut (n + 1) =
      (prikryJoinLeft_l split cut n, prikryJoinRight_l split cut n + 1) := by
  change (match prikryJoinTurnAt_l split cut n with
    | .left => (prikryJoinLeft_l split cut n + 1, prikryJoinRight_l split cut n)
    | .candidate => prikryJoinCursor_l split cut n
    | .right => (prikryJoinLeft_l split cut n, prikryJoinRight_l split cut n + 1)) = _
  rw [h]

theorem prikry_join_prefix_l (n : Nat) (hn : n ≤ split) :
    prikryJoinCursor_l split cut n = (n, 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have lt : n < split := by omega
    have value := ih (by omega)
    have turn : prikryJoinTurnAt_l split cut n = .left := prikry_join_turn_before_l lt
    simpa only [prikryJoinLeft_l, prikryJoinRight_l, value] using prikry_join_left_step_l turn

theorem prikry_join_at_candidate_l :
    prikryJoinCursor_l split cut (split + 1) = (split, 0) := by
  have turn : prikryJoinTurnAt_l split cut split = .candidate := prikry_join_candidate_l.mpr rfl
  exact (prikry_join_candidate_step_l turn).trans (prikry_join_prefix_l split (Nat.le_refl split))

private theorem prikry_join_le_of_step_l {f : Nat → Nat}
    (step : ∀ n, f n ≤ f (n + 1)) {m n : Nat} (hmn : m ≤ n) : f m ≤ f n := by
  induction n with
  | zero =>
    have eq : m = 0 := by omega
    subst m
    exact Nat.le_refl _
  | succ n ih =>
    by_cases eq : m = n + 1
    · subst m
      exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (step n)

theorem prikry_join_step_bounds_l (n : Nat) :
    let a := prikryJoinLeft_l split cut n
    let b := prikryJoinRight_l split cut n
    let a' := prikryJoinLeft_l split cut (n + 1)
    let b' := prikryJoinRight_l split cut (n + 1)
    a ≤ a' ∧ a' ≤ a + 1 ∧ b ≤ b' ∧ b' ≤ b + 1 := by
  change (prikryJoinCursor_l split cut n).1 ≤ (prikryJoinCursor_l split cut (n + 1)).1 ∧
    (prikryJoinCursor_l split cut (n + 1)).1 ≤ (prikryJoinCursor_l split cut n).1 + 1 ∧
    (prikryJoinCursor_l split cut n).2 ≤ (prikryJoinCursor_l split cut (n + 1)).2 ∧
    (prikryJoinCursor_l split cut (n + 1)).2 ≤ (prikryJoinCursor_l split cut n).2 + 1
  cases h : prikryJoinTurnAt_l split cut n with
  | left =>
    rw [prikry_join_left_step_l h]
    exact ⟨Nat.le_succ _, Nat.le_refl _, Nat.le_refl _, Nat.le_succ _⟩
  | candidate =>
    rw [prikry_join_candidate_step_l h]
    exact ⟨Nat.le_refl _, Nat.le_succ _, Nat.le_refl _, Nat.le_succ _⟩
  | right =>
    rw [prikry_join_right_step_l h]
    exact ⟨Nat.le_refl _, Nat.le_succ _, Nat.le_succ _, Nat.le_refl _⟩

theorem prikry_join_left_mono_l {m n : Nat} (h : m ≤ n) :
    prikryJoinLeft_l split cut m ≤ prikryJoinLeft_l split cut n :=
  prikry_join_le_of_step_l (fun i => (prikry_join_step_bounds_l (split := split) (cut := cut) i).1) h

theorem prikry_join_right_mono_l {m n : Nat} (h : m ≤ n) :
    prikryJoinRight_l split cut m ≤ prikryJoinRight_l split cut n :=
  prikry_join_le_of_step_l (fun i => (prikry_join_step_bounds_l (split := split) (cut := cut) i).2.2.1) h

theorem prikry_join_left_above_split_l {n : Nat} (h : split ≤ n) :
    split ≤ prikryJoinLeft_l split cut n := by
  have le := prikry_join_left_mono_l (split := split) (cut := cut) h
  have eq : prikryJoinLeft_l split cut split = split :=
    congrArg Prod.fst (prikry_join_prefix_l (cut := cut) split (Nat.le_refl split))
  simpa only [eq] using le

private theorem prikry_join_cut_mono_l (gap : ∀ i, cut i < cut (i + 1)) {m n : Nat} (h : m ≤ n) :
    cut m ≤ cut n :=
  prikry_join_le_of_step_l (fun i => Nat.le_of_lt (gap i)) h

private theorem prikry_join_cut_lower_l (gap : ∀ i, cut i < cut (i + 1)) (m : Nat) :
    m ≤ cut m := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih => have lt := gap m; omega

theorem prikry_join_wait_l (start : split ≤ cut 0) (gap : ∀ i, cut i < cut (i + 1)) (n : Nat) :
    prikryJoinLeft_l split cut n ≤ cut (prikryJoinRight_l split cut n) := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    change (prikryJoinCursor_l split cut (n + 1)).1 ≤ cut (prikryJoinCursor_l split cut (n + 1)).2
    cases h : prikryJoinTurnAt_l split cut n with
    | candidate =>
      rw [prikry_join_candidate_step_l h]
      exact ih
    | right =>
      rw [prikry_join_right_step_l h]
      exact Nat.le_trans ih (Nat.le_of_lt (gap _))
    | left =>
      rw [prikry_join_left_step_l h]
      by_cases before : n < split
      · have value := prikry_join_prefix_l (cut := cut) n (Nat.le_of_lt before)
        have next : n + 1 ≤ cut 0 := by omega
        simpa only [prikryJoinLeft_l, prikryJoinRight_l, value] using next
      · have ne : n ≠ split := by
          intro eq
          have pick := (prikry_join_candidate_l (cut := cut)).mpr eq
          rw [h] at pick
          cases pick
        have after : split < n := by omega
        have lt : prikryJoinLeft_l split cut n < cut (prikryJoinRight_l split cut n) := by
          apply Nat.lt_of_not_ge
          intro enough
          have turn := (prikry_join_right_turn_l (split := split) (cut := cut)).mpr ⟨after, enough⟩
          rw [h] at turn
          cases turn
        exact lt

theorem prikry_join_right_exact_l (start : split ≤ cut 0) (gap : ∀ i, cut i < cut (i + 1))
    {n : Nat} (h : prikryJoinTurnAt_l split cut n = .right) :
    prikryJoinLeft_l split cut n = cut (prikryJoinRight_l split cut n) :=
  Nat.le_antisymm (prikry_join_wait_l start gap n) (prikry_join_right_turn_l.mp h).2

/-- A consumed right coordinate keeps its full left initial segment at every later stage.
    The next merged support can therefore use the foundation chosen for that coordinate. -/
theorem prikry_join_consumed_cut_l (n : Nat) :
    ∀ i, i < prikryJoinRight_l split cut n → cut i ≤ prikryJoinLeft_l split cut n := by
  induction n with
  | zero =>
    intro i hi
    change i < 0 at hi
    omega
  | succ n ih =>
    intro i hi
    change i < (prikryJoinCursor_l split cut (n + 1)).2 at hi
    change cut i ≤ (prikryJoinCursor_l split cut (n + 1)).1
    cases h : prikryJoinTurnAt_l split cut n with
    | left =>
      rw [prikry_join_left_step_l h] at hi ⊢
      exact Nat.le_trans (ih i hi) (Nat.le_succ _)
    | candidate =>
      rw [prikry_join_candidate_step_l h] at hi ⊢
      exact ih i hi
    | right =>
      rw [prikry_join_right_step_l h] at hi ⊢
      change i < prikryJoinRight_l split cut n + 1 at hi
      by_cases hi' : i < prikryJoinRight_l split cut n
      · exact ih i hi'
      · have eq : i = prikryJoinRight_l split cut n := by omega
        rw [eq]
        exact (prikry_join_right_turn_l.mp h).2

private theorem prikry_join_tail_bound_l (gap : ∀ i, cut i < cut (i + 1)) (n : Nat) :
    prikryJoinRight_l split cut n ≤ prikryJoinLeft_l split cut n + 1 := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    change (prikryJoinCursor_l split cut (n + 1)).2 ≤ (prikryJoinCursor_l split cut (n + 1)).1 + 1
    cases h : prikryJoinTurnAt_l split cut n with
    | candidate =>
      rw [prikry_join_candidate_step_l h]
      exact ih
    | left =>
      rw [prikry_join_left_step_l h]
      have next : prikryJoinRight_l split cut n ≤ prikryJoinLeft_l split cut n + 1 + 1 := by omega
      exact next
    | right =>
      rw [prikry_join_right_step_l h]
      have enough := (prikry_join_right_turn_l.mp h).2
      have lower := prikry_join_cut_lower_l gap (prikryJoinRight_l split cut n)
      exact Nat.add_le_add_right (Nat.le_trans lower enough) 1

private theorem prikry_join_balance_l (n : Nat) (after : split < n) :
    prikryJoinLeft_l split cut n + prikryJoinRight_l split cut n + 1 = n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : n = split
    · subst n
      have value : prikryJoinCursor_l split cut (split + 1) = (split, 0) := prikry_join_at_candidate_l
      simp [prikryJoinLeft_l, prikryJoinRight_l, value]
    · have gt : split < n := by omega
      have current := ih gt
      change (prikryJoinCursor_l split cut (n + 1)).1 +
        (prikryJoinCursor_l split cut (n + 1)).2 + 1 = n + 1
      cases h : prikryJoinTurnAt_l split cut n with
      | left =>
        rw [prikry_join_left_step_l h]
        change prikryJoinLeft_l split cut n + 1 + prikryJoinRight_l split cut n + 1 = n + 1
        omega
      | candidate => exact (e (prikry_join_candidate_l.mp h)).elim
      | right =>
        rw [prikry_join_right_step_l h]
        change prikryJoinLeft_l split cut n + (prikryJoinRight_l split cut n + 1) + 1 = n + 1
        omega

/-- Both projections are cofinal. The right branch waits for its original first-branch initial segment,
    and every left coordinate still occurs. -/
theorem prikry_join_cofinal_l (start : split ≤ cut 0) (gap : ∀ i, cut i < cut (i + 1)) :
    (∀ k, ∃ n, k ≤ prikryJoinLeft_l split cut n) ∧
    (∀ k, ∃ n, k ≤ prikryJoinRight_l split cut n) := by
  constructor
  · intro k
    let n := split + k + k + 3
    have after : split < n := by dsimp [n]; omega
    have length : prikryJoinLeft_l split cut n + prikryJoinRight_l split cut n + 1 =
        split + k + k + 3 := prikry_join_balance_l (cut := cut) n after
    have bound := prikry_join_tail_bound_l (split := split) gap n
    exact ⟨n, by omega⟩
  · intro k
    let n := split + cut k + k + 2
    have after : split < n := by dsimp [n]; omega
    have length : prikryJoinLeft_l split cut n + prikryJoinRight_l split cut n + 1 =
        split + cut k + k + 2 := prikry_join_balance_l (cut := cut) n after
    have wait := prikry_join_wait_l start gap n
    refine ⟨n, Nat.le_of_not_gt ?_⟩
    intro lt
    have bound := prikry_join_cut_mono_l gap (Nat.le_of_lt lt)
    omega

private theorem prikry_join_crossing_l {f : Nat → Nat} (zero : f 0 = 0)
    (step : ∀ n, f (n + 1) ≤ f n + 1) {i n : Nat} (hi : i < f n) :
    ∃ k, f k = i ∧ f (k + 1) = i + 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases already : i < f n
    · exact ih already
    · have bound := step n
      exact ⟨n, by omega, by omega⟩

/-- Each original left coordinate, and each right-tail coordinate, has a stage that reads it.
    At a right stage the available left initial segment has exactly the prescribed length. -/
theorem prikry_join_read_stages_l (start : split ≤ cut 0) (gap : ∀ i, cut i < cut (i + 1)) :
    (∀ i, ∃ n, prikryJoinTurnAt_l split cut n = .left ∧ prikryJoinLeft_l split cut n = i) ∧
    (∀ i, ∃ n, prikryJoinTurnAt_l split cut n = .right ∧
      prikryJoinRight_l split cut n = i ∧ prikryJoinLeft_l split cut n = cut i) := by
  obtain ⟨leftCover, rightCover⟩ := prikry_join_cofinal_l start gap
  constructor
  · intro i
    obtain ⟨n, hn⟩ := leftCover (i + 1)
    obtain ⟨k, now, next⟩ := prikry_join_crossing_l
      (f := prikryJoinLeft_l split cut) rfl
      (fun t => (prikry_join_step_bounds_l (split := split) (cut := cut) t).2.1) (Nat.lt_of_succ_le hn)
    cases h : prikryJoinTurnAt_l split cut k with
    | left => exact ⟨k, h, now⟩
    | candidate =>
      have same := congrArg Prod.fst (prikry_join_candidate_step_l h)
      change prikryJoinLeft_l split cut (k + 1) = prikryJoinLeft_l split cut k at same
      exact (by omega : False).elim
    | right =>
      have same := congrArg Prod.fst (prikry_join_right_step_l h)
      change prikryJoinLeft_l split cut (k + 1) = prikryJoinLeft_l split cut k at same
      exact (by omega : False).elim
  · intro i
    obtain ⟨n, hn⟩ := rightCover (i + 1)
    obtain ⟨k, now, next⟩ := prikry_join_crossing_l
      (f := prikryJoinRight_l split cut) rfl
      (fun t => (prikry_join_step_bounds_l (split := split) (cut := cut) t).2.2.2) (Nat.lt_of_succ_le hn)
    cases h : prikryJoinTurnAt_l split cut k with
    | left =>
      have same := congrArg Prod.snd (prikry_join_left_step_l h)
      change prikryJoinRight_l split cut (k + 1) = prikryJoinRight_l split cut k at same
      exact (by omega : False).elim
    | candidate =>
      have same := congrArg Prod.snd (prikry_join_candidate_step_l h)
      change prikryJoinRight_l split cut (k + 1) = prikryJoinRight_l split cut k at same
      exact (by omega : False).elim
    | right => exact ⟨k, h, now, now ▸ prikry_join_right_exact_l start gap h⟩

/-- The actual branch values after the candidate is selected. Its value at the split
    is the original tuple with the names, parameter and finite right initial segment. -/
def prikryJoinValue_l {X : Type u} (split : Nat) (cut : Nat → Nat) (first : Nat)
    (g f : Nat → X) (candidate : X) (n : Nat) : X :=
  match prikryJoinTurnAt_l split cut n with
  | .left => g (prikryJoinLeft_l split cut n)
  | .candidate => candidate
  | .right => f (first + prikryJoinRight_l split cut n)

theorem prikry_join_value_before_l {X : Type u} {first : Nat} {g f : Nat → X} {candidate : X}
    {n : Nat} (h : n < split) :
    prikryJoinValue_l split cut first g f candidate n = g n := by
  have left : prikryJoinTurnAt_l split cut n = .left := prikry_join_turn_before_l h
  simp only [prikryJoinValue_l, left, prikryJoinLeft_l, prikry_join_prefix_l n (Nat.le_of_lt h)]

theorem prikry_join_value_candidate_l {X : Type u} {first : Nat} {g f : Nat → X} {candidate : X} :
    prikryJoinValue_l split cut first g f candidate split = candidate := by
  have h : prikryJoinTurnAt_l split cut split = .candidate := prikry_join_candidate_l.mpr rfl
  simp only [prikryJoinValue_l, h]

/-- Read back the left branch, the candidate, and the right tail using their stages.
    These stages depend only on the schedule, so repeated values do not affect decoding. -/
theorem prikry_join_decodes_l {X : Type u} {first : Nat} {g f : Nat → X} {candidate : X}
    (start : split ≤ cut 0) (gap : ∀ i, cut i < cut (i + 1)) :
    ∃ p q : Nat → Nat,
      (∀ i, prikryJoinTurnAt_l split cut (p i) = .left ∧
        prikryJoinLeft_l split cut (p i) = i ∧
        prikryJoinValue_l split cut first g f candidate (p i) = g i) ∧
      (∀ i, prikryJoinTurnAt_l split cut (q i) = .right ∧
        prikryJoinRight_l split cut (q i) = i ∧
        prikryJoinLeft_l split cut (q i) = cut i ∧
        prikryJoinValue_l split cut first g f candidate (q i) = f (first + i)) ∧
      prikryJoinValue_l split cut first g f candidate split = candidate := by
  obtain ⟨left, right⟩ := prikry_join_read_stages_l start gap
  let p : Nat → Nat := fun i => Classical.choose (left i)
  let q : Nat → Nat := fun i => Classical.choose (right i)
  refine ⟨p, q, ?_, ?_, prikry_join_value_candidate_l⟩
  · intro i
    have h := Classical.choose_spec (left i)
    change prikryJoinTurnAt_l split cut (p i) = .left ∧ prikryJoinLeft_l split cut (p i) = i at h
    exact ⟨h.1, h.2, by simp only [prikryJoinValue_l, h.1, h.2]⟩
  · intro i
    have h := Classical.choose_spec (right i)
    change prikryJoinTurnAt_l split cut (q i) = .right ∧ prikryJoinRight_l split cut (q i) = i ∧
      prikryJoinLeft_l split cut (q i) = cut i at h
    exact ⟨h.1, h.2.1, h.2.2, by simp only [prikryJoinValue_l, h.1, h.2.1]⟩

end YesMetaZFC.SetTheory.LargeCardinal
