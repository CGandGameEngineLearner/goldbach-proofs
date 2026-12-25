import Mathlib

noncomputable section
namespace Bh02Proof
open Filter Topology Finset

private def logStep (m : ℕ) : ℝ := -Real.log (1 - (2 * (m : ℝ))⁻¹)

private lemma logStep_pos {m : ℕ} (hm : 1 ≤ m) : 0 < logStep m := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlt : 1 - (2 * (m : ℝ))⁻¹ < 1 := by
    have : 0 < (2 * (m : ℝ))⁻¹ := by positivity
    linarith
  have hpos : 0 < 1 - (2 * (m : ℝ))⁻¹ := by
    have : (2 * (m : ℝ))⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]
      gcongr
      linarith
    linarith
  exact neg_pos.mpr (Real.log_neg hpos hlt)

private lemma inv_two_mul_le_logStep {m : ℕ} (hm : 1 ≤ m) :
    (2 * (m : ℝ))⁻¹ ≤ logStep m := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hpos : 0 < 1 - (2 * (m : ℝ))⁻¹ := by
    have : (2 * (m : ℝ))⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]
      gcongr
      linarith
    linarith
  have h := Real.log_le_sub_one_of_pos hpos
  unfold logStep
  linarith

private lemma logStep_le_inv {m : ℕ} (hm : 1 ≤ m) :
    logStep m ≤ (m : ℝ)⁻¹ := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmp : (0 : ℝ) < m := by linarith
  have hden : 0 < 2 * (m : ℝ) - 1 := by linarith
  have hstep1 : (1 - (2 * (m : ℝ))⁻¹)⁻¹ = 1 + (2 * (m : ℝ) - 1)⁻¹ := by
    field_simp
    ring
  have h1 : logStep m = Real.log (1 + (2 * (m : ℝ) - 1)⁻¹) := by
    rw [logStep, ← Real.log_inv, hstep1]
  rw [h1]
  have h2 := Real.log_le_sub_one_of_pos (show 0 < 1 + (2 * (m : ℝ) - 1)⁻¹ by positivity)
  have h3 : (2 * (m : ℝ) - 1)⁻¹ ≤ (m : ℝ)⁻¹ := inv_anti₀ hmp (by linarith)
  linarith

private lemma logStep_sub_succ_le {m : ℕ} (hm : 2 ≤ m) :
    logStep m - logStep (m + 1) ≤ ((m : ℝ) ^ 2)⁻¹ := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : 0 < 2 * (m : ℝ) - 1 := by linarith
  have h2 : 0 < 2 * (m : ℝ) := by linarith
  have h3 : 0 < 2 * (m : ℝ) + 1 := by linarith
  have h4 : 0 < 2 * (m : ℝ) + 2 := by linarith
  have ha : 1 - (2 * (m : ℝ))⁻¹ = (2 * (m : ℝ) - 1) / (2 * (m : ℝ)) := by field_simp
  have hb : 1 - (2 * ((m + 1 : ℕ) : ℝ))⁻¹ = (2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2) := by
    push_cast
    field_simp
    ring
  have hratio : (1 - (2 * ((m + 1 : ℕ) : ℝ))⁻¹) / (1 - (2 * (m : ℝ))⁻¹) =
      1 + 2 / ((2 * (m : ℝ) + 2) * (2 * (m : ℝ) - 1)) := by
    rw [ha, hb]
    field_simp
    ring
  have hdiff : logStep m - logStep (m + 1) =
      Real.log (1 + 2 / ((2 * (m : ℝ) + 2) * (2 * (m : ℝ) - 1))) := by
    unfold logStep
    rw [← hratio, Real.log_div (by rw [hb]; positivity) (by rw [ha]; positivity)]
    ring
  rw [hdiff]
  have hlog := Real.log_le_sub_one_of_pos
    (show 0 < 1 + 2 / ((2 * (m : ℝ) + 2) * (2 * (m : ℝ) - 1)) by positivity)
  have hbound : 2 / ((2 * (m : ℝ) + 2) * (2 * (m : ℝ) - 1)) ≤ ((m : ℝ) ^ 2)⁻¹ := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

private lemma exists_next_idx {m : ℕ} {r : ℝ} (hr : 0 < r) :
    ∃ n : ℕ, m < n ∧ logStep n ≤ r := by
  obtain ⟨k, hk⟩ := exists_nat_gt r⁻¹
  refine ⟨max (m + 1) (k + 1), by omega, ?_⟩
  have hn1 : 1 ≤ max (m + 1) (k + 1) := by omega
  refine (logStep_le_inv hn1).trans ?_
  have hkr : r⁻¹ < ((max (m + 1) (k + 1) : ℕ) : ℝ) := by
    have hle : (k : ℝ) + 1 ≤ ((max (m + 1) (k + 1) : ℕ) : ℝ) := by
      exact_mod_cast le_max_right (m + 1) (k + 1)
    linarith
  exact (inv_le_comm₀ (by exact_mod_cast hn1) hr).mpr hkr.le

private structure BalState where
  val : Option (ℕ × ℝ)
  valid : ∀ m r, val = some (m, r) → 6 ≤ m ∧ 0 < r ∧ r < (((m - 1 : ℕ) : ℝ) ^ 2)⁻¹

private noncomputable def nextState (s : BalState) : BalState := by
  classical
  exact match hv : s.val with
  | none => ⟨none, by simp⟩
  | some (m, r) =>
    let hm_r := s.valid m r hv
    let hex := exists_next_idx (m := m) hm_r.2.1
    let n := Nat.find hex
    let hn := Nat.find_spec hex
    let r' := r - logStep n
    if hr' : 0 < r' then
      ⟨some (n, r'), by
        intro m1 r1 h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hm6 : 6 ≤ m := hm_r.1
        have hnm : m < n := hn.1
        refine ⟨by omega, hr', ?_⟩
        have h2m : 2 * m ≤ n := by
          have h1 := (inv_two_mul_le_logStep (by omega : 1 ≤ n)).trans hn.2
          have hsub_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          have h2 : (((m - 1 : ℕ) : ℝ) ^ 2) < 2 * (n : ℝ) :=
            (inv_lt_inv₀ (by positivity) (pow_pos hsub_pos 2)).mp (h1.trans_lt hm_r.2.2)
          have hmR : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm6
          have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ m)]; simp
          rw [hsub] at h2
          have h3 : (2 : ℝ) * (2 * (m : ℝ)) ≤ 2 * (n : ℝ) := by nlinarith
          exact_mod_cast (by linarith : (2 * (m : ℝ)) ≤ (n : ℝ))
        have hn1_gt : m < n - 1 := by omega
        have hnot : ¬ logStep (n - 1) ≤ r := fun hle =>
          Nat.find_min hex (by omega : n - 1 < n) ⟨hn1_gt, hle⟩
        have hlt : r < logStep (n - 1) := lt_of_not_ge hnot
        have hstep := logStep_sub_succ_le (m := n - 1) (by omega)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hstep
        dsimp only [r']
        linarith⟩
    else
      ⟨none, by simp⟩

private noncomputable def initState (x₀ : ℕ) (hx₀ : 6 ≤ x₀) (u : ℝ) (_hu0 : 0 ≤ u)
    (hu1 : u < logStep x₀) : BalState := by
  classical
  exact if hu : 0 < u then
    let hex := exists_next_idx (m := x₀) hu
    let n := Nat.find hex
    let hn := Nat.find_spec hex
    let r' := u - logStep n
    if hr' : 0 < r' then
      ⟨some (n, r'), by
        intro m1 r1 h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hlt : u < logStep (n - 1) := by
          by_cases heq : n - 1 = x₀
          · rw [heq]; exact hu1
          · have hgt : x₀ < n - 1 := by omega
            exact lt_of_not_ge fun hle =>
              Nat.find_min hex (by omega : n - 1 < n) ⟨hgt, hle⟩
        have hstep := logStep_sub_succ_le (m := n - 1) (by omega)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hstep
        refine ⟨by omega, hr', by dsimp only [r']; linarith⟩⟩
    else
      ⟨none, by simp⟩
  else
    ⟨none, by simp⟩

private noncomputable def pickedAt (x₀ : ℕ) (hx₀ : 6 ≤ x₀) (u : ℝ) (hu0 : 0 ≤ u)
    (hu1 : u < logStep x₀) (k : ℕ) : Option ℕ := by
  classical
  exact match k with
  | 0 =>
    if hu : 0 < u then
      some (Nat.find (exists_next_idx (m := x₀) hu))
    else none
  | k + 1 =>
    let s := nextState^[k] (initState x₀ hx₀ u hu0 hu1)
    match hv : s.val with
    | none => none
    | some (m, r) => some (Nat.find (exists_next_idx (m := m) (s.valid m r hv).2.1))

private def remAt (s : BalState) : ℝ :=
  match s.val with
  | none => 0
  | some (_, r) => r

private lemma pickedAt_step_sum (x₀ : ℕ) (hx₀ : 6 ≤ x₀) (u : ℝ) (hu0 : 0 ≤ u)
    (hu1 : u < logStep x₀) (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1),
      match pickedAt x₀ hx₀ u hu0 hu1 j with
      | none => (0 : ℝ)
      | some m => logStep m) =
    u - remAt (nextState^[k] (initState x₀ hx₀ u hu0 hu1)) := by
  induction k with
  | zero =>
    rw [Finset.range_one, Finset.sum_singleton, Function.iterate_zero, id_eq]
    by_cases hu : 0 < u
    · simp only [pickedAt, initState, remAt, hu, ↓reduceDIte]
      by_cases hr' : 0 < u - logStep (Nat.find (exists_next_idx (m := x₀) hu))
      · simp only [hr', ↓reduceDIte]; ring
      · simp only [hr', ↓reduceDIte, sub_zero]
        have hge : logStep (Nat.find (exists_next_idx (m := x₀) hu)) ≤ u :=
          (Nat.find_spec (exists_next_idx (m := x₀) hu)).2
        linarith
    · simp only [pickedAt, initState, remAt, hu, ↓reduceDIte]; linarith
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Function.iterate_succ_apply']
    change u - remAt (nextState^[k] (initState x₀ hx₀ u hu0 hu1)) +
      (match pickedAt x₀ hx₀ u hu0 hu1 (k + 1) with | none => 0 | some m => logStep m) =
      u - remAt (nextState (nextState^[k] (initState x₀ hx₀ u hu0 hu1)))
    have hnone : ∀ s : BalState, s.val = none → (nextState s).val = none := by
      intro s hv; unfold nextState; split
      · rfl
      · next _ _ hv' => rw [hv] at hv'; cases hv'
    have hsome : ∀ (s : BalState) (m : ℕ) (r : ℝ) (hv : s.val = some (m, r)),
        let n := Nat.find (exists_next_idx (m := m) (s.valid m r hv).2.1)
        (nextState s).val = if 0 < r - logStep n then some (n, r - logStep n) else none := by
      intro s m r hv; unfold nextState; split
      · next hv' => rw [hv] at hv'; cases hv'
      · next m' r' hv' =>
        rw [hv] at hv'; simp only [Option.some.injEq, Prod.mk.injEq] at hv'
        rcases hv' with ⟨rfl, rfl⟩
        by_cases h : 0 < r - logStep (Nat.find (exists_next_idx (m := m) (s.valid m r hv).2.1))
        · simp only [h, ↓reduceDIte, ↓reduceIte]
        · simp only [h, ↓reduceDIte, ↓reduceIte]
    cases hv : (nextState^[k] (initState x₀ hx₀ u hu0 hu1)).val with
    | none =>
      have hp : pickedAt x₀ hx₀ u hu0 hu1 (k + 1) = none := by
        dsimp only [pickedAt]; split
        · rfl
        · next m' r' hv' => rw [hv] at hv'; cases hv'
      rw [hp, remAt, remAt, hv, hnone _ hv]; simp
    | some p =>
      rcases p with ⟨m, r⟩
      set n := Nat.find (exists_next_idx (m := m)
        ((nextState^[k] (initState x₀ hx₀ u hu0 hu1)).valid m r hv).2.1)
      have hp : pickedAt x₀ hx₀ u hu0 hu1 (k + 1) = some n := by
        dsimp only [pickedAt]; split
        · next hv' => rw [hv] at hv'; cases hv'
        · next m' r' hv' =>
          rw [hv] at hv'; simp only [Option.some.injEq, Prod.mk.injEq] at hv'
          rcases hv' with ⟨rfl, rfl⟩; rfl
      have hns := hsome _ m r hv
      rw [hp, remAt, remAt, hv, hns]
      change u - r + logStep n =
        u - match if 0 < r - logStep n then some (n, r - logStep n) else none with
          | none => 0 | some (_, r') => r'
      by_cases hr' : 0 < r - logStep n
      · rw [ite_eq_left hr']; ring
      · rw [ite_eq_right hr']
        have hge : logStep n ≤ r := (Nat.find_spec (exists_next_idx (m := m)
          ((nextState^[k] (initState x₀ hx₀ u hu0 hu1)).valid m r hv).2.1)).2
        linarith

private lemma pickedAt_of_val_some (x₀ : ℕ) (hx₀ : 6 ≤ x₀) (u : ℝ) (hu0 : 0 ≤ u)
    (hu1 : u < logStep x₀) (k m : ℕ) (r : ℝ)
    (hv : (nextState^[k] (initState x₀ hx₀ u hu0 hu1)).val = some (m, r)) :
    pickedAt x₀ hx₀ u hu0 hu1 k = some m := by
  cases k with
  | zero =>
    rw [Function.iterate_zero, id_eq] at hv
    dsimp only [initState] at hv
    dsimp only [pickedAt]
    by_cases hu : 0 < u
    · rw [dite_eq_left hu] at hv ⊢
      by_cases hr' : 0 < u - logStep (Nat.find (exists_next_idx (m := x₀) hu))
      · rw [dite_eq_left hr'] at hv
        simp only [Option.some.injEq, Prod.mk.injEq] at hv
        exact congrArg some hv.1
      · rw [dite_eq_right hr'] at hv; cases hv
    · rw [dite_eq_right hu] at hv; cases hv
  | succ k' =>
    rw [Function.iterate_succ_apply'] at hv
    have hstep : ∀ s : BalState, (nextState s).val = some (m, r) →
        (match h : s.val with
          | none => none
          | some (m', _) => some (Nat.find (exists_next_idx (m := m') (s.valid m' _ h).2.1))) = some m := by
      intro s hs
      unfold nextState at hs
      split at hs
      · cases hs
      · next m' r' hv' =>
        by_cases hr' : 0 < r' - logStep (Nat.find (exists_next_idx (m := m') (s.valid m' r' hv').2.1))
        · rw [dite_eq_left hr'] at hs
          simp only [Option.some.injEq, Prod.mk.injEq] at hs
          exact congrArg some hs.1
        · rw [dite_eq_right hr'] at hs; cases hs
    exact hstep (nextState^[k'] (initState x₀ hx₀ u hu0 hu1)) hv

private lemma step_double {m : ℕ} {r : ℝ} (hm : 6 ≤ m) (hr : 0 < r)
    (hrb : r < (((m - 1 : ℕ) : ℝ) ^ 2)⁻¹) :
    2 * m ≤ Nat.find (exists_next_idx (m := m) hr) := by
  set n := Nat.find (exists_next_idx (m := m) hr)
  have hn := Nat.find_spec (exists_next_idx (m := m) hr)
  have h1 := (inv_two_mul_le_logStep (by omega : 1 ≤ n)).trans hn.2
  have hsub_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h2 : (((m - 1 : ℕ) : ℝ) ^ 2) < 2 * (n : ℝ) :=
    (inv_lt_inv₀ (by positivity) (pow_pos hsub_pos 2)).mp (h1.trans_lt hrb)
  have hmR : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m)]; simp
  rw [hsub] at h2
  have h3 : (2 : ℝ) * (2 * (m : ℝ)) ≤ 2 * (n : ℝ) := by nlinarith
  exact_mod_cast (by linarith : (2 * (m : ℝ)) ≤ (n : ℝ))

private lemma state_eq_some_of_pickedAt_succ (x₀ : ℕ) (hx₀ : 6 ≤ x₀) (u : ℝ) (hu0 : 0 ≤ u)
    (hu1 : u < logStep x₀) (k n : ℕ)
    (h : pickedAt x₀ hx₀ u hu0 hu1 (k + 1) = some n) :
    ∃ m r, (nextState^[k] (initState x₀ hx₀ u hu0 hu1)).val = some (m, r) ∧
      pickedAt x₀ hx₀ u hu0 hu1 k = some m ∧ 2 * m ≤ n := by
  have hval : ∃ m r, (nextState^[k] (initState x₀ hx₀ u hu0 hu1)).val = some (m, r) ∧
      ∀ (hv : (nextState^[k] (initState x₀ hx₀ u hu0 hu1)).val = some (m, r)),
        n = Nat.find (exists_next_idx (m := m)
          ((nextState^[k] (initState x₀ hx₀ u hu0 hu1)).valid m r hv).2.1) := by
    have h' : (match hv : (nextState^[k] (initState x₀ hx₀ u hu0 hu1)).val with
      | none => none
      | some (m, r) => some (Nat.find (exists_next_idx (m := m)
          ((nextState^[k] (initState x₀ hx₀ u hu0 hu1)).valid m r hv).2.1))) = some n := h
    split at h'
    · simp at h'
    · next m r hv =>
      refine ⟨m, r, hv, fun hv' => ?_⟩
      simp only [Option.some.injEq] at h'
      exact h'.symm
  obtain ⟨m, r, hv, hn⟩ := hval
  refine ⟨m, r, hv, pickedAt_of_val_some x₀ hx₀ u hu0 hu1 k m r hv, ?_⟩
  have hvalid := (nextState^[k] (initState x₀ hx₀ u hu0 hu1)).valid m r hv
  rw [hn hv]
  exact step_double hvalid.1 hvalid.2.1 hvalid.2.2

private lemma pickedAt_lower (x₀ : ℕ) (hx₀ : 6 ≤ x₀) (u : ℝ) (hu0 : 0 ≤ u)
    (hu1 : u < logStep x₀) (k n : ℕ)
    (h : pickedAt x₀ hx₀ u hu0 hu1 k = some n) :
    x₀ * 2 ^ k ≤ n := by
  induction k generalizing n with
  | zero =>
    unfold pickedAt at h
    split_ifs at h with hu
    · simp only [Option.some.injEq] at h
      have hgt := (Nat.find_spec (exists_next_idx (m := x₀) hu)).1
      simp only [pow_zero, mul_one]
      omega
  | succ k ih =>
    obtain ⟨m, _, _, hprev, h2m⟩ := state_eq_some_of_pickedAt_succ x₀ hx₀ u hu0 hu1 k n h
    have hm := ih m hprev
    calc x₀ * 2 ^ (k + 1) = 2 * (x₀ * 2 ^ k) := by ring
      _ ≤ 2 * m := Nat.mul_le_mul_left 2 hm
      _ ≤ n := h2m

private lemma pickedAt_strictMono (x₀ : ℕ) (hx₀ : 6 ≤ x₀) (u : ℝ) (hu0 : 0 ≤ u)
    (hu1 : u < logStep x₀) {j k m n : ℕ} (hjk : j < k)
    (hj : pickedAt x₀ hx₀ u hu0 hu1 j = some m)
    (hk : pickedAt x₀ hx₀ u hu0 hu1 k = some n) :
    m < n := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    obtain ⟨m', _, _, hprev, h2m⟩ := state_eq_some_of_pickedAt_succ x₀ hx₀ u hu0 hu1 k n hk
    have hm'pos : 0 < m' := by
      have := pickedAt_lower x₀ hx₀ u hu0 hu1 k m' hprev
      have : 0 < 2 ^ k := by positivity
      nlinarith
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hjk) with rfl | hlt
    · rw [hj] at hprev
      simp only [Option.some.injEq] at hprev
      omega
    · have := ih hlt hprev
      omega

private lemma pickedAt_ge_x0 (x₀ : ℕ) (hx₀ : 6 ≤ x₀) (u : ℝ) (hu0 : 0 ≤ u)
    (hu1 : u < logStep x₀) (k n : ℕ) (h : pickedAt x₀ hx₀ u hu0 hu1 k = some n) :
    x₀ < n := by
  cases k with
  | zero =>
    unfold pickedAt at h
    split_ifs at h with hu
    · simp only [Option.some.injEq] at h
      rw [← h]
      exact (Nat.find_spec (exists_next_idx (m := x₀) hu)).1
  | succ k =>
    have h1 := pickedAt_lower x₀ hx₀ u hu0 hu1 (k + 1) n h
    have h2 : 2 ≤ 2 ^ (k + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    nlinarith

private lemma remAt_tendsto_zero (x₀ : ℕ) (hx₀ : 6 ≤ x₀) (u : ℝ) (hu0 : 0 ≤ u)
    (hu1 : u < logStep x₀) :
    Tendsto (fun k => remAt (nextState^[k] (initState x₀ hx₀ u hu0 hu1))) atTop (𝓝 0) := by
  refine squeeze_zero (g := fun k => (((2 : ℝ) ^ k) ^ 2)⁻¹) (fun k => ?_) (fun k => ?_) ?_
  · unfold remAt
    cases hv : (nextState^[k] (initState x₀ hx₀ u hu0 hu1)).val with
    | none => exact le_rfl
    | some p => exact ((nextState^[k] (initState x₀ hx₀ u hu0 hu1)).valid p.1 p.2 hv).2.1.le
  · unfold remAt
    cases hv : (nextState^[k] (initState x₀ hx₀ u hu0 hu1)).val with
    | none => positivity
    | some p =>
      rcases p with ⟨m, r⟩
      have hprev : pickedAt x₀ hx₀ u hu0 hu1 k = some m :=
        pickedAt_of_val_some x₀ hx₀ u hu0 hu1 k m r hv
      have hm_ge := pickedAt_lower x₀ hx₀ u hu0 hu1 k m hprev
      have hvalid := (nextState^[k] (initState x₀ hx₀ u hu0 hu1)).valid m r hv
      have h1 : (2 : ℝ) ^ k ≤ ((m - 1 : ℕ) : ℝ) := by
        have hnat : 2 ^ k ≤ m - 1 := by
          have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          calc 2 ^ k ≤ 6 * 2 ^ k - 1 := by omega
            _ ≤ x₀ * 2 ^ k - 1 := Nat.sub_le_sub_right (Nat.mul_le_mul_right _ hx₀) 1
            _ ≤ m - 1 := Nat.sub_le_sub_right hm_ge 1
        exact_mod_cast hnat
      exact hvalid.2.2.le.trans (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h1 2))
  · have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1))
    refine h.congr fun k => ?_
    rw [one_div, inv_pow, ← pow_mul, mul_comm k 2, pow_mul]
    norm_num

theorem exists_composite_balance (x₀ : ℕ) (hx₀ : 6 ≤ x₀) (u : ℝ) (hu0 : 0 ≤ u)
    (hu1 : u < -Real.log (1 - (2 * (x₀ : ℝ))⁻¹)) :
    ∃ R : ℕ → Bool,
      (∀ r, R r = true → 2 * x₀ ≤ r ∧ ¬ r.Prime ∧ Even r) ∧
      (∀ ε : ℝ, 0 < ε → Summable (fun r : ℕ => if R r then (r : ℝ) ^ (-ε) else 0)) ∧
      (∑' r : ℕ, if R r then -Real.log (1 - (r : ℝ)⁻¹) else 0) = u := by
  classical
  let pk := pickedAt x₀ hx₀ u hu0 hu1
  let R : ℕ → Bool := fun r => decide (∃ k : ℕ, ∃ m : ℕ, pk k = some m ∧ r = 2 * m)
  refine ⟨R, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨k, m, hm, rfl⟩ := of_decide_eq_true hr
    have hgt := pickedAt_ge_x0 x₀ hx₀ u hu0 hu1 k m hm
    refine ⟨by omega, ?_, ⟨m, by omega⟩⟩
    intro hp
    have h2 : 2 = 2 * m := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (dvd_mul_right 2 m)
    omega
  · intro ε hε
    let g : ℕ → ℝ := fun k => ((2 : ℝ) ^ (-ε)) ^ k
    have hg : Summable g :=
      summable_geometric_of_lt_one (by positivity)
        (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
    let F : ℕ → ℝ := fun k =>
      match pk k with
      | none => 0
      | some m => ((2 * m : ℕ) : ℝ) ^ (-ε)
    have hF : Summable F := by
      refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hg
      · dsimp only [F]
        cases pk k with
        | none => exact le_rfl
        | some m => positivity
      · dsimp only [F, g]
        cases hm : pk k with
        | none => positivity
        | some m =>
          have hlo := pickedAt_lower x₀ hx₀ u hu0 hu1 k m hm
          have h2k : (2 : ℝ) ^ k ≤ ((2 * m : ℕ) : ℝ) := by
            have : 2 ^ k ≤ 2 * m := by nlinarith
            exact_mod_cast this
          have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) h2k (by linarith : -ε ≤ 0)
          refine hpow.trans_eq ?_
          rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_natCast ((2 : ℝ) ^ (-ε)) k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          congr 1; ring
    let f : ℕ → ℝ := fun r => if R r then (r : ℝ) ^ (-ε) else 0
    refine summable_of_sum_le (c := ∑' k, F k) (fun r => by dsimp only [f]; split_ifs <;> positivity) ?_
    intro s
    have hinj : ∀ r ∈ s, R r = true → ∃ k, pk k = some (r / 2) ∧ 2 * (r / 2) = r := by
      intro r _ hr
      obtain ⟨k, m, hm, rfl⟩ := of_decide_eq_true hr
      exact ⟨k, by simpa using hm, by omega⟩
    let s' := s.filter (fun r => R r = true)
    have hsum_eq : ∑ r ∈ s, f r = ∑ r ∈ s', (r : ℝ) ^ (-ε) := by
      dsimp only [f, s']
      rw [Finset.sum_filter]
    rw [hsum_eq]
    let φ : ℕ → ℕ := fun r =>
      if h : ∃ k, ∃ m, pk k = some m ∧ r = 2 * m then h.choose else 0
    have hφ_inj : Set.InjOn φ s' := by
      intro r1 hr1 r2 hr2 heq
      have h1 : ∃ k, ∃ m, pk k = some m ∧ r1 = 2 * m :=
        of_decide_eq_true (Finset.mem_filter.mp hr1).2
      have h2 : ∃ k, ∃ m, pk k = some m ∧ r2 = 2 * m :=
        of_decide_eq_true (Finset.mem_filter.mp hr2).2
      dsimp only [φ] at heq
      rw [dite_eq_left h1, dite_eq_left h2] at heq
      obtain ⟨m1, hm1, hr1eq⟩ := h1.choose_spec
      obtain ⟨m2, hm2, hr2eq⟩ := h2.choose_spec
      rw [heq, hm2] at hm1
      simp only [Option.some.injEq] at hm1
      omega
    have hle : ∑ r ∈ s', (r : ℝ) ^ (-ε) ≤ ∑ k ∈ s'.image φ, F k := by
      rw [Finset.sum_image hφ_inj]
      refine Finset.sum_le_sum fun r hr => ?_
      have h1 : ∃ k, ∃ m, pk k = some m ∧ r = 2 * m :=
        of_decide_eq_true (Finset.mem_filter.mp hr).2
      dsimp only [F, φ]
      rw [dite_eq_left h1]
      obtain ⟨m, hm, rfl⟩ := h1.choose_spec
      rw [hm]
    exact hle.trans (hF.sum_le_tsum _ fun k _ => by
      dsimp only [F]; cases pk k <;> positivity)
  · let f : ℕ → ℝ := fun r => if R r then -Real.log (1 - (r : ℝ)⁻¹) else 0
    let F : ℕ → ℝ := fun k =>
      match pk k with
      | none => 0
      | some m => logStep m
    have hF_sum : HasSum F u := by
      rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by
        dsimp only [F]
        cases hm : pk k with
        | none => exact le_rfl
        | some m =>
          exact (logStep_pos (by have := pickedAt_ge_x0 x₀ hx₀ u hu0 hu1 k m hm; omega)).le)]
      have hstep : ∀ k : ℕ, ∑ j ∈ Finset.range (k + 1), F j =
          u - remAt (nextState^[k] (initState x₀ hx₀ u hu0 hu1)) :=
        pickedAt_step_sum x₀ hx₀ u hu0 hu1
      have ht := (tendsto_const_nhds (x := u)).sub (remAt_tendsto_zero x₀ hx₀ u hu0 hu1)
      rw [sub_zero] at ht
      have ht' := ht.congr (fun k => (hstep k).symm)
      exact (tendsto_add_atTop_iff_nat 1).mp ht'
    have hf_nn : ∀ r, 0 ≤ f r := by
      intro r
      dsimp only [f]
      split_ifs with hr
      · obtain ⟨k, m, hm, rfl⟩ := of_decide_eq_true hr
        have hgt := pickedAt_ge_x0 x₀ hx₀ u hu0 hu1 k m hm
        exact (logStep_pos (by omega : 1 ≤ m)).le.trans_eq (by unfold logStep; push_cast; rfl)
      · exact le_rfl
    have hfin_le : ∀ s : Finset ℕ, ∑ r ∈ s, f r ≤ u := by
      intro s
      let s' := s.filter (fun r => R r = true)
      have hsum_eq : ∑ r ∈ s, f r = ∑ r ∈ s', -Real.log (1 - (r : ℝ)⁻¹) := by
        dsimp only [f, s']; rw [Finset.sum_filter]
      rw [hsum_eq]
      let φ : ℕ → ℕ := fun r =>
        if h : ∃ k, ∃ m, pk k = some m ∧ r = 2 * m then h.choose else 0
      have hφ_inj : Set.InjOn φ s' := by
        intro r1 hr1 r2 hr2 heq
        have h1 : ∃ k, ∃ m, pk k = some m ∧ r1 = 2 * m :=
          of_decide_eq_true (Finset.mem_filter.mp hr1).2
        have h2 : ∃ k, ∃ m, pk k = some m ∧ r2 = 2 * m :=
          of_decide_eq_true (Finset.mem_filter.mp hr2).2
        dsimp only [φ] at heq
        rw [dite_eq_left h1, dite_eq_left h2] at heq
        obtain ⟨m1, hm1, hr1eq⟩ := h1.choose_spec
        obtain ⟨m2, hm2, hr2eq⟩ := h2.choose_spec
        rw [heq, hm2] at hm1
        simp only [Option.some.injEq] at hm1
        omega
      have hle : ∑ r ∈ s', -Real.log (1 - (r : ℝ)⁻¹) ≤ ∑ k ∈ s'.image φ, F k := by
        rw [Finset.sum_image hφ_inj]
        refine Finset.sum_le_sum fun r hr => ?_
        have h1 : ∃ k, ∃ m, pk k = some m ∧ r = 2 * m :=
          of_decide_eq_true (Finset.mem_filter.mp hr).2
        dsimp only [F, φ]
        rw [dite_eq_left h1]
        obtain ⟨m, hm, rfl⟩ := h1.choose_spec
        rw [hm]
        exact le_of_eq (by unfold logStep; push_cast; rfl)
      exact hle.trans (by
        rw [← hF_sum.tsum_eq]
        exact hF_sum.summable.sum_le_tsum _ fun k _ => by
          dsimp only [F]
          cases hm : pk k with
          | none => exact le_rfl
          | some m =>
            exact (logStep_pos (by have := pickedAt_ge_x0 x₀ hx₀ u hu0 hu1 k m hm; omega)).le)
    have hf_summ : Summable f := summable_of_sum_le hf_nn hfin_le
    refine le_antisymm (hf_summ.tsum_le_of_sum_le hfin_le) ?_
    have hge : ∀ N : ℕ, ∑ k ∈ Finset.range N, F k ≤ ∑' r, f r := by
      intro N
      let validK := (Finset.range N).filter fun k => (pk k).isSome
      let ψ : ℕ → ℕ := fun k => match pk k with | none => 0 | some m => 2 * m
      have hψ_inj : Set.InjOn ψ validK := by
        intro k1 hk1 k2 hk2 heq
        have hs1 := (Finset.mem_filter.mp hk1).2
        have hs2 := (Finset.mem_filter.mp hk2).2
        obtain ⟨m1, hm1⟩ := Option.isSome_iff_exists.mp hs1
        obtain ⟨m2, hm2⟩ := Option.isSome_iff_exists.mp hs2
        dsimp only [ψ] at heq
        rw [hm1, hm2] at heq
        dsimp only at heq
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := pickedAt_strictMono x₀ hx₀ u hu0 hu1 hlt hm1 hm2; omega
        · have := pickedAt_strictMono x₀ hx₀ u hu0 hu1 hgt hm2 hm1; omega
      have heqS : ∑ k ∈ Finset.range N, F k = ∑ r ∈ validK.image ψ, f r := by
        rw [Finset.sum_image hψ_inj]
        have hfilt : ∑ k ∈ Finset.range N, F k = ∑ k ∈ validK, F k := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot => ?_
          have hnone : pk k = none := by
            by_contra hne
            exact hnot (Finset.mem_filter.mpr ⟨hk, Option.isSome_iff_ne_none.mpr hne⟩)
          simp [F, hnone]
        rw [hfilt]
        refine Finset.sum_congr rfl fun k hk => ?_
        obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hk).2
        have hR : R (2 * m) = true := decide_eq_true ⟨k, m, hm, rfl⟩
        simp only [F, ψ, hm, f, hR, ↓reduceIte, logStep]
        push_cast
        rfl
      rw [heqS]
      exact hf_summ.sum_le_tsum (validK.image ψ) fun r _ => hf_nn r
    exact le_of_tendsto hF_sum.tendsto_sum_nat (Eventually.of_forall hge)

end Bh02Proof
