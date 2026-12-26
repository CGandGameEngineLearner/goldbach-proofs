import Mathlib

private def cVal {M : ℕ} (v : Fin M → Bool) : ℕ :=
  ∑ j : Fin M, (if v j then 1 else 0) * 3 ^ (j : ℕ)

private lemma cVal_succ {M : ℕ} (v : Fin (M + 1) → Bool) :
    cVal v = (if v 0 then 1 else 0) + 3 * cVal (fun j => v j.succ) := by
  simp only [cVal, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ',
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma cVal_eq_iff {M : ℕ} (a b c d : Fin (M + 1) → Bool) :
    cVal a + cVal b = cVal c + cVal d ↔
      ((if a 0 then 1 else 0) + (if b 0 then 1 else 0) =
        (if c 0 then 1 else 0) + (if d 0 then 1 else 0)) ∧
      cVal (fun j => a j.succ) + cVal (fun j => b j.succ) =
        cVal (fun j => c j.succ) + cVal (fun j => d j.succ) := by
  rw [cVal_succ a, cVal_succ b, cVal_succ c, cVal_succ d]
  cases a 0 <;> cases b 0 <;> cases c 0 <;> cases d 0 <;> simp <;> omega

private lemma cantor_card (M : ℕ) :
    ((Finset.univ : Finset ((Fin M → Bool) × (Fin M → Bool) × (Fin M → Bool) × (Fin M → Bool))).filter
      (fun t => cVal t.1 + cVal t.2.1 = cVal t.2.2.1 + cVal t.2.2.2)).card = 6 ^ M := by
  induction M with
  | zero =>
    have : ∀ v : Fin 0 → Bool, cVal v = 0 := fun v => by simp [cVal]
    simp [this, Finset.filter_true_of_mem]
  | succ M ih =>
    let S0 : Finset (Bool × Bool × Bool × Bool) :=
      Finset.univ.filter fun t =>
        (if t.1 then (1 : ℕ) else 0) + (if t.2.1 then 1 else 0) =
          (if t.2.2.1 then 1 else 0) + (if t.2.2.2 then 1 else 0)
    have hS0 : S0.card = 6 := by decide
    let SM := (Finset.univ : Finset ((Fin M → Bool) × (Fin M → Bool) × (Fin M → Bool) × (Fin M → Bool))).filter
      (fun t => cVal t.1 + cVal t.2.1 = cVal t.2.2.1 + cVal t.2.2.2)
    have hbij :
        ((Finset.univ : Finset ((Fin (M + 1) → Bool) × (Fin (M + 1) → Bool) ×
            (Fin (M + 1) → Bool) × (Fin (M + 1) → Bool))).filter
          (fun t => cVal t.1 + cVal t.2.1 = cVal t.2.2.1 + cVal t.2.2.2)).card = (S0 ×ˢ SM).card := by
      refine Finset.card_bij
        (fun t _ => ((t.1 0, t.2.1 0, t.2.2.1 0, t.2.2.2 0),
          ((fun j => t.1 j.succ), (fun j => t.2.1 j.succ),
           (fun j => t.2.2.1 j.succ), (fun j => t.2.2.2 j.succ)))) ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, cVal_eq_iff] at ht
        simp only [Finset.mem_product, S0, SM, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ht
      · intro t₁ _ t₂ _ heq
        simp only [Prod.mk.injEq] at heq
        obtain ⟨⟨h10, h20, h30, h40⟩, ⟨h1s, h2s, h3s, h4s⟩⟩ := heq
        have hf : ∀ {f g : Fin (M + 1) → Bool}, f 0 = g 0 → (fun (j : Fin M) => f j.succ) = (fun (j : Fin M) => g j.succ) → f = g := by
          intro f g h0 hs
          funext j
          exact Fin.cases h0 (fun k => congrFun hs k) j
        exact Prod.ext (hf h10 h1s) (Prod.ext (hf h20 h2s) (Prod.ext (hf h30 h3s) (hf h40 h4s)))
      · intro ⟨⟨b1, b2, b3, b4⟩, ⟨v1, v2, v3, v4⟩⟩ hmem
        simp only [Finset.mem_product, S0, SM, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        refine ⟨(Fin.cons b1 v1, Fin.cons b2 v2, Fin.cons b3 v3, Fin.cons b4 v4), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, cVal_eq_iff,
            Fin.cons_zero, Fin.cons_succ]
          exact hmem
        · simp [Fin.cons_zero, Fin.cons_succ]
    rw [hbij, Finset.card_product, hS0, ih, pow_succ']

theorem Conjectures.Goldbach.RoughCantorEnergyAndSparseShiftThresholds : (by
  classical
  let cantorVal : ∀ {M : ℕ}, (Fin M → Bool) → ℕ := fun {M} v =>
    ∑ j : Fin M, (if v j then 1 else 0) * 3 ^ (j : ℕ)
  let Hbin : ℝ → ℝ := fun a => -(a * Real.log a + (1 - a) * Real.log (1 - a))
  exact
    (∀ M : ℕ,
      ((Finset.univ : Finset ((Fin M → Bool) × (Fin M → Bool) × (Fin M → Bool) × (Fin M → Bool))).filter
        (fun t => cantorVal t.1 + cantorVal t.2.1 = cantorVal t.2.2.1 + cantorVal t.2.2.2)).card =
        6 ^ M) ∧
    ((3 : ℝ) ^ (49 : ℕ) < (2 : ℝ) ^ (78 : ℕ) ∧
      (3 : ℝ) ^ ((5 : ℝ) / 13) < 8 / (3 * Real.sqrt 3)) ∧
    (∀ a : ℝ, 0 < a → a < 1 →
      (Hbin a - ((1 : ℝ) / 2) * Real.log 2) / a ≤ Real.log (1 + Real.sqrt 2)) ∧
    ((Hbin (1 - 1 / Real.sqrt 2) - ((1 : ℝ) / 2) * Real.log 2) / (1 - 1 / Real.sqrt 2) =
      Real.log (1 + Real.sqrt 2)) ∧
    (∀ (s C K H L A E : ℝ), 1 ≤ s → 0 < C → 0 < K → 1 ≤ H → 1 ≤ L → 0 < A → 0 ≤ E →
      E ≤ K * A ^ s →
      A ^ (2 * s) ≤ C * L ^ (2 * s + 1) * Real.sqrt H * E →
      A ≤ (C * K) ^ (1 / s) * L ^ (2 + 1 / s) * H ^ (1 / (2 * s)))) := by
  dsimp only
  have hs2_pos : 0 < Real.sqrt 2 := by positivity
  have hs2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs2_gt1 : 1 < Real.sqrt 2 := by nlinarith
  set q : ℝ := 1 / Real.sqrt 2
  set p : ℝ := 1 - 1 / Real.sqrt 2
  have hq_pos : 0 < q := by positivity
  have hp_pos : 0 < p := by
    change 0 < 1 - 1 / Real.sqrt 2
    have : 1 / Real.sqrt 2 < 1 := by rw [div_lt_one hs2_pos]; exact hs2_gt1
    linarith
  have hpq : p + q = 1 := by change (1 - 1 / Real.sqrt 2) + 1 / Real.sqrt 2 = 1; ring
  have hlog_q : Real.log q = -((1 : ℝ) / 2) * Real.log 2 := by
    change Real.log (1 / Real.sqrt 2) = _
    rw [one_div, Real.log_inv, Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hp_mul : p * (1 + Real.sqrt 2) = q := by
    change (1 - 1 / Real.sqrt 2) * (1 + Real.sqrt 2) = 1 / Real.sqrt 2
    field_simp
    nlinarith
  have hlog_p : Real.log p = Real.log q - Real.log (1 + Real.sqrt 2) := by
    have h1 : Real.log (p * (1 + Real.sqrt 2)) = Real.log p + Real.log (1 + Real.sqrt 2) :=
      Real.log_mul hp_pos.ne' (by positivity)
    rw [hp_mul] at h1
    linarith
  refine ⟨?_, ⟨by norm_num, ?_⟩, ?_, ?_, ?_⟩
  · intro M
    convert cantor_card M using 2
    ext t; simp [cVal]
  · have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ ((5 : ℝ) / 13) := by positivity
    have h8 : (0 : ℝ) ≤ 8 / (3 * Real.sqrt 3) := by positivity
    have hpow : ((3 : ℝ) ^ ((5 : ℝ) / 13)) ^ (26 : ℕ) < (8 / (3 * Real.sqrt 3)) ^ (26 : ℕ) := by
      have hl : ((3 : ℝ) ^ ((5 : ℝ) / 13)) ^ (26 : ℕ) = (3 : ℝ) ^ (10 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
        norm_num
      have hr : (8 / (3 * Real.sqrt 3)) ^ (26 : ℕ) = (2 : ℝ) ^ (78 : ℕ) / (3 : ℝ) ^ (39 : ℕ) := by
        have hs3 : (Real.sqrt 3) ^ (26 : ℕ) = (3 : ℝ) ^ (13 : ℕ) := by
          rw [show (26 : ℕ) = 2 * 13 by norm_num, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        rw [div_pow, mul_pow, hs3]
        norm_num
      rw [hl, hr, lt_div_iff₀ (by positivity)]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 26 h8 hpow
  · intro a ha ha1
    have h1a : 0 < 1 - a := by linarith
    rw [div_le_iff₀ ha]
    have h1 : Real.log (p / a) ≤ p / a - 1 := Real.log_le_sub_one_of_pos (div_pos hp_pos ha)
    have h2 : Real.log (q / (1 - a)) ≤ q / (1 - a) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hq_pos h1a)
    rw [Real.log_div hp_pos.ne' ha.ne'] at h1
    rw [Real.log_div hq_pos.ne' h1a.ne'] at h2
    have hsum : a * (Real.log p - Real.log a) + (1 - a) * (Real.log q - Real.log (1 - a)) ≤ 0 := by
      have ha' := mul_le_mul_of_nonneg_left h1 ha.le
      have hb' := mul_le_mul_of_nonneg_left h2 h1a.le
      have hpa : a * (p / a - 1) = p - a := by field_simp
      have hqa : (1 - a) * (q / (1 - a) - 1) = q - (1 - a) := by field_simp
      linarith
    rw [hlog_p, hlog_q] at hsum
    linarith
  · change (-(p * Real.log p + (1 - p) * Real.log (1 - p)) - ((1 : ℝ) / 2) * Real.log 2) / p =
      Real.log (1 + Real.sqrt 2)
    have h1p : 1 - p = q := by linarith
    rw [h1p, hlog_p, hlog_q, div_eq_iff hp_pos.ne']
    linarith
  · intro s C K H L A E hs hC hK hH hL hA hE hEK hbound
    have hs_pos : 0 < s := by linarith
    have hAs_pos : 0 < A ^ s := Real.rpow_pos_of_pos hA s
    have hH_pos : 0 < H := by linarith
    have hL_pos : 0 < L := by linarith
    have h1 : A ^ (2 * s) ≤ (C * K * L ^ (2 * s + 1) * Real.sqrt H) * A ^ s := by
      calc A ^ (2 * s)
          ≤ C * L ^ (2 * s + 1) * Real.sqrt H * E := hbound
        _ ≤ C * L ^ (2 * s + 1) * Real.sqrt H * (K * A ^ s) :=
            mul_le_mul_of_nonneg_left hEK (by positivity)
        _ = (C * K * L ^ (2 * s + 1) * Real.sqrt H) * A ^ s := by ring
    have h2 : A ^ (2 * s) = A ^ s * A ^ s := by
      rw [← Real.rpow_add hA]; ring_nf
    rw [h2] at h1
    have h3 : A ^ s ≤ C * K * L ^ (2 * s + 1) * Real.sqrt H := le_of_mul_le_mul_right h1 hAs_pos
    have h4 : (A ^ s) ^ (1 / s) ≤ (C * K * L ^ (2 * s + 1) * Real.sqrt H) ^ (1 / s) :=
      Real.rpow_le_rpow hAs_pos.le h3 (by positivity)
    have hLhs : (A ^ s) ^ (1 / s) = A := by
      rw [← Real.rpow_mul hA.le, mul_one_div_cancel hs_pos.ne', Real.rpow_one]
    have hRhs : (C * K * L ^ (2 * s + 1) * Real.sqrt H) ^ (1 / s) =
        (C * K) ^ (1 / s) * L ^ (2 + 1 / s) * H ^ (1 / (2 * s)) := by
      rw [Real.sqrt_eq_rpow,
          Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hL_pos.le,
          ← Real.rpow_mul hH_pos.le]
      have eL : (2 * s + 1) * (1 / s) = 2 + 1 / s := by field_simp
      have eH : ((1 : ℝ) / 2) * (1 / s) = 1 / (2 * s) := by ring
      rw [eL, eH]
    rw [hLhs, hRhs] at h4
    exact h4
