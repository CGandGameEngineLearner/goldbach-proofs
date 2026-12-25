import Mathlib

/-!
Centres, part 2: pointwise bounds at integers, positive monic centres (centres24)
and the choice of `K, a, b, c` with (choice24) and (growth24).
-/

namespace SurfaceCore

open Polynomial

theorem centres_abs_le_sq (x : ℤ) : |x| ≤ x ^ 2 := by
  rcases eq_or_ne x 0 with h | h
  · rw [h]; simp
  · have h1 := Int.one_le_abs h
    have h2 : x ^ 2 = |x| * |x| := by rw [abs_mul_abs_self x]; ring
    nlinarith

theorem centres_pow_le (t : ℤ) {i e : ℕ} (h : i ≤ e) : |t| ^ i ≤ 1 + |t| ^ e := by
  rcases eq_or_ne t 0 with ht | ht
  · rw [ht, abs_zero]
    have h0 : (0:ℤ) ^ i ≤ 1 := pow_le_one₀ le_rfl zero_le_one
    have h1 : (0:ℤ) ≤ 0 ^ e := pow_nonneg le_rfl e
    linarith
  · have := pow_le_pow_right₀ (Int.one_le_abs ht) h
    linarith

theorem centres_eval_bound (p : Polynomial ℤ) (e : ℕ) (hp : p.natDegree ≤ e) :
    ∃ A : ℤ, 0 ≤ A ∧ ∀ t : ℤ, |p.eval t| ≤ A * (1 + |t| ^ e) := by
  refine ⟨∑ i ∈ Finset.range (e + 1), |p.coeff i|,
    Finset.sum_nonneg (fun i _ => abs_nonneg _), fun t => ?_⟩
  rw [eval_eq_sum_range' (by omega : p.natDegree < e + 1), Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left (centres_pow_le t (by simp at hi; omega)) (abs_nonneg _)

theorem centres_fadic_bound (F : Polynomial ℤ) (hF : F.Monic) (hF1 : 0 < F.natDegree) (e : ℕ)
    (he : F.natDegree ≤ e + 1) (hFt : ∀ t : ℤ, F.eval t ≠ 0) :
    ∀ N : ℕ, ∀ R : Polynomial ℤ, R.natDegree < (N + 1) * F.natDegree →
      ∃ A : ℤ, 0 ≤ A ∧ ∀ t : ℤ, |R.eval t| ≤ |F.eval t| ^ N * (A * (1 + |t| ^ e)) := by
  intro N
  induction N with
  | zero =>
    intro R hR
    obtain ⟨A, hA, h⟩ := centres_eval_bound R e (by rw [zero_add, one_mul] at hR; omega)
    exact ⟨A, hA, fun t => by rw [pow_zero, one_mul]; exact h t⟩
  | succ N ih =>
    intro R hR
    have hF1' : F ≠ 1 := by
      intro h; rw [h, natDegree_one] at hF1; omega
    have hr := natDegree_modByMonic_lt R hF hF1'
    have hq : (R /ₘ F).natDegree < (N + 1) * F.natDegree := by
      rw [natDegree_divByMonic R hF]
      rw [Nat.succ_mul] at hR
      have : 0 < (N + 1) * F.natDegree := Nat.mul_pos (by omega) hF1
      omega
    obtain ⟨A1, hA1, h1⟩ := ih _ hq
    obtain ⟨A0, hA0, h0⟩ := centres_eval_bound (modByMonic R F) e (by omega)
    refine ⟨A0 + A1, add_nonneg hA0 hA1, fun t => ?_⟩
    have hsplit := modByMonic_add_div R F
    have hE : R.eval t = (modByMonic R F).eval t + F.eval t * (R /ₘ F).eval t := by
      conv_lhs => rw [← hsplit]
      rw [eval_add, eval_mul]
    rw [hE]
    have hFa : 1 ≤ |F.eval t| := Int.one_le_abs (hFt t)
    have hP : 1 ≤ |F.eval t| ^ (N + 1) := one_le_pow₀ hFa
    have hu : 0 ≤ 1 + |t| ^ e := by positivity
    have k0 := h0 t
    have k1 := h1 t
    have hA0u : 0 ≤ A0 * (1 + |t| ^ e) := mul_nonneg hA0 hu
    have hA0P : A0 * (1 + |t| ^ e) ≤ |F.eval t| ^ (N + 1) * (A0 * (1 + |t| ^ e)) :=
      le_mul_of_one_le_left hA0u hP
    have eq : |F.eval t| ^ (N + 1) * ((A0 + A1) * (1 + |t| ^ e)) =
        |F.eval t| ^ (N + 1) * (A0 * (1 + |t| ^ e)) +
          |F.eval t| * (|F.eval t| ^ N * (A1 * (1 + |t| ^ e))) := by ring
    rw [eq]
    calc |(modByMonic R F).eval t + F.eval t * (R /ₘ F).eval t|
        ≤ |(modByMonic R F).eval t| + |F.eval t| * |(R /ₘ F).eval t| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ A0 * (1 + |t| ^ e) + |F.eval t| * (|F.eval t| ^ N * (A1 * (1 + |t| ^ e))) := by
          exact add_le_add k0 (mul_le_mul_of_nonneg_left k1 (abs_nonneg _))
      _ ≤ _ := by linarith

/-- Positive monic centres: modify `A0` modulo `F^(k+1)`. -/
theorem centres_build (F : Polynomial ℤ) (hF : F.Monic) (hF2 : 2 ≤ F.natDegree)
    (hFt : ∀ t : ℤ, F.eval t ≠ 0) (k : ℕ) (hk : 2 ≤ k) (hke : Even k) (A0 : Polynomial ℤ) :
    ∃ α' : Polynomial ℤ, F ^ (k + 1) ∣ α' - A0 ∧ (F * α').Monic ∧
      (F * α').natDegree < (2 * k + 2) * F.natDegree ∧ ∀ t : ℤ, 0 < (F * α').eval t := by
  have hFk : (F ^ (k + 1)).Monic := hF.pow _
  have hFk1 : F ^ (k + 1) ≠ 1 := by
    intro h
    have h1 := congrArg natDegree h
    rw [hF.natDegree_pow, natDegree_one] at h1
    have : 0 < (k + 1) * F.natDegree := Nat.mul_pos (by omega) (by omega)
    omega
  have hR : (modByMonic A0 (F ^ (k + 1))).natDegree < (k + 1) * F.natDegree := by
    have := natDegree_modByMonic_lt A0 hFk hFk1
    rwa [hF.natDegree_pow] at this
  obtain ⟨A, hA, hbound⟩ :=
    centres_fadic_bound F hF (by omega) (F.natDegree - 1) (by omega) hFt k _ hR
  have hQm : (X ^ (2 * (F.natDegree - 1)) + C (1 + A + A ^ 2)).Monic :=
    monic_X_pow_add_C _ (by omega)
  have hQd : (X ^ (2 * (F.natDegree - 1)) + C (1 + A + A ^ 2)).natDegree =
      2 * (F.natDegree - 1) := natDegree_X_pow_add_C
  have hMm : (F ^ (k + 2) * (X ^ (2 * (F.natDegree - 1)) + C (1 + A + A ^ 2))).Monic :=
    (hF.pow _).mul hQm
  have hMd : (F ^ (k + 2) * (X ^ (2 * (F.natDegree - 1)) + C (1 + A + A ^ 2))).natDegree =
      (k + 2) * F.natDegree + 2 * (F.natDegree - 1) := by
    rw [(hF.pow _).natDegree_mul hQm, hF.natDegree_pow, hQd]
  have hFR : (F * (modByMonic A0 (F ^ (k + 1)))).natDegree < (k + 2) * F.natDegree := by
    have := natDegree_mul_le (p := F) (q := modByMonic A0 (F ^ (k + 1)))
    have e1 : (k + 2) * F.natDegree = (k + 1) * F.natDegree + F.natDegree := by ring
    omega
  have hsplit : F * ((modByMonic A0 (F ^ (k + 1))) + F ^ (k + 1) *
      (X ^ (2 * (F.natDegree - 1)) + C (1 + A + A ^ 2))) =
      F * (modByMonic A0 (F ^ (k + 1))) +
        F ^ (k + 2) * (X ^ (2 * (F.natDegree - 1)) + C (1 + A + A ^ 2)) := by ring
  refine ⟨(modByMonic A0 (F ^ (k + 1))) + F ^ (k + 1) *
      (X ^ (2 * (F.natDegree - 1)) + C (1 + A + A ^ 2)), ?_, ?_, ?_, ?_⟩
  · have hs := modByMonic_add_div A0 (F ^ (k + 1))
    exact ⟨X ^ (2 * (F.natDegree - 1)) + C (1 + A + A ^ 2) - A0 /ₘ F ^ (k + 1),
      by linear_combination hs⟩
  · rw [hsplit]
    exact hMm.add_of_right (degree_lt_degree (by omega))
  · rw [hsplit, natDegree_add_eq_right_of_natDegree_lt (by omega), hMd]
    have h2 : 2 * F.natDegree ≤ k * F.natDegree := Nat.mul_le_mul_right _ hk
    have e1 : (k + 2) * F.natDegree = k * F.natDegree + 2 * F.natDegree := by ring
    have e2 : (2 * k + 2) * F.natDegree = 2 * (k * F.natDegree) + 2 * F.natDegree := by ring
    omega
  · intro t
    have hx : t ^ (2 * (F.natDegree - 1)) = (|t| ^ (F.natDegree - 1)) ^ 2 := by
      rw [pow_mul, ← sq_abs t, ← pow_mul, ← pow_mul, mul_comm]
    have hev : (F * ((modByMonic A0 (F ^ (k + 1))) + F ^ (k + 1) *
        (X ^ (2 * (F.natDegree - 1)) + C (1 + A + A ^ 2)))).eval t =
        F.eval t * (modByMonic A0 (F ^ (k + 1))).eval t + F.eval t ^ (k + 2) *
          ((|t| ^ (F.natDegree - 1)) ^ 2 + (1 + A + A ^ 2)) := by
      simp only [eval_mul, eval_add, eval_pow, eval_X, eval_C]
      rw [hx]; ring
    rw [hev]
    have hb := hbound t
    set f := F.eval t
    set r := (modByMonic A0 (F ^ (k + 1))).eval t
    set x := |t| ^ (F.natDegree - 1)
    have hx0 : 0 ≤ x := pow_nonneg (abs_nonneg t) _
    have hfa : 1 ≤ |f| := Int.one_le_abs (hFt t)
    have hP : 1 ≤ |f| ^ (k + 1) := one_le_pow₀ hfa
    have h1 : -(|f| * |r|) ≤ f * r := by rw [← abs_mul]; exact neg_abs_le _
    have h2 : |f| * |r| ≤ |f| ^ (k + 1) * (A * (1 + x)) := by
      calc |f| * |r| ≤ |f| * (|f| ^ k * (A * (1 + x))) :=
            mul_le_mul_of_nonneg_left hb (abs_nonneg _)
        _ = |f| ^ (k + 1) * (A * (1 + x)) := by ring
    have h3 : f ^ (k + 2) = |f| * |f| ^ (k + 1) := by
      have hk2 : Even (k + 2) := hke.add even_two
      rw [← hk2.pow_abs]; ring
    have h4 : |f| ^ (k + 1) ≤ |f| * |f| ^ (k + 1) := le_mul_of_one_le_left (by positivity) hfa
    have hq0 : 0 ≤ x ^ 2 + (1 + A + A ^ 2) := by nlinarith [sq_nonneg x, sq_nonneg A]
    have h5 : |f| ^ (k + 1) * (x ^ 2 + (1 + A + A ^ 2)) ≤
        f ^ (k + 2) * (x ^ 2 + (1 + A + A ^ 2)) := by
      rw [h3]; exact mul_le_mul_of_nonneg_right h4 hq0
    have hAx : A * (1 + x) + 1 ≤ x ^ 2 + (1 + A + A ^ 2) := by
      nlinarith [sq_nonneg (A - x), mul_nonneg hA hx0]
    have h6 : |f| ^ (k + 1) * (A * (1 + x) + 1) ≤ |f| ^ (k + 1) * (x ^ 2 + (1 + A + A ^ 2)) :=
      mul_le_mul_of_nonneg_left hAx (by positivity)
    linarith

theorem centres_lift_monic (p0 M : Polynomial ℤ) (hM : M.Monic) (h : p0.natDegree < M.natDegree) :
    (p0 + M).Monic ∧ (p0 + M).natDegree = M.natDegree :=
  ⟨hM.add_of_right (degree_lt_degree h), natDegree_add_eq_right_of_natDegree_lt h⟩

/-- The choices (choice24) and (growth24). -/
theorem centres_choice (α β γ S extra : Polynomial ℤ) (hSm : S.Monic)
    (hS : ∀ t : ℤ, S.eval t ≠ 0) :
    ∃ K a b c : Polynomial ℤ,
      S ^ 2 ∣ K - 1 ∧ S ^ 2 ∣ a - (2 * α - β * γ) ∧ S ^ 2 ∣ b - (2 * β - α * γ) ∧
      S ^ 2 ∣ c - (2 * γ - α * β) ∧
      2 * (α.natDegree + β.natDegree + (γ + S).natDegree) < a.natDegree ∧
      (α.natDegree + β.natDegree + (γ + S).natDegree) + a.natDegree < b.natDegree ∧
      (α.natDegree + β.natDegree + (γ + S).natDegree) + b.natDegree < c.natDegree ∧
      (α.natDegree + β.natDegree + (γ + S).natDegree) + c.natDegree < K.natDegree ∧ K.Monic ∧
      (∀ t : ℤ, 6 + |a.eval t| + |b.eval t| + |c.eval t| +
        2 * (α.eval t + β.eval t + γ.eval t + S.eval t) < K.eval t) ∧
      extra.natDegree < K.natDegree := by
  obtain ⟨s, hs⟩ : ∃ s, s = α.natDegree + β.natDegree + (γ + S).natDegree := ⟨_, rfl⟩
  rw [← hs]
  have hS2 : (S ^ 2).Monic := hSm.pow 2
  have step : ∀ (p0 : Polynomial ℤ) (n : ℕ), p0.natDegree < n →
      (p0 + S ^ 2 * X ^ n).Monic ∧ (p0 + S ^ 2 * X ^ n).natDegree = S.natDegree * 2 + n ∧
        S ^ 2 ∣ (p0 + S ^ 2 * X ^ n) - p0 := by
    intro p0 n hn
    have hM : (S ^ 2 * X ^ n).Monic := hS2.mul (monic_X_pow n)
    have hMd : (S ^ 2 * X ^ n).natDegree = S.natDegree * 2 + n := by
      rw [hS2.natDegree_mul (monic_X_pow n), hSm.natDegree_pow, natDegree_X_pow, mul_comm 2]
    obtain ⟨h1, h2⟩ := centres_lift_monic p0 _ hM (by omega)
    exact ⟨h1, h2.trans hMd, ⟨X ^ n, by ring⟩⟩
  obtain ⟨a, ha⟩ : ∃ a, a = (2 * α - β * γ) + S ^ 2 * X ^ ((2 * α - β * γ).natDegree + 2 * s + 1) :=
    ⟨_, rfl⟩
  obtain ⟨ha1, ha2, ha3⟩ := step (2 * α - β * γ) ((2 * α - β * γ).natDegree + 2 * s + 1)
    (by omega)
  rw [← ha] at ha1 ha2 ha3
  obtain ⟨b, hb⟩ : ∃ b, b = (2 * β - α * γ) +
      S ^ 2 * X ^ ((2 * β - α * γ).natDegree + s + a.natDegree + 1) := ⟨_, rfl⟩
  obtain ⟨hb1, hb2, hb3⟩ := step (2 * β - α * γ) ((2 * β - α * γ).natDegree + s + a.natDegree + 1)
    (by omega)
  rw [← hb] at hb1 hb2 hb3
  obtain ⟨y, hy⟩ : ∃ y, y = α + β + γ + S := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = (2 * γ - α * β) + S ^ 2 * X ^ ((2 * γ - α * β).natDegree + s +
      b.natDegree + extra.natDegree + y.natDegree + 1) := ⟨_, rfl⟩
  obtain ⟨hc1, hc2, hc3⟩ := step (2 * γ - α * β) ((2 * γ - α * β).natDegree + s +
      b.natDegree + extra.natDegree + y.natDegree + 1) (by omega)
  rw [← hc] at hc1 hc2 hc3
  have hlow : (a ^ 2 + b ^ 2 + y ^ 2 + 7).natDegree < (c ^ 2).natDegree := by
    rw [hc1.natDegree_pow]
    have : (a ^ 2 + b ^ 2 + y ^ 2 + 7 : Polynomial ℤ).natDegree ≤ 2 * c.natDegree - 1 := by
      refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
        (natDegree_add_le_of_degree_le ?_ ?_) ?_) ?_
      · exact natDegree_pow_le.trans (by omega)
      · exact natDegree_pow_le.trans (by omega)
      · exact natDegree_pow_le.trans (by omega)
      · rw [show (7 : Polynomial ℤ) = C 7 by simp, natDegree_C]; omega
    omega
  obtain ⟨hZ1, hZ2⟩ := centres_lift_monic _ _ (hc1.pow 2) hlow
  rw [hc1.natDegree_pow] at hZ2
  have hKd : (1 : Polynomial ℤ).natDegree < (S ^ 2 * ((a ^ 2 + b ^ 2 + y ^ 2 + 7) + c ^ 2)).natDegree := by
    rw [natDegree_one, hS2.natDegree_mul hZ1, hZ2]; omega
  obtain ⟨hK1, hK2⟩ := centres_lift_monic _ _ (hS2.mul hZ1) hKd
  rw [hS2.natDegree_mul hZ1, hZ2, hSm.natDegree_pow] at hK2
  refine ⟨1 + S ^ 2 * ((a ^ 2 + b ^ 2 + y ^ 2 + 7) + c ^ 2), a, b, c,
    ⟨(a ^ 2 + b ^ 2 + y ^ 2 + 7) + c ^ 2, by ring⟩, ha3, hb3, hc3,
    by omega, by omega, by omega, by omega, hK1, ?_, by omega⟩
  intro t
  have hyt : y.eval t = α.eval t + β.eval t + γ.eval t + S.eval t := by
    rw [hy]; simp only [eval_add]
  have hK : (1 + S ^ 2 * ((a ^ 2 + b ^ 2 + y ^ 2 + 7) + c ^ 2)).eval t =
      1 + (S.eval t) ^ 2 * (((a.eval t) ^ 2 + (b.eval t) ^ 2 + (y.eval t) ^ 2 + 7) +
        (c.eval t) ^ 2) := by
    simp only [eval_add, eval_mul, eval_pow, eval_one, eval_ofNat]
  rw [hK, ← hyt]
  have hS1 : 1 ≤ (S.eval t) ^ 2 := by
    have := Int.one_le_abs (hS t)
    nlinarith [sq_abs (S.eval t)]
  have hZ0 : 0 ≤ ((a.eval t) ^ 2 + (b.eval t) ^ 2 + (y.eval t) ^ 2 + 7) + (c.eval t) ^ 2 := by
    positivity
  have hZZ := le_mul_of_one_le_left hZ0 hS1
  have e1 := centres_abs_le_sq (a.eval t)
  have e2 := centres_abs_le_sq (b.eval t)
  have e3 := centres_abs_le_sq (c.eval t)
  nlinarith [sq_nonneg (y.eval t - 1)]

end SurfaceCore
