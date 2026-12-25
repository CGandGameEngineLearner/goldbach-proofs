import Conjectures.CenterManuscripts.QuarticUniversalRelations.QuarticSystemFibres.Ring

/-! Congruences modulo powers of J in Q4, digit extraction, and expansions of units. -/

open Polynomial

namespace QSF
noncomputable section

variable {m : ℕ}

/-- x is congruent to p modulo J^j -/
def cong (j : ℕ) (x : Q4 m) (p : ℚ[X]) : Prop := ∃ N : ℚ[X], x = mk4 m (p + JJ ℚ m ^ j * N)

lemma cong_of_eq {j : ℕ} {x : Q4 m} {p : ℚ[X]} (h : x = mk4 m p) : cong j x p :=
  ⟨0, by rw [h, mul_zero, add_zero]⟩

lemma cong_mul {j : ℕ} {x y : Q4 m} {p q : ℚ[X]} (hx : cong j x p) (hy : cong j y q) :
    cong j (x * y) (p * q) := by
  obtain ⟨N, rfl⟩ := hx
  obtain ⟨N', rfl⟩ := hy
  refine ⟨N * q + p * N' + JJ ℚ m ^ j * N * N', ?_⟩
  rw [← map_mul]
  congr 1
  ring

lemma cong_add {j : ℕ} {x y : Q4 m} {p q : ℚ[X]} (hx : cong j x p) (hy : cong j y q) :
    cong j (x + y) (p + q) := by
  obtain ⟨N, rfl⟩ := hx
  obtain ⟨N', rfl⟩ := hy
  exact ⟨N + N', by rw [← map_add]; congr 1; ring⟩

lemma cong_congr {j : ℕ} {x : Q4 m} {p p' : ℚ[X]} (hx : cong j x p) (hd : JJ ℚ m ^ j ∣ p - p') :
    cong j x p' := by
  obtain ⟨N, rfl⟩ := hx
  obtain ⟨r, hr⟩ := hd
  exact ⟨N + r, by congr 1; linear_combination hr⟩

lemma cong_mono {j j' : ℕ} {x : Q4 m} {p : ℚ[X]} (hx : cong j x p) (hj : j' ≤ j) :
    cong j' x p := by
  obtain ⟨N, rfl⟩ := hx
  refine ⟨JJ ℚ m ^ (j - j') * N, ?_⟩
  rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hj]

lemma cong_four {x : Q4 m} {p : ℚ[X]} (hx : cong 4 x p) : x = mk4 m p := by
  obtain ⟨N, rfl⟩ := hx
  rw [map_add, mk4_J4_mul, add_zero]

lemma cong_unique {j : ℕ} (hj : j ≤ 4) {x : Q4 m} {p q : ℚ[X]} (h1 : cong j x p)
    (h2 : cong j x q) : JJ ℚ m ^ j ∣ p - q := by
  obtain ⟨N, rfl⟩ := h1
  obtain ⟨N', h⟩ := h2
  obtain ⟨r, hr⟩ := (mk4_eq_iff m _ _).mp h
  refine ⟨N' - N + JJ ℚ m ^ (4 - j) * r, ?_⟩
  have e : JJ ℚ m ^ 4 = JJ ℚ m ^ j * JJ ℚ m ^ (4 - j) := by
    rw [← pow_add, Nat.add_sub_cancel' hj]
  rw [e] at hr
  linear_combination hr

/-- one digit step: J^(j+1) | p + J q with deg p < d gives p = 0 and J^j | q -/
lemma digit_step (j : ℕ) (p q : ℚ[X]) (hp : p.natDegree < dd m)
    (h : JJ ℚ m ^ (j + 1) ∣ p + JJ ℚ m * q) : p = 0 ∧ JJ ℚ m ^ j ∣ q := by
  have h1 : JJ ℚ m ∣ p := by
    have : JJ ℚ m ∣ p + JJ ℚ m * q := (dvd_pow_self _ (Nat.succ_ne_zero j)).trans h
    exact (dvd_add_left (dvd_mul_right _ _)).mp this
  have hp0 := digit_zero m p hp h1
  refine ⟨hp0, ?_⟩
  rw [hp0, zero_add, pow_succ'] at h
  exact (mul_dvd_mul_iff_left (JJ_monic ℚ m).ne_zero).mp h

/-- four digits -/
lemma digits4 (p0 p1 p2 p3 : ℚ[X]) (h0 : p0.natDegree < dd m) (h1 : p1.natDegree < dd m)
    (h2 : p2.natDegree < dd m) (h3 : p3.natDegree < dd m)
    (h : mk4 m (p0 + JJ ℚ m * p1 + JJ ℚ m ^ 2 * p2 + JJ ℚ m ^ 3 * p3) = 0) :
    p0 = 0 ∧ p1 = 0 ∧ p2 = 0 ∧ p3 = 0 := by
  have hd : JJ ℚ m ^ 4 ∣ p0 + JJ ℚ m * (p1 + JJ ℚ m * (p2 + JJ ℚ m * p3)) := by
    rw [← sub_zero (p0 + _), ← mk4_eq_iff, map_zero, ← h]
    congr 1
    ring
  obtain ⟨e0, d1⟩ := digit_step 3 _ _ h0 hd
  obtain ⟨e1, d2⟩ := digit_step 2 _ _ h1 d1
  obtain ⟨e2, d3⟩ := digit_step 1 _ _ h2 d2
  obtain ⟨e3, -⟩ := digit_step 0 p3 0 h3 (by simpa using d3)
  exact ⟨e0, e1, e2, e3⟩

/-- the unit 1 + J a of Q4 -/
def U1 (m : ℕ) (a : ℚ[X]) : (Q4 m)ˣ :=
  (by have h := isUnit_mk4 m 1 one_ne_zero a; rwa [C_1] at h :
    IsUnit (mk4 m (1 + JJ ℚ m * a))).unit

lemma U1_val (a : ℚ[X]) : ((U1 m a : (Q4 m)ˣ) : Q4 m) = mk4 m (1 + JJ ℚ m * a) := rfl

lemma U1_inv_val (a : ℚ[X]) : ((U1 m a)⁻¹ : (Q4 m)ˣ) =
    mk4 m (1 - JJ ℚ m * a + JJ ℚ m ^ 2 * a ^ 2 - JJ ℚ m ^ 3 * a ^ 3) := by
  have h : ((U1 m a : (Q4 m)ˣ) : Q4 m) *
      mk4 m (1 - JJ ℚ m * a + JJ ℚ m ^ 2 * a ^ 2 - JJ ℚ m ^ 3 * a ^ 3) = 1 := by
    rw [U1_val, ← map_mul, ← map_one (mk4 m), mk4_eq_iff]
    exact ⟨-a ^ 4, by ring⟩
  exact (Units.inv_eq_of_mul_eq_one_right h)

/-- (1 + J a)^n modulo J^2 -/
lemma U1_zpow2 (a : ℚ[X]) (n : ℤ) :
    cong 2 (((U1 m a) ^ n : (Q4 m)ˣ) : Q4 m) (1 + (n : ℚ[X]) * JJ ℚ m * a) := by
  induction n using Int.induction_on with
  | zero => exact cong_of_eq (by simp)
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul]
    refine cong_congr (cong_mul ih (cong_of_eq (U1_val a))) ⟨(n : ℚ[X]) * a ^ 2, ?_⟩
    push_cast
    ring
  | pred n ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Units.val_mul]
    refine cong_congr (cong_mul ih (cong_of_eq (U1_inv_val a)))
      ⟨a ^ 2 * (1 + (n : ℚ[X]) - JJ ℚ m * a - (n : ℚ[X]) * JJ ℚ m * a +
        (n : ℚ[X]) * JJ ℚ m ^ 2 * a ^ 2), ?_⟩
    push_cast
    ring

/-- (1 + J a)^n modulo J^3 -/
lemma U1_zpow3 (a : ℚ[X]) (n : ℤ) : ∃ c : ℚ,
    cong 3 (((U1 m a) ^ n : (Q4 m)ˣ) : Q4 m)
      (1 + (n : ℚ[X]) * JJ ℚ m * a + C c * JJ ℚ m ^ 2 * a ^ 2) := by
  induction n using Int.induction_on with
  | zero => exact ⟨0, cong_of_eq (by simp)⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c + n, ?_⟩
    rw [zpow_add_one, Units.val_mul]
    refine cong_congr (cong_mul hc (cong_of_eq (U1_val a))) ⟨C c * a ^ 3, ?_⟩
    simp only [map_add, map_natCast]
    push_cast
    ring
  | pred n ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c + n + 1, ?_⟩
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Units.val_mul]
    refine cong_congr (cong_mul hc (cong_of_eq (U1_inv_val a)))
      ⟨a ^ 3 * (-1 - (n : ℚ[X]) - C c + (C c + (n : ℚ[X])) * JJ ℚ m * a -
        C c * JJ ℚ m ^ 2 * a ^ 2), ?_⟩
    simp only [map_add, map_natCast, map_one]
    push_cast
    ring

/-- the class of J in Q4 -/
abbrev jj (m : ℕ) : Q4 m := mk4 m (JJ ℚ m)

lemma jj4 : jj m ^ 4 = 0 := by rw [← map_pow, mk4_J4]

lemma jj_pows : jj m ^ 4 = 0 ∧ jj m ^ 5 = 0 ∧ jj m ^ 6 = 0 ∧ jj m ^ 7 = 0 ∧ jj m ^ 8 = 0 ∧
    jj m ^ 9 = 0 ∧ jj m ^ 10 = 0 ∧ jj m ^ 11 = 0 ∧ jj m ^ 12 = 0 := by
  have h5 : jj m ^ 5 = 0 := by rw [pow_succ, jj4, zero_mul]
  have h6 : jj m ^ 6 = 0 := by rw [pow_succ, h5, zero_mul]
  have h7 : jj m ^ 7 = 0 := by rw [pow_succ, h6, zero_mul]
  have h8 : jj m ^ 8 = 0 := by rw [pow_succ, h7, zero_mul]
  have h9 : jj m ^ 9 = 0 := by rw [pow_succ, h8, zero_mul]
  have h10 : jj m ^ 10 = 0 := by rw [pow_succ, h9, zero_mul]
  have h11 : jj m ^ 11 = 0 := by rw [pow_succ, h10, zero_mul]
  have h12 : jj m ^ 12 = 0 := by rw [pow_succ, h11, zero_mul]
  exact ⟨jj4, h5, h6, h7, h8, h9, h10, h11, h12⟩

end
end QSF
