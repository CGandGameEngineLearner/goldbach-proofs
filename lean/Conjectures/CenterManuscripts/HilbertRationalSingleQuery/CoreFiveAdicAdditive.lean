import Mathlib
import Conjectures.CenterManuscripts.HilbertRationalSingleQuery.VeluDefs
import Conjectures.CenterManuscripts.PlaneCandidateTables.NagellLutz

/-!
# CoreFiveAdicAdditive

Elementary `5`-adic valuation lemmas for integral short Weierstrass curves
`y^2 = x^3 + A * x + B` (`A, B : ℤ`):
1. Every pair of torsion points has integral addition/doubling slope `λ : ℤ`.
2. Good reduction at `5` rules out rational prime torsion `p ≥ 17`.
3. `5`-minimal additive reduction (`5 ∣ A`, `5 ∣ B`, `¬ (5^4 ∣ A ∧ 5^6 ∣ B)`)
   rules out rational prime torsion `p ≥ 17` across all Kodaira types
   (`II, III, IV, I_0^*, I_n^*, IV^*, III^*, II^*`).
-/

namespace CoreHilbert

open Conjectures.CenterManuscripts.PlaneCandidateTables.NagellLutz

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Divisibility predicate `5^k ∣ z` on `ℤ`. -/
def D5 (k : ℕ) (z : ℤ) : Prop := (5 : ℤ) ^ k ∣ z

/-- Exact `5`-adic valuation `v_5(z) = k` on `ℤ`. -/
def V5Eq (k : ℕ) (z : ℤ) : Prop := D5 k z ∧ ¬ D5 (k + 1) z

lemma d5_zero (k : ℕ) : D5 k 0 := dvd_zero _
lemma d5_zero_exp (a : ℤ) : D5 0 a := by simp [D5]
lemma d5_of_le {j k : ℕ} {z : ℤ} (h : j ≤ k) (hz : D5 k z) : D5 j z :=
  dvd_trans (pow_dvd_pow (5 : ℤ) h) hz
lemma d5_add {k : ℕ} {a b : ℤ} (ha : D5 k a) (hb : D5 k b) : D5 k (a + b) :=
  dvd_add ha hb
lemma d5_sub {k : ℕ} {a b : ℤ} (ha : D5 k a) (hb : D5 k b) : D5 k (a - b) :=
  dvd_sub ha hb
lemma d5_neg {k : ℕ} {a : ℤ} (ha : D5 k a) : D5 k (-a) := dvd_neg.mpr ha
lemma d5_mul {j k : ℕ} {a b : ℤ} (ha : D5 j a) (hb : D5 k b) : D5 (j + k) (a * b) := by
  unfold D5 at ha hb ⊢; rw [pow_add]; exact mul_dvd_mul ha hb
lemma d5_pow {k : ℕ} {a : ℤ} (ha : D5 k a) (m : ℕ) : D5 (m * k) (a ^ m) := by
  unfold D5 at ha ⊢; rw [mul_comm m k, pow_mul]; exact pow_dvd_pow_of_dvd ha m

lemma d5_one_of_sq {a : ℤ} (h : D5 1 (a ^ 2)) : D5 1 a :=
  (show Prime (5 : ℤ) by norm_num).dvd_of_dvd_pow (by simpa [D5] using h)

lemma d5_of_sq {k : ℕ} {a : ℤ} (h : D5 (2 * k) (a ^ 2)) : D5 k a := by
  induction k generalizing a with
  | zero => simp [D5]
  | succ k ih =>
    have h1 : D5 1 (a ^ 2) := d5_of_le (by omega) h
    obtain ⟨b, hb⟩ := by simpa [D5] using d5_one_of_sq h1
    have h2 : (5 : ℤ) ^ 2 * (5 : ℤ) ^ (2 * k) ∣ (5 : ℤ) ^ 2 * b ^ 2 := by
      rw [← pow_add, show 2 + 2 * k = 2 * (k + 1) by omega]
      simpa [D5, hb, mul_pow] using h
    have h3 : D5 (2 * k) (b ^ 2) := (mul_dvd_mul_iff_left (by norm_num : (5 : ℤ) ^ 2 ≠ 0)).mp h2
    obtain ⟨c, hc⟩ := ih h3
    exact ⟨c, by rw [hb, hc, pow_succ']; ring⟩

lemma v5Eq_of_ne_zero {z : ℤ} (hz : z ≠ 0) : ∃ k : ℕ, V5Eq k z := by
  have aux : ∀ (n : ℕ) (w : ℤ), w.natAbs ≤ n → w ≠ 0 → ∃ k : ℕ, V5Eq k w := by
    intro n
    induction n with
    | zero => intro w hle hw; exact absurd (Int.natAbs_eq_zero.mp (by omega)) hw
    | succ n ih =>
      intro w hle hw
      by_cases h5 : D5 1 w
      · obtain ⟨w', hw'⟩ := by simpa [D5] using h5
        have hw'_ne : w' ≠ 0 := fun h0 => hw (by rw [hw', h0, mul_zero])
        have hlt : w'.natAbs ≤ n := by
          have : w.natAbs = 5 * w'.natAbs := by rw [hw', Int.natAbs_mul]; norm_num
          have := Int.natAbs_pos.mpr hw'_ne; omega
        obtain ⟨k, hk⟩ := ih w' hlt hw'_ne
        refine ⟨k + 1, ?_, ?_⟩
        · unfold D5; rw [hw', pow_succ']; exact mul_dvd_mul_left (5 : ℤ) hk.1
        · intro hd
          unfold D5 at hd; rw [hw', pow_succ'] at hd
          exact hk.2 ((mul_dvd_mul_iff_left (by norm_num : (5 : ℤ) ≠ 0)).mp hd)
      · exact ⟨0, by simp [D5], h5⟩
  exact aux z.natAbs z le_rfl hz

lemma d5_cancel_left {j k : ℕ} {a b : ℤ} (ha : V5Eq j a) (hab : D5 (j + k) (a * b)) : D5 k b := by
  obtain ⟨u, hu⟩ := ha.1
  have hu5 : ¬ (5 : ℤ) ∣ u := fun ⟨v, hv⟩ => ha.2 ⟨v, by rw [hu, hv, pow_succ]; ring⟩
  have h1 : (5 : ℤ) ^ j * (5 : ℤ) ^ k ∣ (5 : ℤ) ^ j * (u * b) := by
    rw [← pow_add]; simpa [D5, hu, mul_assoc] using hab
  have h2 : (5 : ℤ) ^ k ∣ u * b := (mul_dvd_mul_iff_left (by positivity : (5 : ℤ) ^ j ≠ 0)).mp h1
  have hcop : IsCoprime ((5 : ℤ) ^ k) u :=
    IsCoprime.pow_left ((show Prime (5 : ℤ) by norm_num).coprime_iff_not_dvd.mpr hu5)
  exact hcop.dvd_of_dvd_mul_left h2

lemma v5Eq_mul {j k : ℕ} {a b : ℤ} (ha : V5Eq j a) (hb : V5Eq k b) : V5Eq (j + k) (a * b) :=
  ⟨d5_mul ha.1 hb.1, fun h => hb.2 (d5_cancel_left ha (by simpa [add_assoc] using h))⟩

lemma v5Eq_add_left {j k : ℕ} {a b : ℤ} (hlt : j < k) (ha : V5Eq j a) (hb : D5 k b) :
    V5Eq j (a + b) :=
  ⟨d5_add ha.1 (d5_of_le hlt.le hb), fun h =>
    ha.2 (by simpa using d5_sub h (d5_of_le (Nat.succ_le_of_lt hlt) hb))⟩

lemma v5Eq_add_right {j k : ℕ} {a b : ℤ} (hlt : j < k) (ha : D5 k a) (hb : V5Eq j b) :
    V5Eq j (a + b) := by rw [add_comm]; exact v5Eq_add_left hlt hb ha

lemma v5Eq_sub_left {j k : ℕ} {a b : ℤ} (hlt : j < k) (ha : V5Eq j a) (hb : D5 k b) :
    V5Eq j (a - b) := by
  rw [sub_eq_add_neg]; exact v5Eq_add_left hlt ha (d5_neg hb)

lemma v5Eq_neg {j : ℕ} {a : ℤ} (ha : V5Eq j a) : V5Eq j (-a) :=
  ⟨d5_neg ha.1, fun h => ha.2 (by simpa using d5_neg h)⟩

lemma v5Eq_two_mul {j : ℕ} {a : ℤ} (ha : V5Eq j a) : V5Eq j (2 * a) := by
  simpa using v5Eq_mul (j := 0) (k := j) (⟨by simp [D5], by norm_num [D5]⟩) ha

lemma v5Eq_three_mul {j : ℕ} {a : ℤ} (ha : V5Eq j a) : V5Eq j (3 * a) := by
  simpa using v5Eq_mul (j := 0) (k := j) (⟨by simp [D5], by norm_num [D5]⟩) ha

lemma v5Eq_zero_of_not_d5 {a : ℤ} (ha : ¬ D5 1 a) : V5Eq 0 a :=
  ⟨by simp [D5], ha⟩

lemma d5_of_val_ge_pow {k : ℕ} {z : ℤ} (h : D5 (2 * k + 1) (z ^ 2)) : D5 (k + 1) z := by
  have hz := d5_of_le (show 2 * k ≤ 2 * k + 1 by omega) h
  obtain ⟨w, hw⟩ := by simpa [D5] using d5_of_sq hz
  have hw1 : (5 : ℤ) ^ (2 * k) * (5 : ℤ) ∣ (5 : ℤ) ^ (2 * k) * w ^ 2 := by
    rw [← pow_succ]; simpa [D5, hw, mul_pow, ← pow_mul, mul_comm] using h
  have hw2 : D5 1 (w ^ 2) := by
    simpa [D5] using (mul_dvd_mul_iff_left (by positivity : (5 : ℤ) ^ (2 * k) ≠ 0)).mp hw1
  obtain ⟨t, ht⟩ := by simpa [D5] using d5_one_of_sq hw2
  exact ⟨t, by rw [hw, ht, pow_succ]; ring⟩

lemma not_v5Eq_odd_sq {k : ℕ} {z : ℤ} (h : V5Eq (2 * k + 1) (z ^ 2)) : False := by
  have hd : D5 (k + 1) z := d5_of_val_ge_pow h.1
  have hsq : D5 (2 * k + 2) (z ^ 2) := by
    simpa [show 2 * (k + 1) = 2 * k + 2 by omega] using d5_pow hd 2
  exact h.2 hsq

lemma v5Eq_sq {j : ℕ} {a : ℤ} (ha : V5Eq j a) : V5Eq (2 * j) (a ^ 2) := by
  simpa [sq, two_mul] using v5Eq_mul ha ha

lemma v5Eq_cube {j : ℕ} {a : ℤ} (ha : V5Eq j a) : V5Eq (3 * j) (a ^ 3) := by
  simpa [pow_succ, show j + j + j = 3 * j by omega] using v5Eq_mul (v5Eq_mul ha ha) ha

lemma padicValRat_five_int_eq {z : ℤ} {k : ℕ} (h : V5Eq k z) :
    padicValRat 5 (z : ℚ) = (k : ℤ) := by
  obtain ⟨u, hu⟩ := h.1
  have hu5 : ¬ (5 : ℤ) ∣ u := fun ⟨v, hv⟩ => h.2 ⟨v, by rw [hu, hv, pow_succ]; ring⟩
  have hu_ne : (u : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (fun h0 => hu5 (h0 ▸ dvd_zero _))
  have h5_ne : (5 : ℚ) ≠ 0 := by norm_num
  have hval_u : padicValRat 5 (u : ℚ) = 0 := by
    rw [padicValRat.of_int]
    have hnd : ¬ (5 : ℕ) ∣ u.natAbs := fun hd => hu5 (by
      exact_mod_cast (Int.natCast_dvd_natCast.mpr hd |>.trans (Int.natAbs_dvd.mpr dvd_rfl)))
    rw [padicValInt, multiplicity_eq_zero_of_not_dvd hnd]; simp
  have hval5 : padicValRat 5 (5 : ℚ) = 1 := by
    exact_mod_cast padicValRat.self (by decide : 1 < 5)
  have hval_pow : ∀ m : ℕ, padicValRat 5 ((5 : ℚ) ^ m) = (m : ℤ) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, padicValRat.mul (pow_ne_zero m h5_ne) h5_ne, ih, hval5]; omega
  rw [hu, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
    padicValRat.mul (pow_ne_zero k h5_ne) hu_ne, hval_pow k, hval_u, add_zero]

lemma int_of_rat_sq_int {q : ℚ} {z : ℤ} (h : q ^ 2 = (z : ℚ)) : ∃ m : ℤ, q = (m : ℚ) := by
  have hden : q.den = 1 := by
    have h2 : (q.num : ℚ) ^ 2 = (z : ℚ) * (q.den : ℚ) ^ 2 := by
      have hq := Rat.num_div_den q
      rw [← hq, div_pow, div_eq_iff (pow_ne_zero 2 (by exact_mod_cast q.den_nz))] at h
      exact h
    have h3 : q.num ^ 2 = z * (q.den : ℤ) ^ 2 := by exact_mod_cast h2
    have hdvd : q.den ∣ q.num.natAbs ^ 2 := by
      have : (q.den : ℤ) ∣ q.num ^ 2 := ⟨z * q.den, by rw [h3]; ring⟩
      exact_mod_cast (show (q.den : ℤ) ∣ (q.num.natAbs : ℤ) ^ 2 by simpa [sq_abs] using this)
    exact Nat.dvd_one.mp ((q.reduced.symm.pow_right 2).dvd_of_dvd_mul_right (by simpa using hdvd))
  exact ⟨q.num, (int_of_den_eq_one hden).symm⟩

lemma intCurve_negY (A B : ℤ) (x y : ℚ) : (intCurve A B).negY x y = -y :=
  VeluStrip.shortCurve_negY (A : ℚ) (B : ℚ) x y

lemma intCurve_equation_int {A B x y : ℤ} (h : (intCurve A B).Nonsingular (x : ℚ) (y : ℚ)) :
    y ^ 2 = x ^ 3 + A * x + B := by
  have h' := (VeluStrip.shortCurve_equation_iff (A : ℚ) (B : ℚ) x y).mp h.left
  exact_mod_cast (show (y : ℚ) ^ 2 = ((x ^ 3 + A * x + B : ℤ) : ℚ) by
    push_cast; simpa [VeluStrip.shortEq] using h')

lemma intCurve_nonsingular_neg {A B x y : ℤ}
    (h : (intCurve A B).Nonsingular (x : ℚ) (y : ℚ)) :
    (intCurve A B).Nonsingular (x : ℚ) ((-y : ℤ) : ℚ) := by
  have heq : (y : ℚ) ^ 2 = (x : ℚ) ^ 3 + (A : ℚ) * (x : ℚ) + (B : ℚ) := by
    exact_mod_cast intCurve_equation_int h
  rw [WeierstrassCurve.Affine.nonsingular_iff'] at h ⊢
  refine ⟨?_, ?_⟩
  · change (shortCurve (A : ℚ) (B : ℚ)).toAffine.Equation (x : ℚ) ((-y : ℤ) : ℚ)
    have hneg_eq : ((-y : ℤ) : ℚ) ^ 2 = (x : ℚ) ^ 3 + (A : ℚ) * (x : ℚ) + (B : ℚ) := by
      push_cast; linear_combination heq
    exact (VeluStrip.shortCurve_equation_iff (A : ℚ) (B : ℚ) x ((-y : ℤ) : ℚ)).mpr
      (by unfold VeluStrip.shortEq; exact hneg_eq)
  · rcases h.2 with hx | hy
    · left; simpa [intCurve, shortCurve] using hx
    · right; simp only [zero_mul, add_zero, Int.cast_neg] at hy ⊢; intro h0; apply hy; linarith

/-- Integral torsion coordinates for a point of finite order on `intCurve A B`. -/
lemma torsion_int_coords {A B : ℤ} (P : (intCurve A B).Point)
    (hord : ∃ k : ℕ, 0 < k ∧ k • P = 0) (hP0 : P ≠ 0) :
    ∃ (x y : ℤ) (hns : (intCurve A B).Nonsingular (x : ℚ) (y : ℚ)),
      P = .some (x : ℚ) (y : ℚ) hns ∧ y ^ 2 = x ^ 3 + A * x + B := by
  cases P with
  | zero => exact absurd rfl hP0
  | some x y hns =>
    obtain ⟨hxd, hyd⟩ := integral_torsion_den_eq_one A B hns hord
    have hx : (x.num : ℚ) = x := int_of_den_eq_one hxd
    have hy : (y.num : ℚ) = y := int_of_den_eq_one hyd
    have hns' : (intCurve A B).Nonsingular (x.num : ℚ) (y.num : ℚ) := by rwa [hx, hy]
    refine ⟨x.num, y.num, hns', ?_, intCurve_equation_int hns'⟩
    simp only [WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨hx.symm, hy.symm⟩

/-- Addition of two distinct-abscissa integral torsion points has an integral slope `λ : ℤ`. -/
lemma torsion_add_slope_int {A B x₁ y₁ x₂ y₂ : ℤ}
    {h₁ : (intCurve A B).Nonsingular (x₁ : ℚ) (y₁ : ℚ)}
    {h₂ : (intCurve A B).Nonsingular (x₂ : ℚ) (y₂ : ℚ)}
    (hx : x₁ ≠ x₂)
    (ht1 : ∃ k : ℕ, 0 < k ∧ k • (WeierstrassCurve.Affine.Point.some (x₁ : ℚ) (y₁ : ℚ) h₁ :
      (intCurve A B).Point) = 0)
    (ht2 : ∃ k : ℕ, 0 < k ∧ k • (WeierstrassCurve.Affine.Point.some (x₂ : ℚ) (y₂ : ℚ) h₂ :
      (intCurve A B).Point) = 0) :
    ∃ (lam x₃ y₃ : ℤ) (h₃ : (intCurve A B).Nonsingular (x₃ : ℚ) (y₃ : ℚ)),
      WeierstrassCurve.Affine.Point.some (x₁ : ℚ) (y₁ : ℚ) h₁ +
        WeierstrassCurve.Affine.Point.some (x₂ : ℚ) (y₂ : ℚ) h₂ =
          WeierstrassCurve.Affine.Point.some (x₃ : ℚ) (y₃ : ℚ) h₃ ∧
      (x₂ - x₁) * lam = y₂ - y₁ ∧
      x₃ = lam ^ 2 - x₁ - x₂ ∧
      y₃ = -lam * (x₃ - x₁) - y₁ := by
  have hxQ : (x₁ : ℚ) ≠ (x₂ : ℚ) := by exact_mod_cast hx
  have hadd := WeierstrassCurve.Affine.Point.add_of_X_ne (h₁ := h₁) (h₂ := h₂) hxQ
  have ht3 : ∃ k : ℕ, 0 < k ∧ k • (WeierstrassCurve.Affine.Point.some (x₁ : ℚ) (y₁ : ℚ) h₁ +
      WeierstrassCurve.Affine.Point.some (x₂ : ℚ) (y₂ : ℚ) h₂) = 0 := by
    obtain ⟨k₁, hk₁, h1⟩ := ht1; obtain ⟨k₂, hk₂, h2⟩ := ht2
    refine ⟨k₁ * k₂, Nat.mul_pos hk₁ hk₂, ?_⟩
    rw [nsmul_add, mul_comm k₁ k₂, mul_nsmul', h1, nsmul_zero, zero_add,
      mul_comm k₂ k₁, mul_nsmul', h2, nsmul_zero]
  have hne0 : WeierstrassCurve.Affine.Point.some (x₁ : ℚ) (y₁ : ℚ) h₁ +
      WeierstrassCurve.Affine.Point.some (x₂ : ℚ) (y₂ : ℚ) h₂ ≠ 0 := by
    rw [hadd]; exact WeierstrassCurve.Affine.Point.some_ne_zero _
  obtain ⟨x₃, y₃, h₃, hP3, _⟩ := torsion_int_coords _ ht3 hne0
  let L : ℚ := (intCurve A B).slope (x₁ : ℚ) (x₂ : ℚ) (y₁ : ℚ) (y₂ : ℚ)
  have heq_xy := hadd.symm.trans hP3
  rw [WeierstrassCurve.Affine.Point.some.injEq] at heq_xy
  have hx3Q : (x₃ : ℚ) = L ^ 2 - (x₁ : ℚ) - (x₂ : ℚ) := by
    have := heq_xy.1.symm
    change (x₃ : ℚ) = L ^ 2 + 0 * L - 0 - (x₁ : ℚ) - (x₂ : ℚ) at this
    linarith
  obtain ⟨lam, hlam⟩ := int_of_rat_sq_int (show L ^ 2 = ((x₃ + x₁ + x₂ : ℤ) : ℚ) by push_cast; linarith)
  have hslopeQ : ((x₂ - x₁ : ℤ) : ℚ) * (lam : ℚ) = ((y₂ - y₁ : ℤ) : ℚ) := by
    rw [← hlam]; dsimp only [L]
    rw [WeierstrassCurve.Affine.slope_of_X_ne hxQ]
    have : (x₁ : ℚ) - (x₂ : ℚ) ≠ 0 := sub_ne_zero.mpr hxQ
    push_cast; field_simp [this]; ring
  have hy3Q : (y₃ : ℚ) = -(lam : ℚ) * ((x₃ : ℚ) - (x₁ : ℚ)) - (y₁ : ℚ) := by
    have := heq_xy.2.symm
    rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.negY] at this
    simp only [intCurve, shortCurve, zero_mul, sub_zero] at this
    have hx3_eq : (intCurve A B).addX (x₁ : ℚ) (x₂ : ℚ) L = (x₃ : ℚ) := heq_xy.1
    change (y₃ : ℚ) = -(L * ((intCurve A B).addX (x₁ : ℚ) (x₂ : ℚ) L - (x₁ : ℚ)) + (y₁ : ℚ)) at this
    rw [hx3_eq, hlam] at this; linarith
  refine ⟨lam, x₃, y₃, h₃, hP3, by exact_mod_cast hslopeQ,
    by exact_mod_cast (show (x₃ : ℚ) = (lam : ℚ) ^ 2 - (x₁ : ℚ) - (x₂ : ℚ) by rwa [← hlam]),
    by exact_mod_cast hy3Q⟩

/-- Doubling of a non-2-torsion integral torsion point has an integral slope `λ : ℤ`. -/
lemma torsion_double_slope_int {A B x₁ y₁ : ℤ}
    {h₁ : (intCurve A B).Nonsingular (x₁ : ℚ) (y₁ : ℚ)}
    (hy : y₁ ≠ 0)
    (ht1 : ∃ k : ℕ, 0 < k ∧ k • (WeierstrassCurve.Affine.Point.some (x₁ : ℚ) (y₁ : ℚ) h₁ :
      (intCurve A B).Point) = 0) :
    ∃ (lam x₃ y₃ : ℤ) (h₃ : (intCurve A B).Nonsingular (x₃ : ℚ) (y₃ : ℚ)),
      WeierstrassCurve.Affine.Point.some (x₁ : ℚ) (y₁ : ℚ) h₁ +
        WeierstrassCurve.Affine.Point.some (x₁ : ℚ) (y₁ : ℚ) h₁ =
          WeierstrassCurve.Affine.Point.some (x₃ : ℚ) (y₃ : ℚ) h₃ ∧
      2 * y₁ * lam = 3 * x₁ ^ 2 + A ∧
      x₃ = lam ^ 2 - 2 * x₁ ∧
      y₃ = -lam * (x₃ - x₁) - y₁ := by
  have hyQ : (y₁ : ℚ) ≠ (intCurve A B).negY (x₁ : ℚ) (y₁ : ℚ) := by
    rw [intCurve_negY]; intro h
    exact hy (by exact_mod_cast (mul_eq_zero.mp (show (2 : ℚ) * (y₁ : ℚ) = 0 by linarith)).resolve_left two_ne_zero)
  have hadd := WeierstrassCurve.Affine.Point.add_self_of_Y_ne (h₁ := h₁) hyQ
  have ht3 : ∃ k : ℕ, 0 < k ∧ k • (WeierstrassCurve.Affine.Point.some (x₁ : ℚ) (y₁ : ℚ) h₁ +
      WeierstrassCurve.Affine.Point.some (x₁ : ℚ) (y₁ : ℚ) h₁) = 0 := by
    obtain ⟨k, hk, h⟩ := ht1; exact ⟨k, hk, by rw [nsmul_add, h, add_zero]⟩
  have hne0 : WeierstrassCurve.Affine.Point.some (x₁ : ℚ) (y₁ : ℚ) h₁ +
      WeierstrassCurve.Affine.Point.some (x₁ : ℚ) (y₁ : ℚ) h₁ ≠ 0 := by
    rw [hadd]; exact WeierstrassCurve.Affine.Point.some_ne_zero _
  obtain ⟨x₃, y₃, h₃, hP3, _⟩ := torsion_int_coords _ ht3 hne0
  let L : ℚ := (intCurve A B).slope (x₁ : ℚ) (x₁ : ℚ) (y₁ : ℚ) (y₁ : ℚ)
  have heq_xy := hadd.symm.trans hP3
  rw [WeierstrassCurve.Affine.Point.some.injEq] at heq_xy
  have hx3Q : (x₃ : ℚ) = L ^ 2 - 2 * (x₁ : ℚ) := by
    have := heq_xy.1.symm
    change (x₃ : ℚ) = L ^ 2 + 0 * L - 0 - (x₁ : ℚ) - (x₁ : ℚ) at this
    linarith
  obtain ⟨lam, hlam⟩ := int_of_rat_sq_int (show L ^ 2 = ((x₃ + 2 * x₁ : ℤ) : ℚ) by push_cast; linarith)
  have hslopeQ : 2 * (y₁ : ℚ) * (lam : ℚ) = 3 * (x₁ : ℚ) ^ 2 + (A : ℚ) := by
    rw [← hlam]; dsimp only [L]
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hyQ]
    have hden : (y₁ : ℚ) - (intCurve A B).negY (x₁ : ℚ) (y₁ : ℚ) = 2 * (y₁ : ℚ) := by
      rw [intCurve_negY]; ring
    rw [hden]
    have h2y : 2 * (y₁ : ℚ) ≠ 0 := mul_ne_zero two_ne_zero (by exact_mod_cast hy)
    field_simp [h2y]; ring
  have hy3Q : (y₃ : ℚ) = -(lam : ℚ) * ((x₃ : ℚ) - (x₁ : ℚ)) - (y₁ : ℚ) := by
    have := heq_xy.2.symm
    rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.negY] at this
    simp only [intCurve, shortCurve, zero_mul, sub_zero] at this
    have hx3_eq : (intCurve A B).addX (x₁ : ℚ) (x₁ : ℚ) L = (x₃ : ℚ) := heq_xy.1
    change (y₃ : ℚ) = -(L * ((intCurve A B).addX (x₁ : ℚ) (x₁ : ℚ) L - (x₁ : ℚ)) + (y₁ : ℚ)) at this
    rw [hx3_eq, hlam] at this; linarith
  refine ⟨lam, x₃, y₃, h₃, hP3, by exact_mod_cast hslopeQ,
    by exact_mod_cast (show (x₃ : ℚ) = (lam : ℚ) ^ 2 - 2 * (x₁ : ℚ) by rwa [← hlam]),
    by exact_mod_cast hy3Q⟩

lemma d5_one_of_two_mul {a : ℤ} (h : D5 1 (2 * a)) : D5 1 a :=
  ((show Prime (5 : ℤ) by norm_num).dvd_or_dvd (by simpa [D5] using h)).resolve_left (by norm_num)

lemma d5_one_of_three_mul {a : ℤ} (h : D5 1 (3 * a)) : D5 1 a :=
  ((show Prime (5 : ℤ) by norm_num).dvd_or_dvd (by simpa [D5] using h)).resolve_left (by norm_num)

lemma d5_one_iff_zmod {a : ℤ} : D5 1 a ↔ (a : ZMod 5) = 0 := by
  simpa [D5] using (ZMod.intCast_zmod_eq_zero_iff_dvd a 5).symm

lemma mod5_curve_card_le_ten (a b : ZMod 5) :
    ((Finset.univ : Finset (ZMod 5 × ZMod 5)).filter
      fun p => p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b).card ≤ 10 := by
  have hy2 : ∀ c : ZMod 5, ((Finset.univ : Finset (ZMod 5)).filter fun y => y ^ 2 = c).card ≤ 2 := by
    decide
  let S := (Finset.univ : Finset (ZMod 5 × ZMod 5)).filter
    fun p => p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b
  have hsub : S ⊆ Finset.univ.biUnion fun x : ZMod 5 =>
      ((Finset.univ : Finset (ZMod 5)).filter fun y => y ^ 2 = x ^ 3 + a * x + b).image (x, ·) := by
    intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩⟩
  calc S.card
      ≤ (Finset.univ.biUnion fun x : ZMod 5 =>
          ((Finset.univ : Finset (ZMod 5)).filter fun y => y ^ 2 = x ^ 3 + a * x + b).image (x, ·)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ x : ZMod 5, (((Finset.univ : Finset (ZMod 5)).filter
          fun y => y ^ 2 = x ^ 3 + a * x + b).image (x, ·)).card := Finset.card_biUnion_le
    _ ≤ ∑ _x : ZMod 5, 2 := Finset.sum_le_sum fun x _ =>
        Finset.card_image_le.trans (hy2 _)
    _ = 10 := by decide

lemma not_two_torsion_in_prime_ge_17 {A B : ℤ} {p : ℕ} (hp : p.Prime) (hp17 : 17 ≤ p)
    {P : (intCurve A B).Point} (hord : addOrderOf P = p)
    {x₁ y₁ : ℤ} {h₁ : (intCurve A B).Nonsingular (x₁ : ℚ) (y₁ : ℚ)}
    (hm1 : WeierstrassCurve.Affine.Point.some (x₁ : ℚ) (y₁ : ℚ) h₁ ∈ AddSubgroup.zmultiples P) :
    y₁ ≠ 0 := by
  intro h0
  have h2 : (2 : ℕ) • (WeierstrassCurve.Affine.Point.some (x₁ : ℚ) (y₁ : ℚ) h₁ :
      (intCurve A B).Point) = 0 := by
    rw [two_nsmul]; exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq
      (by rw [intCurve_negY, h0]; simp)
  obtain ⟨m, hm⟩ := hm1
  have hp2 : p • (WeierstrassCurve.Affine.Point.some (x₁ : ℚ) (y₁ : ℚ) h₁ :
      (intCurve A B).Point) = 0 := by
    dsimp only at hm
    rw [← hm, ← natCast_zsmul, ← mul_zsmul, mul_comm, mul_zsmul, natCast_zsmul,
      ← hord, addOrderOf_nsmul_eq_zero P, smul_zero]
  rcases hp.odd_of_ne_two (by omega) with ⟨t, ht⟩
  have h10 : (WeierstrassCurve.Affine.Point.some (x₁ : ℚ) (y₁ : ℚ) h₁ :
      (intCurve A B).Point) = 0 := by
    have : (2 * t + 1) • (WeierstrassCurve.Affine.Point.some (x₁ : ℚ) (y₁ : ℚ) h₁ :
        (intCurve A B).Point) = 0 := ht ▸ hp2
    rw [add_nsmul, one_nsmul, mul_comm 2 t, mul_nsmul', h2, nsmul_zero, zero_add] at this
    exact this
  exact WeierstrassCurve.Affine.Point.some_ne_zero _ h10

lemma tors_of_mem_zmultiples {A B : ℤ} {p : ℕ} (hp : p.Prime)
    {P Q : (intCurve A B).Point} (hord : addOrderOf P = p)
    (hm : Q ∈ AddSubgroup.zmultiples P) :
    ∃ k : ℕ, 0 < k ∧ k • Q = 0 := by
  obtain ⟨m, rfl⟩ := hm
  exact ⟨p, hp.pos, by dsimp only; rw [← natCast_zsmul, ← mul_zsmul, mul_comm, mul_zsmul,
    natCast_zsmul, ← hord, addOrderOf_nsmul_eq_zero P, smul_zero]⟩

/-- If two points of a prime-order-`p` subgroup (`p ≥ 17`) have congruent coordinates
mod `5` and the first is nonsingular mod `5`, they are equal. -/
lemma mod5_inj_of_nonsingular {A B : ℤ} {p : ℕ} (hp : p.Prime) (hp17 : 17 ≤ p)
    {P : (intCurve A B).Point} (hord : addOrderOf P = p)
    {x₁ y₁ x₂ y₂ : ℤ}
    {h₁ : (intCurve A B).Nonsingular (x₁ : ℚ) (y₁ : ℚ)}
    {h₂ : (intCurve A B).Nonsingular (x₂ : ℚ) (y₂ : ℚ)}
    (hm1 : WeierstrassCurve.Affine.Point.some (x₁ : ℚ) (y₁ : ℚ) h₁ ∈ AddSubgroup.zmultiples P)
    (hm2 : WeierstrassCurve.Affine.Point.some (x₂ : ℚ) (y₂ : ℚ) h₂ ∈ AddSubgroup.zmultiples P)
    (hns5 : ¬ (D5 1 y₁ ∧ D5 1 (3 * x₁ ^ 2 + A)))
    (hx5 : D5 1 (x₂ - x₁)) (hy5 : D5 1 (y₂ - y₁)) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have ht1 := tors_of_mem_zmultiples hp hord hm1
  have ht2 := tors_of_mem_zmultiples hp hord hm2
  have hy1_ne := not_two_torsion_in_prime_ge_17 hp hp17 hord hm1
  have hnot_dy : ¬ D5 1 y₁ := by
    intro hdy
    obtain ⟨lam, _, _, _, _, hlam, _, _⟩ := torsion_double_slope_int hy1_ne ht1
    exact hns5 ⟨hdy, hlam ▸ d5_mul (d5_mul (d5_zero_exp 2) hdy) (d5_zero_exp lam)⟩
  by_cases hxeq : x₁ = x₂
  · refine ⟨hxeq, ?_⟩
    subst hxeq
    have hy_eq : (y₁ : ℚ) = (y₂ : ℚ) ∨ (y₁ : ℚ) = -(y₂ : ℚ) := by
      have h1e := intCurve_equation_int h₁
      have h2e := intCurve_equation_int h₂
      have : y₁ ^ 2 = y₂ ^ 2 := h1e.trans h2e.symm
      exact sq_eq_sq_iff_eq_or_eq_neg.mp (by exact_mod_cast this)
    rcases hy_eq with h | h
    · exact_mod_cast h
    · have hy2_eq : y₂ = -y₁ := by exact_mod_cast (show (y₂ : ℚ) = -(y₁ : ℚ) by linarith)
      have h2y : D5 1 (2 * y₁) := by
        have : D5 1 (-(2 * y₁)) := by
          convert hy5 using 1; rw [hy2_eq]; ring
        simpa using d5_neg this
      exact absurd (d5_one_of_two_mul h2y) hnot_dy
  · exfalso
    have hneg2 : (intCurve A B).Nonsingular (x₂ : ℚ) ((-y₂ : ℤ) : ℚ) := intCurve_nonsingular_neg h₂
    have ht2n : ∃ k : ℕ, 0 < k ∧ k • (WeierstrassCurve.Affine.Point.some (x₂ : ℚ) ((-y₂ : ℤ) : ℚ) hneg2 :
        (intCurve A B).Point) = 0 := by
      obtain ⟨k, hk, h0⟩ := ht2
      refine ⟨k, hk, ?_⟩
      have heq : (WeierstrassCurve.Affine.Point.some (x₂ : ℚ) ((-y₂ : ℤ) : ℚ) hneg2 :
          (intCurve A B).Point) = -WeierstrassCurve.Affine.Point.some (x₂ : ℚ) (y₂ : ℚ) h₂ := by
        rw [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq]
        exact ⟨rfl, by rw [intCurve_negY]; simp⟩
      rw [heq, ← natCast_zsmul, zsmul_neg, natCast_zsmul, h0, neg_zero]
    obtain ⟨lam, _, _, _, _, hlam, _, _⟩ := torsion_add_slope_int hxeq ht1 ht2n
    have hd_rhs : D5 1 (-y₂ - y₁) := hlam ▸ (by simpa using d5_mul hx5 (by simp [D5] : D5 0 lam))
    have h2y : D5 1 (2 * y₁) := by
      have : 2 * y₁ = -((-y₂ - y₁) + (y₂ - y₁)) := by ring
      rw [this]; exact d5_neg (d5_add hd_rhs hy5)
    exact hnot_dy (d5_one_of_two_mul h2y)

/-- Good reduction at `5` rules out rational prime torsion `p ≥ 17`. -/
theorem good_at_5_impossible {A B : ℤ} {p : ℕ} (hp : p.Prime) (hp17 : 17 ≤ p)
    (hgood : ¬ D5 1 (4 * A ^ 3 + 27 * B ^ 2))
    (P : (intCurve A B).Point) (hord : addOrderOf P = p) : False := by
  have hns_all : ∀ x y : ℤ, y ^ 2 = x ^ 3 + A * x + B → ¬ (D5 1 y ∧ D5 1 (3 * x ^ 2 + A)) := by
    intro x y heq ⟨hy, hx⟩
    apply hgood
    have hy0 : (y : ZMod 5) = 0 := d5_one_iff_zmod.mp hy
    have hx0 : (3 * x ^ 2 + A : ZMod 5) = 0 := by exact_mod_cast d5_one_iff_zmod.mp hx
    have hf0 : (x ^ 3 + A * x + B : ZMod 5) = 0 := by
      have : ((y ^ 2 : ℤ) : ZMod 5) = ((x ^ 3 + A * x + B : ℤ) : ZMod 5) := congrArg _ heq
      rw [Int.cast_pow, hy0, zero_pow two_ne_zero] at this
      exact_mod_cast this.symm
    have hdisc0 : (4 * A ^ 3 + 27 * B ^ 2 : ZMod 5) = 0 := by
      have hA : (A : ZMod 5) = -3 * (x : ZMod 5) ^ 2 := by linear_combination hx0
      have hB : (B : ZMod 5) = 2 * (x : ZMod 5) ^ 3 := by linear_combination hf0 - (x : ZMod 5) * hx0
      rw [hA, hB]; ring
    exact d5_one_iff_zmod.mpr (by exact_mod_cast hdisc0)
  have hpts_ne : ∀ k ∈ Finset.Ico 1 p, k • P ≠ 0 := fun k hk h0 => by
    have hd := Nat.le_of_dvd (Finset.mem_Ico.mp hk).1 (addOrderOf_dvd_of_nsmul_eq_zero h0)
    have hlt := (Finset.mem_Ico.mp hk).2
    rw [hord] at hd; omega
  have hpts_inj : ∀ k₁ ∈ Finset.Ico 1 p, ∀ k₂ ∈ Finset.Ico 1 p, k₁ • P = k₂ • P → k₁ = k₂ := by
    intro k₁ hk₁ k₂ hk₂ heq
    have h1 := Finset.mem_Ico.mp hk₁
    have h2 := Finset.mem_Ico.mp hk₂
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h0 : (k₂ - k₁) • P = 0 := by
        rw [show k₂ = (k₂ - k₁) + k₁ by omega, add_nsmul] at heq
        exact add_right_cancel (by rw [zero_add]; exact heq.symm)
      have hd := Nat.le_of_dvd (by omega) (addOrderOf_dvd_of_nsmul_eq_zero h0)
      rw [hord] at hd; omega
    · have h0 : (k₁ - k₂) • P = 0 := by
        rw [show k₁ = (k₁ - k₂) + k₂ by omega, add_nsmul] at heq
        exact add_right_cancel (by rw [zero_add]; exact heq)
      have hd := Nat.le_of_dvd (by omega) (addOrderOf_dvd_of_nsmul_eq_zero h0)
      rw [hord] at hd; omega
  have hex : ∀ k : ℕ, k ∈ Finset.Ico 1 p →
      ∃ (x y : ℤ) (hns : (intCurve A B).Nonsingular (x : ℚ) (y : ℚ)),
        k • P = .some (x : ℚ) (y : ℚ) hns ∧ y ^ 2 = x ^ 3 + A * x + B := fun k hk =>
    torsion_int_coords (k • P) (tors_of_mem_zmultiples hp hord ⟨(k : ℤ), by simp [natCast_zsmul]⟩)
      (hpts_ne k hk)
  let red : ℕ → ZMod 5 × ZMod 5 := fun k =>
    if hk : k ∈ Finset.Ico 1 p then ((hex k hk).choose, (hex k hk).choose_spec.choose) else (0, 0)
  let target := (Finset.univ : Finset (ZMod 5 × ZMod 5)).filter
    fun q => q.2 ^ 2 = q.1 ^ 3 + (A : ZMod 5) * q.1 + (B : ZMod 5)
  have hmaps : Set.MapsTo red (Finset.Ico 1 p : Set ℕ) (target : Set (ZMod 5 × ZMod 5)) := by
    intro k hk
    have hk' : k ∈ Finset.Ico 1 p := hk
    simp only [red, dite_eq_left hk', target, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    have heq := (hex k hk').choose_spec.choose_spec.choose_spec.2
    have h := congrArg (fun z : ℤ => (z : ZMod 5)) heq
    simpa only [Int.cast_pow, Int.cast_add, Int.cast_mul] using h
  have hinj : Set.InjOn red (Finset.Ico 1 p : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ hreq
    have h1 : k₁ ∈ Finset.Ico 1 p := hk₁
    have h2 : k₂ ∈ Finset.Ico 1 p := hk₂
    simp only [red, dite_eq_left h1, dite_eq_left h2, Prod.mk.injEq] at hreq
    set x₁ := (hex k₁ h1).choose; set y₁ := (hex k₁ h1).choose_spec.choose
    set hns1 := (hex k₁ h1).choose_spec.choose_spec.choose
    set p1 := (hex k₁ h1).choose_spec.choose_spec.choose_spec
    set x₂ := (hex k₂ h2).choose; set y₂ := (hex k₂ h2).choose_spec.choose
    set hns2 := (hex k₂ h2).choose_spec.choose_spec.choose
    set p2 := (hex k₂ h2).choose_spec.choose_spec.choose_spec
    have hx5 : D5 1 (x₂ - x₁) := d5_one_iff_zmod.mpr (by rw [Int.cast_sub, hreq.1, sub_self])
    have hy5 : D5 1 (y₂ - y₁) := d5_one_iff_zmod.mpr (by rw [Int.cast_sub, hreq.2, sub_self])
    have hm1 : WeierstrassCurve.Affine.Point.some (x₁ : ℚ) (y₁ : ℚ) hns1 ∈ AddSubgroup.zmultiples P :=
      ⟨(k₁ : ℤ), by dsimp only; rw [natCast_zsmul]; exact p1.1⟩
    have hm2 : WeierstrassCurve.Affine.Point.some (x₂ : ℚ) (y₂ : ℚ) hns2 ∈ AddSubgroup.zmultiples P :=
      ⟨(k₂ : ℤ), by dsimp only; rw [natCast_zsmul]; exact p2.1⟩
    have ⟨hx_eq, hy_eq⟩ := mod5_inj_of_nonsingular hp hp17 hord hm1 hm2 (hns_all x₁ y₁ p1.2) hx5 hy5
    apply hpts_inj k₁ h1 k₂ h2
    rw [p1.1, p2.1]; simp only [WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨by exact_mod_cast hx_eq, by exact_mod_cast hy_eq⟩
  have hcard_le : (Finset.Ico 1 p).card ≤ target.card :=
    Finset.card_le_card_of_injOn red hmaps hinj
  have h10 : target.card ≤ 10 := mod5_curve_card_le_ten (A : ZMod 5) (B : ZMod 5)
  simp only [Nat.card_Ico] at hcard_le
  omega

/-- On the cusp `y^2 ≡ x^3 (mod 5)`, smooth points `5 ∤ x` form a subgroup whose map
`(x, y) ↦ x / y mod 5` is a homomorphism into `(ZMod 5, +)`. -/
private lemma cusp_add_mem_and_hom {A B : ℤ} {p : ℕ} (hp : p.Prime) (hp17 : 17 ≤ p)
    (hA5 : D5 1 A) (hB5 : D5 1 B)
    {P : (intCurve A B).Point} (hord : addOrderOf P = p)
    {x₁ y₁ x₂ y₂ : ℤ}
    {h₁ : (intCurve A B).Nonsingular (x₁ : ℚ) (y₁ : ℚ)}
    {h₂ : (intCurve A B).Nonsingular (x₂ : ℚ) (y₂ : ℚ)}
    (hm1 : WeierstrassCurve.Affine.Point.some (x₁ : ℚ) (y₁ : ℚ) h₁ ∈ AddSubgroup.zmultiples P)
    (hm2 : WeierstrassCurve.Affine.Point.some (x₂ : ℚ) (y₂ : ℚ) h₂ ∈ AddSubgroup.zmultiples P)
    (hx1 : ¬ D5 1 x₁) (hx2 : ¬ D5 1 x₂)
    (hne_neg : WeierstrassCurve.Affine.Point.some (x₁ : ℚ) (y₁ : ℚ) h₁ +
      WeierstrassCurve.Affine.Point.some (x₂ : ℚ) (y₂ : ℚ) h₂ ≠ 0) :
    ∃ (x₃ y₃ : ℤ) (h₃ : (intCurve A B).Nonsingular (x₃ : ℚ) (y₃ : ℚ)),
      WeierstrassCurve.Affine.Point.some (x₁ : ℚ) (y₁ : ℚ) h₁ +
        WeierstrassCurve.Affine.Point.some (x₂ : ℚ) (y₂ : ℚ) h₂ =
          WeierstrassCurve.Affine.Point.some (x₃ : ℚ) (y₃ : ℚ) h₃ ∧
      ¬ D5 1 x₃ ∧
      (x₃ : ZMod 5) / (y₃ : ZMod 5) = (x₁ : ZMod 5) / (y₁ : ZMod 5) + (x₂ : ZMod 5) / (y₂ : ZMod 5) := by
  have ht1 := tors_of_mem_zmultiples hp hord hm1
  have ht2 := tors_of_mem_zmultiples hp hord hm2
  have h1e : y₁ ^ 2 = x₁ ^ 3 + A * x₁ + B := intCurve_equation_int h₁
  have h2e : y₂ ^ 2 = x₂ ^ 3 + A * x₂ + B := intCurve_equation_int h₂
  have hx1z : (x₁ : ZMod 5) ≠ 0 := mt d5_one_iff_zmod.mpr hx1
  have hx2z : (x₂ : ZMod 5) ≠ 0 := mt d5_one_iff_zmod.mpr hx2
  have hAz : (A : ZMod 5) = 0 := d5_one_iff_zmod.mp hA5
  have hBz : (B : ZMod 5) = 0 := d5_one_iff_zmod.mp hB5
  have hc1 : (y₁ : ZMod 5) ^ 2 = (x₁ : ZMod 5) ^ 3 := by
    have h := congrArg (fun z : ℤ => (z : ZMod 5)) h1e
    simp only [Int.cast_pow, Int.cast_add, Int.cast_mul, hAz, hBz, zero_mul, add_zero] at h
    exact h
  have hc2 : (y₂ : ZMod 5) ^ 2 = (x₂ : ZMod 5) ^ 3 := by
    have h := congrArg (fun z : ℤ => (z : ZMod 5)) h2e
    simp only [Int.cast_pow, Int.cast_add, Int.cast_mul, hAz, hBz, zero_mul, add_zero] at h
    exact h
  have hy1z : (y₁ : ZMod 5) ≠ 0 := fun h0 => hx1z (eq_zero_of_pow_eq_zero
    (by rw [← hc1, h0, zero_pow two_ne_zero]))
  have hy2z : (y₂ : ZMod 5) ≠ 0 := fun h0 => hx2z (eq_zero_of_pow_eq_zero
    (by rw [← hc2, h0, zero_pow two_ne_zero]))
  set t1 : ZMod 5 := (y₁ : ZMod 5) / (x₁ : ZMod 5)
  set t2 : ZMod 5 := (y₂ : ZMod 5) / (x₂ : ZMod 5)
  have ht1_ne : t1 ≠ 0 := div_ne_zero hy1z hx1z
  have ht2_ne : t2 ≠ 0 := div_ne_zero hy2z hx2z
  have hx1_eq : (x₁ : ZMod 5) = t1 ^ 2 := by
    dsimp only [t1]; rw [div_pow, eq_div_iff (pow_ne_zero 2 hx1z)]; linear_combination -hc1
  have hy1_eq : (y₁ : ZMod 5) = t1 ^ 3 := by
    dsimp only [t1]; rw [div_pow, eq_div_iff (pow_ne_zero 3 hx1z)]; linear_combination -(y₁ : ZMod 5) * hc1
  have hx2_eq : (x₂ : ZMod 5) = t2 ^ 2 := by
    dsimp only [t2]; rw [div_pow, eq_div_iff (pow_ne_zero 2 hx2z)]; linear_combination -hc2
  have hy2_eq : (y₂ : ZMod 5) = t2 ^ 3 := by
    dsimp only [t2]; rw [div_pow, eq_div_iff (pow_ne_zero 3 hx2z)]; linear_combination -(y₂ : ZMod 5) * hc2
  have hsum_ne : t1 + t2 ≠ 0 := by
    intro hsum
    have ht2n : t2 = -t1 := eq_neg_of_add_eq_zero_right hsum
    have hx5 : D5 1 (x₂ - x₁) := d5_one_iff_zmod.mpr (by
      rw [Int.cast_sub, hx2_eq, hx1_eq, ht2n]; ring)
    have hy5 : D5 1 ((-y₂) - y₁) := d5_one_iff_zmod.mpr (by
      rw [Int.cast_sub, Int.cast_neg, hy2_eq, hy1_eq, ht2n]; ring)
    have hneg2 : (intCurve A B).Nonsingular (x₂ : ℚ) ((-y₂ : ℤ) : ℚ) := intCurve_nonsingular_neg h₂
    have hm2n : WeierstrassCurve.Affine.Point.some (x₂ : ℚ) ((-y₂ : ℤ) : ℚ) hneg2 ∈
        AddSubgroup.zmultiples P := by
      have heq : (WeierstrassCurve.Affine.Point.some (x₂ : ℚ) ((-y₂ : ℤ) : ℚ) hneg2 :
          (intCurve A B).Point) = -WeierstrassCurve.Affine.Point.some (x₂ : ℚ) (y₂ : ℚ) h₂ := by
        rw [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq]
        exact ⟨rfl, by rw [intCurve_negY]; simp⟩
      rw [heq]; exact AddSubgroup.neg_mem _ hm2
    have hns5 : ¬ (D5 1 y₁ ∧ D5 1 (3 * x₁ ^ 2 + A)) := fun ⟨hd, _⟩ => hy1z (d5_one_iff_zmod.mp hd)
    have ⟨hxeq, hyeq⟩ := mod5_inj_of_nonsingular hp hp17 hord hm1 hm2n hns5 hx5 hy5
    apply hne_neg
    have hP2 : WeierstrassCurve.Affine.Point.some (x₂ : ℚ) (y₂ : ℚ) h₂ =
        -WeierstrassCurve.Affine.Point.some (x₁ : ℚ) (y₁ : ℚ) h₁ := by
      rw [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨by exact_mod_cast hxeq.symm, by rw [intCurve_negY]; exact_mod_cast (by linarith : y₂ = -y₁)⟩
    rw [hP2, add_neg_cancel]
  have hlam_eq : ∀ lam : ℤ,
      ((x₁ ≠ x₂ ∧ (x₂ - x₁) * lam = y₂ - y₁) ∨ (x₁ = x₂ ∧ y₁ = y₂ ∧ 2 * y₁ * lam = 3 * x₁ ^ 2 + A)) →
      (lam : ZMod 5) = (t1 ^ 2 + t1 * t2 + t2 ^ 2) / (t1 + t2) := by
    intro lam hcase
    have hmul : (lam : ZMod 5) * (t1 + t2) = t1 ^ 2 + t1 * t2 + t2 ^ 2 := by
      rcases hcase with ⟨hxeq, hslope⟩ | ⟨hxeq, hyeq, hslope⟩
      · have hz := congrArg (fun z : ℤ => (z : ZMod 5)) hslope
        simp only [Int.cast_mul, Int.cast_sub, hx1_eq, hx2_eq, hy1_eq, hy2_eq] at hz
        by_cases hd : t2 - t1 = 0
        · -- Actually `x₁ ≡ x₂ mod 5` with `x₁ ≠ x₂`: use `y₂^2 - y₁^2 = (x₂ - x₁)(...)`!
          have hediff : (y₂ - y₁) * (y₂ + y₁) = (x₂ - x₁) * (x₂ ^ 2 + x₁ * x₂ + x₁ ^ 2 + A) := by
            linear_combination h2e - h1e
          have hlam2 : (y₂ + y₁) * lam = x₂ ^ 2 + x₁ * x₂ + x₁ ^ 2 + A := by
            have : (x₂ - x₁) * ((y₂ + y₁) * lam) = (x₂ - x₁) * (x₂ ^ 2 + x₁ * x₂ + x₁ ^ 2 + A) := by
              calc (x₂ - x₁) * ((y₂ + y₁) * lam)
                  = (y₂ + y₁) * ((x₂ - x₁) * lam) := by ring
                _ = (y₂ - y₁) * (y₂ + y₁) := by rw [hslope]; ring
                _ = (x₂ - x₁) * (x₂ ^ 2 + x₁ * x₂ + x₁ ^ 2 + A) := hediff
            exact mul_left_cancel₀ (sub_ne_zero.mpr hxeq.symm) this
          have hz2 := congrArg (fun z : ℤ => (z : ZMod 5)) hlam2
          have ht12 : t2 = t1 := sub_eq_zero.mp hd
          simp only [Int.cast_mul, Int.cast_add, Int.cast_pow, hAz, add_zero,
            hx1_eq, hx2_eq, hy1_eq, hy2_eq, ht12] at hz2
          rw [ht12]
          have h2t : (2 : ZMod 5) * t1 ^ 2 ≠ 0 := mul_ne_zero (by decide) (pow_ne_zero 2 ht1_ne)
          apply mul_left_cancel₀ h2t
          clear_value t1 t2
          have h2t3 : (2 : ZMod 5) * t1 ^ 3 * (lam : ZMod 5) = 3 * t1 ^ 4 := by
            linear_combination hz2
          apply mul_left_cancel₀ ht1_ne
          linear_combination 2 * t1 * h2t3
        · apply mul_left_cancel₀ hd
          linear_combination hz
      · subst hxeq; subst hyeq
        have ht12 : t2 = t1 := rfl
        have hz := congrArg (fun z : ℤ => (z : ZMod 5)) hslope
        simp only [Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_ofNat, hAz, add_zero,
          hx1_eq, hy1_eq] at hz
        rw [ht12]
        have h2t : (2 : ZMod 5) * t1 ^ 2 ≠ 0 := mul_ne_zero (by decide) (pow_ne_zero 2 ht1_ne)
        apply mul_left_cancel₀ h2t
        clear_value t1 t2
        apply mul_left_cancel₀ ht1_ne
        linear_combination 2 * t1 * hz
    exact eq_div_of_mul_eq hsum_ne hmul
  have hfin : ∀ (lam x₃ y₃ : ℤ) (h₃ : (intCurve A B).Nonsingular (x₃ : ℚ) (y₃ : ℚ)),
      WeierstrassCurve.Affine.Point.some (x₁ : ℚ) (y₁ : ℚ) h₁ +
        WeierstrassCurve.Affine.Point.some (x₂ : ℚ) (y₂ : ℚ) h₂ =
          WeierstrassCurve.Affine.Point.some (x₃ : ℚ) (y₃ : ℚ) h₃ →
      (lam : ZMod 5) = (t1 ^ 2 + t1 * t2 + t2 ^ 2) / (t1 + t2) →
      x₃ = lam ^ 2 - x₁ - x₂ → y₃ = -lam * (x₃ - x₁) - y₁ →
      ∃ (x₃ y₃ : ℤ) (h₃ : (intCurve A B).Nonsingular (x₃ : ℚ) (y₃ : ℚ)),
        WeierstrassCurve.Affine.Point.some (x₁ : ℚ) (y₁ : ℚ) h₁ +
          WeierstrassCurve.Affine.Point.some (x₂ : ℚ) (y₂ : ℚ) h₂ =
            WeierstrassCurve.Affine.Point.some (x₃ : ℚ) (y₃ : ℚ) h₃ ∧
        ¬ D5 1 x₃ ∧
        (x₃ : ZMod 5) / (y₃ : ZMod 5) = (x₁ : ZMod 5) / (y₁ : ZMod 5) + (x₂ : ZMod 5) / (y₂ : ZMod 5) := by
    intro lam x₃ y₃ h₃ hP3 hl hx3 hy3
    have hx3z : (x₃ : ZMod 5) = (t1 * t2 / (t1 + t2)) ^ 2 := by
      have hz := congrArg (fun z : ℤ => (z : ZMod 5)) hx3
      simp only [Int.cast_sub, Int.cast_pow, hl, hx1_eq, hx2_eq] at hz
      rw [hz]; field_simp [hsum_ne]; ring
    have hy3z : (y₃ : ZMod 5) = (t1 * t2 / (t1 + t2)) ^ 3 := by
      have hz := congrArg (fun z : ℤ => (z : ZMod 5)) hy3
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_neg, hl, hx3z, hx1_eq, hy1_eq] at hz
      rw [hz]; field_simp [hsum_ne]; ring
    have hx3_ne : (x₃ : ZMod 5) ≠ 0 := by
      rw [hx3z]; exact pow_ne_zero 2 (div_ne_zero (mul_ne_zero ht1_ne ht2_ne) hsum_ne)
    have hy3_ne : (y₃ : ZMod 5) ≠ 0 := by
      rw [hy3z]; exact pow_ne_zero 3 (div_ne_zero (mul_ne_zero ht1_ne ht2_ne) hsum_ne)
    refine ⟨x₃, y₃, h₃, hP3, mt d5_one_iff_zmod.mp hx3_ne, ?_⟩
    rw [hx3z, hy3z, hx1_eq, hy1_eq, hx2_eq, hy2_eq]
    field_simp [ht1_ne, ht2_ne, hsum_ne]; ring
  by_cases hxeq : x₁ = x₂
  · subst hxeq
    have hyeq : y₁ = y₂ := by
      have hsq : (y₁ : ℚ) ^ 2 = (y₂ : ℚ) ^ 2 := by
        exact_mod_cast (h1e.trans h2e.symm)
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
      · exact_mod_cast h
      · exfalso; apply hne_neg
        have hP2 : WeierstrassCurve.Affine.Point.some (x₁ : ℚ) (y₂ : ℚ) h₂ =
            -WeierstrassCurve.Affine.Point.some (x₁ : ℚ) (y₁ : ℚ) h₁ := by
          rw [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq]
          exact ⟨rfl, by rw [intCurve_negY]; linarith⟩
        rw [hP2, add_neg_cancel]
    subst hyeq
    have hy1_ne := not_two_torsion_in_prime_ge_17 hp hp17 hord hm1
    obtain ⟨lam, x₃, y₃, h₃, hP3, hslope, hx3, hy3⟩ := torsion_double_slope_int hy1_ne ht1
    exact hfin lam x₃ y₃ h₃ hP3 (hlam_eq lam (Or.inr ⟨rfl, rfl, hslope⟩))
      (by linarith) (by linarith)
  · obtain ⟨lam, x₃, y₃, h₃, hP3, hslope, hx3, hy3⟩ := torsion_add_slope_int hxeq ht1 ht2
    exact hfin lam x₃ y₃ h₃ hP3 (hlam_eq lam (Or.inl ⟨hxeq, hslope⟩)) hx3 hy3

/-- No smooth point `5 ∤ x` lies in a prime-order-`p` subgroup (`p ≥ 17`) with additive
reduction at `5` (since `E_0(𝔽_5) ≅ (𝔽_5, +)` has order `5`). -/
private lemma additive_no_smooth_point {A B : ℤ} {p : ℕ} (hp : p.Prime) (hp17 : 17 ≤ p)
    (hA5 : D5 1 A) (hB5 : D5 1 B)
    {P : (intCurve A B).Point} (hord : addOrderOf P = p)
    {Q : (intCurve A B).Point} (hmQ : Q ∈ AddSubgroup.zmultiples P) (hQ0 : Q ≠ 0)
    (hxQ : ∀ (x y : ℤ) (hns : (intCurve A B).Nonsingular (x : ℚ) (y : ℚ)),
      Q = .some (x : ℚ) (y : ℚ) hns → ¬ D5 1 x) : False := by
  have hstep : ∀ k : ℕ, 1 ≤ k → k ≤ 5 →
      ∃ (x y : ℤ) (hns : (intCurve A B).Nonsingular (x : ℚ) (y : ℚ)),
        k • Q = .some (x : ℚ) (y : ℚ) hns ∧ ¬ D5 1 x ∧
        ∃ (x₀ y₀ : ℤ) (h₀ : (intCurve A B).Nonsingular (x₀ : ℚ) (y₀ : ℚ)),
          Q = .some (x₀ : ℚ) (y₀ : ℚ) h₀ ∧
          (x : ZMod 5) / (y : ZMod 5) = (k : ZMod 5) * ((x₀ : ZMod 5) / (y₀ : ZMod 5)) := by
    intro k hk1 hk5
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        obtain ⟨x₀, y₀, h₀, hQeq, _⟩ := torsion_int_coords Q (tors_of_mem_zmultiples hp hord hmQ) hQ0
        exact ⟨x₀, y₀, h₀, by simpa using hQeq, hxQ x₀ y₀ h₀ hQeq, x₀, y₀, h₀, hQeq, by simp⟩
      · obtain ⟨xk, yk, hkns, hkeq, hxk, x₀, y₀, h₀, hQeq, hratio⟩ := ih (by omega) (by omega)
        have hmk : WeierstrassCurve.Affine.Point.some (xk : ℚ) (yk : ℚ) hkns ∈
            AddSubgroup.zmultiples P := by
          rw [← hkeq]; exact AddSubgroup.nsmul_mem _ hmQ k
        have hm0 : WeierstrassCurve.Affine.Point.some (x₀ : ℚ) (y₀ : ℚ) h₀ ∈
            AddSubgroup.zmultiples P := by
          rw [← hQeq]; exact hmQ
        have hne_neg : WeierstrassCurve.Affine.Point.some (xk : ℚ) (yk : ℚ) hkns +
            WeierstrassCurve.Affine.Point.some (x₀ : ℚ) (y₀ : ℚ) h₀ ≠ 0 := by
          rw [← hkeq, ← hQeq]
          rw [show k • Q + Q = (k + 1) • Q by rw [add_nsmul, one_nsmul]]
          intro h0
          have hordQ : addOrderOf Q = p := by
            have hd := addOrderOf_dvd_of_nsmul_eq_zero
              (by obtain ⟨m, hm⟩ := hmQ; rw [← hm, ← natCast_zsmul, ← mul_zsmul, mul_comm,
                mul_zsmul, natCast_zsmul, ← hord, addOrderOf_nsmul_eq_zero P, smul_zero] : p • Q = 0)
            rcases (Nat.dvd_prime hp).mp hd with h1 | hp'
            · exact absurd (by simpa [h1] using addOrderOf_nsmul_eq_zero Q) hQ0
            · exact hp'
          have hd := Nat.le_of_dvd (by omega) (addOrderOf_dvd_of_nsmul_eq_zero h0)
          rw [hordQ] at hd; omega
        obtain ⟨x₃, y₃, h₃, hadd, hx3, hrat3⟩ :=
          cusp_add_mem_and_hom hp hp17 hA5 hB5 hord hmk hm0 hxk (hxQ x₀ y₀ h₀ hQeq) hne_neg
        refine ⟨x₃, y₃, h₃, ?_, hx3, x₀, y₀, h₀, hQeq, ?_⟩
        · rw [show (k + 1) • Q = k • Q + Q by rw [add_nsmul, one_nsmul], hkeq, hQeq]; exact hadd
        · rw [hrat3, hratio]; push_cast; ring
  obtain ⟨x5, y5, h5ns, h5eq, hx5, x₀, y₀, h₀, hQeq, hrat5⟩ := hstep 5 (by decide) (by decide)
  have h5e : y5 ^ 2 = x5 ^ 3 + A * x5 + B := intCurve_equation_int h5ns
  have h5z : (y5 : ZMod 5) ^ 2 = (x5 : ZMod 5) ^ 3 := by
    have h := congrArg (fun z : ℤ => (z : ZMod 5)) h5e
    simp only [Int.cast_pow, Int.cast_add, Int.cast_mul, d5_one_iff_zmod.mp hA5,
      d5_one_iff_zmod.mp hB5, zero_mul, add_zero] at h
    exact h
  have hx5z : (x5 : ZMod 5) ≠ 0 := mt d5_one_iff_zmod.mpr hx5
  have hy5z : (y5 : ZMod 5) ≠ 0 := fun h0 => hx5z (eq_zero_of_pow_eq_zero (by rw [← h5z, h0, zero_pow two_ne_zero]))
  have h5_zero : ((5 : ℕ) : ZMod 5) = 0 := by decide
  rw [h5_zero, zero_mul] at hrat5
  exact div_ne_zero hx5z hy5z hrat5

/-- For any `R ∈ ⟨P⟩` with `5 ∣ x(R)` on a `5`-minimal additive curve (`¬ (5^4 ∣ A ∧ 5^6 ∣ B)`),
some multiple `k • R` with `k ∈ {2, 3, 4}` is smooth mod `5` (`¬ 5 ∣ x(k • R)`). -/
private lemma additive_multiple_smooth {A B : ℤ} {p : ℕ} (hp : p.Prime) (hp17 : 17 ≤ p)
    (hA5 : D5 1 A) (hB5 : D5 1 B) (hmin : ¬ (D5 4 A ∧ D5 6 B))
    {P : (intCurve A B).Point} (hord : addOrderOf P = p)
    {x y : ℤ} {hns : (intCurve A B).Nonsingular (x : ℚ) (y : ℚ)}
    (hm : WeierstrassCurve.Affine.Point.some (x : ℚ) (y : ℚ) hns ∈ AddSubgroup.zmultiples P)
    (hx5 : D5 1 x) :
    ∃ (k : ℕ) (x' y' : ℤ) (h' : (intCurve A B).Nonsingular (x' : ℚ) (y' : ℚ)),
      1 ≤ k ∧ k ≤ 4 ∧
      k • (WeierstrassCurve.Affine.Point.some (x : ℚ) (y : ℚ) hns : (intCurve A B).Point) =
        .some (x' : ℚ) (y' : ℚ) h' ∧ ¬ D5 1 x' := by
  let R : (intCurve A B).Point := .some (x : ℚ) (y : ℚ) hns
  have htR := tors_of_mem_zmultiples hp hord hm
  have hy_ne := not_two_torsion_in_prime_ge_17 hp hp17 hord hm
  have heq : y ^ 2 = x ^ 3 + A * x + B := intCurve_equation_int hns
  -- Helper: from `V5Eq 0 lam` and `D5 1 x`, `x₂ = lam^2 - 2*x` satisfies `¬ D5 1 x₂`.
  have hsmooth_of_lam : ∀ {lam x₁ x₂ x₃ : ℤ}, D5 1 x₁ → D5 1 x₂ → ¬ D5 1 lam →
      x₃ = lam ^ 2 - x₁ - x₂ → ¬ D5 1 x₃ := by
    intro lam x₁ x₂ x₃ h1 h2 hl hx3 h3
    have hlsq : D5 1 (lam ^ 2) := by
      have : lam ^ 2 = x₃ + x₁ + x₂ := by linarith
      rw [this]; exact d5_add (d5_add h3 h1) h2
    exact hl (d5_one_of_sq hlsq)
  -- Helper: `2 • R` equation.
  obtain ⟨lam, x₂, y₂, h₂, h2R, hslope, hx2, hy2⟩ := torsion_double_slope_int hy_ne htR
  have h2R' : (2 : ℕ) • R = .some (x₂ : ℚ) (y₂ : ℚ) h₂ := by rw [two_nsmul]; exact h2R
  have hm2 : (2 : ℕ) • R ∈ AddSubgroup.zmultiples P := AddSubgroup.nsmul_mem _ hm 2
  have ht2 := tors_of_mem_zmultiples hp hord hm2
  -- Case split on `v_5(A)` and `v_5(B)`:
  have hcase_B1 : D5 1 B → ¬ D5 2 B → False := fun hB1 hB2 => by
    have hx3 : D5 2 (x ^ 3) := d5_of_le (by omega) (d5_pow hx5 3)
    have hAx : D5 2 (A * x) := d5_mul hA5 hx5
    exact not_v5Eq_odd_sq (k := 0) (z := y) (by
      rw [heq]; exact v5Eq_add_right (by omega) (d5_add hx3 hAx) ⟨hB1, hB2⟩)
  have hcase_A1_B2 : V5Eq 1 A → D5 2 B → ¬ D5 1 x₂ := fun hA1 hB2 => by
    have hd3x2 : D5 2 (3 * x ^ 2) := d5_mul (by simp [D5]) (d5_pow hx5 2)
    have hv3xA : V5Eq 1 (3 * x ^ 2 + A) := v5Eq_add_right (by omega) hd3x2 hA1
    have hy1 : D5 1 y := d5_one_of_sq (by
      rw [heq]; exact d5_of_le (j := 1) (by omega)
        (d5_add (d5_add (d5_of_le (j := 2) (by omega) (d5_pow hx5 3)) (d5_mul hA5 hx5)) hB2))
    intro hx2d
    have hld : D5 1 lam := by
      by_contra hnl
      exact hsmooth_of_lam hx5 hx5 hnl (by linarith) hx2d
    have h2yl : D5 2 (2 * y * lam) := d5_mul (d5_mul (by simp [D5]) hy1) hld
    exact hv3xA.2 (hslope ▸ h2yl)
  have hcase_A2_B2 : D5 2 A → V5Eq 2 B →
      ∃ (x' y' : ℤ) (h' : (intCurve A B).Nonsingular (x' : ℚ) (y' : ℚ)),
        (3 : ℕ) • R = .some (x' : ℚ) (y' : ℚ) h' ∧ ¬ D5 1 x' := fun hA2 hB2 => by
    have hx3 : D5 3 (x ^ 3) := by simpa using d5_pow hx5 3
    have hAx : D5 3 (A * x) := d5_mul hA2 hx5
    have hv_y2 : V5Eq 2 (y ^ 2) := by
      rw [heq]; exact v5Eq_add_right (by omega) (d5_add hx3 hAx) hB2
    have hy1 : V5Eq 1 y := ⟨d5_of_sq hv_y2.1, fun h => hv_y2.2 (d5_of_le (by omega) (d5_pow h 2))⟩
    have hd3xA : D5 2 (3 * x ^ 2 + A) := d5_add (d5_mul (d5_zero_exp 3) (by simpa using d5_pow hx5 2)) hA2
    have hld : D5 1 lam := d5_cancel_left (v5Eq_two_mul hy1) (hslope ▸ hd3xA)
    have hx2d : D5 1 x₂ := by rw [hx2]; exact d5_sub (d5_of_le (by omega) (d5_pow hld 2)) (d5_mul (d5_zero_exp 2) hx5)
    have hy2_congr : D5 2 (y₂ + y) := by
      have : y₂ + y = -lam * (x₂ - x) := by linarith
      rw [this]; exact d5_mul (d5_neg hld) (d5_sub hx2d hx5)
    have hxeq : x₂ ≠ x := by
      intro heqx
      have hsq : (y₂ : ℚ) ^ 2 = (y : ℚ) ^ 2 := by
        have : y₂ ^ 2 = y ^ 2 := by rw [intCurve_equation_int h₂, intCurve_equation_int hns, heqx]
        exact_mod_cast this
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hy_e | hy_n
      · have : y₂ = y := by exact_mod_cast hy_e
        have h2R_eq : (2 : ℕ) • R = R := by
          rw [h2R']; simp only [R, WeierstrassCurve.Affine.Point.some.injEq]
          exact ⟨by exact_mod_cast heqx, by exact_mod_cast this⟩
        have hR0 : R = 0 := add_right_cancel (by rw [zero_add, ← two_nsmul]; exact h2R_eq)
        exact WeierstrassCurve.Affine.Point.some_ne_zero _ hR0
      · have h3R0 : (3 : ℕ) • R = 0 := by
          rw [show (3 : ℕ) • R = (2 : ℕ) • R + R by change (2 + 1) • R = _; rw [add_nsmul, one_nsmul], h2R']
          have hP2 : WeierstrassCurve.Affine.Point.some (x₂ : ℚ) (y₂ : ℚ) h₂ = -R := by
            rw [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq]
            exact ⟨by exact_mod_cast heqx, by rw [intCurve_negY]; linarith⟩
          rw [hP2, neg_add_cancel]
        have hordR : addOrderOf R = p := by
          have hd := addOrderOf_dvd_of_nsmul_eq_zero
            (by obtain ⟨m, hm'⟩ := hm; dsimp only at hm'
                change p • WeierstrassCurve.Affine.Point.some (x : ℚ) (y : ℚ) hns = 0
                rw [← hm', ← natCast_zsmul, ← mul_zsmul, mul_comm,
                  mul_zsmul, natCast_zsmul, ← hord, addOrderOf_nsmul_eq_zero P, smul_zero] : p • R = 0)
          rcases (Nat.dvd_prime hp).mp hd with h1 | hp'
          · have hR0 : R = 0 := by simpa [h1] using addOrderOf_nsmul_eq_zero R
            exact absurd hR0 (WeierstrassCurve.Affine.Point.some_ne_zero hns)
          · exact hp'
        have hd := Nat.le_of_dvd (by decide) (addOrderOf_dvd_of_nsmul_eq_zero h3R0)
        rw [hordR] at hd; omega
    obtain ⟨lam2, x₃, y₃, h₃, hadd3, hslope2, hx3, _⟩ :=
      torsion_add_slope_int hxeq (by rwa [← h2R']) htR
    have hv_rhs : V5Eq 1 (y₂ - y) := by
      have : y₂ - y = (y₂ + y) + (-(2 * y)) := by ring
      rw [this]; exact v5Eq_add_right (by omega) hy2_congr (v5Eq_neg (v5Eq_two_mul hy1))
    have hnl2 : ¬ D5 1 lam2 := fun hl2 =>
      hv_rhs.2 (by
        rw [show y₂ - y = -((x - x₂) * lam2) by linarith]
        exact d5_neg (d5_mul (d5_sub hx5 hx2d) hl2))
    refine ⟨x₃, y₃, h₃, ?_, hsmooth_of_lam hx2d hx5 hnl2 hx3⟩
    rw [show (3 : ℕ) • R = (2 : ℕ) • R + R by change (2 + 1) • R = _; rw [add_nsmul, one_nsmul], h2R']
    exact hadd3
  have hcase_A3_B4 : D5 3 A → V5Eq 4 B →
      ∃ (x' y' : ℤ) (h' : (intCurve A B).Nonsingular (x' : ℚ) (y' : ℚ)),
        (3 : ℕ) • R = .some (x' : ℚ) (y' : ℚ) h' ∧ ¬ D5 1 x' := fun hA3 hB4 => by
    have hx2d : D5 2 x := by
      by_contra hn2
      have hxv : V5Eq 1 x := ⟨hx5, hn2⟩
      have hx3v : V5Eq 3 (x ^ 3) := by simpa using v5Eq_cube hxv
      have hAx4 : D5 4 (A * x) := d5_mul hA3 hx5
      exact not_v5Eq_odd_sq (k := 1) (z := y) (by
        rw [heq]; exact v5Eq_add_left (by omega) (v5Eq_add_left (by omega) hx3v hAx4) hB4.1)
    have hv_y2 : V5Eq 4 (y ^ 2) := by
      rw [heq]
      exact v5Eq_add_right (by omega) (d5_add (d5_of_le (j := 5) (by omega) (d5_pow hx2d 3))
        (d5_mul hA3 hx2d)) hB4
    have hy2v : V5Eq 2 y := ⟨d5_of_sq hv_y2.1, fun h => hv_y2.2 (d5_of_le (j := 5) (by omega) (d5_pow h 2))⟩
    have hd3xA : D5 3 (3 * x ^ 2 + A) := d5_add (d5_mul (d5_zero_exp 3) (d5_of_le (j := 3) (by omega) (d5_pow hx2d 2))) hA3
    have hld : D5 1 lam := d5_cancel_left (v5Eq_two_mul hy2v) (hslope ▸ hd3xA)
    have hx2_d2 : D5 2 x₂ := by rw [hx2]; exact d5_sub (d5_of_le (by omega) (d5_pow hld 2)) (d5_mul (d5_zero_exp 2) hx2d)
    have hy2_congr : D5 3 (y₂ + y) := by
      have : y₂ + y = -lam * (x₂ - x) := by linarith
      rw [this]; exact d5_mul (d5_neg hld) (d5_sub hx2_d2 hx2d)
    have hxeq : x₂ ≠ x := by
      intro heqx
      have hsq : (y₂ : ℚ) ^ 2 = (y : ℚ) ^ 2 := by
        have : y₂ ^ 2 = y ^ 2 := by rw [intCurve_equation_int h₂, intCurve_equation_int hns, heqx]
        exact_mod_cast this
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hy_e | hy_n
      · have : y₂ = y := by exact_mod_cast hy_e
        have h2R_eq : (2 : ℕ) • R = R := by
          rw [h2R']; simp only [R, WeierstrassCurve.Affine.Point.some.injEq]
          exact ⟨by exact_mod_cast heqx, by exact_mod_cast this⟩
        have hR0 : R = 0 := add_right_cancel (b := R) (by rw [zero_add, ← two_nsmul]; exact h2R_eq)
        exact WeierstrassCurve.Affine.Point.some_ne_zero hns hR0
      · have h3R0 : (3 : ℕ) • R = 0 := by
          rw [show (3 : ℕ) • R = (2 : ℕ) • R + R by change (2 + 1) • R = _; rw [add_nsmul, one_nsmul], h2R']
          have hP2 : WeierstrassCurve.Affine.Point.some (x₂ : ℚ) (y₂ : ℚ) h₂ = -R := by
            rw [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq]
            exact ⟨by exact_mod_cast heqx, by rw [intCurve_negY]; linarith⟩
          rw [hP2, neg_add_cancel]
        have hordR : addOrderOf R = p := by
          have hd := addOrderOf_dvd_of_nsmul_eq_zero
            (by obtain ⟨m, hm'⟩ := hm; dsimp only at hm'
                change p • WeierstrassCurve.Affine.Point.some (x : ℚ) (y : ℚ) hns = 0
                rw [← hm', ← natCast_zsmul, ← mul_zsmul, mul_comm,
                  mul_zsmul, natCast_zsmul, ← hord, addOrderOf_nsmul_eq_zero P, smul_zero] : p • R = 0)
          rcases (Nat.dvd_prime hp).mp hd with h1 | hp'
          · have hR0 : R = 0 := by simpa [h1] using addOrderOf_nsmul_eq_zero R
            exact absurd hR0 (WeierstrassCurve.Affine.Point.some_ne_zero hns)
          · exact hp'
        have hd := Nat.le_of_dvd (by decide) (addOrderOf_dvd_of_nsmul_eq_zero h3R0)
        rw [hordR] at hd; omega
    obtain ⟨lam2, x₃, y₃, h₃, hadd3, hslope2, hx3, _⟩ :=
      torsion_add_slope_int hxeq (by rwa [← h2R']) htR
    have hv_rhs : V5Eq 2 (y₂ - y) := by
      have : y₂ - y = (y₂ + y) + (-(2 * y)) := by ring
      rw [this]; exact v5Eq_add_right (by omega) hy2_congr (v5Eq_neg (v5Eq_two_mul hy2v))
    have hnl2 : ¬ D5 1 lam2 := fun hl2 =>
      hv_rhs.2 (by
        rw [show y₂ - y = -((x - x₂) * lam2) by linarith]
        exact d5_neg (d5_mul (d5_sub hx2d hx2_d2) hl2))
    refine ⟨x₃, y₃, h₃, ?_, hsmooth_of_lam (d5_of_le (by omega) hx2_d2) hx5 hnl2 hx3⟩
    rw [show (3 : ℕ) • R = (2 : ℕ) • R + R by change (2 + 1) • R = _; rw [add_nsmul, one_nsmul], h2R']
    exact hadd3
  have hcase_A3_B5 : V5Eq 3 A → D5 5 B → ¬ D5 1 x₂ := fun hA3 hB5 => by
    have hx2d : D5 2 x := by
      by_contra hn2
      have hxv : V5Eq 1 x := ⟨hx5, hn2⟩
      have hx3v : V5Eq 3 (x ^ 3) := by simpa using v5Eq_cube hxv
      exact not_v5Eq_odd_sq (k := 1) (z := y) (by
        rw [heq]
        exact v5Eq_add_left (by omega)
          (v5Eq_add_left (by omega) hx3v (d5_mul hA3.1 hx5))
          (d5_of_le (j := 4) (by omega) hB5))
    have hy3d : D5 3 y := d5_of_val_ge_pow (k := 2) (by
      have hAx5 : D5 5 (A * x) := d5_mul hA3.1 hx2d
      rw [heq]
      exact d5_add (d5_add (d5_of_le (j := 5) (by omega) (d5_pow hx2d 3)) hAx5) hB5)
    have hv3xA : V5Eq 3 (3 * x ^ 2 + A) :=
      v5Eq_add_right (by omega) (d5_mul (d5_zero_exp 3) (d5_of_le (j := 4) (by omega) (d5_pow hx2d 2))) hA3
    intro hx2_1
    have hld : D5 1 lam := by
      by_contra hnl; exact hsmooth_of_lam hx5 hx5 hnl (by linarith) hx2_1
    exact hv3xA.2 (hslope ▸ d5_mul (d5_mul (d5_zero_exp 2) hy3d) hld)
  have hcase_A4_B5 : D5 4 A → V5Eq 5 B → False := fun hA4 hB5 => by
    by_cases hx2d : D5 2 x
    · exact not_v5Eq_odd_sq (k := 2) (z := y) (by
        rw [heq]; exact v5Eq_add_right (by omega)
          (d5_add (d5_of_le (j := 6) (by omega) (d5_pow hx2d 3)) (d5_mul hA4 hx2d)) hB5)
    · have hxv : V5Eq 1 x := ⟨hx5, hx2d⟩
      have hx3v : V5Eq 3 (x ^ 3) := by simpa using v5Eq_cube hxv
      exact not_v5Eq_odd_sq (k := 1) (z := y) (by
        rw [heq]; exact v5Eq_add_left (by omega)
          (v5Eq_add_left (by omega) hx3v (d5_mul hA4 hx5)) (d5_of_le (j := 4) (by omega) hB5.1))
  have hcase_star : D5 2 A → D5 3 B →
      ∃ (k : ℕ) (x' y' : ℤ) (h' : (intCurve A B).Nonsingular (x' : ℚ) (y' : ℚ)),
        1 ≤ k ∧ k ≤ 4 ∧ k • R = .some (x' : ℚ) (y' : ℚ) h' ∧ ¬ D5 1 x' := fun hA2 hB3 => by
    by_cases hnl : ¬ D5 1 lam
    · exact ⟨2, x₂, y₂, h₂, by decide, by decide, h2R', hsmooth_of_lam hx5 hx5 hnl (by linarith)⟩
    · push Not at hnl
      have hy2d : D5 2 y := d5_of_val_ge_pow (k := 1) (by
        rw [heq]; exact d5_add (d5_add (d5_pow hx5 3) (d5_mul hA2 hx5)) hB3)
      have h3xA3 : D5 3 (3 * x ^ 2 + A) := hslope ▸ d5_mul (d5_mul (by simp [D5]) hy2d) hnl
      have hA3_or : D5 3 A ∨ V5Eq 2 A := by
        by_cases h : D5 3 A; exact Or.inl h; exact Or.inr ⟨hA2, h⟩
      rcases hA3_or with hA3 | hA2v
      · -- `D5 3 A`: handle `D5 4 B` vs `V5Eq 3 B`.
        by_cases hB4 : D5 4 B
        · by_cases hA4 : D5 4 A
          · by_cases hB5 : D5 5 B
            · exact False.elim (hcase_A4_B5 hA4 ⟨hB5, fun h6 => hmin ⟨hA4, h6⟩⟩)
            · obtain ⟨x', y', h', h3R, hx'⟩ := hcase_A3_B4 hA3 ⟨hB4, hB5⟩
              exact ⟨3, x', y', h', by decide, by decide, h3R, hx'⟩
          · by_cases hB5 : D5 5 B
            · exact ⟨2, x₂, y₂, h₂, by decide, by decide, h2R', hcase_A3_B5 ⟨hA3, hA4⟩ hB5⟩
            · obtain ⟨x', y', h', h3R, hx'⟩ := hcase_A3_B4 hA3 ⟨hB4, hB5⟩
              exact ⟨3, x', y', h', by decide, by decide, h3R, hx'⟩
        · have hx2d : D5 2 x := by
            have h3x3 : D5 3 (3 * x ^ 2) := by simpa using d5_sub h3xA3 hA3
            have hx2_3 : D5 3 (x ^ 2) := d5_cancel_left (⟨d5_zero_exp 3, by norm_num [D5]⟩ : V5Eq 0 3) h3x3
            exact d5_of_val_ge_pow (k := 1) hx2_3
          exact False.elim (not_v5Eq_odd_sq (k := 1) (z := y) (by
            rw [heq]; exact v5Eq_add_right (by omega)
              (d5_add (d5_of_le (j := 4) (by omega) (d5_pow hx2d 3))
                (d5_of_le (j := 4) (by omega) (d5_mul hA3 hx2d))) ⟨hB3, hB4⟩))
      · -- `V5Eq 2 A`: then `¬ D5 2 x` (else `V5Eq 2 (3 x^2 + A)` contradicting `h3xA3`).
        have hxv : V5Eq 1 x := ⟨hx5, fun hx2d =>
          hA2v.2 (by
            have : D5 3 (3 * x ^ 2) := d5_mul (d5_zero_exp 3) (d5_of_le (j := 3) (by omega) (d5_pow hx2d 2))
            simpa using d5_sub h3xA3 this)⟩
        by_cases hB4 : D5 4 B
        · -- Compute `3 * y^2 = 2 * A * x + x * (3 * x^2 + A) + 3 * B`, so `V5Eq 3 (y^2)`!
          have h3y2 : V5Eq 3 (3 * y ^ 2) := by
            have he3 : 3 * y ^ 2 = 2 * (A * x) + (x * (3 * x ^ 2 + A) + 3 * B) := by
              linear_combination 3 * heq
            rw [he3]
            have h3B : D5 4 (3 * B) := by simpa using d5_mul (d5_zero_exp 3) hB4
            exact v5Eq_add_left (by omega) (v5Eq_two_mul (v5Eq_mul hA2v hxv))
              (d5_add (d5_mul hx5 h3xA3) h3B)
          have hy3_eq : V5Eq 3 (y ^ 2) := by
            rcases v5Eq_of_ne_zero (pow_ne_zero 2 hy_ne) with ⟨k, hk⟩
            have h3 := v5Eq_three_mul hk
            have : k = 3 := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · exact h3.2 (d5_of_le (by omega) h3y2.1)
              · exact h3y2.2 (d5_of_le (by omega) h3.1)
            rwa [← this]
          exact False.elim (not_v5Eq_odd_sq (k := 1) (z := y) hy3_eq)
        · -- `V5Eq 2 A`, `V5Eq 3 B`, `V5Eq 1 x`, `D5 3 (3 x^2 + A)` (`I_n^*`): show `4 • R` is smooth mod 5!
          have hy2_ne := not_two_torsion_in_prime_ge_17 hp hp17 hord (by rwa [← h2R'])
          obtain ⟨lam2, x₄, y₄, h₄, h4R, hslope2, hx4, _⟩ :=
            torsion_double_slope_int hy2_ne (by rwa [← h2R'])
          have h4R' : (4 : ℕ) • R = .some (x₄ : ℚ) (y₄ : ℚ) h₄ := by
            rw [show (4 : ℕ) • R = (2 : ℕ) • R + (2 : ℕ) • R by rw [← add_nsmul], h2R']; exact h4R
          have hx2d : D5 1 x₂ := by
            rw [hx2]; exact d5_sub (d5_of_le (by omega) (d5_pow hnl 2)) (d5_mul (by simp [D5]) hx5)
          have h3x2A : V5Eq 2 (3 * x₂ ^ 2 + A) := by
            -- `x₂ = lam^2 - 2 x ≡ -2 x (mod 5^2)`, so `3 x₂^2 + A ≡ 12 x^2 + A = (3 x^2 + A) + 9 x^2 (mod 5^3)`!
            have hd_diff : D5 3 (3 * x₂ ^ 2 + A - (3 * x ^ 2 + A + 9 * x ^ 2)) := by
              have hfac : 3 * x₂ ^ 2 + A - (3 * x ^ 2 + A + 9 * x ^ 2) =
                  3 * (lam ^ 2 - 4 * x) * lam ^ 2 := by rw [hx2]; ring
              rw [hfac]
              have h1 : D5 1 (lam ^ 2 - 4 * x) :=
                d5_sub (d5_of_le (j := 1) (by omega) (d5_pow hnl 2))
                  (by simpa using d5_mul (d5_zero_exp 4) hx5)
              have h2 : D5 2 (lam ^ 2) := by simpa using d5_pow hnl 2
              simpa using d5_mul (d5_mul (d5_zero_exp 3) h1) h2
            have hv9x2 : V5Eq 2 (9 * x ^ 2) := by
              have h9 : V5Eq 0 (9 : ℤ) := ⟨by simp [D5], by norm_num [D5]⟩
              simpa [sq] using v5Eq_mul h9 (v5Eq_mul hxv hxv)
            have hv_sum : V5Eq 2 (3 * x ^ 2 + A + 9 * x ^ 2) := v5Eq_add_right (by omega) h3xA3 hv9x2
            have heq_sum : 3 * x₂ ^ 2 + A = (3 * x ^ 2 + A + 9 * x ^ 2) +
                (3 * x₂ ^ 2 + A - (3 * x ^ 2 + A + 9 * x ^ 2)) := by ring
            rw [heq_sum]; exact v5Eq_add_left (by omega) hv_sum hd_diff
          have hnl2 : ¬ D5 1 lam2 := by
            intro hl2
            have hy2_d2 : D5 2 y₂ := d5_of_val_ge_pow (k := 1) (by
              have h2z : y₂ ^ 2 = x₂ ^ 3 + A * x₂ + B := intCurve_equation_int h₂
              rw [h2z]; exact d5_add (d5_add (d5_pow hx2d 3) (d5_mul hA2 hx2d)) hB3)
            exact h3x2A.2 (hslope2 ▸ d5_mul (d5_mul (by simp [D5]) hy2_d2) hl2)
          exact ⟨4, x₄, y₄, h₄, by decide, by decide, h4R',
            hsmooth_of_lam hx2d hx2d hnl2 (by linarith)⟩
  -- Dispatch over `(v_5(A), v_5(B))`.
  by_cases hB2 : D5 2 B
  · by_cases hA2 : D5 2 A
    · by_cases hB3 : D5 3 B
      · exact hcase_star hA2 hB3
      · obtain ⟨x', y', h', h3R, hx'⟩ := hcase_A2_B2 hA2 ⟨hB2, hB3⟩
        exact ⟨3, x', y', h', by decide, by decide, h3R, hx'⟩
    · exact ⟨2, x₂, y₂, h₂, by decide, by decide, h2R', hcase_A1_B2 ⟨hA5, hA2⟩ hB2⟩
  · exact False.elim (hcase_B1 hB5 hB2)

/-- `5`-minimal additive reduction at `5` rules out rational prime torsion `p ≥ 17`. -/
theorem additive_at_5_impossible {A B : ℤ} {p : ℕ} (hp : p.Prime) (hp17 : 17 ≤ p)
    (hA5 : D5 1 A) (hB5 : D5 1 B) (hmin : ¬ (D5 4 A ∧ D5 6 B))
    (P : (intCurve A B).Point) (hord : addOrderOf P = p) : False := by
  have hP0 : P ≠ 0 := fun h0 => by simp [h0] at hord; omega
  obtain ⟨x, y, hns, hPeq, _⟩ := torsion_int_coords P ⟨p, hp.pos, by rw [← hord]; exact addOrderOf_nsmul_eq_zero P⟩ hP0
  by_cases hx5 : D5 1 x
  · have hm : WeierstrassCurve.Affine.Point.some (x : ℚ) (y : ℚ) hns ∈ AddSubgroup.zmultiples P :=
      ⟨1, by simpa using hPeq⟩
    obtain ⟨k, x', y', h', hk1, hk4, hkR, hx'⟩ :=
      additive_multiple_smooth hp hp17 hA5 hB5 hmin hord hm hx5
    let Q : (intCurve A B).Point := k • P
    have hQeq : Q = .some (x' : ℚ) (y' : ℚ) h' := by dsimp only [Q]; rw [hPeq]; exact hkR
    have hQ0 : Q ≠ 0 := by rw [hQeq]; exact WeierstrassCurve.Affine.Point.some_ne_zero _
    have hmQ : Q ∈ AddSubgroup.zmultiples P := ⟨(k : ℤ), by simp [Q, natCast_zsmul]⟩
    refine additive_no_smooth_point hp hp17 hA5 hB5 hord hmQ hQ0 ?_
    intro x'' y'' h'' hQ''
    have heq := hQeq.symm.trans hQ''
    simp only [WeierstrassCurve.Affine.Point.some.injEq] at heq
    have : x'' = x' := by exact_mod_cast heq.1.symm
    rwa [this]
  · refine additive_no_smooth_point hp hp17 hA5 hB5 hord ⟨1, by simp⟩ hP0 ?_
    intro x'' y'' h'' hP''
    have heq := hPeq.symm.trans hP''
    simp only [WeierstrassCurve.Affine.Point.some.injEq] at heq
    have : x'' = x := by exact_mod_cast heq.1.symm
    rwa [this]

end CoreHilbert
