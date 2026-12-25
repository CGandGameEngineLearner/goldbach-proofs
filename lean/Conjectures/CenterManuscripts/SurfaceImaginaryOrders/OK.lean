import Mathlib

/-!
The maximal order `O` of an imaginary quadratic field `Q(omega)` inside the complex numbers,
as a predicate: integral over `Z` and a rational combination of `1, omega`.
Nonzero elements have modulus at least one; the squared modulus is a natural number.
-/

namespace SIO

open Complex

/-- A nonreal root of `X^2 + a X + b`. -/
structure Qd where
  ω : ℂ
  a : ℤ
  b : ℤ
  him : ω.im ≠ 0
  heq : ω ^ 2 + (a : ℂ) * ω + (b : ℂ) = 0

namespace Qd

variable (q : Qd)

lemma re_eq : 2 * q.ω.re = - (q.a : ℝ) := by
  have h := congrArg Complex.im q.heq
  simp [sq] at h
  have : (2 * q.ω.re + q.a) * q.ω.im = 0 := by linarith
  rcases mul_eq_zero.mp this with h1 | h1
  · linarith
  · exact absurd h1 q.him

lemma re_im : q.ω.re ^ 2 - q.ω.im ^ 2 + q.a * q.ω.re + q.b = 0 := by
  have h := congrArg Complex.re q.heq
  simp [sq] at h
  linarith

lemma normSq_comb (x y : ℝ) :
    normSq ((x : ℂ) + (y : ℂ) * q.ω) = x ^ 2 - q.a * x * y + q.b * y ^ 2 := by
  have h1 := q.re_eq
  have h2 := q.re_im
  rw [normSq_apply]
  simp
  have e : q.ω.im * q.ω.im = q.ω.re ^ 2 + q.a * q.ω.re + q.b := by nlinarith
  have e2 : (x + y * q.ω.re) * (x + y * q.ω.re) + y * q.ω.im * (y * q.ω.im)
      = x ^ 2 + 2 * x * y * q.ω.re + y ^ 2 * (q.ω.im * q.ω.im + q.ω.re ^ 2) := by ring
  rw [e2, e]
  have e3 : q.ω.re ^ 2 = (q.a : ℝ) ^ 2 / 4 := by
    have : q.ω.re = -(q.a : ℝ) / 2 := by linarith
    rw [this]; ring
  rw [show 2 * x * y * q.ω.re = x * y * (2 * q.ω.re) by ring, h1]
  have e4 : q.ω.re ^ 2 + q.a * q.ω.re + q.b + q.ω.re ^ 2 = q.b := by
    have : q.a * q.ω.re = -(q.a : ℝ) ^ 2 / 2 := by
      have : (q.a : ℝ) * (2 * q.ω.re) = -(q.a : ℝ) ^ 2 := by rw [h1]; ring
      linarith
    rw [this, e3]; ring
  rw [e4]; ring

lemma isIntegral_ω : IsIntegral ℤ q.ω := by
  refine ⟨Polynomial.X ^ 2 + (Polynomial.C q.a * Polynomial.X + Polynomial.C q.b), ?_, ?_⟩
  · apply Polynomial.monic_X_pow_add
    exact lt_of_le_of_lt Polynomial.degree_linear_le (by norm_num)
  · simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow,
      Polynomial.eval₂_C, Polynomial.eval₂_X]
    have h := q.heq
    simp only [eq_intCast] at *
    linear_combination h

end Qd

/-- Membership in the maximal order. -/
def IsO (q : Qd) (z : ℂ) : Prop := IsIntegral ℤ z ∧ ∃ x y : ℚ, z = (x : ℂ) + (y : ℂ) * q.ω

namespace IsO

variable {q : Qd}

lemma intCast (n : ℤ) : IsO q (n : ℂ) :=
  ⟨by have h := (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := n)); simpa using h,
    ⟨n, 0, by simp⟩⟩

lemma natCast (n : ℕ) : IsO q (n : ℂ) := by
  have := intCast (q := q) (n : ℤ); simpa using this

lemma zero : IsO q 0 := by simpa using intCast (q := q) 0

lemma one : IsO q 1 := by simpa using intCast (q := q) 1

lemma ω : IsO q q.ω := ⟨q.isIntegral_ω, 0, 1, by simp⟩

lemma add {z w : ℂ} (hz : IsO q z) (hw : IsO q w) : IsO q (z + w) := by
  obtain ⟨hz1, x, y, rfl⟩ := hz
  obtain ⟨hw1, x', y', rfl⟩ := hw
  exact ⟨hz1.add hw1, x + x', y + y', by push_cast; ring⟩

lemma neg {z : ℂ} (hz : IsO q z) : IsO q (-z) := by
  obtain ⟨hz1, x, y, rfl⟩ := hz
  exact ⟨hz1.neg, -x, -y, by push_cast; ring⟩

lemma sub {z w : ℂ} (hz : IsO q z) (hw : IsO q w) : IsO q (z - w) := by
  rw [sub_eq_add_neg]; exact hz.add hw.neg

lemma mul {z w : ℂ} (hz : IsO q z) (hw : IsO q w) : IsO q (z * w) := by
  obtain ⟨hz1, x, y, rfl⟩ := hz
  obtain ⟨hw1, x', y', rfl⟩ := hw
  refine ⟨hz1.mul hw1, x * x' - y * y' * q.b, x * y' + y * x' - y * y' * q.a, ?_⟩
  have h := q.heq
  push_cast
  linear_combination (y : ℂ) * y' * h

lemma pow {z : ℂ} (hz : IsO q z) (n : ℕ) : IsO q (z ^ n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => rw [pow_succ]; exact ih.mul hz

/-- Evaluation of an integer polynomial stays in the order. -/
lemma eval {z : ℂ} (hz : IsO q z) (p : Polynomial ℤ) : IsO q (p.eval₂ (Int.castRingHom ℂ) z) := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr => rw [Polynomial.eval₂_add]; exact hp.add hr
  | monomial n c =>
    rw [Polynomial.eval₂_monomial]
    simpa using (intCast (q := q) c).mul (hz.pow n)

lemma normSq_nat {z : ℂ} (hz : IsO q z) : ∃ n : ℕ, normSq z = n := by
  obtain ⟨hz1, x, y, rfl⟩ := hz
  set r : ℚ := x ^ 2 - q.a * x * y + q.b * y ^ 2 with hr
  have hn : normSq ((x : ℂ) + (y : ℂ) * q.ω) = (r : ℝ) := by
    have := q.normSq_comb (x : ℝ) (y : ℝ)
    simp only [Complex.ofReal_ratCast] at this
    rw [this, hr]; push_cast; ring
  have hc : IsIntegral ℤ (starRingEnd ℂ ((x : ℂ) + (y : ℂ) * q.ω)) :=
    hz1.map (starRingEnd ℂ).toIntAlgHom
  have hp := hz1.mul hc
  rw [Complex.mul_conj, hn] at hp
  have hq : IsIntegral ℤ r := by
    have e : (((r : ℝ) : ℂ)) = (algebraMap ℚ ℂ).toIntAlgHom r := by simp
    rw [e] at hp
    exact (isIntegral_algHom_iff _ (algebraMap ℚ ℂ).injective).mp hp
  obtain ⟨n, hn'⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).mp hq
  have hnn : (0 : ℝ) ≤ (n : ℝ) := by
    have h0 := normSq_nonneg ((x : ℂ) + (y : ℂ) * q.ω)
    rw [hn, ← hn'] at h0
    simpa using h0
  refine ⟨n.toNat, ?_⟩
  rw [hn, ← hn']
  have : (0 : ℤ) ≤ n := by exact_mod_cast hnn
  simp only [algebraMap_int_eq, eq_intCast, Rat.cast_intCast]
  exact_mod_cast (Int.toNat_of_nonneg this).symm

lemma one_le_norm {z : ℂ} (hz : IsO q z) (h0 : z ≠ 0) : 1 ≤ ‖z‖ := by
  obtain ⟨n, hn⟩ := hz.normSq_nat
  have hpos : 0 < normSq z := normSq_pos.mpr h0
  rw [hn] at hpos
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by exact_mod_cast hpos)
  have h2 : ‖z‖ ^ 2 = normSq z := by rw [Complex.sq_norm]
  rw [hn] at h2
  nlinarith [norm_nonneg z]

/-- A root of a monic quadratic with coefficients in the order, lying in `Q(omega)`. -/
lemma of_root {z β γ : ℂ} (hβ : IsO q β) (hγ : IsO q γ)
    (hz : ∃ x y : ℚ, z = (x : ℂ) + (y : ℂ) * q.ω) (h : z ^ 2 + β * z + γ = 0) : IsO q z := by
  refine ⟨?_, hz⟩
  let B : integralClosure ℤ ℂ := ⟨β, hβ.1⟩
  let Γ : integralClosure ℤ ℂ := ⟨γ, hγ.1⟩
  have hi : IsIntegral (integralClosure ℤ ℂ) z := by
    refine ⟨Polynomial.X ^ 2 + Polynomial.C B * Polynomial.X + Polynomial.C Γ, ?_, ?_⟩
    · rw [add_assoc]
      apply Polynomial.monic_X_pow_add
      exact lt_of_le_of_lt Polynomial.degree_linear_le (by norm_num)
    · simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow,
        Polynomial.eval₂_C, Polynomial.eval₂_X]
      exact h
  exact isIntegral_trans z hi

end IsO

/-- Divisibility in the order. -/
def ODvd (q : Qd) (s x : ℂ) : Prop := ∃ k, IsO q k ∧ x = s * k

namespace ODvd

variable {q : Qd}

lemma norm_le {s x : ℂ} (h : ODvd q s x) (hx : x ≠ 0) : ‖s‖ ≤ ‖x‖ := by
  obtain ⟨k, hk, rfl⟩ := h
  have hk0 : k ≠ 0 := by rintro rfl; simp at hx
  have := hk.one_le_norm hk0
  rw [norm_mul]
  nlinarith [norm_nonneg s]

lemma add {s x y : ℂ} (h1 : ODvd q s x) (h2 : ODvd q s y) : ODvd q s (x + y) := by
  obtain ⟨k, hk, rfl⟩ := h1
  obtain ⟨l, hl, rfl⟩ := h2
  exact ⟨k + l, hk.add hl, by ring⟩

lemma sub {s x y : ℂ} (h1 : ODvd q s x) (h2 : ODvd q s y) : ODvd q s (x - y) := by
  obtain ⟨k, hk, rfl⟩ := h1
  obtain ⟨l, hl, rfl⟩ := h2
  exact ⟨k - l, hk.sub hl, by ring⟩

lemma mul_left {s x : ℂ} (h : ODvd q s x) {c : ℂ} (hc : IsO q c) : ODvd q s (c * x) := by
  obtain ⟨k, hk, rfl⟩ := h
  exact ⟨c * k, hc.mul hk, by ring⟩

lemma mul_right {s x : ℂ} (h : ODvd q s x) {c : ℂ} (hc : IsO q c) : ODvd q s (x * c) := by
  rw [mul_comm]; exact h.mul_left hc

lemma self_mul {s c : ℂ} (hc : IsO q c) : ODvd q s (s * c) := ⟨c, hc, rfl⟩

lemma zero (s : ℂ) : ODvd q s 0 := ⟨0, IsO.zero, by ring⟩

lemma trans {s t x : ℂ} (h1 : ODvd q s t) (h2 : ODvd q t x) : ODvd q s x := by
  obtain ⟨k, hk, rfl⟩ := h1
  obtain ⟨l, hl, rfl⟩ := h2
  exact ⟨k * l, hk.mul hl, by ring⟩

end ODvd

end SIO
