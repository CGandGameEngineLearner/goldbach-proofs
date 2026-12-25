import Mathlib
import Conjectures.CenterManuscripts.SurfaceDigitLength.IntOrbit

/-!
Module B, part 2: integer descent (manuscript Lemma orbit25, first half), at one integer.
Every integer point of `cub = cub(seed)` in the right congruence class is a reduced word
applied to the seed, provided explicit inequalities (consequences of the degree gaps at a
large integer) hold.
-/

namespace SurfaceDigitLength

open SurfaceCore

/-- Explicit hypotheses at one integer for the descent. -/
structure DescHyp (K a b c S M : ℤ) (s c0 : Fin 3 → ℤ) : Prop where
  pos : ∀ j, 1 ≤ s j
  d1 : 15 * (s 0 * s 1 * s 2) ^ 2 + 3 * (1 + |a| + |b| + |c|) * (s 0 * s 1 * s 2) < K
  d2 : 15 * (s 0 * s 1 * s 2) ^ 2 + 3 * (|a| + |b|) * (s 0 * s 1 * s 2) < |c|
  d3 : 15 * (s 0 * s 1 * s 2) ^ 2 + 3 * |a| * (s 0 * s 1 * s 2) < |b|
  d4 : 4 * ((1 + |a| + |b| + |c|) + (3 * (s 0 * s 1 * s 2) ^ 2
    + (1 + |a| + |b| + |c|) * (s 0 * s 1 * s 2))) ≤ K
  d5 : 288 + 144 * (1 + |a| + |b| + |c|) + 144 * K * (s 0 * s 1 * s 2)
    + 144 * (3 * (s 0 * s 1 * s 2) ^ 2 + (1 + |a| + |b| + |c|) * (s 0 * s 1 * s 2)) < K ^ 2
  Mpos : 0 < M
  cK : S ∣ K - 1
  ca : S ∣ a - (2 * c0 0 - c0 1 * c0 2)
  cb : S ∣ b - (2 * c0 1 - c0 0 * c0 2)
  cc : S ∣ c - (2 * c0 2 - c0 0 * c0 1)
  c0pos : ∀ j, 0 < c0 j
  c0lt : ∀ j, M * c0 j < S

/-- The congruence class of the orbit. -/
def Cong (S M : ℤ) (c0 p : Fin 3 → ℤ) : Prop := ∀ j, S ∣ M * (p j - c0 j)

lemma cub_vieta {R : Type*} [CommRing R] (K a b c : R) (i : Fin 3) (p : Fin 3 → R) :
    cub K a b c (vieta K a b c i p) = cub K a b c p := by
  fin_cases i <;> simp [cub, vieta] <;> ring

lemma cub_act {R : Type*} [CommRing R] (K a b c : R) (w : List (Fin 3)) (p : Fin 3 → R) :
    cub K a b c (act K a b c w p) = cub K a b c p := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [act_cons, cub_vieta, ih]

lemma cong_vieta {K a b c S M : ℤ} {s c0 : Fin 3 → ℤ} (h : DescHyp K a b c S M s c0)
    {p : Fin 3 → ℤ} (hp : Cong S M c0 p) (i : Fin 3) : Cong S M c0 (vieta K a b c i p) := by
  intro j
  by_cases hj : j = i
  · subst hj
    obtain ⟨kK, hK⟩ := h.cK
    obtain ⟨ka, ha⟩ := h.ca
    obtain ⟨kb, hb⟩ := h.cb
    obtain ⟨kc, hc⟩ := h.cc
    obtain ⟨k0, h0⟩ := hp 0
    obtain ⟨k1, h1⟩ := hp 1
    obtain ⟨k2, h2⟩ := hp 2
    fin_cases j
    · refine ⟨M * kK * p 1 * p 2 + M * ka + k1 * p 2 + c0 1 * k2 - k0, ?_⟩
      simp [vieta]
      linear_combination M * p 1 * p 2 * hK + M * ha + p 2 * h1 + c0 1 * h2 - h0
    · refine ⟨M * kK * p 0 * p 2 + M * kb + k0 * p 2 + c0 0 * k2 - k1, ?_⟩
      simp [vieta]
      linear_combination M * p 0 * p 2 * hK + M * hb + p 2 * h0 + c0 0 * h2 - h1
    · refine ⟨M * kK * p 0 * p 1 + M * kc + k0 * p 1 + c0 0 * k1 - k2, ?_⟩
      simp [vieta]
      linear_combination M * p 0 * p 1 * hK + M * hc + p 1 * h0 + c0 0 * h1 - h2
  · rw [vieta_ne K a b c i j hj]; exact hp j

lemma cong_ne {K a b c S M : ℤ} {s c0 : Fin 3 → ℤ} (h : DescHyp K a b c S M s c0)
    {p : Fin 3 → ℤ} (hp : Cong S M c0 p) (j : Fin 3) : p j ≠ 0 := by
  intro h0
  have h1 := hp j
  rw [h0, zero_sub, mul_neg, dvd_neg] at h1
  have hpos : 0 < M * c0 j := mul_pos h.Mpos (h.c0pos j)
  have := Int.le_of_dvd hpos h1
  linarith [h.c0lt j]

/-- If `|k u| ≤ B < |k|` then `u = 0`. -/
lemma eq_zero_of_small {k u B : ℤ} (h1 : |k * u| ≤ B) (h2 : B < |k|) : u = 0 := by
  by_contra hu
  rw [abs_mul] at h1
  have : 1 ≤ |u| := Int.one_le_abs hu
  have : |k| ≤ |k| * |u| := by nlinarith [abs_nonneg k]
  linarith

lemma abs_le_prod {x y z : ℤ} (hy : y ≠ 0) (hz : z ≠ 0) : |x| ≤ |x * y * z| := by
  rw [abs_mul, abs_mul]
  have : 1 ≤ |y| := Int.one_le_abs hy
  have : 1 ≤ |z| := Int.one_le_abs hz
  have hx := abs_nonneg x
  have h1 : |x| ≤ |x| * |y| := le_mul_of_one_le_right hx (by assumption)
  have h2 : |x| * |y| ≤ |x| * |y| * |z| :=
    le_mul_of_one_le_right (mul_nonneg hx (abs_nonneg y)) (by assumption)
  linarith

lemma P0_nonneg {s : Fin 3 → ℤ} (hs : ∀ j, 1 ≤ s j) : 0 ≤ s 0 * s 1 * s 2 := by
  have := hs 0; have := hs 1; have := hs 2
  have : (0 : ℤ) ≤ s 0 * s 1 := mul_nonneg (by linarith) (by linarith)
  exact mul_nonneg this (by linarith)

lemma s_le_P0 {s : Fin 3 → ℤ} (hs : ∀ j, 1 ≤ s j) (j : Fin 3) : s j ≤ s 0 * s 1 * s 2 := by
  have h0 := hs 0; have h1 := hs 1; have h2 := hs 2
  have a01 : s 0 ≤ s 0 * s 1 := le_mul_of_one_le_right (by linarith) h1
  have a10 : s 1 ≤ s 0 * s 1 := le_mul_of_one_le_left (by linarith) h0
  have a2 : s 0 * s 1 ≤ s 0 * s 1 * s 2 := le_mul_of_one_le_right (mul_nonneg (by linarith) (by linarith)) h2
  have a3 : s 2 ≤ s 0 * s 1 * s 2 := le_mul_of_one_le_left (by linarith) (by nlinarith)
  fin_cases j <;> simp <;> linarith

/-- Case A: a point with small product is the seed. -/
lemma caseA {K a b c S M : ℤ} {s c0 : Fin 3 → ℤ} (h : DescHyp K a b c S M s c0)
    {p : Fin 3 → ℤ} (hcub : cub K a b c p = cub K a b c s) (hne : ∀ j, p j ≠ 0)
    (hsmall : |p 0 * p 1 * p 2| ≤ 2 * (s 0 * s 1 * s 2)) : p = s := by
  set P0 := s 0 * s 1 * s 2 with hP0
  have hs0 := h.pos 0; have hs1 := h.pos 1; have hs2 := h.pos 2
  have hb0 : |p 0| ≤ 2 * P0 := (abs_le_prod (hne 1) (hne 2)).trans hsmall
  have hb1 : |p 1| ≤ 2 * P0 := by
    have := abs_le_prod (x := p 1) (hne 0) (hne 2)
    have e : p 1 * p 0 * p 2 = p 0 * p 1 * p 2 := by ring
    rw [e] at this; linarith
  have hb2 : |p 2| ≤ 2 * P0 := by
    have := abs_le_prod (x := p 2) (hne 0) (hne 1)
    have e : p 2 * p 0 * p 1 = p 0 * p 1 * p 2 := by ring
    rw [e] at this; linarith
  have l0 := s_le_P0 h.pos 0; have l1 := s_le_P0 h.pos 1; have l2 := s_le_P0 h.pos 2
  have hP1 : 1 ≤ P0 := by rw [hP0]; nlinarith
  -- squares
  have q0 : p 0 ^ 2 ≤ 4 * P0 ^ 2 := by
    have := sq_abs (p 0); nlinarith [abs_nonneg (p 0)]
  have q1 : p 1 ^ 2 ≤ 4 * P0 ^ 2 := by
    have := sq_abs (p 1); nlinarith [abs_nonneg (p 1)]
  have q2 : p 2 ^ 2 ≤ 4 * P0 ^ 2 := by
    have := sq_abs (p 2); nlinarith [abs_nonneg (p 2)]
  have r0 : s 0 ^ 2 ≤ P0 ^ 2 := by nlinarith
  have r1 : s 1 ^ 2 ≤ P0 ^ 2 := by nlinarith
  have r2 : s 2 ^ 2 ≤ P0 ^ 2 := by nlinarith
  have d0 : |p 0 - s 0| ≤ 3 * P0 := by
    have := abs_sub (p 0) (s 0); rw [abs_of_pos (by linarith : 0 < s 0)] at this; linarith
  have d1' : |p 1 - s 1| ≤ 3 * P0 := by
    have := abs_sub (p 1) (s 1); rw [abs_of_pos (by linarith : 0 < s 1)] at this; linarith
  have d2' : |p 2 - s 2| ≤ 3 * P0 := by
    have := abs_sub (p 2) (s 2); rw [abs_of_pos (by linarith : 0 < s 2)] at this; linarith
  have ea : |a * (p 0 - s 0)| ≤ |a| * (3 * P0) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left d0 (abs_nonneg a)
  have eb : |b * (p 1 - s 1)| ≤ |b| * (3 * P0) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left d1' (abs_nonneg b)
  have ec : |c * (p 2 - s 2)| ≤ |c| * (3 * P0) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left d2' (abs_nonneg c)
  have key : K * (p 0 * p 1 * p 2 - P0) = (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)
      - (s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2) - a * (p 0 - s 0) - b * (p 1 - s 1) - c * (p 2 - s 2) := by
    simp only [cub] at hcub; rw [hP0]; linear_combination -hcub
  have hsq : 0 ≤ p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by positivity
  have hsq' : 0 ≤ s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2 := by positivity
  have hprod : p 0 * p 1 * p 2 - P0 = 0 := by
    apply eq_zero_of_small (k := K) (B := 15 * P0 ^ 2 + 3 * (|a| + |b| + |c|) * P0)
    · rw [key]
      have t1 := abs_sub (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) (s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2)
      rw [abs_of_nonneg hsq, abs_of_nonneg hsq'] at t1
      have t2 := abs_sub (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 - (s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2)
        - a * (p 0 - s 0) - b * (p 1 - s 1)) (c * (p 2 - s 2))
      have t3 := abs_sub (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 - (s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2)
        - a * (p 0 - s 0)) (b * (p 1 - s 1))
      have t4 := abs_sub (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 - (s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2))
        (a * (p 0 - s 0))
      linarith
    · have := h.d1
      have u1 : 0 ≤ P0 ^ 2 := sq_nonneg _
      have hPn : 0 ≤ P0 := P0_nonneg h.pos
      have u2 : 0 ≤ (1 + |a| + |b| + |c|) * P0 := mul_nonneg (by positivity) hPn
      have u3 : 0 ≤ |c| * P0 := mul_nonneg (abs_nonneg c) hPn
      rw [abs_of_pos (by linarith : 0 < K)]
      linarith
  have key2 : c * (p 2 - s 2) = (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)
      - (s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2) - a * (p 0 - s 0) - b * (p 1 - s 1) := by
    have : K * (p 0 * p 1 * p 2 - P0) = 0 := by rw [hprod, mul_zero]
    linarith
  have h2 : p 2 - s 2 = 0 := by
    apply eq_zero_of_small (k := c) (B := 15 * P0 ^ 2 + 3 * (|a| + |b|) * P0)
    · rw [key2]
      have t1 := abs_sub (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) (s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2)
      rw [abs_of_nonneg hsq, abs_of_nonneg hsq'] at t1
      have t3 := abs_sub (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 - (s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2)
        - a * (p 0 - s 0)) (b * (p 1 - s 1))
      have t4 := abs_sub (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 - (s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2))
        (a * (p 0 - s 0))
      linarith
    · exact h.d2
  have key3 : b * (p 1 - s 1) = (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)
      - (s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2) - a * (p 0 - s 0) := by
    have : c * (p 2 - s 2) = 0 := by rw [h2, mul_zero]
    linarith
  have h1 : p 1 - s 1 = 0 := by
    apply eq_zero_of_small (k := b) (B := 15 * P0 ^ 2 + 3 * |a| * P0)
    · rw [key3]
      have t1 := abs_sub (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) (s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2)
      rw [abs_of_nonneg hsq, abs_of_nonneg hsq'] at t1
      have t4 := abs_sub (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 - (s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2))
        (a * (p 0 - s 0))
      linarith
    · exact h.d3
  have e1 : p 1 = s 1 := by linarith
  have e2 : p 2 = s 2 := by linarith
  have e0 : p 0 = s 0 := by
    have : (p 0 - s 0) * (s 1 * s 2) = 0 := by
      have := hprod; rw [e1, e2] at this; rw [hP0] at this; linarith
    have hpos : 0 < s 1 * s 2 := mul_pos (by linarith) (by linarith)
    rcases mul_eq_zero.mp this with h0 | h0
    · linarith
    · linarith
  funext j
  fin_cases j
  · exact e0
  · exact e1
  · exact e2

/-- The numeric core of case B. -/
lemma caseB_num {K L P0 E0 x y z li lj lk κ : ℤ}
    (hy : y ≠ 0) (hz : z ≠ 0) (hyx : |y| ≤ |x|) (hzx : |z| ≤ |x|)
    (hbig : 2 * P0 < |x * y * z|)
    (heq : x ^ 2 + y ^ 2 + z ^ 2 - K * x * y * z - li * x - lj * y - lk * z = κ)
    (hL : 1 + |li| + |lj| + |lk| ≤ L) (hκ : |κ| ≤ K * P0 + E0)
    (hP0 : 0 ≤ P0) (hE0 : 0 ≤ E0)
    (d4 : 4 * (L + E0) ≤ K) (d5 : 288 + 144 * L + 144 * K * P0 + 144 * E0 < K ^ 2) :
    |K * y * z + li - x| < |x| := by
  set R := |x| with hR
  set O := |y| * |z| with hO
  have hy1 : 1 ≤ |y| := Int.one_le_abs hy
  have hz1 : 1 ≤ |z| := Int.one_le_abs hz
  have hO1 : 1 ≤ O := one_le_mul_of_one_le_of_one_le hy1 hz1
  have hR1 : 1 ≤ R := le_trans hy1 hyx
  have hRO1 : 1 ≤ R * O := one_le_mul_of_one_le_of_one_le hR1 hO1
  have hRO : |x * y * z| = R * O := by rw [abs_mul, abs_mul]; ring
  have hL0 : 1 ≤ L := by linarith [abs_nonneg li, abs_nonneg lj, abs_nonneg lk]
  have hK : 0 < K := by linarith
  have hKxyz : K * x * y * z = x ^ 2 + y ^ 2 + z ^ 2 - li * x - lj * y - lk * z - κ := by
    linarith
  have sx : x ^ 2 = R ^ 2 := (sq_abs x).symm
  have sy : y ^ 2 ≤ R ^ 2 := by
    rw [← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg y) hyx 2
  have sz : z ^ 2 ≤ R ^ 2 := by
    rw [← sq_abs z]; exact pow_le_pow_left₀ (abs_nonneg z) hzx 2
  have ax : |li * x| ≤ |li| * R := by rw [abs_mul]
  have ay : |lj * y| ≤ |lj| * R := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hyx (abs_nonneg _)
  have az : |lk * z| ≤ |lk| * R := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hzx (abs_nonneg _)
  have lR : (|li| + |lj| + |lk|) * R ≤ (L - 1) * R :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hup : K * (R * O) ≤ 3 * R ^ 2 + L * R + K * P0 + E0 := by
    have e : K * (R * O) = |K * x * y * z| := by
      rw [show K * x * y * z = K * (x * y * z) by ring, abs_mul, abs_of_pos hK, hRO]
    rw [e, hKxyz]
    have := le_abs_self (li * x); have := neg_abs_le (li * x)
    have := le_abs_self (lj * y); have := neg_abs_le (lj * y)
    have := le_abs_self (lk * z); have := neg_abs_le (lk * z)
    have := le_abs_self κ; have := neg_abs_le κ
    have hyz : 0 ≤ y ^ 2 + z ^ 2 := by positivity
    have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
    rw [abs_le]
    constructor <;> linarith
  have hKO : K * O < 12 * R := by
    by_contra hcon
    push Not at hcon
    have h1 : R * (12 * R) ≤ R * (K * O) := mul_le_mul_of_nonneg_left hcon (by linarith)
    have h2 : K * (2 * P0) < K * (R * O) := by
      rw [← hRO]; exact mul_lt_mul_of_pos_left hbig hK
    have h3 : 3 * R ^ 2 < L * R + E0 := by linarith
    have h5a : L * R ≤ L * (R * O) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith) hO1) (by linarith)
    have h5b : E0 ≤ E0 * (R * O) := le_mul_of_one_le_right hE0 hRO1
    have h6 : 4 * (L + E0) * (R * O) ≤ K * (R * O) :=
      mul_le_mul_of_nonneg_right d4 (by linarith)
    linarith
  have hq : x * (K * y * z + li - x) = y ^ 2 + z ^ 2 - lj * y - lk * z - κ := by
    linarith
  have yO : |y| ≤ O := le_mul_of_one_le_right (abs_nonneg y) hz1
  have zO : |z| ≤ O := le_mul_of_one_le_left (abs_nonneg z) hy1
  have syO : y ^ 2 ≤ O ^ 2 := by
    rw [← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg y) yO 2
  have szO : z ^ 2 ≤ O ^ 2 := by
    rw [← sq_abs z]; exact pow_le_pow_left₀ (abs_nonneg z) zO 2
  have ayO : |lj * y| ≤ |lj| * O := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left yO (abs_nonneg _)
  have azO : |lk * z| ≤ |lk| * O := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left zO (abs_nonneg _)
  have lO : (|lj| + |lk|) * O ≤ L * O :=
    mul_le_mul_of_nonneg_right (by linarith [abs_nonneg li]) (by linarith)
  have hpart : |x * (K * y * z + li - x)| ≤ 2 * O ^ 2 + L * O + (K * P0 + E0) := by
    rw [hq, abs_le]
    have := le_abs_self (lj * y); have := neg_abs_le (lj * y)
    have := le_abs_self (lk * z); have := neg_abs_le (lk * z)
    have := le_abs_self κ; have := neg_abs_le κ
    have hyz : 0 ≤ y ^ 2 + z ^ 2 := by positivity
    have hO2 : 0 ≤ O ^ 2 := sq_nonneg O
    have hLO : 0 ≤ L * O := by positivity
    constructor <;> linarith
  have hKOK : K ≤ K * O := le_mul_of_one_le_right hK.le hO1
  have hKR : K < 12 * R := by linarith
  have k1 : (K * O) ^ 2 ≤ (12 * R) ^ 2 := pow_le_pow_left₀ (by positivity) hKO.le 2
  have k2a : K * (K * O) ≤ (12 * R) * (12 * R) :=
    mul_le_mul hKR.le hKO.le (by positivity) (by linarith)
  have k2 : L * (K * (K * O)) ≤ L * ((12 * R) * (12 * R)) :=
    mul_le_mul_of_nonneg_left k2a (by linarith)
  have k3a : K ^ 2 ≤ (12 * R) ^ 2 := pow_le_pow_left₀ hK.le hKR.le 2
  have hKE : 0 ≤ K * P0 + E0 := by positivity
  have k3 : K ^ 2 * (K * P0 + E0) ≤ (12 * R) ^ 2 * (K * P0 + E0) :=
    mul_le_mul_of_nonneg_right k3a hKE
  have hR2 : 0 < R ^ 2 := by positivity
  have k4 : (288 + 144 * L + 144 * K * P0 + 144 * E0) * R ^ 2 < K ^ 2 * R ^ 2 :=
    mul_lt_mul_of_pos_right d5 hR2
  have hfin : 2 * O ^ 2 + L * O + (K * P0 + E0) < R ^ 2 := by
    have : K ^ 2 * (2 * O ^ 2 + L * O + (K * P0 + E0)) < K ^ 2 * R ^ 2 := by
      have e1 : K ^ 2 * (2 * O ^ 2 + L * O + (K * P0 + E0)) =
          2 * (K * O) ^ 2 + L * (K * (K * O)) + K ^ 2 * (K * P0 + E0) := by ring
      rw [e1]
      nlinarith
    exact lt_of_mul_lt_mul_left this (by positivity)
  have hfin2 : R * |K * y * z + li - x| < R * R := by
    rw [hR, ← abs_mul]
    have : R ^ 2 = R * R := by ring
    rw [← hR]
    linarith
  exact lt_of_mul_lt_mul_left hfin2 (by linarith)

/-- Splitting the cubic at the coordinate `i`. -/
lemma cub_split (K a b c : ℤ) (p : Fin 3 → ℤ) (i : Fin 3) :
    ∃ j k : Fin 3, j ≠ i ∧ k ≠ i ∧ ∃ lj lk : ℤ,
      cub K a b c p = p i ^ 2 + p j ^ 2 + p k ^ 2 - K * p i * p j * p k
        - lin a b c i * p i - lj * p j - lk * p k ∧
      vieta K a b c i p i = K * p j * p k + lin a b c i - p i ∧
      |lin a b c i| + |lj| + |lk| = |a| + |b| + |c| ∧
      |p 0 * p 1 * p 2| = |p i * p j * p k| := by
  fin_cases i
  · refine ⟨1, 2, by decide, by decide, b, c, ?_, ?_, ?_, ?_⟩
    · simp only [cub, lin]; simp
    · simp [vieta, lin]
    · simp [lin]
    · rfl
  · refine ⟨0, 2, by decide, by decide, a, c, ?_, ?_, ?_, ?_⟩
    · simp only [cub, lin]; simp; ring
    · simp [vieta, lin]
    · simp [lin]; ring
    · show |p 0 * p 1 * p 2| = |p 1 * p 0 * p 2|; ring_nf
  · refine ⟨0, 1, by decide, by decide, a, b, ?_, ?_, ?_, ?_⟩
    · simp only [cub, lin]; simp; ring
    · simp [vieta, lin]
    · simp [lin]; ring
    · show |p 0 * p 1 * p 2| = |p 2 * p 0 * p 1|; ring_nf

lemma exists_max_idx (p : Fin 3 → ℤ) : ∃ i, ∀ j, |p j| ≤ |p i| := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => |p j|) Finset.univ_nonempty
  exact ⟨i, fun j => hi j (Finset.mem_univ j)⟩

/-- Sum of absolute values. -/
def meas (p : Fin 3 → ℤ) : ℤ := |p 0| + |p 1| + |p 2|

lemma meas_vieta (K a b c : ℤ) (i : Fin 3) (p : Fin 3 → ℤ) :
    meas (vieta K a b c i p) = meas p - |p i| + |vieta K a b c i p i| := by
  fin_cases i <;> simp [meas, vieta] <;> ring

/-- Bound on the value of the cubic at the seed. -/
lemma kappa_bound {K a b c : ℤ} {s : Fin 3 → ℤ} (hs : ∀ j, 1 ≤ s j) (hK : 0 ≤ K) :
    |cub K a b c s| ≤ K * (s 0 * s 1 * s 2) +
      (3 * (s 0 * s 1 * s 2) ^ 2 + (1 + |a| + |b| + |c|) * (s 0 * s 1 * s 2)) := by
  have l0 := s_le_P0 hs 0; have l1 := s_le_P0 hs 1; have l2 := s_le_P0 hs 2
  have h0 := hs 0; have h1 := hs 1; have h2 := hs 2
  set P0 := s 0 * s 1 * s 2 with hP0
  have r0 : s 0 ^ 2 ≤ P0 ^ 2 := by nlinarith
  have r1 : s 1 ^ 2 ≤ P0 ^ 2 := by nlinarith
  have r2 : s 2 ^ 2 ≤ P0 ^ 2 := by nlinarith
  have ea : |a * s 0| ≤ |a| * P0 := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < s 0)]
    exact mul_le_mul_of_nonneg_left l0 (abs_nonneg a)
  have eb : |b * s 1| ≤ |b| * P0 := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < s 1)]
    exact mul_le_mul_of_nonneg_left l1 (abs_nonneg b)
  have ec : |c * s 2| ≤ |c| * P0 := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < s 2)]
    exact mul_le_mul_of_nonneg_left l2 (abs_nonneg c)
  have hP : 0 ≤ P0 := P0_nonneg hs
  have e : cub K a b c s = s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2 - K * P0 - a * s 0 - b * s 1 - c * s 2 := by
    simp only [cub, hP0]; ring
  rw [e, abs_le]
  have := le_abs_self (a * s 0); have := neg_abs_le (a * s 0)
  have := le_abs_self (b * s 1); have := neg_abs_le (b * s 1)
  have := le_abs_self (c * s 2); have := neg_abs_le (c * s 2)
  have hsq : 0 ≤ s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2 := by positivity
  have hKP : 0 ≤ K * P0 := mul_nonneg hK hP
  constructor <;> nlinarith [abs_nonneg a, abs_nonneg b, abs_nonneg c]

/-- The integer descent. -/
theorem descent {K a b c S M : ℤ} {s c0 : Fin 3 → ℤ} (h : DescHyp K a b c S M s c0)
    (hs : Cong S M c0 s) :
    ∀ p : Fin 3 → ℤ, cub K a b c p = cub K a b c s → Cong S M c0 p →
      ∃ w : List (Fin 3), Reduced w ∧ p = act K a b c w s := by
  have hP0 : 0 ≤ s 0 * s 1 * s 2 := P0_nonneg h.pos
  have hK0 : 0 ≤ K := by
    have := h.d1
    have u1 : 0 ≤ (s 0 * s 1 * s 2) ^ 2 := sq_nonneg _
    have u2 : 0 ≤ (1 + |a| + |b| + |c|) * (s 0 * s 1 * s 2) :=
      mul_nonneg (by positivity) hP0
    linarith
  have hκ := kappa_bound (a := a) (b := b) (c := c) h.pos hK0
  suffices H : ∀ n : ℕ, ∀ p : Fin 3 → ℤ, meas p ≤ n → cub K a b c p = cub K a b c s →
      Cong S M c0 p → ∃ w : List (Fin 3), Reduced w ∧ p = act K a b c w s by
    intro p h1 h2
    exact H (meas p).toNat p (Int.self_le_toNat _) h1 h2
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro p hn hcub hcong
  have hne := cong_ne h hcong
  by_cases hsmall : |p 0 * p 1 * p 2| ≤ 2 * (s 0 * s 1 * s 2)
  · refine ⟨[], fun i hi => by simp at hi, ?_⟩
    exact caseA h hcub hne hsmall
  push Not at hsmall
  obtain ⟨i, hi⟩ := exists_max_idx p
  obtain ⟨j, k, hj, hk, lj, lk, hsplit, hvi, hlin, hprod⟩ := cub_split K a b c p i
  have hlt : |vieta K a b c i p i| < |p i| := by
    rw [hvi]
    apply caseB_num (hne j) (hne k) (hi j) (hi k) (by rw [← hprod]; exact hsmall)
      (by rw [← hsplit]; exact hcub) (L := 1 + |a| + |b| + |c|) (by linarith) hκ hP0
      (by have := sq_nonneg (s 0 * s 1 * s 2)
          have : 0 ≤ (1 + |a| + |b| + |c|) * (s 0 * s 1 * s 2) := mul_nonneg (by positivity) hP0
          linarith) h.d4 h.d5
  set q := vieta K a b c i p with hqdef
  have hmeas : meas q < meas p := by rw [hqdef, meas_vieta]; linarith
  have hm0 : 0 ≤ meas q := by simp only [meas]; positivity
  obtain ⟨w', hw', hq⟩ := ih (meas q).toNat (by omega) q (by omega)
    (by rw [hqdef, cub_vieta]; exact hcub) (cong_vieta h hcong i)
  have hp : p = vieta K a b c i q := by rw [hqdef, vieta_vieta]
  cases w' with
  | nil =>
    refine ⟨[i], fun n hn => by simp at hn, ?_⟩
    rw [hp, hq]; rfl
  | cons j' w'' =>
    by_cases hij : i = j'
    · subst hij
      refine ⟨w'', reduced_tail hw', ?_⟩
      rw [hp, hq, act_cons, vieta_vieta]
    · refine ⟨i :: j' :: w'', reduced_cons hw' (fun j0 w0 he => ?_), ?_⟩
      · simp only [List.cons.injEq] at he
        rw [← he.1]; exact hij
      · rw [hp, hq]; rfl

end SurfaceDigitLength
