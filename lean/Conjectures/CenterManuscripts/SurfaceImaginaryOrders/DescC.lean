import Mathlib
import Conjectures.CenterManuscripts.SurfaceImaginaryOrders.OK
import Conjectures.CenterManuscripts.SurfaceDigitLength.IntDesc

/-!
Complex descent (manuscript orbit25 in complex absolute value): every point of
`cub = cub(seed)` with coordinates in the maximal order `O`, in the right congruence class,
is a reduced word applied to the seed, provided explicit inequalities hold.
Port of `SurfaceDigitLength.descent` with norms.
-/

namespace SIO

open SurfaceCore

/-- Explicit hypotheses at one complex value of the parameter. -/
structure DescHypC (q : Qd) (K a b c S : ℂ) (M : ℕ) (s c0 : Fin 3 → ℂ) : Prop where
  sO : ∀ j, IsO q (s j)
  KO : IsO q K
  aO : IsO q a
  bO : IsO q b
  cO : IsO q c
  pos : ∀ j, 1 ≤ ‖s j‖
  d1 : 15 * (‖s 0‖ * ‖s 1‖ * ‖s 2‖) ^ 2 + 3 * (1 + ‖a‖ + ‖b‖ + ‖c‖) * (‖s 0‖ * ‖s 1‖ * ‖s 2‖)
    < ‖K‖
  d2 : 15 * (‖s 0‖ * ‖s 1‖ * ‖s 2‖) ^ 2 + 3 * (‖a‖ + ‖b‖) * (‖s 0‖ * ‖s 1‖ * ‖s 2‖) < ‖c‖
  d3 : 15 * (‖s 0‖ * ‖s 1‖ * ‖s 2‖) ^ 2 + 3 * ‖a‖ * (‖s 0‖ * ‖s 1‖ * ‖s 2‖) < ‖b‖
  d4 : 4 * ((1 + ‖a‖ + ‖b‖ + ‖c‖) + (3 * (‖s 0‖ * ‖s 1‖ * ‖s 2‖) ^ 2
    + (1 + ‖a‖ + ‖b‖ + ‖c‖) * (‖s 0‖ * ‖s 1‖ * ‖s 2‖))) ≤ ‖K‖
  d5 : 288 + 144 * (1 + ‖a‖ + ‖b‖ + ‖c‖) + 144 * ‖K‖ * (‖s 0‖ * ‖s 1‖ * ‖s 2‖)
    + 144 * (3 * (‖s 0‖ * ‖s 1‖ * ‖s 2‖) ^ 2 + (1 + ‖a‖ + ‖b‖ + ‖c‖) * (‖s 0‖ * ‖s 1‖ * ‖s 2‖))
    < ‖K‖ ^ 2
  Mpos : 0 < M
  cK : ODvd q S (K - 1)
  ca : ODvd q S (a - (2 * c0 0 - c0 1 * c0 2))
  cb : ODvd q S (b - (2 * c0 1 - c0 0 * c0 2))
  cc : ODvd q S (c - (2 * c0 2 - c0 0 * c0 1))
  c0O : ∀ j, IsO q (c0 j)
  c0ne : ∀ j, c0 j ≠ 0
  c0lt : ∀ j, ‖(M : ℂ) * c0 j‖ < ‖S‖

/-- The congruence class of the orbit. -/
def CongC (q : Qd) (S : ℂ) (M : ℕ) (c0 p : Fin 3 → ℂ) : Prop :=
  ∀ j, ODvd q S ((M : ℂ) * (p j - c0 j))

lemma vieta_O {q : Qd} {K a b c : ℂ} (hK : IsO q K) (ha : IsO q a) (hb : IsO q b)
    (hc : IsO q c) {p : Fin 3 → ℂ} (hp : ∀ j, IsO q (p j)) (i : Fin 3) :
    ∀ j, IsO q (vieta K a b c i p j) := by
  intro j
  unfold vieta
  split_ifs
  · exact (((hK.mul (hp 1)).mul (hp 2)).add ha).sub (hp 0)
  · exact (((hK.mul (hp 0)).mul (hp 2)).add hb).sub (hp 1)
  · exact (((hK.mul (hp 0)).mul (hp 1)).add hc).sub (hp 2)
  · exact hp j

lemma act_O {q : Qd} {K a b c : ℂ} (hK : IsO q K) (ha : IsO q a) (hb : IsO q b)
    (hc : IsO q c) {p : Fin 3 → ℂ} (hp : ∀ j, IsO q (p j)) (w : List (Fin 3)) :
    ∀ j, IsO q (act K a b c w p j) := by
  induction w with
  | nil => exact hp
  | cons i w ih => exact vieta_O hK ha hb hc ih i

section

variable {q : Qd} {K a b c S : ℂ} {M : ℕ} {s c0 : Fin 3 → ℂ}

lemma congC_vieta (h : DescHypC q K a b c S M s c0) {p : Fin 3 → ℂ} (hpO : ∀ j, IsO q (p j))
    (hp : CongC q S M c0 p) (i : Fin 3) : CongC q S M c0 (vieta K a b c i p) := by
  intro j
  by_cases hj : j = i
  · subst hj
    obtain ⟨kK, hkK, hK⟩ := h.cK
    obtain ⟨ka, hka, ha⟩ := h.ca
    obtain ⟨kb, hkb, hb⟩ := h.cb
    obtain ⟨kc, hkc, hc⟩ := h.cc
    obtain ⟨k0, hk0, h0⟩ := hp 0
    obtain ⟨k1, hk1, h1⟩ := hp 1
    obtain ⟨k2, hk2, h2⟩ := hp 2
    have hM : IsO q (M : ℂ) := IsO.natCast M
    fin_cases j
    · refine ⟨M * kK * p 1 * p 2 + M * ka + k1 * p 2 + c0 1 * k2 - k0, ?_, ?_⟩
      · exact ((((hM.mul hkK).mul (hpO 1)).mul (hpO 2)).add (hM.mul hka) |>.add
          (hk1.mul (hpO 2)) |>.add ((h.c0O 1).mul hk2)).sub hk0
      · simp [vieta]
        linear_combination (M : ℂ) * p 1 * p 2 * hK + (M : ℂ) * ha + p 2 * h1 + c0 1 * h2 - h0
    · refine ⟨M * kK * p 0 * p 2 + M * kb + k0 * p 2 + c0 0 * k2 - k1, ?_, ?_⟩
      · exact ((((hM.mul hkK).mul (hpO 0)).mul (hpO 2)).add (hM.mul hkb) |>.add
          (hk0.mul (hpO 2)) |>.add ((h.c0O 0).mul hk2)).sub hk1
      · simp [vieta]
        linear_combination (M : ℂ) * p 0 * p 2 * hK + (M : ℂ) * hb + p 2 * h0 + c0 0 * h2 - h1
    · refine ⟨M * kK * p 0 * p 1 + M * kc + k0 * p 1 + c0 0 * k1 - k2, ?_, ?_⟩
      · exact ((((hM.mul hkK).mul (hpO 0)).mul (hpO 1)).add (hM.mul hkc) |>.add
          (hk0.mul (hpO 1)) |>.add ((h.c0O 0).mul hk1)).sub hk2
      · simp [vieta]
        linear_combination (M : ℂ) * p 0 * p 1 * hK + (M : ℂ) * hc + p 1 * h0 + c0 0 * h1 - h2
  · have : vieta K a b c i p j = p j := by
      fin_cases i <;> fin_cases j <;> simp_all [vieta]
    rw [this]; exact hp j

lemma congC_ne (h : DescHypC q K a b c S M s c0) {p : Fin 3 → ℂ}
    (hp : CongC q S M c0 p) (j : Fin 3) : p j ≠ 0 := by
  intro h0
  have h1 := hp j
  rw [h0, zero_sub, mul_neg] at h1
  have hne : -((M : ℂ) * c0 j) ≠ 0 := by
    have hM : (M : ℂ) ≠ 0 := by exact_mod_cast h.Mpos.ne'
    exact neg_ne_zero.mpr (mul_ne_zero hM (h.c0ne j))
  have := h1.norm_le hne
  rw [norm_neg] at this
  linarith [h.c0lt j]

end

/-- If `‖k u‖ ≤ B < ‖k‖` and `u` is in the order then `u = 0`. -/
lemma eq_zero_of_smallC {q : Qd} {k u : ℂ} {B : ℝ} (hu : IsO q u) (h1 : ‖k * u‖ ≤ B)
    (h2 : B < ‖k‖) : u = 0 := by
  by_contra hne
  rw [norm_mul] at h1
  have := hu.one_le_norm hne
  have : ‖k‖ ≤ ‖k‖ * ‖u‖ := le_mul_of_one_le_right (norm_nonneg _) this
  linarith

lemma norm_le_prodC {x y z : ℂ} (hy : 1 ≤ ‖y‖) (hz : 1 ≤ ‖z‖) : ‖x‖ ≤ ‖x * y * z‖ := by
  rw [norm_mul, norm_mul]
  have hx := norm_nonneg x
  have h1 : ‖x‖ ≤ ‖x‖ * ‖y‖ := le_mul_of_one_le_right hx hy
  have h2 : ‖x‖ * ‖y‖ ≤ ‖x‖ * ‖y‖ * ‖z‖ :=
    le_mul_of_one_le_right (mul_nonneg hx (norm_nonneg y)) hz
  linarith

lemma s_le_P0C {s : Fin 3 → ℂ} (hs : ∀ j, 1 ≤ ‖s j‖) (j : Fin 3) :
    ‖s j‖ ≤ ‖s 0‖ * ‖s 1‖ * ‖s 2‖ := by
  have h0 := hs 0; have h1 := hs 1; have h2 := hs 2
  have a01 : ‖s 0‖ ≤ ‖s 0‖ * ‖s 1‖ := le_mul_of_one_le_right (by linarith) h1
  have a10 : ‖s 1‖ ≤ ‖s 0‖ * ‖s 1‖ := le_mul_of_one_le_left (by linarith) h0
  have a2 : ‖s 0‖ * ‖s 1‖ ≤ ‖s 0‖ * ‖s 1‖ * ‖s 2‖ :=
    le_mul_of_one_le_right (mul_nonneg (by linarith) (by linarith)) h2
  have a3 : ‖s 2‖ ≤ ‖s 0‖ * ‖s 1‖ * ‖s 2‖ := le_mul_of_one_le_left (by linarith) (by nlinarith)
  fin_cases j <;> simp <;> linarith

/-- Case A: a point with small product is the seed. -/
lemma caseAC {q : Qd} {K a b c S : ℂ} {M : ℕ} {s c0 : Fin 3 → ℂ}
    (h : DescHypC q K a b c S M s c0) {p : Fin 3 → ℂ} (hpO : ∀ j, IsO q (p j))
    (hcub : cub K a b c p = cub K a b c s) (hne : ∀ j, p j ≠ 0)
    (hsmall : ‖p 0 * p 1 * p 2‖ ≤ 2 * (‖s 0‖ * ‖s 1‖ * ‖s 2‖)) : p = s := by
  set P0 := ‖s 0‖ * ‖s 1‖ * ‖s 2‖ with hP0
  have hs0 := h.pos 0; have hs1 := h.pos 1; have hs2 := h.pos 2
  have hp1 : ∀ j, 1 ≤ ‖p j‖ := fun j => (hpO j).one_le_norm (hne j)
  have hb0 : ‖p 0‖ ≤ 2 * P0 := (norm_le_prodC (hp1 1) (hp1 2)).trans hsmall
  have hb1 : ‖p 1‖ ≤ 2 * P0 := by
    have := norm_le_prodC (x := p 1) (hp1 0) (hp1 2)
    have e : p 1 * p 0 * p 2 = p 0 * p 1 * p 2 := by ring
    rw [e] at this; linarith
  have hb2 : ‖p 2‖ ≤ 2 * P0 := by
    have := norm_le_prodC (x := p 2) (hp1 0) (hp1 1)
    have e : p 2 * p 0 * p 1 = p 0 * p 1 * p 2 := by ring
    rw [e] at this; linarith
  have l0 := s_le_P0C h.pos 0; have l1 := s_le_P0C h.pos 1; have l2 := s_le_P0C h.pos 2
  have hP1 : 1 ≤ P0 := by rw [hP0]; nlinarith
  have q0 : ‖p 0‖ ^ 2 ≤ 4 * P0 ^ 2 := by nlinarith [norm_nonneg (p 0)]
  have q1 : ‖p 1‖ ^ 2 ≤ 4 * P0 ^ 2 := by nlinarith [norm_nonneg (p 1)]
  have q2 : ‖p 2‖ ^ 2 ≤ 4 * P0 ^ 2 := by nlinarith [norm_nonneg (p 2)]
  have r0 : ‖s 0‖ ^ 2 ≤ P0 ^ 2 := by nlinarith
  have r1 : ‖s 1‖ ^ 2 ≤ P0 ^ 2 := by nlinarith
  have r2 : ‖s 2‖ ^ 2 ≤ P0 ^ 2 := by nlinarith
  have d0 : ‖p 0 - s 0‖ ≤ 3 * P0 := by have := norm_sub_le (p 0) (s 0); linarith
  have d1' : ‖p 1 - s 1‖ ≤ 3 * P0 := by have := norm_sub_le (p 1) (s 1); linarith
  have d2' : ‖p 2 - s 2‖ ≤ 3 * P0 := by have := norm_sub_le (p 2) (s 2); linarith
  have ea : ‖a * (p 0 - s 0)‖ ≤ ‖a‖ * (3 * P0) := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left d0 (norm_nonneg a)
  have eb : ‖b * (p 1 - s 1)‖ ≤ ‖b‖ * (3 * P0) := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left d1' (norm_nonneg b)
  have ec : ‖c * (p 2 - s 2)‖ ≤ ‖c‖ * (3 * P0) := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left d2' (norm_nonneg c)
  have sqp : ‖p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2‖ ≤ 12 * P0 ^ 2 := by
    have := norm_add₃_le (a := p 0 ^ 2) (b := p 1 ^ 2) (c := p 2 ^ 2)
    simp only [norm_pow] at this; linarith
  have sqs : ‖s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2‖ ≤ 3 * P0 ^ 2 := by
    have := norm_add₃_le (a := s 0 ^ 2) (b := s 1 ^ 2) (c := s 2 ^ 2)
    simp only [norm_pow] at this; linarith
  have key : K * (p 0 * p 1 * p 2 - s 0 * s 1 * s 2) = (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)
      - (s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2) - a * (p 0 - s 0) - b * (p 1 - s 1) - c * (p 2 - s 2) := by
    simp only [cub] at hcub; linear_combination -hcub
  have hPn : 0 ≤ P0 := by positivity
  have hprod : p 0 * p 1 * p 2 - s 0 * s 1 * s 2 = 0 := by
    apply eq_zero_of_smallC (k := K) (B := 15 * P0 ^ 2 + 3 * (‖a‖ + ‖b‖ + ‖c‖) * P0)
    · exact ((((hpO 0).mul (hpO 1)).mul (hpO 2)).sub (((h.sO 0).mul (h.sO 1)).mul (h.sO 2)))
    · rw [key]
      have t1 := norm_sub_le (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 - (s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2)
        - a * (p 0 - s 0) - b * (p 1 - s 1)) (c * (p 2 - s 2))
      have t2 := norm_sub_le (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 - (s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2)
        - a * (p 0 - s 0)) (b * (p 1 - s 1))
      have t3 := norm_sub_le (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 - (s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2))
        (a * (p 0 - s 0))
      have t4 := norm_sub_le (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) (s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2)
      linarith
    · have := h.d1
      have u2 : 0 ≤ (1 + ‖a‖ + ‖b‖ + ‖c‖) * P0 := mul_nonneg (by positivity) hPn
      have u3 : 0 ≤ ‖c‖ * P0 := mul_nonneg (norm_nonneg c) hPn
      have u1 : 0 ≤ P0 ^ 2 := sq_nonneg _
      linarith
  have key2 : c * (p 2 - s 2) = (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)
      - (s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2) - a * (p 0 - s 0) - b * (p 1 - s 1) := by
    have : K * (p 0 * p 1 * p 2 - s 0 * s 1 * s 2) = 0 := by rw [hprod, mul_zero]
    linear_combination key - this
  have h2 : p 2 - s 2 = 0 := by
    apply eq_zero_of_smallC (k := c) (B := 15 * P0 ^ 2 + 3 * (‖a‖ + ‖b‖) * P0)
    · exact (hpO 2).sub (h.sO 2)
    · rw [key2]
      have t2 := norm_sub_le (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 - (s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2)
        - a * (p 0 - s 0)) (b * (p 1 - s 1))
      have t3 := norm_sub_le (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 - (s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2))
        (a * (p 0 - s 0))
      have t4 := norm_sub_le (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) (s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2)
      linarith
    · exact h.d2
  have key3 : b * (p 1 - s 1) = (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)
      - (s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2) - a * (p 0 - s 0) := by
    have : c * (p 2 - s 2) = 0 := by rw [h2, mul_zero]
    linear_combination key2 - this
  have h1 : p 1 - s 1 = 0 := by
    apply eq_zero_of_smallC (k := b) (B := 15 * P0 ^ 2 + 3 * ‖a‖ * P0)
    · exact (hpO 1).sub (h.sO 1)
    · rw [key3]
      have t3 := norm_sub_le (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 - (s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2))
        (a * (p 0 - s 0))
      have t4 := norm_sub_le (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) (s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2)
      linarith
    · exact h.d3
  have e1 : p 1 = s 1 := by linear_combination h1
  have e2 : p 2 = s 2 := by linear_combination h2
  have e0 : p 0 = s 0 := by
    have hs12 : s 1 * s 2 ≠ 0 := by
      have a1 : s 1 ≠ 0 := by intro h0; rw [h0, norm_zero] at hs1; linarith
      have a2 : s 2 ≠ 0 := by intro h0; rw [h0, norm_zero] at hs2; linarith
      exact mul_ne_zero a1 a2
    have : (p 0 - s 0) * (s 1 * s 2) = 0 := by
      rw [e1, e2] at hprod; linear_combination hprod
    rcases mul_eq_zero.mp this with h0 | h0
    · linear_combination h0
    · exact absurd h0 hs12
  funext j
  fin_cases j
  · exact e0
  · exact e1
  · exact e2

/-- The numeric core of case B. -/
lemma caseB_numC {K x y z li lj lk κ : ℂ} {L P0 E0 : ℝ}
    (hy1 : 1 ≤ ‖y‖) (hz1 : 1 ≤ ‖z‖) (hyx : ‖y‖ ≤ ‖x‖) (hzx : ‖z‖ ≤ ‖x‖)
    (hbig : 2 * P0 < ‖x * y * z‖)
    (heq : x ^ 2 + y ^ 2 + z ^ 2 - K * x * y * z - li * x - lj * y - lk * z = κ)
    (hL : 1 + ‖li‖ + ‖lj‖ + ‖lk‖ ≤ L) (hκ : ‖κ‖ ≤ ‖K‖ * P0 + E0)
    (hP0 : 0 ≤ P0) (hE0 : 0 ≤ E0)
    (d4 : 4 * (L + E0) ≤ ‖K‖) (d5 : 288 + 144 * L + 144 * ‖K‖ * P0 + 144 * E0 < ‖K‖ ^ 2) :
    ‖K * y * z + li - x‖ < ‖x‖ := by
  set R := ‖x‖ with hR
  set O := ‖y‖ * ‖z‖ with hO
  set k := ‖K‖ with hk
  have hO1 : 1 ≤ O := one_le_mul_of_one_le_of_one_le hy1 hz1
  have hR1 : 1 ≤ R := le_trans hy1 hyx
  have hRO1 : 1 ≤ R * O := one_le_mul_of_one_le_of_one_le hR1 hO1
  have hRO : ‖x * y * z‖ = R * O := by rw [norm_mul, norm_mul]; ring
  have hL0 : 1 ≤ L := by linarith [norm_nonneg li, norm_nonneg lj, norm_nonneg lk]
  have hK : 0 < k := by linarith
  have hKxyz : K * x * y * z = x ^ 2 + y ^ 2 + z ^ 2 - li * x - lj * y - lk * z - κ := by
    linear_combination -heq
  have sy : ‖y‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg y) hyx 2
  have sz : ‖z‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hzx 2
  have ax : ‖li * x‖ ≤ ‖li‖ * R := by rw [norm_mul]
  have ay : ‖lj * y‖ ≤ ‖lj‖ * R := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left hyx (norm_nonneg _)
  have az : ‖lk * z‖ ≤ ‖lk‖ * R := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left hzx (norm_nonneg _)
  have lR : (‖li‖ + ‖lj‖ + ‖lk‖) * R ≤ (L - 1) * R :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have n6 : ∀ u1 u2 u3 u4 u5 u6 u7 : ℂ,
      ‖u1 + u2 + u3 - u4 - u5 - u6 - u7‖ ≤ ‖u1‖ + ‖u2‖ + ‖u3‖ + ‖u4‖ + ‖u5‖ + ‖u6‖ + ‖u7‖ := by
    intro u1 u2 u3 u4 u5 u6 u7
    have := norm_sub_le (u1 + u2 + u3 - u4 - u5 - u6) u7
    have := norm_sub_le (u1 + u2 + u3 - u4 - u5) u6
    have := norm_sub_le (u1 + u2 + u3 - u4) u5
    have := norm_sub_le (u1 + u2 + u3) u4
    have := norm_add₃_le (a := u1) (b := u2) (c := u3)
    linarith
  have hup : k * (R * O) ≤ 3 * R ^ 2 + L * R + k * P0 + E0 := by
    have e : k * (R * O) = ‖K * x * y * z‖ := by
      rw [show K * x * y * z = K * (x * y * z) by ring, norm_mul, hRO]
    rw [e, hKxyz]
    have := n6 (x ^ 2) (y ^ 2) (z ^ 2) (li * x) (lj * y) (lk * z) κ
    simp only [norm_pow] at this
    have hx2 : ‖x‖ ^ 2 = R ^ 2 := by rw [hR]
    linarith
  have hKO : k * O < 12 * R := by
    by_contra hcon
    push Not at hcon
    have h1 : R * (12 * R) ≤ R * (k * O) := mul_le_mul_of_nonneg_left hcon (by linarith)
    have h2 : k * (2 * P0) < k * (R * O) := by
      rw [← hRO]; exact mul_lt_mul_of_pos_left hbig hK
    have h5a : L * R ≤ L * (R * O) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith) hO1) (by linarith)
    have h5b : E0 ≤ E0 * (R * O) := le_mul_of_one_le_right hE0 hRO1
    have h6 : 4 * (L + E0) * (R * O) ≤ k * (R * O) :=
      mul_le_mul_of_nonneg_right d4 (by linarith)
    have h7 : R * (k * O) = k * (R * O) := by ring
    have h3 : 3 * R ^ 2 < L * R + E0 := by nlinarith
    linarith
  have hq : x * (K * y * z + li - x) = y ^ 2 + z ^ 2 - lj * y - lk * z - κ := by
    linear_combination -heq
  have yO : ‖y‖ ≤ O := le_mul_of_one_le_right (norm_nonneg y) hz1
  have zO : ‖z‖ ≤ O := le_mul_of_one_le_left (norm_nonneg z) hy1
  have syO : ‖y‖ ^ 2 ≤ O ^ 2 := pow_le_pow_left₀ (norm_nonneg y) yO 2
  have szO : ‖z‖ ^ 2 ≤ O ^ 2 := pow_le_pow_left₀ (norm_nonneg z) zO 2
  have ayO : ‖lj * y‖ ≤ ‖lj‖ * O := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left yO (norm_nonneg _)
  have azO : ‖lk * z‖ ≤ ‖lk‖ * O := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left zO (norm_nonneg _)
  have lO : (‖lj‖ + ‖lk‖) * O ≤ L * O :=
    mul_le_mul_of_nonneg_right (by linarith [norm_nonneg li]) (by linarith)
  have hpart : ‖x * (K * y * z + li - x)‖ ≤ 2 * O ^ 2 + L * O + (k * P0 + E0) := by
    rw [hq]
    have t1 := norm_sub_le (y ^ 2 + z ^ 2 - lj * y - lk * z) κ
    have t2 := norm_sub_le (y ^ 2 + z ^ 2 - lj * y) (lk * z)
    have t3 := norm_sub_le (y ^ 2 + z ^ 2) (lj * y)
    have t4 := norm_add_le (y ^ 2) (z ^ 2)
    simp only [norm_pow] at t4
    linarith
  have hKOK : k ≤ k * O := le_mul_of_one_le_right hK.le hO1
  have hKR : k < 12 * R := by linarith
  have k2a : k * (k * O) ≤ (12 * R) * (12 * R) :=
    mul_le_mul hKR.le hKO.le (by positivity) (by linarith)
  have k2 : L * (k * (k * O)) ≤ L * ((12 * R) * (12 * R)) :=
    mul_le_mul_of_nonneg_left k2a (by linarith)
  have k1 : (k * O) ^ 2 ≤ (12 * R) ^ 2 := pow_le_pow_left₀ (by positivity) hKO.le 2
  have k3a : k ^ 2 ≤ (12 * R) ^ 2 := pow_le_pow_left₀ hK.le hKR.le 2
  have hKE : 0 ≤ k * P0 + E0 := by positivity
  have k3 : k ^ 2 * (k * P0 + E0) ≤ (12 * R) ^ 2 * (k * P0 + E0) :=
    mul_le_mul_of_nonneg_right k3a hKE
  have hR2 : 0 < R ^ 2 := by positivity
  have k4 : (288 + 144 * L + 144 * k * P0 + 144 * E0) * R ^ 2 < k ^ 2 * R ^ 2 :=
    mul_lt_mul_of_pos_right d5 hR2
  have hfin : 2 * O ^ 2 + L * O + (k * P0 + E0) < R ^ 2 := by
    have : k ^ 2 * (2 * O ^ 2 + L * O + (k * P0 + E0)) < k ^ 2 * R ^ 2 := by
      have e1 : k ^ 2 * (2 * O ^ 2 + L * O + (k * P0 + E0)) =
          2 * (k * O) ^ 2 + L * (k * (k * O)) + k ^ 2 * (k * P0 + E0) := by ring
      rw [e1]
      nlinarith
    exact lt_of_mul_lt_mul_left this (by positivity)
  have hfin2 : R * ‖K * y * z + li - x‖ < R * R := by
    have e : ‖x * (K * y * z + li - x)‖ = R * ‖K * y * z + li - x‖ := by rw [norm_mul]
    have hR2 : R ^ 2 = R * R := by ring
    linarith
  exact lt_of_mul_lt_mul_left hfin2 (by linarith)

/-- Linear coefficient of coordinate `i`. -/
def linC (a b c : ℂ) (i : Fin 3) : ℂ := if i = 0 then a else if i = 1 then b else c

/-- Splitting the cubic at the coordinate `i`. -/
lemma cub_splitC (K a b c : ℂ) (p : Fin 3 → ℂ) (i : Fin 3) :
    ∃ j k : Fin 3, j ≠ i ∧ k ≠ i ∧ ∃ lj lk : ℂ,
      cub K a b c p = p i ^ 2 + p j ^ 2 + p k ^ 2 - K * p i * p j * p k
        - linC a b c i * p i - lj * p j - lk * p k ∧
      vieta K a b c i p i = K * p j * p k + linC a b c i - p i ∧
      ‖linC a b c i‖ + ‖lj‖ + ‖lk‖ = ‖a‖ + ‖b‖ + ‖c‖ ∧
      ‖p 0 * p 1 * p 2‖ = ‖p i * p j * p k‖ := by
  fin_cases i
  · refine ⟨1, 2, by decide, by decide, b, c, ?_, ?_, ?_, ?_⟩
    · simp only [cub, linC]; simp
    · simp [vieta, linC]
    · simp [linC]
    · rfl
  · refine ⟨0, 2, by decide, by decide, a, c, ?_, ?_, ?_, ?_⟩
    · simp only [cub, linC]; simp; ring
    · simp [vieta, linC]
    · simp [linC]; ring
    · show ‖p 0 * p 1 * p 2‖ = ‖p 1 * p 0 * p 2‖; ring_nf
  · refine ⟨0, 1, by decide, by decide, a, b, ?_, ?_, ?_, ?_⟩
    · simp only [cub, linC]; simp; ring
    · simp [vieta, linC]
    · simp [linC]; ring
    · show ‖p 0 * p 1 * p 2‖ = ‖p 2 * p 0 * p 1‖; ring_nf

lemma exists_max_idxC (p : Fin 3 → ℂ) : ∃ i, ∀ j, ‖p j‖ ≤ ‖p i‖ := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖p j‖) Finset.univ_nonempty
  exact ⟨i, fun j => hi j (Finset.mem_univ j)⟩

/-- Bound on the value of the cubic at the seed. -/
lemma kappa_boundC {K a b c : ℂ} {s : Fin 3 → ℂ} (hs : ∀ j, 1 ≤ ‖s j‖) :
    ‖cub K a b c s‖ ≤ ‖K‖ * (‖s 0‖ * ‖s 1‖ * ‖s 2‖) +
      (3 * (‖s 0‖ * ‖s 1‖ * ‖s 2‖) ^ 2 + (1 + ‖a‖ + ‖b‖ + ‖c‖) * (‖s 0‖ * ‖s 1‖ * ‖s 2‖)) := by
  have l0 := s_le_P0C hs 0; have l1 := s_le_P0C hs 1; have l2 := s_le_P0C hs 2
  have h0 := hs 0; have h1 := hs 1; have h2 := hs 2
  set P0 := ‖s 0‖ * ‖s 1‖ * ‖s 2‖ with hP0
  have r0 : ‖s 0‖ ^ 2 ≤ P0 ^ 2 := by nlinarith
  have r1 : ‖s 1‖ ^ 2 ≤ P0 ^ 2 := by nlinarith
  have r2 : ‖s 2‖ ^ 2 ≤ P0 ^ 2 := by nlinarith
  have ea : ‖a * s 0‖ ≤ ‖a‖ * P0 := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left l0 (norm_nonneg a)
  have eb : ‖b * s 1‖ ≤ ‖b‖ * P0 := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left l1 (norm_nonneg b)
  have ec : ‖c * s 2‖ ≤ ‖c‖ * P0 := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left l2 (norm_nonneg c)
  have hP : 0 ≤ P0 := by positivity
  have eK : ‖K * s 0 * s 1 * s 2‖ = ‖K‖ * P0 := by
    rw [hP0, norm_mul, norm_mul, norm_mul]; ring
  have e : cub K a b c s = s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2 - K * s 0 * s 1 * s 2 - a * s 0
      - b * s 1 - c * s 2 := by
    simp only [cub]
  rw [e]
  have t1 := norm_sub_le (s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2 - K * s 0 * s 1 * s 2 - a * s 0
      - b * s 1) (c * s 2)
  have t2 := norm_sub_le (s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2 - K * s 0 * s 1 * s 2 - a * s 0) (b * s 1)
  have t3 := norm_sub_le (s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2 - K * s 0 * s 1 * s 2) (a * s 0)
  have t4 := norm_sub_le (s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2) (K * s 0 * s 1 * s 2)
  have t5 := norm_add₃_le (a := s 0 ^ 2) (b := s 1 ^ 2) (c := s 2 ^ 2)
  simp only [norm_pow] at t5
  nlinarith

/-- Integer valued measure. -/
lemma meas_nat {q : Qd} {p : Fin 3 → ℂ} (hp : ∀ j, IsO q (p j)) :
    ∃ n : ℕ, Complex.normSq (p 0) + Complex.normSq (p 1) + Complex.normSq (p 2) = n := by
  obtain ⟨n0, h0⟩ := (hp 0).normSq_nat
  obtain ⟨n1, h1⟩ := (hp 1).normSq_nat
  obtain ⟨n2, h2⟩ := (hp 2).normSq_nat
  exact ⟨n0 + n1 + n2, by rw [h0, h1, h2]; push_cast; ring⟩

lemma vieta_other (K a b c : ℂ) (i j : Fin 3) (h : j ≠ i) (p : Fin 3 → ℂ) :
    vieta K a b c i p j = p j := by
  fin_cases i <;> fin_cases j <;> simp_all [vieta]

/-- The complex descent. -/
theorem descentC {q : Qd} {K a b c S : ℂ} {M : ℕ} {s c0 : Fin 3 → ℂ}
    (h : DescHypC q K a b c S M s c0) :
    ∀ p : Fin 3 → ℂ, (∀ j, IsO q (p j)) → cub K a b c p = cub K a b c s →
      CongC q S M c0 p → ∃ w : List (Fin 3), Reduced w ∧ p = act K a b c w s := by
  have hP0 : 0 ≤ ‖s 0‖ * ‖s 1‖ * ‖s 2‖ := by positivity
  have hκ := kappa_boundC (K := K) (a := a) (b := b) (c := c) h.pos
  suffices H : ∀ n : ℕ, ∀ p : Fin 3 → ℂ, (∀ j, IsO q (p j)) →
      Complex.normSq (p 0) + Complex.normSq (p 1) + Complex.normSq (p 2) = n →
      cub K a b c p = cub K a b c s →
      CongC q S M c0 p → ∃ w : List (Fin 3), Reduced w ∧ p = act K a b c w s by
    intro p hpO h1 h2
    obtain ⟨n, hn⟩ := meas_nat hpO
    exact H n p hpO hn h1 h2
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro p hpO hn hcub hcong
  have hne := congC_ne h hcong
  have hp1 : ∀ j, 1 ≤ ‖p j‖ := fun j => (hpO j).one_le_norm (hne j)
  by_cases hsmall : ‖p 0 * p 1 * p 2‖ ≤ 2 * (‖s 0‖ * ‖s 1‖ * ‖s 2‖)
  · refine ⟨[], fun i hi => by simp at hi, ?_⟩
    exact caseAC h hpO hcub hne hsmall
  push Not at hsmall
  obtain ⟨i, hi⟩ := exists_max_idxC p
  obtain ⟨j, k, hj, hk, lj, lk, hsplit, hvi, hlin, hprod⟩ := cub_splitC K a b c p i
  have hlt : ‖vieta K a b c i p i‖ < ‖p i‖ := by
    rw [hvi]
    apply caseB_numC (hp1 j) (hp1 k) (hi j) (hi k) (by rw [← hprod]; exact hsmall)
      (by rw [← hsplit]; exact hcub) (L := 1 + ‖a‖ + ‖b‖ + ‖c‖) (by linarith) hκ hP0
      (by have := sq_nonneg (‖s 0‖ * ‖s 1‖ * ‖s 2‖)
          have : 0 ≤ (1 + ‖a‖ + ‖b‖ + ‖c‖) * (‖s 0‖ * ‖s 1‖ * ‖s 2‖) :=
            mul_nonneg (by positivity) hP0
          linarith) h.d4 h.d5
  set q' := vieta K a b c i p with hqdef
  have hqO : ∀ j, IsO q (q' j) := vieta_O h.KO h.aO h.bO h.cO hpO i
  obtain ⟨m, hm⟩ := meas_nat hqO
  have hsq : Complex.normSq (q' i) < Complex.normSq (p i) := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    exact pow_lt_pow_left₀ hlt (norm_nonneg _) (by norm_num)
  have hothers : ∀ j', j' ≠ i → q' j' = p j' := fun j' hj' => vieta_other K a b c i j' hj' p
  have hmeas : (m : ℝ) < n := by
    rw [← hm, ← hn]
    fin_cases i
    · rw [hothers 1 (by decide), hothers 2 (by decide)]; simp at hsq ⊢; linarith
    · rw [hothers 0 (by decide), hothers 2 (by decide)]; simp at hsq ⊢; linarith
    · rw [hothers 0 (by decide), hothers 1 (by decide)]; simp at hsq ⊢; linarith
  have hmn : m < n := by exact_mod_cast hmeas
  obtain ⟨w', hw', hq⟩ := ih m hmn q' hqO hm
    (by rw [hqdef, SurfaceDigitLength.cub_vieta]; exact hcub) (congC_vieta h hpO hcong i)
  have hp : p = vieta K a b c i q' := by rw [hqdef, SurfaceDigitLength.vieta_vieta]
  cases w' with
  | nil =>
    refine ⟨[i], fun n hn => by simp at hn, ?_⟩
    rw [hp, hq]; rfl
  | cons j' w'' =>
    by_cases hij : i = j'
    · subst hij
      refine ⟨w'', SurfaceDigitLength.reduced_tail hw', ?_⟩
      rw [hp, hq, SurfaceDigitLength.act_cons, SurfaceDigitLength.vieta_vieta]
    · refine ⟨i :: j' :: w'', SurfaceDigitLength.reduced_cons hw' (fun j0 w0 he => ?_), ?_⟩
      · simp only [List.cons.injEq] at he
        rw [← he.1]; exact hij
      · rw [hp, hq]; rfl

end SIO
