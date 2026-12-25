import Mathlib
import Conjectures.CenterManuscripts.SurfaceImaginaryOrders.DescC

/-!
Complex forward growth: along a reduced word, the coordinate changed last dominates the two
others by the factor `‖K‖ / 2`, and grows like `(‖K‖ / 2) ^ length`.
A linear form in the coordinates with comparable coefficients is then large.
-/

namespace SIO

open SurfaceCore

/-- Hypothesis for complex forward growth. -/
structure GrowHypC (K a b c : ℂ) (s : Fin 3 → ℂ) : Prop where
  pos : ∀ j, 1 ≤ ‖s j‖
  big : 1 + ‖a‖ + ‖b‖ + ‖c‖ + ‖s 0‖ + ‖s 1‖ + ‖s 2‖ ≤ ‖K‖ / 2

lemma vieta_split (K a b c : ℂ) (i : Fin 3) : ∃ j k : Fin 3, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
    (∀ l, l = i ∨ l = j ∨ l = k) ∧ ‖linC a b c i‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ ∧
    ∀ p : Fin 3 → ℂ, vieta K a b c i p i = K * p j * p k + linC a b c i - p i := by
  fin_cases i
  · refine ⟨1, 2, by decide, by decide, by decide, by decide, ?_, fun p => by simp [vieta, linC]⟩
    simp [linC]; linarith [norm_nonneg b, norm_nonneg c]
  · refine ⟨0, 2, by decide, by decide, by decide, by decide, ?_, fun p => by simp [vieta, linC]⟩
    simp [linC]; linarith [norm_nonneg a, norm_nonneg c]
  · refine ⟨0, 1, by decide, by decide, by decide, by decide, ?_, fun p => by simp [vieta, linC]⟩
    simp [linC]; linarith [norm_nonneg a, norm_nonneg b]

lemma s_le_sum (s : Fin 3 → ℂ) (i : Fin 3) : ‖s i‖ ≤ ‖s 0‖ + ‖s 1‖ + ‖s 2‖ := by
  fin_cases i <;> simp <;> linarith [norm_nonneg (s 0), norm_nonneg (s 1), norm_nonneg (s 2)]

theorem growC {K a b c : ℂ} {s : Fin 3 → ℂ} (h : GrowHypC K a b c s) :
    ∀ (w : List (Fin 3)) (i : Fin 3), Reduced (i :: w) →
      (∀ j, 1 ≤ ‖act K a b c (i :: w) s j‖) ∧
      (∀ j, j ≠ i → ‖K‖ / 2 * ‖act K a b c (i :: w) s j‖ ≤ ‖act K a b c (i :: w) s i‖) ∧
      (‖K‖ / 2) ^ (w.length + 1) ≤ ‖act K a b c (i :: w) s i‖ := by
  set k0 := ‖K‖ / 2 with hk0
  have hbig := h.big
  have hk1 : 1 ≤ k0 := by
    have := h.pos 0; have := h.pos 1; have := h.pos 2
    linarith [norm_nonneg a, norm_nonneg b, norm_nonneg c]
  intro w
  induction w with
  | nil =>
    intro i _
    obtain ⟨j, k, hj, hk, hjk, hall, hlin, hv⟩ := vieta_split K a b c i
    simp only [List.length_nil, zero_add, pow_one]
    have e : act K a b c [i] s = vieta K a b c i s := rfl
    rw [e]
    have hsj := h.pos j; have hsk := h.pos k; have hsi := h.pos i
    have hsi' := s_le_sum s i
    have hpi : k0 * ‖s j‖ ≤ ‖vieta K a b c i s i‖ ∧ k0 * ‖s k‖ ≤ ‖vieta K a b c i s i‖ := by
      rw [hv]
      have t1 : ‖K * s j * s k‖ - ‖linC a b c i‖ - ‖s i‖ ≤ ‖K * s j * s k + linC a b c i - s i‖ := by
        have := norm_sub_le (K * s j * s k + linC a b c i - s i) (linC a b c i - s i)
        have e2 : K * s j * s k + linC a b c i - s i - (linC a b c i - s i) = K * s j * s k := by ring
        rw [e2] at this
        have := norm_sub_le (linC a b c i) (s i)
        linarith
      have t2 : ‖K * s j * s k‖ = 2 * k0 * (‖s j‖ * ‖s k‖) := by
        rw [norm_mul, norm_mul, hk0]; ring
      have t3 : ‖s j‖ ≤ ‖s j‖ * ‖s k‖ := le_mul_of_one_le_right (by linarith) hsk
      have t4 : ‖s k‖ ≤ ‖s j‖ * ‖s k‖ := le_mul_of_one_le_left (by linarith) hsj
      have t5 : 1 ≤ ‖s j‖ * ‖s k‖ := one_le_mul_of_one_le_of_one_le hsj hsk
      have t6 : ‖linC a b c i‖ + ‖s i‖ ≤ k0 := by linarith
      constructor
      · nlinarith
      · nlinarith
    have hpi1 : k0 ≤ ‖vieta K a b c i s i‖ := by nlinarith [hpi.1]
    refine ⟨fun l => ?_, fun l hl => ?_, hpi1⟩
    · rcases hall l with rfl | rfl | rfl
      · linarith
      · rw [vieta_other K a b c i l hj]; exact hsj
      · rw [vieta_other K a b c i l hk]; exact hsk
    · rcases hall l with rfl | rfl | rfl
      · exact absurd rfl hl
      · rw [vieta_other K a b c i l hj]; exact hpi.1
      · rw [vieta_other K a b c i l hk]; exact hpi.2
  | cons j' w' ih =>
    intro i hred
    have hij : i ≠ j' := by
      have := hred 0 (by simp)
      simpa using this
    obtain ⟨hr1, hr2, hr3⟩ := ih j' (SurfaceDigitLength.reduced_tail hred)
    set r := act K a b c (j' :: w') s with hr
    have e : act K a b c (i :: j' :: w') s = vieta K a b c i r := rfl
    rw [e]
    obtain ⟨j, k, hj, hk, hjk, hall, hlin, hv⟩ := vieta_split K a b c i
    have hrj := hr1 j; have hrk := hr1 k
    have hj'1 := hr1 j'
    have hri : ‖r i‖ ≤ ‖r j'‖ := by
      have := hr2 i hij
      nlinarith [norm_nonneg (r i)]
    have hprod : ‖r j'‖ ≤ ‖r j‖ * ‖r k‖ := by
      rcases hall j' with h0 | h0 | h0
      · exact absurd h0.symm hij
      · rw [← h0]; exact le_mul_of_one_le_right (by linarith) hrk
      · rw [← h0]; exact le_mul_of_one_le_left (by linarith) hrj
    have hpi : k0 * ‖r j'‖ ≤ ‖vieta K a b c i r i‖ := by
      rw [hv]
      have t1 : ‖K * r j * r k‖ - ‖linC a b c i‖ - ‖r i‖ ≤ ‖K * r j * r k + linC a b c i - r i‖ := by
        have := norm_sub_le (K * r j * r k + linC a b c i - r i) (linC a b c i - r i)
        have e2 : K * r j * r k + linC a b c i - r i - (linC a b c i - r i) = K * r j * r k := by ring
        rw [e2] at this
        have := norm_sub_le (linC a b c i) (r i)
        linarith
      have t2 : ‖K * r j * r k‖ = 2 * k0 * (‖r j‖ * ‖r k‖) := by
        rw [norm_mul, norm_mul, hk0]; ring
      have t6 : ‖linC a b c i‖ + 1 ≤ k0 := by
        have := h.pos 0; have := h.pos 1; have := h.pos 2
        linarith
      have t7 : 2 * k0 * ‖r j'‖ ≤ 2 * k0 * (‖r j‖ * ‖r k‖) :=
        mul_le_mul_of_nonneg_left hprod (by linarith)
      have t8 : ‖linC a b c i‖ ≤ ‖linC a b c i‖ * ‖r j'‖ :=
        le_mul_of_one_le_right (norm_nonneg _) hj'1
      nlinarith
    have hlen : (w'.length + 1 + 1) = (j' :: w').length + 1 := by simp
    refine ⟨fun l => ?_, fun l hl => ?_, ?_⟩
    · rcases hall l with h0 | h0 | h0
      · rw [h0]; nlinarith
      · rw [h0, vieta_other K a b c i j hj]; exact hrj
      · rw [h0, vieta_other K a b c i k hk]; exact hrk
    · rw [vieta_other K a b c i l hl]
      by_cases hlj : l = j'
      · rw [hlj]; exact hpi
      · have := hr2 l hlj
        have : ‖r l‖ ≤ ‖r j'‖ := by nlinarith [norm_nonneg (r l)]
        nlinarith
    · have : k0 ^ ((j' :: w').length + 1) = k0 * k0 ^ (w'.length + 1) := by
        simp [pow_succ]; ring
      rw [this]
      have := mul_le_mul_of_nonneg_left hr3 (by linarith : (0 : ℝ) ≤ k0)
      linarith

/-- A linear form with comparable coefficients at a point dominated by one coordinate. -/
lemma zlow (cc : Fin 3 → ℂ) (c4 : ℂ) (p : Fin 3 → ℂ) (i : Fin 3) (k0 : ℝ) (hk0 : 0 < k0)
    (hdom : ∀ l, l ≠ i → k0 * ‖p l‖ ≤ ‖p i‖) (hci : 1 / 2 ≤ ‖cc i‖)
    (hsum : 8 * (‖cc 0‖ + ‖cc 1‖ + ‖cc 2‖) ≤ k0) (hc4 : 8 * ‖c4‖ ≤ ‖p i‖) :
    ‖p i‖ / 4 ≤ ‖cc 0 * p 0 + cc 1 * p 1 + cc 2 * p 2 + c4‖ := by
  have hb : ∀ l, l ≠ i → ‖cc l * p l‖ * k0 ≤ ‖cc l‖ * ‖p i‖ := by
    intro l hl
    rw [norm_mul, mul_assoc, mul_comm (‖p l‖) k0]
    exact mul_le_mul_of_nonneg_left (hdom l hl) (norm_nonneg _)
  have hpi := norm_nonneg (p i)
  have n0 := norm_nonneg (cc 0); have n1 := norm_nonneg (cc 1); have n2 := norm_nonneg (cc 2)
  have hsum' : (‖cc 0‖ + ‖cc 1‖ + ‖cc 2‖) * ‖p i‖ ≤ k0 * ‖p i‖ / 8 := by nlinarith
  have hmain : ‖cc i * p i‖ = ‖cc i‖ * ‖p i‖ := norm_mul _ _
  have hci' : ‖p i‖ / 2 ≤ ‖cc i‖ * ‖p i‖ := by nlinarith
  fin_cases i
  · have b1 := hb 1 (by decide); have b2 := hb 2 (by decide)
    simp only [Fin.zero_eta, Fin.isValue] at *
    have t := norm_sub_le (cc 0 * p 0 + cc 1 * p 1 + cc 2 * p 2 + c4) (cc 1 * p 1 + cc 2 * p 2 + c4)
    have e : cc 0 * p 0 + cc 1 * p 1 + cc 2 * p 2 + c4 - (cc 1 * p 1 + cc 2 * p 2 + c4) = cc 0 * p 0 := by ring
    rw [e] at t
    have t2 := norm_add₃_le (a := cc 1 * p 1) (b := cc 2 * p 2) (c := c4)
    have m1 : ‖cc 1 * p 1‖ * k0 + ‖cc 2 * p 2‖ * k0 ≤ k0 * ‖p 0‖ / 8 := by nlinarith
    have m2 : (‖cc 1 * p 1‖ + ‖cc 2 * p 2‖) * k0 ≤ (‖p 0‖ / 8) * k0 := by nlinarith
    have m3 : ‖cc 1 * p 1‖ + ‖cc 2 * p 2‖ ≤ ‖p 0‖ / 8 := le_of_mul_le_mul_right m2 hk0
    linarith
  · have b0 := hb 0 (by decide); have b2 := hb 2 (by decide)
    simp only [Fin.mk_one, Fin.isValue] at *
    have t := norm_sub_le (cc 0 * p 0 + cc 1 * p 1 + cc 2 * p 2 + c4) (cc 0 * p 0 + cc 2 * p 2 + c4)
    have e : cc 0 * p 0 + cc 1 * p 1 + cc 2 * p 2 + c4 - (cc 0 * p 0 + cc 2 * p 2 + c4) = cc 1 * p 1 := by ring
    rw [e] at t
    have t2 := norm_add₃_le (a := cc 0 * p 0) (b := cc 2 * p 2) (c := c4)
    have m2 : (‖cc 0 * p 0‖ + ‖cc 2 * p 2‖) * k0 ≤ (‖p 1‖ / 8) * k0 := by nlinarith
    have m3 : ‖cc 0 * p 0‖ + ‖cc 2 * p 2‖ ≤ ‖p 1‖ / 8 := le_of_mul_le_mul_right m2 hk0
    linarith
  · have b0 := hb 0 (by decide); have b1 := hb 1 (by decide)
    simp only [Fin.reduceFinMk, Fin.isValue] at *
    have t := norm_sub_le (cc 0 * p 0 + cc 1 * p 1 + cc 2 * p 2 + c4) (cc 0 * p 0 + cc 1 * p 1 + c4)
    have e : cc 0 * p 0 + cc 1 * p 1 + cc 2 * p 2 + c4 - (cc 0 * p 0 + cc 1 * p 1 + c4) = cc 2 * p 2 := by ring
    rw [e] at t
    have t2 := norm_add₃_le (a := cc 0 * p 0) (b := cc 1 * p 1) (c := c4)
    have m2 : (‖cc 0 * p 0‖ + ‖cc 1 * p 1‖) * k0 ≤ (‖p 2‖ / 8) * k0 := by nlinarith
    have m3 : ‖cc 0 * p 0‖ + ‖cc 1 * p 1‖ ≤ ‖p 2‖ / 8 := le_of_mul_le_mul_right m2 hk0
    linarith

end SIO
