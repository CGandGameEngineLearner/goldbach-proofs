import Conjectures.TriangleLogSaving.Ra01.Moments

/-! An exponential majorant for the row factors, followed by a
quadratic majorant for the exponential on the integer cut range.
Both checks are integer inequalities. -/

namespace RAOne
open Finset Ra05Graph

def scale : ℕ := 1000000
lemma scale_pos : 0 < scale := by decide

structure Box where
  a : ℕ
  r : ℕ
  y : ℕ
  h : ℕ
  q₀ : ℕ
  q₁ : ℕ
  q₂ : ℕ

namespace Box

variable (P : Box)

def scaleAt (U : ℕ) : ℕ := P.r ^ P.h * scale ^ (U - P.h)
def top (k s U : ℕ) : ℕ := P.a ^ k * P.y ^ s * P.scaleAt U
def bot (k s U : ℕ) : ℕ := scale ^ (k + s) * scale ^ U * scale

def rowsOK (m : ℕ) : Bool :=
  decide (scale ≤ P.a) && decide (m.factorial * scale ^ m ≤ P.y ^ m) &&
    allFinAux (fun d => decide (d.factorial ^ 2 * (scale * scale ^ d) ^ d ≤
      (P.a * P.r ^ d) ^ d)) (m + 1)

def quadOK (U : ℕ) : Bool :=
  allFinAux (fun x => decide
    (P.r ^ x * scale ^ (U - x) * scale + P.scaleAt U * P.q₁ * x ≤
      P.scaleAt U * (P.q₀ + P.q₂ * x ^ 2))) (U + 1)

variable {m U k s n : ℕ}

lemma roots (hm : 1 ≤ m) (h : P.rowsOK m = true) :
    rootFac m ≤ (P.y : ℝ) / scale ∧
    ∀ d ≤ m, rootFac d ^ 2 ≤ ((P.a:ℝ) / scale) * ((P.r:ℝ) / scale) ^ d := by
  have hb : (0:ℝ) < scale := by exact_mod_cast scale_pos
  simp only [rowsOK, Bool.and_eq_true, decide_eq_true_eq] at h
  constructor
  · apply le_of_pow_le_pow_left₀ (n:=m) (by omega) (by positivity)
    rw [rootFac_pow hm, div_pow, le_div_iff₀ (by positivity)]
    exact_mod_cast h.1.2
  intro d hd
  by_cases hd0 : d = 0
  · subst d
    simp only [pow_zero, mul_one, rootFac, Nat.cast_zero, div_zero, Real.rpow_zero, one_pow]
    rw [one_le_div hb]
    exact_mod_cast h.1.1
  have hd' := of_decide_eq_true (allFinAux_sound h.2 d (by omega))
  apply le_of_pow_le_pow_left₀ hd0 (by positivity)
  rw [pow_right_comm, rootFac_pow (by omega), div_pow, div_mul_div_comm, div_pow,
    le_div_iff₀ (by positivity)]
  exact_mod_cast hd'

lemma mul_scale {a d b t : ℝ} {N : ℕ} (hb : 0 < b)
    (ht : t ≤ (a / b) ^ k * (d / b) ^ s * ((N:ℝ) / b) ^ m)
    (hm : m ≤ U) :
    t * (b ^ (k+s) * b ^ U * b) ≤
      (a ^ k * d ^ s) * ((N:ℝ) ^ m * b ^ (U-m) * b) := by
  refine (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ b ^ (k+s) * b ^ U * b)).trans_eq ?_
  have he : b ^ U = b ^ m * b ^ (U-m) := by rw [← pow_add, Nat.add_sub_of_le hm]
  rw [he, pow_add, div_pow, div_pow, div_pow]
  field_simp

lemma leaf_bound (G : Fin n → Fin n → Bool) (u : Ports k s ≃ Fin m)
    (hm : 1 ≤ m) (hr : P.rowsOK m = true) (hq : P.quadOK U = true)
    {C : Finset (Fin n)} (hc : C.card = k) (hu : crossCount G C ≤ U)
    (c : Fin k ≃ ↥C) (f : Fin m ≃ Outside C) :
    (solutions (entries G u c f)).card * bot k s U + P.top k s U * P.q₁ * crossCount G C ≤
      P.top k s U * (P.q₀ + P.q₂ * crossCount G C ^ 2) := by
  obtain ⟨hy,hr'⟩ := P.roots hm hr
  have h := exponential_bound G u c f hm hc (by positivity) (by positivity) hy hr'
  have hb : (0:ℝ) < scale := by exact_mod_cast scale_pos
  have h1 := mul_scale hb h hu
  have h2 : (solutions (entries G u c f)).card * bot k s U ≤
      (P.a ^ k * P.y ^ s) * (P.r ^ crossCount G C * scale ^ (U-crossCount G C) * scale) := by
    unfold bot
    exact_mod_cast h1
  have h3 := of_decide_eq_true (allFinAux_sound hq (crossCount G C) (by omega))
  have h4 := Nat.mul_le_mul_left (P.a ^ k * P.y ^ s) h3
  rw [Nat.mul_add, ← Nat.mul_assoc _ (P.scaleAt U), ← Nat.mul_assoc _ (P.scaleAt U * P.q₁),
    ← Nat.mul_assoc _ (P.scaleAt U)] at h4
  exact (Nat.add_le_add_right h2 _).trans h4

end Box
end RAOne
