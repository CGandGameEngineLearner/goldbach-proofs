import Mathlib

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Pure signature-only interfaces for `Pas/Span/Stride.lean` and `Pas/Radio/Basic.lean`.
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Zero theorems, zero lemmas, zero global instances, and zero proof bodies declared here.
-/

noncomputable section

namespace Conjectures.Bsd.UpperPasCollisionV1.Pas

/-- Elementary slot-width data matching `OAI/NumberTheory/RankCircuits/Pas/Span/Stride.lean`. -/
structure SpanSlot where
  a : ℝ
  b : ℝ
  t : ℝ
  a_pos : 0 < a
  lt : a < b
  t_pos : 0 < t
  b_le : b ≤ 2 * a

/-- Horizontal reciprocal measure `t * (a⁻¹ - b⁻¹)` (`Slot.nu`). -/
def SpanSlot.nu (s : SpanSlot) : ℝ := s.t * (s.a⁻¹ - s.b⁻¹)

/-- Logarithmic width `log (b / a)` (`Slot.ell`). -/
def SpanSlot.ell (s : SpanSlot) : ℝ := Real.log (s.b / s.a)

/-- Reciprocal fraction `T.nu / H.nu` (`Pas.spanFrac`). -/
def spanFrac (T H : SpanSlot) : ℝ := T.nu / H.nu

/-- Public task 1 (`Pas/Span/Stride.lean`): elementary `Fin n` stride maximum
interval selection lemma, `spanFrac` telescoping identity, and `seek_bar`
difference lower bound. -/
def PasSpanStride : Prop :=
  (∀ (f : ℝ → ℝ) (a b w : ℝ) (n : ℕ),
    0 < w → a + w ≤ b → f a ≤ f b → 0 < n → b - a ≤ (n : ℝ) * w →
    ∃ l r : ℝ, a ≤ l ∧ r ≤ b ∧ w ≤ r - l ∧ r - l ≤ 2 * w ∧ f l ≤ f r) ∧
  (∀ (H : SpanSlot) (l r : ℝ) (hal : H.a ≤ l) (hlr : l < r) (hrb : r ≤ H.b),
    let nuOn := fun u : ℝ => H.t * (H.a⁻¹ - u⁻¹)
    let T : SpanSlot := ⟨l, r, H.t, H.a_pos.trans_le hal, hlr, H.t_pos,
      by linarith [H.b_le, hal, hrb]⟩
    spanFrac T H = nuOn r / H.nu - nuOn l / H.nu) ∧
  (∀ (f : ℝ → ℝ) (H : SpanSlot) (n : ℕ),
    0 < n → H.b - H.a ≤ (n : ℝ) * (H.a * H.ell / 2) →
    ∃ l r : ℝ, H.a ≤ l ∧ r ≤ H.b ∧
      H.a * H.ell / 2 ≤ r - l ∧ r - l ≤ H.a * H.ell ∧
      (H.t * (l⁻¹ - r⁻¹)) / H.nu * (f H.b - f H.a) ≤ f r - f l)

/-- Ringing unit-circle predicate (`OAI/NumberTheory/RankCircuits/Pas/Radio/Basic.lean`). -/
def Ringing {V S I Q : Type*} (u : V → S → I → Q → ℂ) : Prop :=
  ∀ v σ i q, ‖u v σ i q‖ = 1

/-- Public task 2 (`Pas/Radio/Basic.lean`): `Ringing` subgroup closure
(`1`, `*`, `⁻¹`, cancellation), multiplicative homomorphism `tuner`,
and induced action commutation (`play_comm`, `play_inv`, `gun_comm`). -/
def PasRadioRinging : Prop :=
  (∀ {V S I Q : Type*} (u w : V → S → I → Q → ℂ),
    Ringing (V := V) (S := S) (I := I) (Q := Q) (fun _ _ _ _ => (1 : ℂ)) ∧
    (Ringing u → Ringing w → Ringing (fun v σ i q => u v σ i q * w v σ i q)) ∧
    (Ringing u → Ringing (fun v σ i q => (u v σ i q)⁻¹)) ∧
    (Ringing u → (fun v σ i q => u v σ i q * (u v σ i q)⁻¹) = fun _ _ _ _ => (1 : ℂ))) ∧
  (∀ {R A : Type*} [CommGroup R] [Group A] (play : R →* A) (u w : R),
    Commute (play u) (play w) ∧ play u⁻¹ = (play u)⁻¹)

end Conjectures.Bsd.UpperPasCollisionV1.Pas
