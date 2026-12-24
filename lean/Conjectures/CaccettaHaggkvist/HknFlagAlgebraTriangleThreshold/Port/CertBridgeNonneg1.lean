import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold.Port.CertBridgeNonneg
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
MIT License

Copyright (c) 2026 Anders Houlberg
Copyright (c) 2026 Chucheng Xiang

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Source: Houlberg–Xiang v1.0.1, commit 8e45dce68bef02c196f1c9ee8a7b311cd7a301df.
https://github.com/joangorting/ainders-caccetta-haggkvist-96a-palomar
Basis/certificate adaptations attributed to Chucheng Xiang, CC-BY-4.0:
https://github.com/xccElephant/caccetta-haggkvist-f6
commit 9e7d378a9abc53816c71663adf40506f0a810d36.
https://creativecommons.org/licenses/by/4.0/ . No endorsement.
Full provenance and port modification disclosure in the entry theorem.
-/

namespace HknPort.CH96a

open scoped BigOperators
open HknPort.CH96a.CertData

section SinkAndConePerms

variable {X : Type*} [Fintype X]

 
theorem sink_sum_nonneg_at {k : ℕ} (m d : ℕ) (hm : Fintype.card X = m)
    (E : X → X → Prop) [DecidableRel E]
    (hE : ∀ u v, E u v → ¬ E v u)
    (h3 : ∀ u v w, E u v → E v w → ¬ E w u)
    (hreg : ∀ x : X, (Finset.univ.filter (fun y => E x y)).card = d)
    (hext : ∀ Y : Finset X, Y.Nonempty → ∃ x ∈ Y, m * (Y.filter (fun y => E x y)).card ≤ d * Y.card)
    (θ : Fin (k + 1) → X) (s0 : Fin (k + 1))
    (hsink : ∀ r : Fin (k + 1), r ≠ s0 → E (θ r) (θ s0)) :
    0 ≤ ∑ y : X,
      ((if isS2 E θ y then (m : ℤ) else 0) - (if ¬ isF0 E θ y then (d : ℤ) else 0)) := by
  let σ := Equiv.swap (0 : Fin (k + 1)) s0
  let θ' : Fin (k + 1) → X := fun r => θ (σ r)
  have hsink' : ∀ r : Fin (k + 1), r ≠ 0 → E (θ' r) (θ' 0) := by
    intro r hr
    have hσ0 : σ 0 = s0 := Equiv.swap_apply_left 0 s0
    have hσr : σ r ≠ s0 := fun heq => hr (σ.injective (heq.trans hσ0.symm))
    simp only [θ', hσ0]
    exact hsink (σ r) hσr
  have hF0 : ∀ y, isF0 E θ' y ↔ isF0 E θ y := fun y =>
    ⟨fun h r => by simpa [θ'] using h (σ.symm r), fun h r => h (σ r)⟩
  have hS2 : ∀ y, isS2 E θ' y ↔ isS2 E θ y := fun y => by
    unfold isS2
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun r => by simpa [θ'] using h1 (σ.symm r), fun hf => h2 ((hF0 y).mpr hf)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun r => h1 (σ r), fun hf => h2 ((hF0 y).mp hf)⟩
  have hcongr :
      (∑ y : X, ((if isS2 E θ' y then (m : ℤ) else 0) - (if ¬ isF0 E θ' y then (d : ℤ) else 0))) =
      (∑ y : X, ((if isS2 E θ y then (m : ℤ) else 0) - (if ¬ isF0 E θ y then (d : ℤ) else 0))) := by
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [hS2 y, hF0 y]
  rw [← hcongr]
  exact sink_sum_nonneg m d hm E hE h3 hreg hext θ' hsink'

 
theorem css_cone_sum_nonneg_at [DecidableEq X] {k : ℕ} (m d : ℕ) (hm : Fintype.card X = m)
    (E : X → X → Prop) [DecidableRel E]
    (hE : ∀ u v, E u v → ¬ E v u)
    (h3 : ∀ u v w, E u v → E v w → ¬ E w u)
    (hreg : ∀ x : X, (Finset.univ.filter (fun y => E x y)).card = d)
    (θ : Fin (k + 1) → X) (s0 : Fin (k + 1))
    (hsink : ∀ r : Fin (k + 1), r ≠ s0 → E (θ r) (θ s0))
    (p w μ : ℕ) (hamgm : μ * μ ≤ 4 * p * w) :
    0 ≤ ∑ a : X, ∑ b : X,
      ((p : ℤ) * (m : ℤ) +
       (if isF0 E θ a ∧ isF0 E θ b ∧ ¬ E a b ∧ ¬ E b a then (w : ℤ) * (m : ℤ) else 0) +
       (μ : ℤ) * ((if isS2 E θ a then (m : ℤ) else 0) - (d : ℤ))) := by
  let σ := Equiv.swap (0 : Fin (k + 1)) s0
  let θ' : Fin (k + 1) → X := fun r => θ (σ r)
  have hsink' : ∀ r : Fin (k + 1), r ≠ 0 → E (θ' r) (θ' 0) := by
    intro r hr
    have hσ0 : σ 0 = s0 := Equiv.swap_apply_left 0 s0
    have hσr : σ r ≠ s0 := fun heq => hr (σ.injective (heq.trans hσ0.symm))
    simp only [θ', hσ0]
    exact hsink (σ r) hσr
  have hF0 : ∀ y, isF0 E θ' y ↔ isF0 E θ y := fun y =>
    ⟨fun h r => by simpa [θ'] using h (σ.symm r), fun h r => h (σ r)⟩
  have hS2 : ∀ y, isS2 E θ' y ↔ isS2 E θ y := fun y => by
    unfold isS2
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun r => by simpa [θ'] using h1 (σ.symm r), fun hf => h2 ((hF0 y).mpr hf)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun r => h1 (σ r), fun hf => h2 ((hF0 y).mp hf)⟩
  have hcongr :
      (∑ a : X, ∑ b : X,
        ((p : ℤ) * (m : ℤ) +
         (if isF0 E θ' a ∧ isF0 E θ' b ∧ ¬ E a b ∧ ¬ E b a then (w : ℤ) * (m : ℤ) else 0) +
         (μ : ℤ) * ((if isS2 E θ' a then (m : ℤ) else 0) - (d : ℤ)))) =
      (∑ a : X, ∑ b : X,
        ((p : ℤ) * (m : ℤ) +
         (if isF0 E θ a ∧ isF0 E θ b ∧ ¬ E a b ∧ ¬ E b a then (w : ℤ) * (m : ℤ) else 0) +
         (μ : ℤ) * ((if isS2 E θ a then (m : ℤ) else 0) - (d : ℤ)))) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [hS2 a, hF0 a, hF0 b]
  rw [← hcongr]
  exact css_cone_sum_nonneg m d hm E hE h3 hreg θ' hsink' p w μ hamgm

omit [Fintype X] in
 
theorem sinkWeight_eq_2 (m d : ℕ) (E : X → X → Prop) [DecidableRel E] (u v y : X) :
    sinkWeight m d (decide (E y u) || decide (E y v)) (decide (E u y) && decide (E v y)) =
      (if isS2 E ![u, v] y then (m : ℤ) else 0) - (if ¬ isF0 E ![u, v] y then (d : ℤ) else 0) := by
  unfold sinkWeight isS2 isF0
  have h1 : (∀ r : Fin 2, E (![u, v] r) y) ↔ (E u y ∧ E v y) := by
    constructor
    · intro h; exact ⟨h 0, h 1⟩
    · rintro ⟨h0, h1⟩ r; fin_cases r <;> assumption
  have h2 : (∀ r : Fin 2, ¬ E y (![u, v] r)) ↔ (¬ E y u ∧ ¬ E y v) := by
    constructor
    · intro h; exact ⟨h 0, h 1⟩
    · rintro ⟨h0, h1⟩ r; fin_cases r <;> assumption
  simp only [h1, h2]
  by_cases hyu : E y u <;> by_cases hyv : E y v <;> by_cases huy : E u y <;> by_cases hvy : E v y <;> simp [hyu, hyv, huy, hvy]

omit [Fintype X] in
theorem sinkWeight_eq_3 (m d : ℕ) (E : X → X → Prop) [DecidableRel E] (u0 u1 u2 y : X) :
    sinkWeight m d (decide (E y u0) || decide (E y u1) || decide (E y u2))
      (decide (E u0 y) && decide (E u1 y) && decide (E u2 y)) =
      (if isS2 E ![u0, u1, u2] y then (m : ℤ) else 0) - (if ¬ isF0 E ![u0, u1, u2] y then (d : ℤ) else 0) := by
  unfold sinkWeight isS2 isF0
  have h1 : (∀ r : Fin 3, E (![u0, u1, u2] r) y) ↔ (E u0 y ∧ E u1 y ∧ E u2 y) := by
    constructor
    · intro h; exact ⟨h 0, h 1, h 2⟩
    · rintro ⟨h0, h1, h2⟩ r; fin_cases r <;> assumption
  have h2 : (∀ r : Fin 3, ¬ E y (![u0, u1, u2] r)) ↔ (¬ E y u0 ∧ ¬ E y u1 ∧ ¬ E y u2) := by
    constructor
    · intro h; exact ⟨h 0, h 1, h 2⟩
    · rintro ⟨h0, h1, h2⟩ r; fin_cases r <;> assumption
  simp only [h1, h2]
  by_cases a0 : E y u0 <;> by_cases a1 : E y u1 <;> by_cases a2 : E y u2 <;>
  by_cases b0 : E u0 y <;> by_cases b1 : E u1 y <;> by_cases b2 : E u2 y <;>
  simp [a0, a1, a2, b0, b1, b2]

omit [Fintype X] in
theorem sinkWeight_eq_4 (m d : ℕ) (E : X → X → Prop) [DecidableRel E] (u0 u1 u2 u3 y : X) :
    sinkWeight m d (decide (E y u0) || decide (E y u1) || decide (E y u2) || decide (E y u3))
      (decide (E u0 y) && decide (E u1 y) && decide (E u2 y) && decide (E u3 y)) =
      (if isS2 E ![u0, u1, u2, u3] y then (m : ℤ) else 0) - (if ¬ isF0 E ![u0, u1, u2, u3] y then (d : ℤ) else 0) := by
  unfold sinkWeight isS2 isF0
  have h1 : (∀ r : Fin 4, E (![u0, u1, u2, u3] r) y) ↔ (E u0 y ∧ E u1 y ∧ E u2 y ∧ E u3 y) := by
    constructor
    · intro h; exact ⟨h 0, h 1, h 2, h 3⟩
    · rintro ⟨h0, h1, h2, h3⟩ r; fin_cases r <;> assumption
  have h2 : (∀ r : Fin 4, ¬ E y (![u0, u1, u2, u3] r)) ↔ (¬ E y u0 ∧ ¬ E y u1 ∧ ¬ E y u2 ∧ ¬ E y u3) := by
    constructor
    · intro h; exact ⟨h 0, h 1, h 2, h 3⟩
    · rintro ⟨h0, h1, h2, h3⟩ r; fin_cases r <;> assumption
  simp only [h1, h2]
  by_cases a0 : E y u0 <;> by_cases a1 : E y u1 <;> by_cases a2 : E y u2 <;> by_cases a3 : E y u3 <;>
  by_cases b0 : E u0 y <;> by_cases b1 : E u1 y <;> by_cases b2 : E u2 y <;> by_cases b3 : E u3 y <;>
  simp [a0, a1, a2, a3, b0, b1, b2, b3]

omit [Fintype X] in
theorem sinkWeight_eq_5 (m d : ℕ) (E : X → X → Prop) [DecidableRel E] (u0 u1 u2 u3 u4 y : X) :
    sinkWeight m d
      (decide (E y u0) || decide (E y u1) || decide (E y u2) || decide (E y u3) || decide (E y u4))
      (decide (E u0 y) && decide (E u1 y) && decide (E u2 y) && decide (E u3 y) && decide (E u4 y)) =
      (if isS2 E ![u0, u1, u2, u3, u4] y then (m : ℤ) else 0) - (if ¬ isF0 E ![u0, u1, u2, u3, u4] y then (d : ℤ) else 0) := by
  unfold sinkWeight isS2 isF0
  have h1 : (∀ r : Fin 5, E (![u0, u1, u2, u3, u4] r) y) ↔ (E u0 y ∧ E u1 y ∧ E u2 y ∧ E u3 y ∧ E u4 y) := by
    constructor
    · intro h; exact ⟨h 0, h 1, h 2, h 3, h 4⟩
    · rintro ⟨h0, h1, h2, h3, h4⟩ r; fin_cases r <;> assumption
  have h2 : (∀ r : Fin 5, ¬ E y (![u0, u1, u2, u3, u4] r)) ↔ (¬ E y u0 ∧ ¬ E y u1 ∧ ¬ E y u2 ∧ ¬ E y u3 ∧ ¬ E y u4) := by
    constructor
    · intro h; exact ⟨h 0, h 1, h 2, h 3, h 4⟩
    · rintro ⟨h0, h1, h2, h3, h4⟩ r; fin_cases r <;> assumption
  simp only [h1, h2]
  have hI : (decide (E y u0) || decide (E y u1) || decide (E y u2) || decide (E y u3) || decide (E y u4)) =
      !decide (¬ E y u0 ∧ ¬ E y u1 ∧ ¬ E y u2 ∧ ¬ E y u3 ∧ ¬ E y u4) := by
    by_cases a0 : E y u0 <;> by_cases a1 : E y u1 <;> by_cases a2 : E y u2 <;>
    by_cases a3 : E y u3 <;> by_cases a4 : E y u4 <;> simp [a0, a1, a2, a3, a4]
  have hO : (decide (E u0 y) && decide (E u1 y) && decide (E u2 y) && decide (E u3 y) && decide (E u4 y)) =
      decide (E u0 y ∧ E u1 y ∧ E u2 y ∧ E u3 y ∧ E u4 y) := by
    by_cases b0 : E u0 y <;> by_cases b1 : E u1 y <;> by_cases b2 : E u2 y <;>
    by_cases b3 : E u3 y <;> by_cases b4 : E u4 y <;> simp [b0, b1, b2, b3, b4]
  rw [hI, hO]
  by_cases hA : ¬ E y u0 ∧ ¬ E y u1 ∧ ¬ E y u2 ∧ ¬ E y u3 ∧ ¬ E y u4 <;>
  by_cases hB : E u0 y ∧ E u1 y ∧ E u2 y ∧ E u3 y ∧ E u4 y <;>
  simp [hA, hB]

end SinkAndConePerms

section Pieces3456

variable {X : Type*} [Fintype X]

 
def eIdx03 : Fin 6 ≃ (Fin 0 ⊕ Fin 3) ⊕ (Fin 3 ⊕ Fin 0) where
  toFun
    | 0 => Sum.inl (Sum.inr 0)
    | 1 => Sum.inl (Sum.inr 1)
    | 2 => Sum.inl (Sum.inr 2)
    | 3 => Sum.inr (Sum.inl 0)
    | 4 => Sum.inr (Sum.inl 1)
    | 5 => Sum.inr (Sum.inl 2)
  invFun
    | Sum.inl (Sum.inl i) => Fin.elim0 i
    | Sum.inl (Sum.inr 0) => 0
    | Sum.inl (Sum.inr 1) => 1
    | Sum.inl (Sum.inr 2) => 2
    | Sum.inr (Sum.inl 0) => 3
    | Sum.inr (Sum.inl 1) => 4
    | Sum.inr (Sum.inl 2) => 5
    | Sum.inr (Sum.inr i) => Fin.elim0 i
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by rcases x with (i | i) | (i | i) <;> first | exact Fin.elim0 i | (fin_cases i <;> rfl)

def eIdx22 : Fin 6 ≃ (Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 0) where
  toFun
    | 0 => Sum.inl (Sum.inl 0)
    | 1 => Sum.inl (Sum.inl 1)
    | 2 => Sum.inl (Sum.inr 0)
    | 3 => Sum.inl (Sum.inr 1)
    | 4 => Sum.inr (Sum.inl 0)
    | 5 => Sum.inr (Sum.inl 1)
  invFun
    | Sum.inl (Sum.inl 0) => 0
    | Sum.inl (Sum.inl 1) => 1
    | Sum.inl (Sum.inr 0) => 2
    | Sum.inl (Sum.inr 1) => 3
    | Sum.inr (Sum.inl 0) => 4
    | Sum.inr (Sum.inl 1) => 5
    | Sum.inr (Sum.inr i) => Fin.elim0 i
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by rcases x with (i | i) | (i | i) <;> first | exact Fin.elim0 i | (fin_cases i <;> rfl)

def eIdx31 : Fin 6 ≃ (Fin 3 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1) where
  toFun
    | 0 => Sum.inl (Sum.inl 0)
    | 1 => Sum.inl (Sum.inl 1)
    | 2 => Sum.inl (Sum.inl 2)
    | 3 => Sum.inl (Sum.inr 0)
    | 4 => Sum.inr (Sum.inl 0)
    | 5 => Sum.inr (Sum.inr 0)
  invFun
    | Sum.inl (Sum.inl 0) => 0
    | Sum.inl (Sum.inl 1) => 1
    | Sum.inl (Sum.inl 2) => 2
    | Sum.inl (Sum.inr 0) => 3
    | Sum.inr (Sum.inl 0) => 4
    | Sum.inr (Sum.inr 0) => 5
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by rcases x with (i | i) | (i | i) <;> fin_cases i <;> rfl

def eIdx41 : Fin 6 ≃ (Fin 4 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 0) where
  toFun
    | 0 => Sum.inl (Sum.inl 0)
    | 1 => Sum.inl (Sum.inl 1)
    | 2 => Sum.inl (Sum.inl 2)
    | 3 => Sum.inl (Sum.inl 3)
    | 4 => Sum.inl (Sum.inr 0)
    | 5 => Sum.inr (Sum.inl 0)
  invFun
    | Sum.inl (Sum.inl 0) => 0
    | Sum.inl (Sum.inl 1) => 1
    | Sum.inl (Sum.inl 2) => 2
    | Sum.inl (Sum.inl 3) => 3
    | Sum.inl (Sum.inr 0) => 4
    | Sum.inr (Sum.inl 0) => 5
    | Sum.inr (Sum.inr i) => Fin.elim0 i
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by rcases x with (i | i) | (i | i) <;> first | exact Fin.elim0 i | (fin_cases i <;> rfl)

 
def relTrit (E : X → X → Prop) [DecidableRel E] (a b : X) : Nat :=
  pairTrit (decide (E a b)) (decide (E b a))

omit [Fintype X] in
theorem ofRel_pullback_trit (E : X → X → Prop) [DecidableRel E] (φ : Fin 6 → X) (a b : Fin 6) :
    (G6.ofRel (pullback E φ)).trit a.val b.val = relTrit E (φ a) (φ b) := by
  simp only [G6.trit, relTrit]
  have h1 : (G6.ofRel (pullback E φ)).edge a.val b.val = decide (E (φ a) (φ b)) :=
    G6.toRel_ofRel (pullback E φ) a b
  have h2 : (G6.ofRel (pullback E φ)).edge b.val a.val = decide (E (φ b) (φ a)) :=
    G6.toRel_ofRel (pullback E φ) b a
  rw [h1, h2]

def relCode3 (E : X → X → Prop) [DecidableRel E] (a b c : X) : Nat :=
  relTrit E a b + 3 * (relTrit E a c + 3 * relTrit E b c)

def relCode4 (E : X → X → Prop) [DecidableRel E] (a b c d : X) : Nat :=
  relTrit E a b + 3 * (relTrit E a c + 3 * (relTrit E a d + 3 * (relTrit E b c + 3 * (relTrit E b d + 3 * relTrit E c d))))

def relCode4_2 (E : X → X → Prop) [DecidableRel E] (r0 r1 a b : X) : Nat :=
  relTrit E r0 a + 3 * (relTrit E r0 b + 3 * (relTrit E r1 a + 3 * (relTrit E r1 b + 3 * relTrit E a b)))

def relCode4_3 (E : X → X → Prop) [DecidableRel E] (r0 r1 r2 a : X) : Nat :=
  relTrit E r0 a + 3 * (relTrit E r1 a + 3 * relTrit E r2 a)

def relCode5_4 (E : X → X → Prop) [DecidableRel E] (r0 r1 r2 r3 a : X) : Nat :=
  relTrit E r0 a + 3 * (relTrit E r1 a + 3 * (relTrit E r2 a + 3 * relTrit E r3 a))

omit [Fintype X] in
theorem ofRel_pullback_code3 (E : X → X → Prop) [DecidableRel E] (φ : Fin 6 → X) (a b c : Fin 6) :
    (G6.ofRel (pullback E φ)).code3 a.val b.val c.val = relCode3 E (φ a) (φ b) (φ c) := by
  simp only [G6.code3, relCode3, ofRel_pullback_trit]; rfl

omit [Fintype X] in
theorem ofRel_pullback_code4 (E : X → X → Prop) [DecidableRel E] (φ : Fin 6 → X) (a b c d : Fin 6) :
    (G6.ofRel (pullback E φ)).code4 a.val b.val c.val d.val = relCode4 E (φ a) (φ b) (φ c) (φ d) := by
  simp only [G6.code4, relCode4, ofRel_pullback_trit]; rfl

omit [Fintype X] in
theorem ofRel_pullback_code4_2 (E : X → X → Prop) [DecidableRel E] (φ : Fin 6 → X) (r0 r1 a b : Fin 6) :
    (G6.ofRel (pullback E φ)).code4_2 r0.val r1.val a.val b.val = relCode4_2 E (φ r0) (φ r1) (φ a) (φ b) := by
  simp only [G6.code4_2, relCode4_2, ofRel_pullback_trit]; rfl

omit [Fintype X] in
theorem ofRel_pullback_code4_3 (E : X → X → Prop) [DecidableRel E] (φ : Fin 6 → X) (r0 r1 r2 a : Fin 6) :
    (G6.ofRel (pullback E φ)).code4_3 r0.val r1.val r2.val a.val = relCode4_3 E (φ r0) (φ r1) (φ r2) (φ a) := by
  simp only [G6.code4_3, relCode4_3, ofRel_pullback_trit]; rfl

omit [Fintype X] in
theorem ofRel_pullback_code5_4 (E : X → X → Prop) [DecidableRel E] (φ : Fin 6 → X) (r0 r1 r2 r3 a : Fin 6) :
    (G6.ofRel (pullback E φ)).code5_4 r0.val r1.val r2.val r3.val a.val =
      relCode5_4 E (φ r0) (φ r1) (φ r2) (φ r3) (φ a) := by
  simp only [G6.code5_4, relCode5_4, ofRel_pullback_trit]; rfl

 
theorem sum_rawE33_nonneg (m : ℕ) (E : X → X → Prop) [DecidableRel E] :
    0 ≤ ∑ φ : Fin 6 → X, rawE33 m (pullback E φ) := by
  have hlt : ∀ c, R8Tree.get2 0 F3IdxTree c < 6 := fun c =>
    Nat.le_of_ble_eq_true (R8Tree.get2_ok (by decide) f3Idx_lt c)
  have hrew :
      (∑ φ : Fin 6 → X, rawE33 m (pullback E φ)) =
      ∑ φ : Fin 6 → X,
        let _θ : Fin 0 → X := fun i => φ (eIdx03.symm (Sum.inl (Sum.inl i)))
        let u1 : Fin 3 → X := fun i => φ (eIdx03.symm (Sum.inl (Sum.inr i)))
        let u2 : Fin 3 → X := fun i => φ (eIdx03.symm (Sum.inr (Sum.inl i)))
        (m : ℤ) * ∑ c : Fin 2,
          (PSD.Vfn_e33 (R8Tree.get2 0 F3IdxTree (relCode3 E (u1 0) (u1 1) (u1 2))) c.val).toInt *
          (PSD.Vfn_e33 (R8Tree.get2 0 F3IdxTree (relCode3 E (u2 0) (u2 1) (u2 2))) c.val).toInt := by
    refine Finset.sum_congr rfl fun φ _ => ?_
    unfold rawE33
    have hc1 : (G6.ofRel (pullback E φ)).code3 0 1 2 = relCode3 E (φ 0) (φ 1) (φ 2) := ofRel_pullback_code3 E φ 0 1 2
    have hc2 : (G6.ofRel (pullback E φ)).code3 3 4 5 = relCode3 E (φ 3) (φ 4) (φ 5) := ofRel_pullback_code3 E φ 3 4 5
    dsimp only at hc1 hc2 ⊢
    rw [hc1, hc2]
    congr 1
    exact PSD.Q_eq_VVT_e33 ⟨_, hlt _⟩ ⟨_, hlt _⟩
  rw [hrew]
  exact sum_wsos_nonneg eIdx03 (fun _ => (m : ℤ)) (fun _ => Nat.cast_nonneg m)
    (fun _ u => ⟨R8Tree.get2 0 F3IdxTree (relCode3 E (u 0) (u 1) (u 2)), hlt _⟩)
    (fun i c => (PSD.Vfn_e33 i.val c.val).toInt)

 
theorem sum_rawBetaNe44_nonneg (m : ℕ) (E : X → X → Prop) [DecidableRel E] :
    0 ≤ ∑ φ : Fin 6 → X, rawBetaNe44 m (pullback E φ) := by
  have hltB : ∀ c, R8Tree.get3 0 F4BetaIdxTree c < 89 := fun c =>
    Nat.le_of_ble_eq_true (R8Tree.get3_ok (by decide) f4BetaIdx_lt c)
  have hltN : ∀ c, R8Tree.get3 0 F4NeIdxTree c < 109 := fun c =>
    Nat.le_of_ble_eq_true (R8Tree.get3_ok (by decide) f4NeIdx_lt c)
  have hsplit :
      (∑ φ : Fin 6 → X, rawBetaNe44 m (pullback E φ)) =
      (∑ φ : Fin 6 → X,
        let θ : Fin 2 → X := fun i => φ (eIdx22.symm (Sum.inl (Sum.inl i)))
        let u1 : Fin 2 → X := fun i => φ (eIdx22.symm (Sum.inl (Sum.inr i)))
        let u2 : Fin 2 → X := fun i => φ (eIdx22.symm (Sum.inr (Sum.inl i)))
        (if E (θ 1) (θ 0) then (m : ℤ) else 0) * ∑ c : Fin 17,
          (PSD.Vfn_beta44 (R8Tree.get3 0 F4BetaIdxTree (relCode4_2 E (θ 0) (θ 1) (u1 0) (u1 1))) c.val).toInt *
          (PSD.Vfn_beta44 (R8Tree.get3 0 F4BetaIdxTree (relCode4_2 E (θ 0) (θ 1) (u2 0) (u2 1))) c.val).toInt) +
      (∑ φ : Fin 6 → X,
        let θ : Fin 2 → X := fun i => φ (eIdx22.symm (Sum.inl (Sum.inl i)))
        let u1 : Fin 2 → X := fun i => φ (eIdx22.symm (Sum.inl (Sum.inr i)))
        let u2 : Fin 2 → X := fun i => φ (eIdx22.symm (Sum.inr (Sum.inl i)))
        (if ¬ E (θ 1) (θ 0) ∧ ¬ E (θ 0) (θ 1) then (m : ℤ) else 0) * ∑ c : Fin 20,
          (PSD.Vfn_ne44 (R8Tree.get3 0 F4NeIdxTree (relCode4_2 E (θ 0) (θ 1) (u1 0) (u1 1))) c.val).toInt *
          (PSD.Vfn_ne44 (R8Tree.get3 0 F4NeIdxTree (relCode4_2 E (θ 0) (θ 1) (u2 0) (u2 1))) c.val).toInt) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun φ _ => ?_
    unfold rawBetaNe44
    have hc1 : (G6.ofRel (pullback E φ)).code4_2 0 1 2 3 = relCode4_2 E (φ 0) (φ 1) (φ 2) (φ 3) := ofRel_pullback_code4_2 E φ 0 1 2 3
    have hc2 : (G6.ofRel (pullback E φ)).code4_2 0 1 4 5 = relCode4_2 E (φ 0) (φ 1) (φ 4) (φ 5) := ofRel_pullback_code4_2 E φ 0 1 4 5
    change (if pullback E φ 1 0 = true then (m : ℤ) * (PSD.Qfn_beta44 _ _).toInt else if (!pullback E φ 0 1) = true then (m : ℤ) * (PSD.Qfn_ne44 _ _).toInt else 0) = _; rw [hc1, hc2]; simp only [eIdx22]; unfold pullback
    by_cases h10 : E (φ 1) (φ 0)
    · simp [h10]
      exact Or.inl (PSD.Q_eq_VVT_beta44 ⟨_, hltB _⟩ ⟨_, hltB _⟩)
    · by_cases h01 : E (φ 0) (φ 1)
      · simp [h10, h01]
      · simp [h10, h01]
        exact Or.inl (PSD.Q_eq_VVT_ne44 ⟨_, hltN _⟩ ⟨_, hltN _⟩)
  rw [hsplit]
  refine add_nonneg ?_ ?_
  · exact sum_wsos_nonneg eIdx22
      (fun θ => if E (θ 1) (θ 0) then (m : ℤ) else 0)
      (fun θ => by split_ifs <;> positivity)
      (fun θ u => ⟨R8Tree.get3 0 F4BetaIdxTree (relCode4_2 E (θ 0) (θ 1) (u 0) (u 1)), hltB _⟩)
      (fun i c => (PSD.Vfn_beta44 i.val c.val).toInt)
  · exact sum_wsos_nonneg eIdx22
      (fun θ => if ¬ E (θ 1) (θ 0) ∧ ¬ E (θ 0) (θ 1) then (m : ℤ) else 0)
      (fun θ => by split_ifs <;> positivity)
      (fun θ u => ⟨R8Tree.get3 0 F4NeIdxTree (relCode4_2 E (θ 0) (θ 1) (u 0) (u 1)), hltN _⟩)
      (fun i c => (PSD.Vfn_ne44 i.val c.val).toInt)

end Pieces3456

end HknPort.CH96a
