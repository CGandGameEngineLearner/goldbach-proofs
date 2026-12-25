import Mathlib.NumberTheory.Dioph
import Mathlib.Data.Int.ModEq

/- Adapted from CGandGameEngineLearner/goldbach-proofs at 6ac06bbbd (Apache-2.0). -/
/-!
Auxiliary facts about `Poly`: finite support, a monotone Diophantine bound,
compatibility with congruences, and reduction to finitely many witnesses.
-/

namespace DprmCore

open Dioph

theorem poly_finite_support {γ : Type*} (p : Poly γ) :
    ∃ s : Finset γ, ∀ x y : γ → ℕ, (∀ i ∈ s, x i = y i) → p x = p y := by
  classical
  induction p using Poly.induction with
  | H1 i =>
    refine ⟨{i}, fun x y h => ?_⟩
    simp [Poly.proj_apply, h i (Finset.mem_singleton_self i)]
  | H2 n => exact ⟨∅, fun x y _ => by simp [Poly.const_apply]⟩
  | H3 f g hf hg =>
    obtain ⟨s, hs⟩ := hf
    obtain ⟨t, ht⟩ := hg
    refine ⟨s ∪ t, fun x y h => ?_⟩
    rw [sub_apply, sub_apply,
      hs x y (fun i hi => h i (Finset.mem_union_left _ hi)),
      ht x y (fun i hi => h i (Finset.mem_union_right _ hi))]
  | H4 f g hf hg =>
    obtain ⟨s, hs⟩ := hf
    obtain ⟨t, ht⟩ := hg
    refine ⟨s ∪ t, fun x y h => ?_⟩
    rw [mul_apply, mul_apply,
      hs x y (fun i hi => h i (Finset.mem_union_left _ hi)),
      ht x y (fun i hi => h i (Finset.mem_union_right _ hi))]

theorem poly_bound {γ : Type} (p : Poly γ) :
    ∃ B : (γ → ℕ) → ℕ, DiophFn B ∧ (∀ x y : γ → ℕ, (∀ i, x i ≤ y i) → B x ≤ B y) ∧
      ∀ x, (p x).natAbs ≤ B x := by
  induction p using Poly.induction with
  | H1 i =>
    refine ⟨fun x => x i, proj_dioph i, fun x y h => h i, fun x => ?_⟩
    simp [Poly.proj_apply]
  | H2 n =>
    refine ⟨fun _ => n.natAbs, const_dioph n.natAbs, fun x y _ => le_rfl, fun x => ?_⟩
    simp [Poly.const_apply]
  | H3 f g hf hg =>
    obtain ⟨B, dB, mB, hB⟩ := hf
    obtain ⟨C, dC, mC, hC⟩ := hg
    refine ⟨fun x => B x + C x, add_dioph dB dC,
      fun x y h => Nat.add_le_add (mB x y h) (mC x y h), fun x => ?_⟩
    rw [sub_apply]
    exact (Int.natAbs_sub_le _ _).trans (Nat.add_le_add (hB x) (hC x))
  | H4 f g hf hg =>
    obtain ⟨B, dB, mB, hB⟩ := hf
    obtain ⟨C, dC, mC, hC⟩ := hg
    refine ⟨fun x => B x * C x, mul_dioph dB dC,
      fun x y h => Nat.mul_le_mul (mB x y h) (mC x y h), fun x => ?_⟩
    rw [mul_apply, Int.natAbs_mul]
    exact Nat.mul_le_mul (hB x) (hC x)

theorem poly_modEq {γ : Type*} (p : Poly γ) (m : ℤ) (x y : γ → ℕ)
    (h : ∀ i, Int.ModEq m (x i) (y i)) : Int.ModEq m (p x) (p y) := by
  induction p using Poly.induction with
  | H1 i => simpa [Poly.proj_apply] using h i
  | H2 n => simp [Poly.const_apply]
  | H3 f g hf hg => rw [sub_apply, sub_apply]; exact hf.sub hg
  | H4 f g hf hg => rw [mul_apply, mul_apply]; exact hf.mul hg

/-- Every Diophantine set has a representation with finitely many witnesses. -/
theorem dioph_fintype_witness {α : Type} {S : Set (α → ℕ)} (d : Dioph S) :
    ∃ (γ : Type) (_ : Fintype γ) (p : Poly (α ⊕ γ)),
      ∀ v, v ∈ S ↔ ∃ t : γ → ℕ, p (Sum.elim v t) = 0 := by
  classical
  obtain ⟨β, p, pe⟩ := d
  obtain ⟨s, hs⟩ := poly_finite_support p
  let sb : Finset β := s.preimage Sum.inr (Sum.inr_injective.injOn)
  let g : α ⊕ β → α ⊕ Option sb := fun z =>
    match z with
    | Sum.inl a => Sum.inl a
    | Sum.inr b => if h : b ∈ sb then Sum.inr (some ⟨b, h⟩) else Sum.inr none
  refine ⟨Option sb, inferInstance, p.map g, fun v => (pe v).trans ?_⟩
  constructor
  · rintro ⟨t0, ht0⟩
    refine ⟨fun o => match o with
      | some b => t0 b.1
      | none => 0, ?_⟩
    rw [Poly.map_apply, ← ht0]
    apply hs
    intro i hi
    rcases i with a | b
    · rfl
    · have hb : b ∈ sb := by simpa [sb] using hi
      simp [g, hb]
  · rintro ⟨t, ht⟩
    refine ⟨fun b => (Sum.elim v t ∘ g) (Sum.inr b), ?_⟩
    rw [Poly.map_apply] at ht
    rw [← ht]
    congr 1
    funext z
    rcases z with a | b <;> rfl

end DprmCore
