
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.GOSDrinfeld.Density
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.GOSDrinfeld.Euler
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.GOSDrinfeld.Equations
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-! # Single lower jump, cyclic characters and the conductor -/
noncomputable section
open scoped Classical
namespace LanglandsGaloisGeo.GOSDrinfeld

open Finset Representation Module

def jump (G : Type*) [Group G] (m : ℕ) : Tower G where
  level i := if i ≤ m then ⊤ else ⊥
  last := m
  decreasing := by
    intro i j h
    by_cases hj : j ≤ m
    · simp [h.trans hj]
    simp [hj]
  ends i h := by simp [not_le.mpr h]

variable {k G : Type*} [Field k] [Group G] [Fintype G] {n m p : ℕ}

omit [Fintype G] in
theorem jump_criterion (g : G) (hg : g ≠ 1) (i : ℕ) :
    g ∈ (jump G m).level i ↔ i < m + 1 := by
  by_cases h : i ≤ m <;> simp [jump, h, hg]

@[simp] theorem jump_e : (jump G m).e = Nat.card G := by simp [Tower.e, jump]

omit [Fintype G] in
theorem jump_different :
    (jump G m).different = (m+1) * (Nat.card G - 1) := by
  unfold Tower.different
  have hc : (jump G m).layers.card = m+1 := card_range _
  conv_rhs => lhs; rw [← hc]
  apply sum_const_nat
  intro i hi
  have h : i ≤ m := Nat.le_of_lt_succ (mem_range.mp hi)
  simp [jump, h]

theorem jump_swan (χ : G → k) :
    (jump G m).swan χ = (m : k) * defect ⊤ χ / Nat.card G := by
  rw [Tower.swan, Tower.charge, jump_e]
  congr 1
  have hc : ((jump G m).wild).card = m := by
    simp [Tower.wild, jump, card_image_of_injective _ Nat.succ_injective]
  conv_rhs => lhs; rw [← hc]
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro i hi
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
  have h : j+1 ≤ m := mem_range.mp hj
  simp [jump, h]

theorem top_translates (g : G) : translates (⊤ : Subgroup G) g = (Nat.card G : k) := by
  have hall : members (⊤ : Subgroup G) = univ := by ext; simp
  have inn (a : G) : ∑ h : G, pointMass (a * h * a⁻¹) g = (1 : k) := by
    change ∑ h, pointMass (MulAut.conj a h) g = (1 : k)
    refine (Equiv.sum_comp (MulAut.conj a).toEquiv (fun x => pointMass x g)).trans ?_
    simp [pointMass]
  simp [translates, hall, inn]

abbrev Cyclic (n : ℕ) := Multiplicative (ZMod n)

@[simp] theorem cyclic_size [NeZero n] : Nat.card (Cyclic n) = n := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card, ZMod.card]

def lineRep (φ : G →* k) : Representation k G k :=
  (algebraMap k (Module.End k k)).toMonoidHom.comp φ

omit [Fintype G] in
theorem line_character (φ : G →* k) (g : G) : (lineRep φ).character g = φ g := by
  change LinearMap.trace k k (φ g • (1 : Module.End k k)) = _
  rw [map_smul, LinearMap.trace_one, Module.finrank_self, Nat.cast_one, smul_eq_mul, mul_one]

omit [Fintype G] in
theorem line_simple (φ : G →* k) : IsIrreducible (lineRep φ) := by
  apply full_irred
  intro f
  refine ⟨algebraMap k (MonoidAlgebra k G) (f 1), ?_⟩
  rw [AlgHom.commutes]
  apply LinearMap.ext
  intro x
  change f 1 * x = f x
  simpa [mul_comm] using (f.map_smul x 1).symm

theorem swan_psi [NeZero p] [CharZero k] (ψ : AddChar (ZMod p) k) (hne : ψ ≠ 1) :
    (jump (Cyclic p) m).swan (lineRep ψ.toMonoidHom).character = (m : k) := by
  have hs : ∑ g : Cyclic p, ψ.toMonoidHom g = 0 :=
    (Equiv.sum_comp Multiplicative.toAdd ψ).trans (AddChar.sum_eq_zero_of_ne_one hne)
  have hall : members (⊤ : Subgroup (Cyclic p)) = univ := by ext; simp
  rw [jump_swan]
  simp only [defect, line_character, map_one, hall, sum_sub_distrib, hs, sub_zero,
    sum_const, card_univ, Fintype.card_eq_nat_card, nsmul_eq_mul, mul_one]
  exact mul_div_cancel_right₀ _ (by exact_mod_cast Nat.card_pos.ne')

theorem swan_tame (χ : G → k) : (jump G 0).swan χ = 0 := by simp [jump_swan]

end LanglandsGaloisGeo.GOSDrinfeld
