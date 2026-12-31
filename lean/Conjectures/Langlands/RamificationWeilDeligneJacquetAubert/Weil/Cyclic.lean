
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.Weil.Swan
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.GroupTheory.Sylow

/-! Cyclic tests and the obstruction to integrality for abstract filtrations. -/

noncomputable section
namespace LFInfra.Weil
open Module

abbrev Cyclic (n : ℕ) := Multiplicative (ZMod n)

theorem card_cyclic (n : ℕ) : Nat.card (Cyclic n) = n := Nat.card_zmod n

section Prime
variable (p : ℕ) [Fact p.Prime] (b : ℕ)
  {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

theorem cyclic_line (ρ : Representation k (Cyclic p) V)
    (hd : finrank k V = 1) (h : ¬ ∀ g, ρ g = 1) :
    swan (plateau ⊤ b) ρ = b :=
  swan_line ρ b hd h

theorem cyclic_regular (k : Type*) [Field k] :
    swan (plateau ⊤ b) (Representation.leftRegular k (Cyclic p)) = b * ((p : ℚ) - 1) := by
  rw [swan_regular, card_cyclic]
end Prime

namespace Counterexample
abbrev C6 := Cyclic 6

/-- The element 2 mod 6 generates the order-three subgroup. -/
def t : C6 := Multiplicative.ofAdd 2
def H : Subgroup C6 := Subgroup.zpowers t

theorem card_H : Nat.card H = 3 := by
  rw [H, Nat.card_zpowers]
  exact orderOf_eq_prime (by decide) (by decide)

def chain : Filtration C6 := plateau H 1

theorem first : chain.level 1 = H := rfl

theorem tail (n : ℕ) (hn : 2 ≤ n) : chain.level n = ⊥ := chain.terminal hn

theorem first_sylow : ∃ S : Sylow 3 C6, chain.level 1 = S.toSubgroup := by
  refine ⟨Sylow.ofCard H ?_, rfl⟩
  rw [card_H, card_cyclic]
  rw [show 6 = 2 * 3 by rfl, Nat.factorization_mul (by decide) (by decide),
    Nat.prime_two.factorization, Nat.prime_three.factorization]
  simp

/-- The primitive character of C6 on the complex line. -/
def χ : Representation ℂ C6 ℂ :=
  (Algebra.lsmul ℂ ℂ ℂ (A := ℂ)).toMonoidHom.comp ZMod.stdAddChar.toMonoidHom

theorem nontrivial_on_H : ¬ ∀ h : H, (χ.comp H.subtype) h = 1 := by
  intro h
  have he := DFunLike.congr_fun (h ⟨t, Subgroup.mem_zpowers t⟩) (1 : ℂ)
  change ZMod.stdAddChar (2 : ZMod 6) * 1 = 1 at he
  rw [mul_one, ← (ZMod.stdAddChar (N := 6)).map_zero_eq_one] at he
  exact (by decide : (2 : ZMod 6) ≠ 0) (ZMod.injective_stdAddChar he)

theorem half : swan chain χ = 1 / 2 := by
  rw [chain, swan_plateau, card_H, card_cyclic, defect_line _ (finrank_self ℂ) nontrivial_on_H]
  norm_num

theorem not_integral : ¬ ∃ z : ℤ, swan chain χ = z := by
  rintro ⟨z, hz⟩
  rw [half] at hz
  have he : (1 : ℚ) = (z : ℚ) * 2 := (div_eq_iff (by norm_num : (2 : ℚ) ≠ 0)).mp hz
  have hi : (1 : ℤ) = z * 2 := by exact_mod_cast he
  lia

end Counterexample
end LFInfra.Weil
