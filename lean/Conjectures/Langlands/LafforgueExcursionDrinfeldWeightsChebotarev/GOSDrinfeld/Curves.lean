
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.GOSDrinfeld.Models

/-! # Artin–Schreier and Kummer trace regressions
The character models below have concrete nonnegative cohomology dimensions.
The genus deductions also apply to any realization of the indicated traces.
-/
noncomputable section
open scoped Classical
namespace LanglandsGaloisGeo.GOSDrinfeld

open Representation Module
variable {k : Type*} [Field k] [CharZero k] {p m n : ℕ}

def asGenus (p m : ℕ) := (p-1)*(m-1)/2

theorem parity (hp : p.Prime) (hpm : p.Coprime m) :
    2 * asGenus p m = (p-1)*(m-1) := by
  apply Nat.two_mul_div_two_of_even
  rw [Nat.even_mul, Nat.even_iff, Nat.even_iff]
  rcases hp.eq_two_or_odd with rfl | h
  · have hne := Nat.prime_two.coprime_iff_not_dvd.mp hpm
    omega
  · omega

theorem as_model (k : Type*) [Field k] [CharZero k] [Fact p.Prime]
    (hm : 0 < m) (hpm : p.Coprime m) :
    (uniform (Cyclic p) Unit m).CompactTrace (constantRep k (Cyclic p) 2)
      (middle k (Cyclic p) m) 0 (asGenus p m) := by
  have hp : p.Prime := Fact.out
  have hp' := hp.pos
  constructor
  · rw [← char_one (constantRep k (Cyclic p) 2), ← char_one (middle k (Cyclic p) m),
      constant_char, middle_char, regular_value, cyclic_size]
    have he : 2 * (asGenus p m : k) = ↑(p-1) * (↑(m-1) : k) := by
      exact_mod_cast parity hp hpm
    rw [he, Nat.cast_sub hp', Nat.cast_one]
    simp
  · rw [euler, constant_fixed, middle_fixed]
    simp
  · intro g hg
    rw [uniform_fixed, alt, middle_char, constant_char, regular_value,
      ite_eq_right hg, Nat.cast_sub hm]
    simp
    ring

theorem as_localization (k : Type*) [Field k] [CharZero k] [NeZero p] (m : ℕ)
    (g : Cyclic p) :
    alt (constantRep k (Cyclic p) 1) (middle k (Cyclic p) m) g =
    alt (constantRep k (Cyclic p) 2) (middle k (Cyclic p) m) g -
      (uniform (Cyclic p) Unit m).punctures g := by
  rw [uniform_punctures, alt, alt, constant_char, constant_char]
  simp
  ring

theorem as_euler [Fact p.Prime] (hm : 0 < m) (hpm : p.Coprime m)
    (ψ : AddChar (ZMod p) k) (hne : ψ ≠ 1) :
    (jump (Cyclic p) m).swan (lineRep ψ.toMonoidHom).character = (m : k) ∧
    twistEuler (lineRep ψ.toMonoidHom) (constantRep k (Cyclic p) 1)
      (middle k (Cyclic p) m) = 1 - (m : k) := by
  refine ⟨swan_psi ψ hne, ?_⟩
  rw [(as_model k hm hpm).gos_open _ _ _ (as_localization k m)]
  simp [Boundary.openEuler, uniform, swan_psi ψ hne]
  ring

theorem as_linear [Fact p.Prime] (ψ : AddChar (ZMod p) k) (hne : ψ ≠ 1) :
    twistEuler (lineRep ψ.toMonoidHom) (constantRep k (Cyclic p) 1)
      (middle k (Cyclic p) 1) = 0 := by
  simpa using (as_euler (m := 1) Nat.one_pos (Nat.coprime_one_right p) ψ hne).2

variable {E O : Type*} [AddCommGroup E] [Module k E] [FiniteDimensional k E]
  [AddCommGroup O] [Module k O] [FiniteDimensional k O]

theorem as_genus [Fact p.Prime] (hpm : p.Coprime m) (hm : 0 < m)
    {P : Representation k (Cyclic p) E} {Q : Representation k (Cyclic p) O} {g : ℕ}
    (h : (uniform (Cyclic p) Unit m).CompactTrace P Q 0 g) :
    g = (p-1)*(m-1)/2 := by
  have hp : p.Prime := Fact.out
  have he := h.wild_genus
  have hn : (p : k) ≠ 0 := by exact_mod_cast hp.pos.ne'
  simp only [uniform, cyclic_size, jump_e, jump_different, div_self hn, one_mul,
    Nat.cast_one, Nat.cast_zero, mul_zero, Fintype.sum_unique] at he
  have hg : 2 * (g : k) = ↑(p-1) * (↑(m-1) : k) := by
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hp.pos] at he
    rw [Nat.cast_sub hp.pos, Nat.cast_sub hm]
    simp only [Nat.cast_one] at he ⊢
    linear_combination he
  have h2 : 2*g = (p-1)*(m-1) := by exact_mod_cast hg
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (h2.trans (parity hp hpm).symm)

theorem kummer_model (k : Type*) [Field k] [CharZero k] (n : ℕ) [NeZero n] :
    (uniform (Cyclic n) Bool 0).CompactTrace (constantRep k (Cyclic n) 2)
      (constantRep k (Cyclic n) 0) 0 0 := by
  constructor
  · simp
  · rw [euler, constant_fixed, constant_fixed]
    simp
  · intro g _
    rw [uniform_fixed, alt, constant_char, constant_char]
    simp

theorem kummer_genus [NeZero n]
    {P : Representation k (Cyclic n) E} {Q : Representation k (Cyclic n) O} {g : ℕ}
    (h : (uniform (Cyclic n) Bool 0).CompactTrace P Q 0 g) : g = 0 := by
  have he := h.wild_genus
  have hn' := Nat.pos_of_ne_zero (NeZero.ne n)
  simp [uniform, jump_e, jump_different, Cyclic, ZMod.card, Nat.cast_sub hn'] at he
  have hg : (g : k) = 0 := by linear_combination he / 2
  exact_mod_cast hg

theorem kummer_euler [NeZero n] (χ : Cyclic n →* k) :
    (jump (Cyclic n) 0).swan (lineRep χ).character = 0 ∧
    twistEuler (lineRep χ) (constantRep k (Cyclic n) 1)
      (constantRep k (Cyclic n) 1) = 0 := by
  have loc (g : Cyclic n) :
      alt (constantRep k (Cyclic n) 1) (constantRep k (Cyclic n) 1) g =
      alt (constantRep k (Cyclic n) 2) (constantRep k (Cyclic n) 0) g -
        (uniform (Cyclic n) Bool 0).punctures g := by
    rw [uniform_punctures]
    simp [alt, constant_char]
  refine ⟨swan_tame _, ?_⟩
  rw [(kummer_model k n).gos_open _ _ _ loc]
  simp [uniform, swan_tame, Boundary.openEuler]

end LanglandsGaloisGeo.GOSDrinfeld
