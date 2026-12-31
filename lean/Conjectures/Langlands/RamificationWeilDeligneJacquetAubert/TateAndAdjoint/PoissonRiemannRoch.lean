
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.TateAndAdjoint.Poisson
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Riemann–Roch from adelic Poisson summation

The genus is the dimension of H¹(O), identified with A/(F + A(0)). The
zero-lattice volume is deduced from this description and the constant field.
The remaining volumes follow from the idele modulus. The dualizing divisor
is specified by the additive annihilators. No dimension relation for nonzero
divisors and no value of the degree of the dualizing divisor are assumed.
-/

noncomputable section

namespace LanglandsAutomorphic.TateAndAdjoint

variable {F A : Type*} [Field F] [CommRing A] [Algebra F A]
  (D : AdelicData F A) (k : Type*) [Field k] [Fintype k] [Algebra k F] [Algebra k A]
  (Div : Type*) [AddCommGroup Div] (H : Type*) [AddCommGroup H] [Module k H]

/-- Divisor data, where H is an explicit model of the additive obstruction space
for the integral lattice. The chosen idele multiplies A(B) into A(0). -/
structure DivisorData where
  deg : Div →+ ℤ
  canonical : Div
  lattice : Div → AdelicLattice F A D.ψ
  test : ∀ B : Div, lattice B ∈ D.lattices
  sections : Div → Submodule k F
  sections_iff : ∀ (B : Div) (x : F), x ∈ sections B ↔ algebraMap F A x ∈ (lattice B).K
  constants : sections 0 ≃ k
  boundary : A →ₗ[k] H
  onto : Function.Surjective boundary
  exact_boundary : (lattice 0).C = boundary.toAddMonoidHom.ker
  idele : Div → Aˣ
  rescale : ∀ (B : Div) (x : A), x ∈ (lattice B).K ↔
    (idele B : A) * x ∈ (lattice 0).K
  abs_idele : ∀ B : Div, D.modulus (idele B) = (Fintype.card k : ℂ) ^ (-deg B)
  canonical_iff : ∀ (B : Div) (y : A),
    (∀ x ∈ (lattice B).K, D.ψ (x * y) = 1) ↔ y ∈ (lattice (canonical - B)).K

variable {D k Div H}

namespace DivisorData

variable (R : DivisorData D k Div H)

/-- Dimension of the Riemann–Roch space over the full field of constants. -/
def ell (B : Div) : ℕ := Module.finrank k (R.sections B)

def genus (_R : DivisorData D k Div H) : ℕ := Module.finrank k H

def sectionPoints (B : Div) :
    R.sections B ≃ {t : F // algebraMap F A t ∈ (R.lattice B).K} :=
  Equiv.subtypeEquivRight (R.sections_iff B)

theorem finite_sections (B : Div) : Finite (R.sections B) := by
  let _ := (R.lattice B).discrete.fintype
  exact Finite.of_injective _ (R.sectionPoints B).injective

theorem count_sections (B : Div) :
    Nat.card {t : F // algebraMap F A t ∈ (R.lattice B).K} =
      Fintype.card k ^ R.ell B := by
  let _ := R.finite_sections B
  let _ := Fintype.ofFinite (R.sections B)
  rw [← Nat.card_congr (R.sectionPoints B), Nat.card_eq_fintype_card]
  exact Module.card_eq_pow_finrank (K := k)

def obstruction : (A ⧸ (R.lattice 0).C) ≃ H := by
  rw [R.exact_boundary]
  exact (QuotientAddGroup.quotientKerEquivOfSurjective R.boundary.toAddMonoidHom R.onto).toEquiv

theorem count_obstructions :
    Nat.card (A ⧸ (R.lattice 0).C) = Fintype.card k ^ R.genus := by
  let _ := (R.lattice 0).cocompact
  let _ := Fintype.ofFinite (A ⧸ (R.lattice 0).C)
  let _ := Fintype.ofEquiv _ R.obstruction
  rw [Nat.card_congr R.obstruction, Nat.card_eq_fintype_card]
  exact Module.card_eq_pow_finrank (K := k)

theorem volume_zero :
    (R.lattice 0).volume = (Fintype.card k : ℂ) ^ (1 - (R.genus : ℤ)) := by
  have q0 : (Fintype.card k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h := (R.lattice 0).covolume
  rw [R.count_obstructions, ← Nat.card_congr (R.sectionPoints 0),
    Nat.card_congr R.constants, Nat.card_eq_fintype_card, Nat.cast_pow] at h
  rw [zpow_sub₀ q0, zpow_one, zpow_natCast, eq_div_iff (pow_ne_zero _ q0)]
  exact h

theorem volume (B : Div) :
    (R.lattice B).volume = (Fintype.card k : ℂ) ^ (R.deg B + 1 - (R.genus : ℤ)) := by
  classical
  have hscale : (R.lattice B).cell 0 =
      fun x => (R.lattice 0).cell 0 ((R.idele B : A) * x) := by
    ext x
    simp only [AdelicLattice.cell, Set.indicator_apply, Set.mem_ofPred_eq, sub_zero, R.rescale B]
  have q0 : (Fintype.card k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← D.mass _ (R.test B), hscale, D.change (D.cell_mem (R.test 0) 0),
    D.mass _ (R.test 0), R.volume_zero, R.abs_idele, zpow_neg, inv_inv,
    ← zpow_add₀ q0, ← add_sub_assoc]

theorem theta (B : Div) :
    (∑' t : F, (R.lattice B).cell 0 (algebraMap F A t)) =
      (Fintype.card k : ℂ) ^ R.ell B := by
  classical
  rw [((R.lattice B).count 0).2, ite_eq_left ((R.lattice B).C.zero_mem),
    R.count_sections, Nat.cast_pow]

theorem dual_indicator (B : Div) (y : A) :
    D.fourier ((R.lattice B).cell 0) y =
      (R.lattice B).volume * (R.lattice (R.canonical - B)).cell 0 y := by
  classical
  rw [D.fourier_lattice (R.test B)]
  simp only [annihilatorCell, AdelicLattice.cell, Set.indicator_apply,
    Set.mem_ofPred_eq, sub_zero, R.canonical_iff]

/-- The multiplicative form obtained by evaluating Poisson at the lattice
indicator. The zero section is included on both sides. -/
theorem poisson_sections (B : Div) :
    (Fintype.card k : ℂ) ^ R.ell B =
      (Fintype.card k : ℂ) ^ (R.deg B + 1 - (R.genus : ℤ)) *
        (Fintype.card k : ℂ) ^ R.ell (R.canonical - B) := by
  rw [← R.theta B, D.poisson_diag (D.cell_mem (R.test B) 0)]
  simp_rw [R.dual_indicator, tsum_mul_left, R.theta, R.volume]

/-- Adelic Riemann–Roch. -/
theorem riemann_roch (B : Div) :
    (R.ell B : ℤ) - R.ell (R.canonical - B) = R.deg B + 1 - (R.genus : ℤ) := by
  have q0 : (Fintype.card k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have q1 : 1 < (Fintype.card k : ℝ) := Nat.one_lt_cast.mpr Fintype.one_lt_card
  rw [sub_eq_iff_eq_add]
  apply (zpow_right_inj₀ (zero_lt_one.trans q1) (ne_of_gt q1)).mp
  apply Complex.ofReal_injective
  rw [Complex.ofReal_zpow, Complex.ofReal_zpow, Complex.ofReal_natCast, zpow_add₀ q0,
    zpow_natCast, zpow_natCast]
  exact R.poisson_sections B

theorem canonical_degree :
    R.deg R.canonical = 2 * (R.genus : ℤ) - 2 := by
  have h₀ := R.riemann_roch 0
  have hk := R.riemann_roch R.canonical
  rw [sub_zero, map_zero] at h₀
  rw [sub_self] at hk
  omega

theorem ell_zero : R.ell 0 = 1 := by
  have h := R.count_sections 0
  rw [← Nat.card_congr (R.sectionPoints 0), Nat.card_congr R.constants,
    Nat.card_eq_fintype_card] at h
  exact (Nat.pow_right_injective Fintype.one_lt_card) (h.symm.trans (pow_one _).symm)

theorem canonical_dimension : R.ell R.canonical = R.genus := by
  have h := R.riemann_roch 0
  rw [sub_zero, map_zero, R.ell_zero] at h
  omega

end DivisorData

end LanglandsAutomorphic.TateAndAdjoint
