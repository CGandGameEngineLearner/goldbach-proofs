import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.CenterManuscripts.PlaneHighFiniteness.H24Hochschild

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Cartier/Operator.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

namespace Cartier

open FunctionField IntermediateField MvPolynomial Set

variable {κ L : Type} [Field κ] [Field L] [Algebra κ L] {p : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

omit [DecidableEq σ] in

theorem prod_pow_eq_pow_mul_prod_pow_mod {A : Type} [CommMonoid A] (p : ℕ) (z : σ → A) (γ : σ → ℕ) :
    ∏ i, z i ^ γ i = (∏ i, z i ^ (γ i / p)) ^ p * ∏ i, z i ^ (γ i % p) := by
  simp only [← Finset.prod_pow, ← Finset.prod_mul_distrib, ← pow_mul, ← pow_add, Nat.div_add_mod']

variable {z : σ → L} {f : L} [Fact p.Prime] [CharP L p]

variable (p z) in

def IsPIndependent : Prop :=
  LinearIndependent (frobenius L p).fieldRange fun α : σ → Fin p ↦ ∏ i, z i ^ (α i : ℕ)

variable (p z) in

noncomputable def cartierOperator : L →+ L :=
  let ℓ := (Finsupp.linearCombination (frobenius L p).fieldRange
    fun α : σ → Fin p ↦ ∏ i, z i ^ (α i : ℕ)).leftInverse
  .mk' (fun f ↦ (frobenius L p).rangeRestrictFieldEquiv.symm (ℓ f fun _ ↦ .rev 0)) (by simp)

omit [DecidableEq σ] in

theorem cartierOperator_pow_mul (a f : L) : (cartierOperator p) z (a ^ p * f) = a * (cartierOperator p) z f := by
  let e := (frobenius L p).rangeRestrictFieldEquiv
  have root : a ^ p * f = e a • f := rfl
  simp [cartierOperator, root, e]

namespace IsPIndependent

variable (hz : IsPIndependent p z)
include hz

omit [DecidableEq σ] in

theorem cartierOperator_monomial (α : σ → Fin p) :
    (cartierOperator p) z (∏ i, z i ^ (α i : ℕ)) = if ∀ i, (α i : ℕ) + 1 = p then 1 else 0 := by
  have coefficients := LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.2 hz) (.single α 1)
  have top (n : Fin p) : n = .rev 0 ↔ (n : ℕ) + 1 = p := by grind
  rw [Finsupp.linearCombination_single, one_smul] at coefficients
  simp [cartierOperator, coefficients, Finsupp.single_apply, funext_iff, top,
    apply_ite (frobenius L p).rangeRestrictFieldEquiv.symm]

omit [DecidableEq σ] in

theorem cartierOperator_monomial_mul (α β : σ → Fin p) :
    (cartierOperator p) z ((∏ i, z i ^ (α i : ℕ)) * ∏ i, z i ^ (β i : ℕ)) = if α = Fin.rev ∘ β then 1 else 0 := by

  have remainder (m n : Fin p) : ((m : ℕ) + n) % p + 1 = p ↔ m = n.rev := by
    rw [← Fin.val_add, Fin.val_add_eq_ite]
    grind
  have quotient (n : Fin p) : ((n.rev : ℕ) + n) / p = 0 := Nat.div_eq_of_lt (by grind)
  have value : (cartierOperator p) z (∏ i, z i ^ (((α i : ℕ) + β i) % p)) = if α = Fin.rev ∘ β then 1 else 0 := by
    simpa [Fin.val_add, remainder, funext_iff] using hz.cartierOperator_monomial (α + β)
  simp only [← Finset.prod_mul_distrib, ← pow_add]
  rw [prod_pow_eq_pow_mul_prod_pow_mod p, cartierOperator_pow_mul, value]
  split_ifs with same <;> simp [same, quotient, -Fin.val_rev]

theorem cartierOperator_sum_mul_monomial_eq_coeff (a : (σ → Fin p) → L) (β : σ → Fin p) :
    (cartierOperator p) z ((∑ α, a α ^ p * ∏ i, z i ^ (α i : ℕ)) * ∏ i, z i ^ (β i : ℕ)) = a (Fin.rev ∘ β) := by
  simp [Finset.sum_mul, mul_assoc, cartierOperator_pow_mul, hz.cartierOperator_monomial_mul]

omit [DecidableEq σ] in

theorem cartierOperator_pow_mul_prod_pow_sub_one (a : L) :
    (cartierOperator p) z (a ^ p * ∏ i, z i ^ (p - 1)) = a := by
  have top : (cartierOperator p) z (∏ i, z i ^ (p - 1)) = 1 := by
    simpa using hz.cartierOperator_monomial_mul (Fin.rev ∘ 0) 0
  rw [cartierOperator_pow_mul, top, mul_one]

end IsPIndependent

variable (p z) in

abbrev pthField : IntermediateField (frobenius L p).fieldRange L := adjoin _ (range z)

theorem mem_pthField_iff :
    f ∈ pthField p z ↔ ∃ a : (σ → Fin p) → L, f = ∑ α, a α ^ p * ∏ i, z i ^ (α i : ℕ) := by
  let E := (frobenius L p).fieldRange

  have algebraic (x : L) : IsAlgebraic E x :=
    .of_pow (NeZero.pos p) (.of_mem ⟨x, rfl⟩)
  have spans : (pthField p z).toSubalgebra.toSubmodule =
      .span E (range fun α : σ → Fin p ↦ ∏ i, z i ^ (α i : ℕ)) := by
    rw [adjoin_toSubalgebra_of_isAlgebraic fun x _ ↦ algebraic x, Algebra.adjoin_eq_span]
    refine Submodule.span_eq_span (fun _ product ↦ ?_) (range_subset_iff.2 fun α ↦ ?_)
    · obtain ⟨γ, rfl⟩ := Submonoid.exists_of_mem_closure_range _ _ product
      rw [prod_pow_eq_pow_mul_prod_pow_mod p]
      exact Submodule.smul_mem _ (⟨_, _, rfl⟩ : E)
        (Submodule.subset_span ⟨fun i ↦ Fin.ofNat p (γ i), rfl⟩)
    · exact Submodule.subset_span
        (prod_mem fun i _ ↦ pow_mem (Submonoid.subset_closure (by simp)) _)

  have roots : Function.Surjective fun a : L ↦ (⟨a ^ p, a, rfl⟩ : E) := fun ⟨_, a, rfl⟩ ↦ ⟨a, rfl⟩
  refine (SetLike.ext_iff.1 spans f).trans ?_
  rw [Submodule.mem_span_range_iff_exists_fun, roots.comp_left.exists]
  simp [Subfield.smul_def, eq_comm]

omit [Fintype σ] [DecidableEq σ] in

theorem mem_pthField_of_isSeparable [PerfectField κ]
    (separable : Algebra.IsSeparable (adjoin κ (range z)) L) (f : L) : f ∈ pthField p z := by

  have : CharP κ p := (Algebra.charP_iff κ L p).2 ‹_›
  set S := pthField p z
  set F := adjoin κ (range z)
  have powers (a : L) : a ^ p ∈ S := S.algebraMap_mem ⟨_, a, rfl⟩
  have rational : F.toSubfield ≤ S.toSubfield := adjoin_le_subfield κ _
    (by simp [range_subset_iff, (surjective_frobenius κ p).forall, frobenius_def, powers])
    (subset_adjoin _ _)

  have generate : ⊤ = adjoin F (range fun a : L ↦ a ^ p) := by
    simpa using adjoin_eq_adjoin_pow_expChar_of_isSeparable' F L univ p
  exact adjoin_le_subfield F _ (K := S.toSubfield) (range_subset_iff.2 fun c ↦ rational c.2)
    (range_subset_iff.2 powers) (generate.le mem_top)

theorem IsPIndependent.exists_cartierOperator_mul_ne_zero (hz : IsPIndependent p z)
    (hf : f ∈ pthField p z) (ne : f ≠ 0) :
    ∃ γ : σ → Fin p, (cartierOperator p) z (f * ∏ i, z i ^ (γ i : ℕ)) ≠ 0 := by
  obtain ⟨a, rfl⟩ := mem_pthField_iff.1 hf
  obtain ⟨α, -, term⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
  exact ⟨Fin.rev ∘ α, (hz.cartierOperator_sum_mul_monomial_eq_coeff ..).trans_ne
    (by simp_all [Function.comp_def, NeZero.ne p])⟩

theorem IsPIndependent.cartierOperator_sumElim (hz : IsPIndependent p z) (hf : f ∈ pthField p z)
    {τ : Type} [Fintype τ] {y : τ → L} (hy : IsPIndependent p (Sum.elim z y)) :
    (cartierOperator p) (Sum.elim z y) (f * ∏ i, y i ^ (p - 1)) = (cartierOperator p) z f := by
  obtain ⟨a, rfl⟩ := mem_pthField_iff.1 hf
  have monomial (α : σ → Fin p) :
      (cartierOperator p) (Sum.elim z y) ((∏ i, z i ^ (α i : ℕ)) * ∏ i, y i ^ (p - 1)) =
        (cartierOperator p) z (∏ i, z i ^ (α i : ℕ)) := by
    simpa [hz.cartierOperator_monomial, Nat.sub_add_cancel NeZero.one_le] using
      hy.cartierOperator_monomial (Sum.elim α fun _ ↦ .rev 0)
  simp only [Finset.sum_mul, map_sum, mul_assoc, cartierOperator_pow_mul, monomial]

variable {δ : Derivation κ L L} {j : σ} (dual : ∀ i, δ (z i) = if j = i then 1 else 0)
include dual

theorem iterate_char_eq_zero (hf : f ∈ pthField p z) : δ^[p] f = 0 := by

  obtain ⟨E, eq⟩ := δ.exists_coe_eq_iterate (p := p)
  have kills (i) : E (z i) = 0 := eq ▸ δ.iterate_char_eq_zero _ (by simp [dual, apply_ite δ])
  obtain ⟨a, rfl⟩ := mem_pthField_iff.1 hf
  simp [← eq, E.leibniz_finsetProd, kills]

namespace IsPIndependent

variable (hz : IsPIndependent p z) {w : σ → L} (hw : IsPIndependent p w)
  (same : ∀ i ≠ j, w i = z i) (le : pthField p w ≤ pthField p z) (hf : f ∈ pthField p w)
include hz

include hw same le hf in

theorem cartierOperator_pow_mul_iterate :
    (cartierOperator p) z (z j ^ (p - 1) * δ^[p - 1] (f * δ (w j))) = -(δ (w j) * (cartierOperator p) w f) := by

  obtain ⟨a, expansion⟩ := mem_pthField_iff.1 hf
  let c := ∑ α with (α j : ℕ) + 1 = p, a α ^ p * ∏ i ∈ {j}ᶜ, w i ^ (α i : ℕ)
  have hochschild : δ^[p - 1] (f * δ (w j)) = -(δ (w j) ^ p * c) := by
    rw [δ.iterate_mul_of_eq_sum (by simp +contextual [same, dual, eq_comm]) expansion,
      iterate_char_eq_zero dual (le (subset_adjoin _ _ ⟨j, rfl⟩)), mul_zero, zero_sub]

  have terms : z j ^ (p - 1) * c = ∑ α with (α j : ℕ) + 1 = p, a α ^ p * ∏ i, z i ^ (α i : ℕ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α top ↦ ?_
    rw [Fintype.prod_eq_mul_prod_compl j, mul_left_comm, show p - 1 = α j by grind,
      Finset.prod_congr rfl fun i hi ↦ by rw [same i (by simpa using hi)]]
  have top : (cartierOperator p) z (z j ^ (p - 1) * c) = (cartierOperator p) w f := by
    simp only [terms, expansion, map_sum, cartierOperator_pow_mul, hz.cartierOperator_monomial,
      hw.cartierOperator_monomial]
    exact Finset.sum_subset (by simp) (by simp +contextual [not_forall_of_exists_not ⟨j, _⟩])
  rw [hochschild, mul_neg, mul_left_comm, map_neg, cartierOperator_pow_mul, top]

theorem cartierOperator_pow_mul_iterate_self (hf : f ∈ pthField p z) :
    (cartierOperator p) z (z j ^ (p - 1) * δ^[p - 1] f) = -(cartierOperator p) z f := by
  simpa [dual] using hz.cartierOperator_pow_mul_iterate dual hz (by simp) le_rfl hf

theorem cartierOperator_derivation_eq_zero (all : ∀ f, f ∈ pthField p z) (b : L) :
    (cartierOperator p) z (δ b) = 0 := by

  have zero : δ^[p - 1] (δ b) = 0 := by
    rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel NeZero.one_le,
      iterate_char_eq_zero dual (all b)]
  rw [← neg_eq_zero, ← hz.cartierOperator_pow_mul_iterate_self dual (all _), zero, mul_zero,
    map_zero]

include hw same le hf in

theorem cartierOperator_mul_derivation (mem : δ (w j) ∈ pthField p z) :
    (cartierOperator p) z (δ (w j) * f) = δ (w j) * (cartierOperator p) w f := by

  rw [← neg_inj, ← hz.cartierOperator_pow_mul_iterate dual hw same le hf, mul_comm f,
    hz.cartierOperator_pow_mul_iterate_self dual (mul_mem mem (le hf))]

end IsPIndependent

end Cartier
