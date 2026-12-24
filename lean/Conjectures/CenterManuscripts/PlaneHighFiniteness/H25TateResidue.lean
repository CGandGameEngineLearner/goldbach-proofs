import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/LinearAlgebra/TateResidue.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open Module
open scoped LinearMap.FiniteRangeSetoid

noncomputable section

variable {k K V W : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

namespace LinearMap

theorem dualTensorHom_injective : Function.Injective (dualTensorHom k V W) := by

  classical
  let b := Basis.ofVectorSpace k W
  let coeff := TensorProduct.equivFinsuppOfBasisRight (M := Dual k V) b
  have coeff_eq (x i) : coeff x i = b.coord i ∘ₗ dualTensorHom k V W x := by
    induction x <;> simp [*, coeff, comp_add, LinearMap.ext_iff, mul_comm]
  exact fun x y eq ↦ coeff.injective (Finsupp.ext fun i ↦ by rw [coeff_eq, coeff_eq, eq])

def finiteRankTrace : End k V →ₗ[k] k := by
  let f := dualTensorHom k V V
  let g := LinearMap.leftInverse (K := k) (V := TensorProduct k (Dual k V) V)
    (V' := End k V) (by exact f)
  exact contractLeft k V ∘ₗ g

theorem finiteRankTrace_comp_eq_trace [FiniteDimensional k W] (s : W →ₗ[k] V) (r : V →ₗ[k] W) :
    finiteRankTrace (s ∘ₗ r) = trace k W (r ∘ₗ s) := by
  obtain ⟨x, rfl⟩ := dualTensorHom_bijective_of_finite_projective_right.surjective r
  induction x with
  | add x y hx hy => simp only [map_add, comp_add, add_comp, hx, hy]
  | tmul φ w =>
    calc _ = finiteRankTrace (dualTensorHom k V V (φ ⊗ₜ s w)) := by congr; ext; simp
      _ = φ (s w) := by
        rw [finiteRankTrace, comp_apply,
          leftInverse_apply_of_inj (ker_eq_bot.2 dualTensorHom_injective), contractLeft_apply]
      _ = trace k W ((φ ∘ₗ s).smulRight w) := (trace_smulRight (φ ∘ₗ s) w).symm

theorem finiteRankTrace_eq_trace_restrict {U : Submodule k V} [FiniteDimensional k U] {T : End k V}
    (mem : ∀ v, T v ∈ U) : finiteRankTrace T = trace k U (T.restrict fun v _ ↦ mem v) :=
  finiteRankTrace_comp_eq_trace U.subtype (T.codRestrict U mem)

theorem exists_matrix_finiteRankTrace_eq {ι : Type*} [Fintype ι] {U : Submodule k V}
    (e : Basis ι k U) {T : End k V} (mem : ∀ v, T v ∈ U) : ∃ m : Matrix ι ι k,
      (∀ i, T (e i) = ∑ j, m i j • (e j).1) ∧ finiteRankTrace T = m.trace := by
  classical
  have := e.finiteDimensional_of_finite
  let S : End k U := T.restrict fun v _ ↦ mem v
  refine ⟨(toMatrix e e S).transpose, fun i ↦ ?_, ?_⟩
  · simpa [toMatrix_apply, -Basis.sum_repr] using! (congrArg Subtype.val (e.sum_repr (S (e i)))).symm
  · rw [finiteRankTrace_eq_trace_restrict mem, trace_eq_matrix_trace k e, Matrix.trace_transpose]

theorem finiteRankTrace_eq_trace [FiniteDimensional k W] {T : End k V} {S : End k W} {r : V →ₗ[k] W}
    (surjective : Function.Surjective r) (ker_le : ker r ≤ ker T)
    (induced : ∀ v, r (T v) = S (r v)) : finiteRankTrace T = trace k W S := by

  obtain ⟨s, rfl⟩ : ∃ s : W →ₗ[k] V, s ∘ₗ r = T :=
    ⟨liftOfSurjective surjective ⟨T, ker_le⟩, ext fun _ ↦ equivOfSurjective_apply _ ker_le⟩
  rw [finiteRankTrace_comp_eq_trace]
  exact congrArg (trace k W) (ext (surjective.forall.2 induced))

theorem finiteRankTrace_comp_comm {x : V →ₗ[k] W} (hx : x ≈ 0) (y : W →ₗ[k] V) :
    finiteRankTrace (y ∘ₗ x) = finiteRankTrace (x ∘ₗ y) :=
  have : IsNoetherian k x.range := FiniteRangeSetoid.equiv_zero_iff_hasNoetherianRange.mp hx
  (finiteRankTrace_comp_eq_trace (y ∘ₗ x.range.subtype) x.rangeRestrict).trans
    (finiteRankTrace_comp_eq_trace x.range.subtype (x.rangeRestrict ∘ₗ y)).symm

theorem finiteRankTrace_cycle {U : Type*} [AddCommGroup U] [Module k U] {x : V →ₗ[k] W} (hx : x ≈ 0)
    (y : W →ₗ[k] U) (z : U →ₗ[k] V) :
    finiteRankTrace (y ∘ₗ x ∘ₗ z) = finiteRankTrace (x ∘ₗ z ∘ₗ y) :=
  finiteRankTrace_comp_comm (x := x ∘ₗ z) (by grw [hx, zero_comp]) y

namespace FiniteRangeSetoid

variable {a a' b b' : End k V}

theorem equiv_mul (ha : a ≈ a') (hb : b ≈ b') : a * b ≈ a' * b' := equiv_comp hb ha

theorem equiv_sub (ha : a ≈ a') (hb : b ≈ b') : a - b ≈ a' - b' := by
  rw [equiv_iff_hasFiniteRange] at *
  simpa only [sub_sub_sub_comm] using ha.sub hb

theorem finiteRankTrace_lie_congr (ha : a ≈ a') :
    finiteRankTrace ⁅a, b⁆ = finiteRankTrace ⁅a', b⁆ := by
  have comm := finiteRankTrace_comp_comm (x := a - a') (by simpa only [sub_self] using equiv_sub ha (Setoid.refl a')) b
  simp only [comp_sub, sub_comp, map_sub, Ring.lie_def, End.mul_eq_comp] at comm ⊢
  linear_combination -comm

end FiniteRangeSetoid

open FiniteRangeSetoid

variable [CommRing K] [Algebra k K] [Module K V] [IsScalarTower k K V] [Module K W]
  [IsScalarTower k K W] (x : K)

def commutator : (V →ₗ[k] W) →ₗ[k] K →ₗ[k] V →ₗ[k] W :=
  (llcomp k V V W).compl₂ (Algebra.lsmul k k V).toLinearMap - (Algebra.lsmul k k _).toLinearMap.flip

@[simp] theorem commutator_apply (T : V →ₗ[k] W) (v : V) :
    T.commutator x v = T (x • v) - x • T v := rfl

theorem commutator_commutator_comm (T : V →ₗ[k] W) (y : K) :
    (T.commutator x).commutator y = (T.commutator y).commutator x := by
  ext
  simp only [commutator_apply, smul_sub, smul_smul, mul_comm x y]
  abel

theorem finiteRankTrace_commutator_comp {T : W →ₗ[k] V} (hT : T ≈ 0) (P : V →ₗ[k] W) :
    finiteRankTrace (T.commutator x ∘ₗ P) = -finiteRankTrace (T ∘ₗ P.commutator x) := by
  have leibniz : T.commutator x ∘ₗ P + T ∘ₗ P.commutator x =
      T ∘ₗ P ∘ₗ Algebra.lsmul k k V x - Algebra.lsmul k k V x ∘ₗ T ∘ₗ P := by
    ext
    simp
  rw [eq_neg_iff_add_eq_zero, ← map_add, leibniz, map_sub, finiteRankTrace_cycle hT, sub_self]

theorem finiteRankTrace_commutator_smulRight {T : W →ₗ[k] K} (hT : T ≈ 0) (w : W) :
    finiteRankTrace (T.commutator x ∘ₗ smulRight .id w) = 0 := by

  have commutes : commutator (smulRight .id w) x = (0 : K →ₗ[k] W) := ext (by simp [mul_smul])
  rw [finiteRankTrace_commutator_comp x hT, commutes, comp_zero, map_zero, neg_zero]

theorem finiteRankTrace_commutator_mul {T : W →ₗ[k] K} (hT : T.commutator x ≈ 0) (y : K) (w : W) :
    finiteRankTrace (T.commutator (y * x) ∘ₗ smulRight .id w) =
      finiteRankTrace (T.commutator x ∘ₗ smulRight .id (y • w)) +
        finiteRankTrace (T.commutator y ∘ₗ smulRight .id (x • w)) := by

  have leibniz : T.commutator (y * x) ∘ₗ smulRight .id w =
      T.commutator x ∘ₗ smulRight .id (y • w) + T.commutator y ∘ₗ smulRight .id (x • w) -
        (T.commutator x).commutator y ∘ₗ smulRight (.id : End k K) w := by
    ext φ
    simp [smul_smul, mul_sub, mul_comm, mul_left_comm]
    ring
  rw [leibniz, map_sub, finiteRankTrace_commutator_smulRight y hT, sub_zero, map_add]

end LinearMap
