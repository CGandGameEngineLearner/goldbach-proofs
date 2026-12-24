import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Curve/Extension/Constant.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open TensorProduct Submodule
open Field (IsDisjointCompositum)

noncomputable section

theorem Submodule.mem_baseChange_iInf_comap {R R' M N I : Type*} [CommRing R] [CommRing R']
    [Algebra R R'] [Module.Flat R R'] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Finite I] {f : I → M →ₗ[R] N} {P : I → Submodule R N} {t : R' ⊗[R] M}
    (mem : ∀ i, (f i).lTensor R' t ∈ (P i).baseChange R') :
    t ∈ (⨅ i, (P i).comap (f i)).baseChange R' := by

  classical
  cases nonempty_fintype I
  let q := LinearMap.pi fun i ↦ (P i).mkQ ∘ₗ f i
  have ker_eq : ⨅ i, (P i).comap (f i) = q.ker := by simp [q, LinearMap.ker_pi, LinearMap.ker_comp]

  have component (i) : piRight R R R' _ (q.lTensor R' t) i = 0 :=
    calc _ = (P i).mkQ.lTensor R' ((f i).lTensor R' t) := by
          exact t.inductionOn (by simp [q]) (by simp +contextual)
      _ = 0 := (Module.Flat.lTensor_exact R' (LinearMap.exact_subtype_mkQ (P i)) _).2 (mem i)
  have zero : q.lTensor R' t = 0 := (piRight R R R' _).map_eq_zero_iff.1 (funext component)

  rw [ker_eq]
  exact (Module.Flat.lTensor_exact R' q.exact_subtype_ker_map t).1 zero

namespace Curve

variable {k K k' E : Type*} [Field k] [Field K] [Field k'] [Field E] [Algebra k K] [Algebra k k']
  [Algebra k' E]

variable (k K k' E) in

abbrev IsConstantExtension (j : K →+* E := by exact algebraMap _ _) : Prop :=
  IsDisjointCompositum (algebraMap k k') j

namespace IsConstantExtension

theorem isFunctionField [IsFunctionField k K] [PerfectField k'] {j : K →+* E}
    (h : IsConstantExtension k K k' E j) : IsFunctionField k' E := by

  algebraize [(algebraMap k' E).comp (algebraMap k k')]
  have : Algebra.EssFiniteType k' E :=
    .of_adjoin_range_eq_top (j := ⟨j, h.commutes⟩) inferInstance h.adjoin_eq_top
  obtain ⟨t, ht⟩ := ‹IsFunctionField k K›
  exact .of_trdeg_eq_one <| by
    simpa using (h.isTranscendenceBasis ht.isTranscendenceBasis).lift_cardinalMk_eq_trdeg.symm

variable [Algebra K E] (h : IsConstantExtension k K k' E)
include h

theorem exists_isScalarTower : ∃ _ : Algebra k E, IsScalarTower k k' E ∧ IsScalarTower k K E :=
  let := ((algebraMap k' E).comp (algebraMap k k')).toAlgebra
  ⟨_, .of_algebraMap_eq' rfl, .of_algebraMap_eq fun c ↦ (h.commutes c).symm⟩

variable {R : Type*} (R' : Type*) [CommRing R] [CommRing R'] [Algebra R k] [IsFractionRing R k]
  [Algebra R' k'] [FaithfulSMul R' k'] [Algebra R R'] [Algebra R K] [Algebra R E] [Algebra R' E]
  [IsScalarTower R k K] [IsScalarTower R K E] [IsScalarTower R R' E] [IsScalarTower R' k' E]

theorem ker_liftEquiv [Module.Flat R R'] {B : Type*} [CommRing B] [Algebra R B]
    {j : B →ₐ[R] K} (hj : Function.Injective j) :
    RingHom.ker (AlgHom.liftEquiv R R' B E ((IsScalarTower.toAlgHom R K E).comp j)) = ⊥ := by

  algebraize [(algebraMap R' k').comp (algebraMap R R')]
  have : IsScalarTower R k' E := .to₁₃₄ R R' k' E
  have : IsScalarTower R k k' := .of_algebraMap_eq fun r ↦ (algebraMap k' E).injective <| by
    simp only [← h.commutes, ← IsScalarTower.algebraMap_apply]
  have := (Module.flat_iff_of_isLocalization k (nonZeroDivisors R) K).1 inferInstance
  let ι := TensorProduct.map (IsScalarTower.toAlgHom R R' k').toLinearMap j.toLinearMap
  have hι : Function.Injective ι :=
    TensorProduct.map_injective_of_flat_flat' _ _ (FaithfulSMul.algebraMap_injective R' k') hj
  let e := (IsLocalization.moduleTensorEquiv (nonZeroDivisors R) k k' K).symm
  obtain ⟨μ, injective, μ_tmul⟩ := h.exists_algHom_tensorProduct_injective
  have factors (x) :
      AlgHom.liftEquiv R R' B E ((IsScalarTower.toAlgHom R K E).comp j) x = μ (e (ι x)) := by
    induction x with
    | tmul r b =>
      simpa [← Algebra.smul_def] using! (μ_tmul (algebraMap R' k' r) (j b)).symm
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [← RingHom.injective_iff_ker_eq_bot, funext factors]
  exact (injective.comp e.injective).comp hι

theorem mem_span_image_of_mul_mem_adjoin [IsDedekindDomain R] {I : Type*} [Finite I] {τ : I → K}
    (ne : ∃ i, τ i ≠ 0) {B : I → Subalgebra R K} {y : E}
    (hy : ∀ i, y * algebraMap K E (τ i) ∈ Algebra.adjoin R' (algebraMap K E '' B i)) :
    y ∈ span R' (algebraMap K E '' {φ | ∀ i, φ * τ i ∈ B i}) := by

  have : FaithfulSMul R K := .trans R k K
  have : FaithfulSMul R E := .trans R K E
  have : FaithfulSMul R R' := .tower_bot R R' E
  have := (FaithfulSMul.algebraMap_injective R' k').isDomain
  let μ := AlgHom.liftEquiv R R' K E (IsScalarTower.toAlgHom R K E)
  have injective : Function.Injective μ :=
    (RingHom.injective_iff_ker_eq_bot μ).2 (h.ker_liftEquiv R' (j := .id R K) fun _ _ ↦ id)

  have span_eq (N : Submodule R K) :
      span R' (algebraMap K E '' N) = (N.baseChange R').map μ.toLinearMap := by
    simp [μ, baseChange_eq_span, map_span, Set.image_image]
  let P (i) := (B i).toSubmodule
  have lifts (i) : ∃ s ∈ (P i).baseChange R', μ s = y * algebraMap K E (τ i) :=
    (span_eq (P i)).le <|
      (Algebra.adjoin_coe_eq_span R' ((B i).toSubring.map (algebraMap K E))).le (hy i)
  choose s mem eq using lifts

  obtain ⟨j, ne⟩ := ne
  obtain ⟨t, rfl⟩ : ∃ t, μ t = y := by
    use s j * 1 ⊗ₜ (τ j)⁻¹
    rw [map_mul, eq]
    simp [μ, ne]
  let f (i) := LinearMap.mulRight R (τ i)
  have product (i) : μ ((f i).lTensor R' t) = μ t * algebraMap K E (τ i) :=
    t.inductionOn (by simp [μ, f]) (by simp +contextual [add_mul])
  have s_eq (i) : (f i).lTensor R' t = s i := injective ((product i).trans (eq i).symm)

  have set_eq : {φ | ∀ i, φ * τ i ∈ B i} = (⨅ i, (P i).comap (f i) :) := by
    simp [P, f, Set.ext_iff]
  rw [set_eq, span_eq]
  exact mem_map_of_mem (mem_baseChange_iInf_comap (by simpa only [s_eq]))

end IsConstantExtension

theorem exists_isConstantExtension (k K k' : Type) [Field k] [CharZero k] [Field K]
    [Field k'] [Algebra k K] [Algebra k k'] [IsIntegrallyClosedIn k K] [IsFunctionField k K] :
    ∃ (E : Type) (_ : Field E) (_ : Algebra k' E) (_ : Algebra K E) (_ : IsFunctionField k' E),
      IsConstantExtension k K k' E := by
  obtain ⟨E, _, _, _, _, j, hj⟩ := FunctionField.exists_isFieldBaseChange k K k'
  let := j.toAlgebra
  have extension : IsConstantExtension k K k' E := hj.isDisjointCompositum
  have := Algebra.charZero_of_charZero k k'
  exact ⟨E, _, _, _, extension.isFunctionField, extension⟩

end Curve
