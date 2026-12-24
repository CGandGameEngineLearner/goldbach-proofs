import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.CenterManuscripts.PlaneHighFiniteness.H07Centre
import Conjectures.CenterManuscripts.PlaneHighFiniteness.H08Constant
import Conjectures.CenterManuscripts.PlaneHighFiniteness.H09Fibre
import Conjectures.CenterManuscripts.PlaneHighFiniteness.H20SmoothAffine

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Curve/VectorField/TangentField.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open FunctionField KaehlerDifferential

namespace Curve

variable {A B K L : Type*} [CommRing A] [CommRing B] [Field K] [Field L] [Algebra A B] [Algebra K L]
  {ρ : B →+* L} {δ : B → B} {θ : Ω[L⁄K]} {b : B} {P : Place K L} {f : L}

theorem exists_diff_ne_zero_of_adjoin_eq_top [IsFunctionField K L] {ι : Type*} {y : ι → L}
    (generates : IntermediateField.adjoin K (Set.range y) = ⊤) : ∃ i, diff K (y i) ≠ 0 := by
  obtain ⟨t, ht⟩ := IsFunctionField.exists_isSeparating (k := K) (K := L)
  by_contra! kills
  exact ht.diff_ne_zero ((D K L).apply_eq_zero_of_isSeparable (Set.forall_mem_range.2 kills)
    (isSeparable_algebraMap (⟨t, generates.ge trivial⟩ : IntermediateField.adjoin K _)))

variable (A ρ δ θ) in

structure IsTangentField : Prop where
  essFiniteType : Algebra.EssFiniteType A B

  constant (a : A) : ρ (algebraMap A B a) ∈ (algebraMap K L).range

  adjoin_eq_top : IntermediateField.adjoin K (Set.range ρ) = ⊤

  smul_D (f g : B) : δ f • D A B g = δ g • D A B f

  diff_eq (f : B) : diff K (ρ f) = ρ (δ f) • θ

namespace IsTangentField

variable (h : IsTangentField A ρ δ θ)
include h

theorem baseChange {K' L' : Type*} [Field K'] [Field L'] [Algebra K K']
    [Algebra K L'] [Algebra K' L']
    [Algebra L L'] [IsScalarTower K K' L'] [IsScalarTower K L L']
    (extension : IsConstantExtension K L K' L') :
    IsTangentField A ((algebraMap L L').comp ρ) δ (map K K' L L' θ) where
  essFiniteType := h.essFiniteType
  constant a := (h.constant a).elim fun c hc ↦
    ⟨algebraMap K K' c, by simp [← hc, ← IsScalarTower.algebraMap_apply]⟩
  adjoin_eq_top := by simpa [Set.range_comp] using extension.adjoin_image_eq_top h.adjoin_eq_top
  smul_D := h.smul_D
  diff_eq f := by simpa using congrArg (map K K' L L') (h.diff_eq f)

theorem exists_diff_ne_zero [IsFunctionField K L] : ∃ f, diff K (ρ f) ≠ 0 :=
  exists_diff_ne_zero_of_adjoin_eq_top h.adjoin_eq_top

theorem ne_zero [IsFunctionField K L] : θ ≠ 0 :=
  h.exists_diff_ne_zero.elim fun f hf ↦ right_ne_zero_of_smul (h.diff_eq f ▸ hf)

theorem diff_ne_zero [IsFunctionField K L] (ne : ρ (δ b) ≠ 0) : diff K (ρ b) ≠ 0 :=
  (h.diff_eq b).trans_ne (smul_ne_zero ne h.ne_zero)

section Jacobian

variable {W : Type*} [CommRing W] [Algebra W K] [IsFractionRing W K] [Algebra W L]
    [IsScalarTower W K L]

theorem isFractionRing_adjoin : IsFractionRing (Algebra.adjoin W (Set.range ρ)) L :=
  Subalgebra.isFractionRing_of_adjoin_eq_top h.adjoin_eq_top Algebra.subset_adjoin

variable [PerfectField K] [IsFunctionField K L] {U : ValuationSubring L}
  (unit : IsUnitIn U (ρ (δ b)))
include unit

theorem isLocalCoordinates_localAt_adjoin
    (base : ∀ a, ρ (algebraMap A B a) ∈ (algebraMap W L).range) :
    IsLocalCoordinates (localAt (Algebra.adjoin W (Set.range ρ)) U) fun _ : Fin 1 ↦ ρ b := by

  have := h.essFiniteType
  have : FaithfulSMul W L := .trans W K L
  let := (ρ.comp (algebraMap A B)).toAlgebra
  obtain ⟨e, he⟩ := RingHom.exists_comp_eq_of_forall_mem_range
    (FaithfulSMul.algebraMap_injective W L) (algebraMap A L) base
  let := e.toAlgebra
  have : IsScalarTower A W L := .of_algebraMap_eq fun a ↦ (he a).symm
  have : Algebra.EssFiniteType W (Algebra.adjoin W (Set.range ρ)) := .adjoin_range (R := A) ⟨ρ, fun _ ↦ rfl⟩
  have : IsFractionRing (Algebra.adjoin W (Set.range ρ)) L := h.isFractionRing_adjoin
  let S := localAt (Algebra.adjoin W (Set.range ρ)) U
  let σ : B →+* S := ρ.codRestrict _ fun f ↦ le_localAt (Algebra.adjoin W (Set.range ρ)) U (Algebra.subset_adjoin ⟨f, rfl⟩)

  have over_K : Transcendental K (ρ b) :=
    transcendental_of_diff_ne_zero (h.diff_ne_zero unit.ne_zero)
  have over_W : Transcendental W (ρ b) := over_K.restrictScalars (IsFractionRing.injective W K)

  let := σ.toAlgebra
  have : IsScalarTower A B S := .of_algebraMap_eq fun a ↦ rfl
  have proportional (f) : σ (δ b) • D W S (σ f) = σ (δ f) • D W S (σ b) := by
    simpa using! congrArg (map A W B S) (h.smul_D b f)
  let N := Submodule.span S (.range fun _ : Fin 1 ↦ D W S (σ b))
  have invertible : IsUnit (σ (δ b)) := isUnitIn_iff_isUnit.1 <|
    isUnitIn_localAt_of_valuation_eq_one (σ (δ b)).2 (U.valuation_eq_one_iff_isUnitIn.2 unit)
  have multiple (f) : D W S (σ f) ∈ N := by
    rw [← N.smul_mem_iff_of_isUnit invertible, proportional]
    exact N.smul_mem _ (Submodule.subset_span ⟨0, rfl⟩)
  have span : N = ⊤ := eq_top_mono (Submodule.span_le.2 (Set.range_subset_iff.2 multiple))
    (span_range_eq_top_of_eq_localAt (y := σ) rfl)
  exact ⟨algebraicIndependent_unique_type_iff.2 over_W, fun _ ↦ (σ b).2, span⟩

omit unit in

theorem exists_mul_pow_mem_adjoin [IsDomain W] [IsIntegrallyClosed W]
    (base : ∀ a, ρ (algebraMap A B a) ∈ (algebraMap W L).range) (integral : IsIntegral (Algebra.adjoin W (Set.range ρ)) f) (b) :
    ∃ n : ℕ, f * ρ (δ b) ^ n ∈ (Algebra.adjoin W (Set.range ρ)) := by

  let I := (1 : Submodule (Algebra.adjoin W (Set.range ρ)) L).colon {f}
  suffices ⟨ρ (δ b), Algebra.subset_adjoin ⟨_, rfl⟩⟩ ∈ I.radical by
    simpa [I, Ideal.mem_radical_iff, Subalgebra.smul_def, mul_comm f] using this
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
  rintro p ⟨le, _⟩

  obtain ⟨U, hU, rfl⟩ := exists_eq_centre p
  by_contra unit
  rw [notMem_centre, U.valuation_eq_one_iff_isUnitIn] at unit
  have chart := h.isLocalCoordinates_localAt_adjoin unit base
  have := chart.isFractionRing
  have := chart.isIntegrallyClosed
  obtain ⟨⟨_, s, hs, one, cleared⟩, rfl⟩ :=
    IsIntegrallyClosed.isIntegral_iff.1 (integral.tower_top (A := localAt (Algebra.adjoin W (Set.range ρ)) U))
  have denominator : ⟨s, hs⟩ ∈ I := by simpa [I, Subalgebra.smul_def]
  exact (notMem_centre hU).2 one (le denominator)

end Jacobian

variable [PerfectField K] [IsFunctionField K L]

section Place

variable (regular : ∀ f, ρ f ∈ P.ring) (unit : IsUnitIn P.ring (ρ (δ b)))
include regular unit

theorem coe_localAt_adjoin :
    (localAt (Algebra.adjoin K (.range ρ)) P.ring : Set L) = P.ring := by
  have subset := (adjoin_subset_iff P.algebraMap_mem_ring).2 (Set.range_subset_iff.2 regular)
  have chart := h.isLocalCoordinates_localAt_adjoin unit h.constant
  have := chart.isFractionRing
  have := chart.isIntegrallyClosed
  exact (dominates_localAt subset).coe_eq_of_trdeg_le_one (IsFunctionField.trdeg_eq K L).le

theorem mapsTo_ring {R : Type*} [CommRing R] [Algebra R L] (E : Derivation R L L)
    (constants : ∀ c, E (algebraMap K L c) ∈ P.ring) (coordinate : E (ρ b) ∈ P.ring) :
    Set.MapsTo E P.ring P.ring := fun f hf ↦ by

  let S := localAt (Algebra.adjoin K (.range ρ)) P.ring
  have eq : (S : Set L) = P.ring := h.coe_localAt_adjoin regular unit
  have chart : IsLocalCoordinates S fun _ : Fin 1 ↦ ρ b :=
    h.isLocalCoordinates_localAt_adjoin unit h.constant
  exact E.map_mem_of_span_eq_top chart.span_eq_top S.subtype (fun g _ ↦ mul_mem (eq.le g.2))
    constants (fun _ ↦ coordinate) ⟨f, eq.ge hf⟩

theorem ordForm_diff_eq_zero : P.ordForm (diff K (ρ b)) = 0 :=
  P.ordForm_diff_eq_zero_of_mapsTo (regular b) <| h.mapsTo_ring regular unit _ (by simp)
    (by simp [derivation_self (h.diff_ne_zero unit.ne_zero)])

theorem ordForm_eq_zero : P.ordForm θ = 0 := by
  simpa [h.diff_eq, P.ordForm_smul unit.ne_zero h.ne_zero, P.ord_eq_zero_of_isUnitIn unit]
    using h.ordForm_diff_eq_zero regular unit

end Place

theorem ord_sub_eq_one {ξ : B → K} (value : ∀ f, P ∈ fibre K (ρ f) (ξ f))
    (hb : ξ (δ b) ≠ 0) : P.ord (ρ b - algebraMap K L (ξ b)) = 1 := by
  have regular (f) : ρ f ∈ P.ring := fibre.valuation_le_one (value f)
  have unit : IsUnitIn P.ring (ρ (δ b)) :=
    P.isUnitIn_ring_iff.2 (fibre.valuation_eq_one (value _) hb)
  exact P.ord_eq_one_of_ordForm_diff_eq_zero (by simpa using h.diff_ne_zero unit.ne_zero) (value b)
    (by simpa using h.ordForm_diff_eq_zero regular unit)

end IsTangentField

section Coordinate

variable [IsFunctionField K L]

omit [IsFunctionField K L] in

theorem IsFractionRing.adjoin_range_eq_top [Algebra B L] [IsFractionRing B L] :
    IntermediateField.adjoin K (.range (algebraMap B L)) = ⊤ :=
  top_unique <| (IsFractionRing.closure_range_algebraMap B L).ge.trans
    (Subfield.closure_mono Set.subset_union_right)

variable [Algebra A K] [Algebra A L] [Algebra B L] [IsScalarTower A K L] [IsScalarTower A B L]
  [Algebra.EssFiniteType A B] [FaithfulSMul B L]

theorem exists_isTangentField_of_span_eq_top {u : B} (span : Submodule.span B {D A B u} = ⊤)
    (generates : IntermediateField.adjoin K (.range (algebraMap B L)) = ⊤) :
    ∃ δ : B → B, δ u = 1 ∧ IsTangentField A (algebraMap B L) δ (diff K (algebraMap B L u)) := by
  choose δ hδ using fun f ↦ (Submodule.span_singleton_eq_top_iff B _).1 span (D A B f)
  have field : IsTangentField A (algebraMap B L) δ (diff K (algebraMap B L u)) :=
    { essFiniteType := inferInstance
      constant a := ⟨algebraMap A K a, by simp [← IsScalarTower.algebraMap_apply]⟩
      adjoin_eq_top := generates
      smul_D f g := by rw [← hδ f, ← hδ g, smul_comm]
      diff_eq f := by simpa using (congrArg (map A K B L) (hδ f)).symm }
  have one : algebraMap B L (δ u) = 1 :=
    smul_left_injective L field.ne_zero (by simp [← field.diff_eq])
  exact ⟨δ, by simpa using one, field⟩

variable (A) in

theorem exists_isTangentField_of_formallySmooth [IsDomain A] [FaithfulSMul A K]
    [Algebra.IsAlgebraic A K] [IsLocalRing B] [Algebra.FormallySmooth A B]
    (generates : IntermediateField.adjoin K (.range (algebraMap B L)) = ⊤) : ∃ (u : B) (δ : B → B),
      δ u = 1 ∧ IsTangentField A (algebraMap B L) δ (diff K (algebraMap B L u)) := by

  have : FaithfulSMul A L := .trans A K L
  have : FaithfulSMul A B := .tower_bot A B L
  obtain ⟨τ, _, u, over_A : AlgebraicIndependent A u, span⟩ :=
    Algebra.FormallySmooth.exists_algebraicIndependent_span_eq_top (span_range_derivation A B)
  have over_K : AlgebraicIndependent K (IsScalarTower.toAlgHom A B L ∘ u) :=
    (over_A.map' (FaithfulSMul.algebraMap_injective B L)).extendScalars K
  have : Subsingleton τ := Fintype.card_le_one_iff_subsingleton.1 <| by
    simpa [IsFunctionField.trdeg_eq K L] using over_K.lift_cardinalMk_le_trdeg

  refine ⟨∑ i, u i, exists_isTangentField_of_span_eq_top (eq_top_mono ?_ span) generates⟩
  exact Submodule.span_mono (Set.range_subset_iff.2 fun i ↦ by simp [Fintype.sum_subsingleton u i])

theorem Place.exists_isTangentField [PerfectField K] (P : Place K L) :
    ∃ (u : P.ring) (δ : _), δ u = 1 ∧ IsTangentField K P.ring.subtype δ (diff K u.1) :=
  let u : P.ring := ⟨P.uniformizer, P.uniformizer_mem_ring⟩
  have span : Submodule.span P.ring {D K P.ring u} = ⊤ := by
    simpa using P.span_D_eq_top (u := u) P.ord_uniformizer
  ⟨u, exists_isTangentField_of_span_eq_top span IsFractionRing.adjoin_range_eq_top⟩

end Coordinate

open Polynomial Bivariate

theorem bivariate_range_aevalAeval (x y : B) :
    (aevalAeval (R := A) x y).range = Algebra.adjoin A {x, y} := by
  rw [← Matrix.range_cons_cons_empty x y ![], Algebra.adjoin_range_eq_range_aeval]
  ext
  simp [(equivMvPolynomial A).surjective.exists, aeval_equivMvPolynomial]

end Curve
