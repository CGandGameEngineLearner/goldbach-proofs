import Mathlib
import Conjectures.CenterManuscripts.HilbertRationalUnconditional.V104
import Conjectures.CenterManuscripts.HilbertRationalUnconditional.V105
import Conjectures.CenterManuscripts.HilbertRationalUnconditional.V106
import Conjectures.CenterManuscripts.HilbertRationalUnconditional.V107

-- Merged module: Conjectures.CenterManuscripts.PlaneHighFiniteness.H22TangentField
section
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
end

-- Merged module: Conjectures.CenterManuscripts.PlaneHighFiniteness.H05LinearSys
noncomputable section
/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Curve/Divisor/LinearSystem.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open IntermediateField Module Polynomial WithZero


namespace Curve

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

theorem LinearIndependent.transcendental_div [IsIntegrallyClosedIn k K] {ι : Type*}
    {f : ι → K} (hf : LinearIndependent k f) {i j : ι} (hij : i ≠ j) :
    Transcendental k (f i / f j) := by
  intro algebraic
  obtain ⟨c, hc⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral algebraic.isIntegral
  have proportional : (1 : k) • f i = c • f j := by
    rw [one_smul, Algebra.smul_def, hc, div_mul_cancel₀ _ (hf.ne_zero j)]
  exact hij (hf.eq_of_smul_apply_eq_smul_apply 1 c i j one_ne_zero proportional)

structure Divisor.IsBasePointFree (D : Divisor k K) (V : Submodule k K) : Prop where

  le_sections : V ≤ D.sections

  exists_valuation_eq : ∀ P : Place k K, ∃ f ∈ V, P.1 f = exp (D P)

namespace Divisor

variable [IsFunctionField k K] {D E : Divisor k K} {V : Submodule k K}

theorem exists_isBasePointFree (hV : 0 < finrank k V) : ∃ D : Divisor k K, D.IsBasePointFree V := by

  have := finite_of_finrank_pos hV
  let b := finBasis k V
  have := Fin.pos_iff_nonempty.1 hV
  let D := Finset.univ.sup' Finset.univ_nonempty fun i ↦ -div k (b i : K)
  have least (E : Divisor k K) : V ≤ E.sections ↔ D ≤ E := by
    rw [← V.map_subtype_top, ← b.span_eq, Submodule.map_span_le]
    simp [D, mem_sections_iff_div_add_nonneg, b.ne_zero, neg_le_iff_add_nonneg']
  have le := (least D).2 le_rfl

  refine ⟨D, le, fun P ↦ by_contra fun base_point ↦ ?_⟩
  have smaller : D ≤ D - .single P 1 :=
    (least _).1 fun f hf ↦ mem_sections_sub_single (le hf) fun eq ↦ base_point ⟨f, hf, eq⟩
  simpa using smaller P

theorem IsBasePointFree.exists_forall_valuation_eq [Infinite k] (hV : D.IsBasePointFree V)
    {S : Set (Place k K)} (hS : S.Finite) : ∃ t ∈ V, t ≠ 0 ∧ ∀ P ∈ S, P.1 t = exp (D P) := by

  obtain ⟨Q⟩ : Nonempty (Place k K) := inferInstance
  have := (hS.insert Q).to_subtype
  choose g mem size using hV.exists_valuation_eq
  obtain ⟨t, large⟩ := Valuation.exists_forall_le_map (fun P : ↥(insert Q S) ↦ P.val.1)
    (fun _ ↦ V.subtype) fun P ↦ ⟨g P, mem P⟩
  have unit (P) (hP : P ∈ insert Q S) : P.1 (t : K) = exp (D P) :=
    (hV.le_sections t.2 P).antisymm ((size P).ge.trans (large ⟨P, hP⟩))
  exact ⟨t, t.2, Q.ne_zero_of_valuation_eq (unit Q (.inl rfl)), fun P hP ↦ unit P (.inr hP)⟩

open Submodule in

theorem finrank_add_finrank_le_add_ell [Infinite k] {A : Divisor k K} {U W X Y : Submodule k K}
    [FiniteDimensional k U] (hX : D.IsBasePointFree X) (hY : E.IsBasePointFree Y)
    (hV : V ≤ (D + A).sections) (hW : W ≤ (E + A).sections) (le : X * W ⊔ Y * V ≤ U) :
    finrank k V + finrank k W ≤ finrank k U + A.ell := by

  obtain ⟨s, s_mem, hs, -⟩ := hX.exists_forall_valuation_eq Set.finite_empty
  obtain ⟨t, t_mem, ht, t_unit⟩ := hY.exists_forall_valuation_eq (D.finite_setOf_valuation_ne hs)

  have sum : (k ∙ t) * V ⊔ (k ∙ s) * W ≤ U := by
    grw [← le, sup_comm]
    gcongr <;> simpa
  have inter : (k ∙ t) * V ⊓ (k ∙ s) * W ≤ (k ∙ s * t) * A.sections := by

    simp only [span_singleton_mul]
    rintro _ ⟨⟨v, hv, rfl⟩, w, hw, eq⟩
    obtain ⟨c, rfl⟩ : s ∣ v := hs.isUnit.dvd
    obtain rfl : w = t * c := by simpa [mul_left_comm t, hs] using eq
    refine ⟨c, fun P ↦ ?_, by simp [mul_assoc, mul_left_comm]⟩
    obtain unit | zero := eq_or_ne (P.1 s) (exp (D P))
    · simpa [unit] using hV hv P
    · simpa [t_unit P zero] using hW hw P
  have := finiteDimensional_of_le hV
  have := finiteDimensional_of_le hW
  grw [← finrank_span_singleton_mul ht V, ← finrank_span_singleton_mul hs W,
    ← finrank_sup_add_finrank_inf_eq, finrank_mono sum, finrank_mono inter,
    finrank_span_singleton_mul (mul_ne_zero hs ht), ell]

theorem span_sections_eq_top [PerfectField k] [IsIntegrallyClosedIn k K] {t : K}
    (ht : Transcendental k t) (hD : finrank k⟮t⟯ K + (2 * genus k K - 1) ≤ D.deg) :
    Submodule.span k⟮t⟯ (D.sections : Set K) = ⊤ := by

  have := finiteDimensional_adjoin ht
  obtain ⟨E, rfl⟩ : ∃ E, D = poles k t + E := ⟨D - poles k t, by simp⟩
  have top : E.approximable = ⊤ :=
    approximable_eq_top_of_le_deg (by simpa [deg_poles_eq_finrank] using hD)
  exact Submodule.eq_top_of_finrank_eq
    (mod_cast (finrank_span_sections ht top).trans (deg_poles_eq_finrank t))

variable [IsAlgClosed k]

theorem finrank_add_finrank_le_finrank_mul_add_one {V W : Submodule k K}
    (hV : 0 < finrank k V) (hW : 0 < finrank k W) :
    finrank k V + finrank k W ≤ finrank k ↥(V * W) + 1 := by

  have := finite_of_finrank_pos hV
  have := finite_of_finrank_pos hW
  obtain ⟨D, hD⟩ := exists_isBasePointFree hV
  obtain ⟨E, hE⟩ := exists_isBasePointFree hW
  simpa using finrank_add_finrank_le_add_ell (A := 0) (U := V * W) hD hE
    (by simp [hD.le_sections]) (by simp [hE.le_sections]) (by simp [mul_comm])

theorem isBasePointFree_sections (hD : 2 * genus k K ≤ D.deg) : D.IsBasePointFree D.sections :=
  ⟨le_rfl, fun P ↦ exists_mem_sections_valuation_eq hD P.deg_eq_one⟩

theorem IsBasePointFree.mul_sections (hV : D.IsBasePointFree V)
    (hE : 2 * genus k K - 1 ≤ E.deg - D.deg) : V * E.sections = (D + E).sections := by

  have mul_le : V * E.sections ≤ (D + E).sections :=
    Submodule.mul_le.2 fun f hf g ↦ mul_mem_sections (hV.le_sections hf)
  have := Submodule.finiteDimensional_of_le mul_le
  have pencil : E.ell + E.ell ≤ finrank k ↥(V * E.sections) + (E - D).ell :=
    finrank_add_finrank_le_add_ell hV hV (by simp) (by simp) (by simp)
  have nonneg : 0 ≤ D.deg := by
    obtain ⟨s, mem, ne, -⟩ := hV.exists_forall_valuation_eq Set.finite_empty
    exact deg_nonneg_of_mem_sections (hV.le_sections mem) ne
  have count : (D + E).ell + (E - D).ell = E.ell + E.ell := by
    zify
    iterate 3 rw [ell_eq_deg_add_one_sub_genus_of_le_deg]
    all_goals grind
  exact Submodule.eq_of_le_of_finrank_le mul_le (by grind [ell])

end Divisor

variable [IsFunctionField k K] [IsAlgClosed k] {ω : Ω[K⁄k]}

theorem Divisor.clifford (hω : ω ≠ 0) {D : Divisor k K} (hD : 0 < D.ell)
    (hspecial : 0 < (divForm ω - D).ell) : 2 * (D.ell : ℤ) ≤ D.deg + 2 := by

  have product : D.sections * (divForm ω - D).sections ≤ (divForm ω).sections :=
    Submodule.mul_le.2 fun _ hf _ hg ↦ by simpa using mul_mem_sections hf hg
  have sum_le : D.ell + (divForm ω - D).ell ≤ (divForm ω).ell + 1 :=
    (Divisor.finrank_add_finrank_le_finrank_mul_add_one hD hspecial).trans
      (Nat.succ_le_succ (Submodule.finrank_mono product))
  have difference : (D.ell : ℤ) - (divForm ω - D).ell = D.deg + 1 - genus k K := riemann_roch hω D
  grind [ell_divForm_eq_genus hω]

theorem mul_lt_finrank_pow_mul {x : K} (hx : diff k x ≠ 0) (hg : 2 ≤ genus k K) {j l : ℕ}
    {V : Submodule k K} (le : V ≤ pluricanonical k x l) (hj : j < finrank k V) (m : ℕ) :
    m * (j + min j (genus k K)) < finrank k ↥(V ^ m * pluricanonical k x (l + 2)) := by

  let C := divForm (diff k x)
  obtain ⟨M, free⟩ := Divisor.exists_isBasePointFree hj.pos
  have lower : (j + min j (genus k K) :) ≤ M.deg := by
    have lt : j < M.ell := hj.trans_le (Submodule.finrank_mono free.le_sections)
    have special := Divisor.clifford hx (D := M)
    have nonspecial := riemann_roch hx M
    omega
  have upper : M.deg ≤ (l • C).deg := Divisor.deg_mono fun P ↦ by
    obtain ⟨f, hf, size⟩ := free.exists_valuation_eq P
    simpa [C, size] using le hf P

  have pencil (D : Divisor k K) (large : 2 * genus k K - 1 ≤ D.deg - M.deg) :
      V ^ m * D.sections = (m • M + D).sections := by
    induction m generalizing D with
    | zero => simp
    | succ m ih =>
      have still_large : 2 * genus k K - 1 ≤ (M + D).deg - M.deg := by
        rw [map_add]
        omega
      rw [pow_succ, mul_assoc, free.mul_sections large, ih _ still_large, succ_nsmul, add_assoc]

  have large : 2 * genus k K - 1 ≤ ((l + 2) • C).deg - M.deg := by
    rw [add_nsmul, map_add, deg_nsmul_divForm hx 2]
    omega
  rw [pencil _ large]
  zify at lower ⊢
  calc _ < (m • M + (l + 2) • C).deg + 1 - genus k K := by
        grw [map_add, map_nsmul, nsmul_eq_mul, ← lower]
        omega
    _ ≤ (m • M + (l + 2) • C).ell := Divisor.deg_add_one_sub_genus_le_ell _

end Curve
end

-- Merged module: Conjectures.CenterManuscripts.PlaneHighFiniteness.H12Degree
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Curve/PlaneModel/Degree.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open IntermediateField Module MvPolynomial

namespace Curve

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {D : Divisor k K}
  {G : MvPolynomial (Fin 2) k} {x y : K}

theorem Divisor.aeval_mem_sections_nsmul {σ : Type*} (hD : 0 ≤ D) {z : σ → K}
    (hz : ∀ i, z i ∈ D.sections) {H : MvPolynomial σ k} {n : ℕ} (hH : H.totalDegree ≤ n) :
    aeval z H ∈ (n • D).sections := fun P ↦ by
  simpa [← WithZero.exp_nsmul] using P.1.map_aeval_le_mul_pow (M := 1)
    (fun _ ↦ P.algebraMap_mem_ring _) (WithZero.exp_le_exp.2 (hD P)) (fun i ↦ hz i P) hH

variable [IsFunctionField k K]

theorem pow_mem_sections_poles (f : K) {i n : ℕ} (le : i ≤ n) :
    f ^ i ∈ (n • poles k f).sections :=
  Divisor.sections_mono (nsmul_le_nsmul_left (poles_nonneg f) le)
    (Divisor.pow_mem_sections (mem_sections_poles f) i)

theorem IsIrreducibleEquation.degreeOf_zero_mul_finrank (hG : IsIrreducibleEquation G x y) :
    G.degreeOf 0 * finrank k⟮x, y⟯ K = finrank k⟮y⟯ K := by
  by_cases hy : IsAlgebraic k y
  ·
    have constant : G.degreeOf 0 = 0 := by
      by_contra involves
      have free : AlgebraicIndependent k (![x, y] ∘ (finSuccEquiv 1).symm ∘ some) :=
        .of_degreeOf_ne_zero (fun H ↦ (hG.aeval_eq_zero_iff_dvd H).1) _ involves
      exact free.transcendental 0 hy
    simp [finrank_adjoin_eq_zero hy, constant]
  ·
    rw [← (hG.swap hy).degreeOf_mul_finrank, Set.pair_comm y,
      ← degreeOf_rename_of_injective (Equiv.swap 0 1).injective 0, Equiv.swap_apply_left]

theorem IsIrreducibleEquation.degreeOf_add_le_finrank_add (hG : IsIrreducibleEquation G x y) :
    G.degreeOf 1 + G.degreeOf 0 ≤ finrank k⟮x⟯ K + finrank k⟮y⟯ K := by
  have := finiteDimensional_adjoin hG.transcendental
  have pos : 0 < finrank k⟮x, y⟯ K :=
    pos_of_mul_pos_right (finrank_pos.trans_eq hG.degreeOf_mul_finrank.symm) zero_le
  rw [← hG.degreeOf_mul_finrank, ← hG.degreeOf_zero_mul_finrank, ← add_mul]
  exact Nat.le_mul_of_pos_right _ pos

theorem IsIrreducibleEquation.totalDegree_le_finrank_add (hG : IsIrreducibleEquation G x y) :
    G.totalDegree ≤ finrank k⟮x⟯ K + finrank k⟮y⟯ K :=
  totalDegree_le_iff_fin_two.2 fun e he ↦ by
    linarith [monomial_le_degreeOf 0 he, monomial_le_degreeOf 1 he, hG.degreeOf_add_le_finrank_add]

theorem finrank_le_of_aeval_mul_eq {u : K} {w : ℕ} {A B : MvPolynomial (Fin 2) k}
    (hA : A.totalDegree ≤ w) (hB : B.totalDegree ≤ w) (ne : aeval ![x, y] A ≠ 0)
    (eq : aeval ![x, y] A * u = aeval ![x, y] B) :
    finrank k⟮u⟯ K ≤ w * (finrank k⟮x⟯ K + finrank k⟮y⟯ K) := by

  let E := poles k x + poles k y
  have coordinate : ∀ i, ![x, y] i ∈ E.sections := Fin.forall_fin_two.2
    ⟨Divisor.sections_mono (le_add_of_nonneg_right (poles_nonneg y)) (mem_sections_poles x),
      Divisor.sections_mono (le_add_of_nonneg_left (poles_nonneg x)) (mem_sections_poles y)⟩
  have mem {Q : MvPolynomial (Fin 2) k} (hQ : Q.totalDegree ≤ w) :
      aeval ![x, y] Q ∈ (w • E).sections :=
    Divisor.aeval_mem_sections_nsmul (add_nonneg (poles_nonneg x) (poles_nonneg y)) coordinate hQ
  zify
  simpa [E, deg_poles_eq_finrank, mul_add] using
    Divisor.finrank_le_deg_of_mul_mem ne (mem hA) (eq ▸ mem hB)

namespace IsPlaneModel

variable (h : IsPlaneModel G x y)
include h

theorem finrank_snd_eq_degreeOf : finrank k⟮y⟯ K = G.degreeOf 0 := by
  rw [← h.degreeOf_zero_mul_finrank, h.adjoin_eq_top, IntermediateField.finrank_top, mul_one]

theorem finrank_snd_le_totalDegree : finrank k⟮y⟯ K ≤ G.totalDegree :=
  h.finrank_snd_eq_degreeOf.trans_le (degreeOf_le_totalDegree G 0)

end IsPlaneModel

end Curve
end

-- Merged module: Conjectures.CenterManuscripts.PlaneHighFiniteness.H17Punctured
noncomputable section
/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Curve/Pointed/Punctured.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open FunctionField Module


namespace Curve.Place

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsFunctionField k K] (x : Place k K)

section Normal

variable [PerfectField k]

theorem exists_isSeparating_mem_affineRing : ∃ t ∈ x.affineRing, IsSeparating k t ∧ 1 < x.1 t := by

  obtain ⟨P, hP⟩ := exists_ne x
  obtain ⟨t, regular, zero⟩ := exists_mem_affineRing_ord_eq_one hP
  have ht := isSeparating_iff_diff_ne_zero.2 (P.diff_ne_zero_of_ord_eq_one zero)
  obtain ⟨Q, pole⟩ := exists_one_lt_valuation_of_transcendental ht.transcendental
  obtain rfl : Q = x := by_contra fun ne ↦ pole.not_ge (regular Q ne)
  exact ⟨t, regular, ht, pole⟩

theorem exists_affineRing_eq_integralOver :
    ∃ t, IsSeparating k t ∧ x.affineRing = integralOver k {t} := by
  obtain ⟨t, regular, ht, pole⟩ := x.exists_isSeparating_mem_affineRing
  refine ⟨t, ht, le_antisymm (fun f hf ↦ mem_integralOver fun P finite ↦ hf P ?_)
    fun _ hf P ne ↦ P.integralOver_subset (regular P ne) hf⟩
  rintro rfl
  exact pole.not_ge finite

instance isFractionRing_affineRing : IsFractionRing x.affineRing K :=
  have ⟨_, ⟨_, _, _⟩, eq⟩ := x.exists_affineRing_eq_integralOver
  eq ▸ inferInstance

instance finiteType_affineRing : Algebra.FiniteType k x.affineRing :=
  have ⟨_, ⟨_, _, _⟩, eq⟩ := x.exists_affineRing_eq_integralOver
  eq ▸ inferInstance

theorem coe_localAt_affineRing {P : Place k K} (ne : P ≠ x) :
    (localAt x.affineRing P.ring : Set K) = P.ring :=
  have ⟨_, ⟨_, _, _⟩, eq⟩ := x.exists_affineRing_eq_integralOver
  coe_localAt_eq eq.ge fun f (hf : f ∈ x.affineRing) ↦ hf P ne

end Normal

omit [IsFunctionField k K] in

theorem mem_sections_single_iff {n : ℤ} {f : K} :
    f ∈ Divisor.sections (Finsupp.single x n) ↔ f ∈ x.affineRing ∧ x.1 f ≤ WithZero.exp n := by

  refine ⟨fun hf ↦ ⟨fun P ne ↦ by simpa [ne] using hf P, by simpa using hf x⟩, fun hf P ↦ ?_⟩
  obtain rfl | ne := eq_or_ne P x
  · simpa using hf.2
  · simpa [ne] using hf.1 P ne

variable {x}

theorem eq_zero_of_mem_affineRing {f : K} (regular : f ∈ x.affineRing) (zero : x.1 f < 1) :
    f = 0 := by
  rw [← Submodule.mem_bot k, ← Divisor.sections_neg_single x, ← Finsupp.single_neg]
  exact x.mem_sections_single_iff.2 ⟨regular, x.valuation_le_exp_neg_one zero⟩

theorem eq_algebraMap_of_mem_fibre {f : K} {a : k} (regular : f ∈ x.affineRing)
    (value : x ∈ fibre k f a) : f = algebraMap k K a :=
  sub_eq_zero.1 (eq_zero_of_mem_affineRing (sub_mem regular (algebraMap_mem ..)) value)

def character (P : ({x}ᶜ : Set (Place k K)))
    (deg : P.1.deg = 1 := by exact Curve.Place.deg_eq_one _) : x.affineRing →ₐ[k] k :=
  (P.1.isAlgHomOn_value deg).toAlgHom fun _ hf ↦ hf P P.2

theorem character_injective [IsAlgClosed k] : Function.Injective (character (x := x) ·) := by

  rintro ⟨P, P_ne⟩ ⟨Q, Q_ne⟩ eq
  have at_P (f : x.affineRing) : P ∈ fibre k f.1 (Q.value f) :=
    P.mem_fibre_iff.2 ⟨f.2 P P_ne, congr($eq f)⟩
  have at_Q (f : x.affineRing) : Q ∈ fibre k f.1 (Q.value f) := Q.mem_fibre_iff.2 ⟨f.2 Q Q_ne, rfl⟩
  exact Subtype.ext <| eq_of_common_values at_P at_Q <| by
    simpa [Algebra.adjoin_eq] using x.coe_localAt_affineRing P_ne

theorem character_surjective [IsAlgClosed k] : Function.Surjective (character (x := x) ·) := by

  intro χ
  obtain ⟨P, hP⟩ := chevalley_exists_mem_fibre (k := k) x.affineRing.val χ
    fun a zero ↦ (Subtype.ext zero : a = 0) ▸ zero_mem _
  obtain ⟨s, regular, -, pole⟩ := x.exists_isSeparating_mem_affineRing
  have ne : P ≠ x := fun eq ↦ pole.not_ge (eq ▸ fibre.valuation_le_one (hP ⟨s, regular⟩))
  exact ⟨⟨P, ne⟩, AlgHom.ext fun a ↦ fibre.value_eq (hP a)⟩

end Curve.Place
end

-- Merged module: Conjectures.CenterManuscripts.PlaneHighFiniteness.H14Monic
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Curve/PlaneModel/Monic.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open Polynomial Bivariate IntermediateField

namespace Curve

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

theorem aeval_map_eq_aevalAeval {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [Algebra R K]
    [Algebra A K] [IsScalarTower R A K] (s : A) (y : K) (u : R[X][Y]) :
    aeval y (u.map (aeval s).toRingHom) = aevalAeval (algebraMap A K s) y u := by
  rw [aeval_def, eval₂_map, aevalAeval_eq_eval₂]
  exact congrArg (eval₂ · y u) (RingHom.ext fun p ↦ (aeval_algebraMap_apply K s p).symm)

variable {G : k[X][Y]} {t y : K}

theorem aevalAeval_mem_fibre {P : Place k K} {a b : k} (ha : P ∈ fibre k t a)
    (hb : P ∈ fibre k y b) (G : k[X][Y]) : P ∈ fibre k (aevalAeval t y G) (G.evalEval a b) := by
  rw [← aeval_equivMvPolynomial, ← eval_equivMvPolynomial]
  exact Place.aeval_mem_fibre (Fin.forall_fin_two.2 ⟨ha, hb⟩) _

theorem exists_monic_isIrreducibleEquation [IsFunctionField k K] (ht : Transcendental k t)
    (regular : ∀ P : Place k K, P.1 t ≤ 1 → P.1 y ≤ 1) :
    ∃ G : k[X][Y], G.Monic ∧ IsIrreducibleEquation (equivMvPolynomial k G) t y := by

  let := (aeval t : k[X] →ₐ[k] K).toAlgebra
  have integral : IsIntegral k[X] y :=
    isIntegral_iff_valuation_le_one.2 fun P finite ↦ regular P (aeval_X (R := k) t ▸ finite X :)
  refine ⟨minpoly k[X] y, minpoly.monic integral, (minpoly.irreducible integral).map _, ht, ?_⟩
  rw [aeval_equivMvPolynomial, aevalAeval_eq_eval₂]
  exact minpoly.aeval k[X] y

namespace IsIrreducibleEquation

variable (hG : IsIrreducibleEquation (equivMvPolynomial k G) t y)
include hG

theorem aevalAeval_eq_zero_iff_dvd_of_irreducible {u : k[X][Y]} : aevalAeval t y u = 0 ↔ G ∣ u := by
  rw [← aeval_equivMvPolynomial, hG.aeval_eq_zero_iff_dvd, map_dvd_iff]

theorem aevalAeval_eq_zero : aevalAeval t y G = 0 :=
  hG.aevalAeval_eq_zero_iff_dvd_of_irreducible.2 dvd_rfl

theorem evalEval_eq_zero_iff [IsFunctionField k K] {a b : k} :
    G.evalEval a b = 0 ↔ ∃ P ∈ fibre k t a, P ∈ fibre k y b := by
  refine ⟨fun root ↦ ?_, fun ⟨P, ha, hb⟩ ↦ ?_⟩
  · simpa using hG.exists_mem_fibre ((eval_equivMvPolynomial ..).trans root)
  · rw [← fibre.value_eq (aevalAeval_mem_fibre ha hb G), hG.aevalAeval_eq_zero, map_zero]

theorem associated_minpoly :
    Associated (minpoly k⟮t⟯ y) (G.map (aeval (AdjoinSimple.gen k t)).toRingHom) := by
  have gen : Transcendental k (AdjoinSimple.gen k t) := mt isAlgebraic_iff.1 hG.transcendental
  refine associated_of_dvd_of_natDegree_le
    (minpoly.dvd _ _ ((aeval_map_eq_aevalAeval ..).trans hG.aevalAeval_eq_zero))
    ((Polynomial.map_ne_zero_iff (transcendental_iff_injective.1 gen)).2
      (ne_zero_of_map hG.irreducible.ne_zero)) ?_
  grw [natDegree_map_le, hG.natDegree_minpoly, degreeOf_one_equivMvPolynomial]

theorem map_eq_minpoly (monic : G.Monic) :
    G.map (aeval (AdjoinSimple.gen k t)).toRingHom = minpoly k⟮t⟯ y :=
  eq_of_monic_of_associated (monic.map _) (minpoly.monic hG.isIntegral) hG.associated_minpoly.symm

end IsIrreducibleEquation

section Separating

variable [PerfectField k] [IsFunctionField k K] {H : MvPolynomial (Fin 2) k}
    (hH : IsIrreducibleEquation H t y)
  (ht : diff k t ≠ 0)
include hH ht

theorem IsIrreducibleEquation.aeval_pderiv_ne_zero : (H.pderiv 1).aeval ![t, y] ≠ 0 := by
  obtain ⟨G, rfl⟩ := (equivMvPolynomial k).surjective H
  have separable : IsSeparable k⟮t⟯ y := (isSeparating_iff_diff_ne_zero.2 ht).separable.1 y
  rw [pderiv_one_equivMvPolynomial, aeval_equivMvPolynomial, ← AdjoinSimple.algebraMap_gen k t,
    ← aeval_map_eq_aevalAeval, ← derivative_map]
  exact (hH.associated_minpoly.separable separable).aeval_derivative_ne_zero
    ((aeval_map_eq_aevalAeval ..).trans hH.aevalAeval_eq_zero)

theorem IsIrreducibleEquation.derivation_eq_neg_pderiv_div_pderiv :
    derivation k t y = -(H.pderiv 0).aeval ![t, y] / (H.pderiv 1).aeval ![t, y] := by
  rw [eq_div_iff (hH.aeval_pderiv_ne_zero ht), eq_neg_iff_add_eq_zero, add_comm, mul_comm]
  simpa [hH.aeval_eq_zero, derivation_self ht] using
    ((derivation k t).map_aeval_eq_sum_pderiv ![t, y] H).symm

end Separating

structure IsMonicPlaneModel (G : k[X][Y]) (t y : K) :
    Prop extends IsPlaneModel (equivMvPolynomial k G) t y where
  monic : G.Monic

namespace IsMonicPlaneModel

noncomputable abbrev derivY (_ : IsMonicPlaneModel G t y) : K := aevalAeval t y G.derivative

noncomputable def form (hG : IsMonicPlaneModel G t y) : Ω[K⁄k] := hG.derivY⁻¹ • diff k t

variable (hG : IsMonicPlaneModel G t y)

section Integral

variable {R : Type*} [CommRing R] [Algebra R k] [Algebra R K] [IsScalarTower R k K]
  (G_mem : G ∈ lifts (mapRingHom (algebraMap R k)))
include hG G_mem

theorem isIntegral_of_mem_lifts {A : Type*} [CommRing A] [Algebra R A] [Algebra A K]
    [IsScalarTower R A K] (s : A) (hs : algebraMap A K s = t) : IsIntegral A y := by

  obtain ⟨G, rfl, -, monic⟩ := lifts_and_natDegree_eq_and_monic G_mem hG.monic
  have root : aeval y (G.map (aeval s).toRingHom) = 0 := by
    rw [← hG.aevalAeval_eq_zero, aevalAeval_map_algebraMap, aeval_map_eq_aevalAeval, hs]
  exact ⟨_, monic.map _, root⟩

theorem adjoin_le_integralOver : Algebra.adjoin R {t, y} ≤ integralOver R {t} :=
  Algebra.adjoin_le <| Set.pair_subset (subset_integralOver rfl) <|
    hG.isIntegral_of_mem_lifts G_mem ⟨t, Algebra.self_mem_adjoin_singleton R t⟩ rfl

end Integral

theorem derivY_eq_aeval_minpoly : hG.derivY = aeval y (minpoly k⟮t⟯ y).derivative := by
  rw [← hG.map_eq_minpoly hG.monic, derivative_map, aeval_map_eq_aevalAeval,
    AdjoinSimple.algebraMap_gen]

variable [CharZero k]

theorem derivY_ne_zero : hG.derivY ≠ 0 := by
  have := hG.isFunctionField
  simpa only [pderiv_one_equivMvPolynomial, aeval_equivMvPolynomial] using
    hG.aeval_pderiv_ne_zero hG.transcendental.diff_ne_zero

theorem form_ne_zero : hG.form ≠ 0 :=
  have := hG.isFunctionField
  smul_ne_zero (inv_ne_zero hG.derivY_ne_zero) hG.transcendental.diff_ne_zero

theorem derivY_smul_form : hG.derivY • hG.form = diff k t :=
  smul_inv_smul₀ hG.derivY_ne_zero _

end IsMonicPlaneModel

end Curve
end

-- Merged module: Conjectures.CenterManuscripts.PlaneHighFiniteness.H21Basic
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Curve/VectorField/Basic.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open IntermediateField WithZero

namespace Curve

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [IsFunctionField K L]

theorem mem_range_of_derivation_eq_zero [CharZero K] [IsIntegrallyClosedIn K L]
    {D : Derivation K L L} (hD : D ≠ 0) {g : L} (zero : D g = 0) :
    g ∈ Set.range (algebraMap K L) := by
  refine IsIntegrallyClosedIn.algebraMap_eq_of_integral
    (IsAlgebraic.isIntegral (by_contra fun hg ↦ hD ?_))
  ext f
  simp [apply_eq_derivation_mul_apply (Transcendental.diff_ne_zero hg) D f, zero]

variable [IsAlgClosed K] (genus_le : genus K L ≤ 1)
include genus_le

theorem sections_neg_divForm_ne_bot {ω : Ω[L⁄K]} (hω : ω ≠ 0) : (-divForm ω).sections ≠ ⊥ := by

  have riemann := riemann_roch hω (-divForm ω)
  have double (zero : (divForm ω + divForm ω).ell = 0) : genus K L = 0 := by
    simp only [← ell_divForm_eq_genus hω, Divisor.ell_eq_zero_iff, Submodule.eq_bot_iff] at zero ⊢
    exact fun f hf ↦ mul_self_eq_zero.1 (zero _ (Divisor.mul_mem_sections hf hf))
  rw [sub_neg_eq_add, map_neg, deg_divForm hω] at riemann
  exact Divisor.ell_eq_zero_iff.not.1 (by omega)

theorem exists_regular_derivation_of_genus_le_one : ∃ D : Derivation K L L,
    D ≠ 0 ∧ ∀ P : Place K L, Set.MapsTo D P.ring P.ring := by

  obtain ⟨t, ht⟩ := IsFunctionField.exists_isSeparating (k := K) (K := L)
  have dt := ht.diff_ne_zero
  obtain ⟨f, hf, f_ne⟩ := (Submodule.ne_bot_iff _).1 (sections_neg_divForm_ne_bot genus_le dt)
  refine ⟨f • derivation K t, fun zero ↦ f_ne ?_, fun P ↦ (P.mapsTo_ring_iff dt _).2 ?_⟩
  · simpa [derivation_self dt] using congr($zero t)
  · simpa [derivation_self dt] using hf P

end Curve
end

-- Merged module: Conjectures.CenterManuscripts.PlaneHighFiniteness.H04LocalCoordinate
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Curve/Differential/LocalCoordinate.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open Set Submodule WithZero

namespace Curve

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {D : Derivation k K K} {J : ℕ}

variable (D J) in

def wronskianQuotients {ι : Type*} (φ : ι → K) : Set K := {u | ∃ j ≤ J, ∃ a a' : Fin j → ι,
  u = D.iterateWronskian (φ ∘ a) / D.iterateWronskian (φ ∘ a')}

theorem wronskianQuotients_subset {φ : Fin (J + 2) → K} {b : Fin (J + 2)} (ne : φ b ≠ 0) :
    wronskianQuotients D J (fun i ↦ D (φ (b.succAbove i) / φ b)) ⊆
      wronskianQuotients D (J + 1) φ := by
  rintro _ ⟨j, j_le, a, a', rfl⟩
  refine ⟨j + 1, by omega, Fin.cons b (b.succAbove ∘ a), Fin.cons b (b.succAbove ∘ a'), ?_⟩
  simp [D.iterateWronskian_succ, mul_div_mul_left _ _ (pow_ne_zero _ ne), Function.comp_def, ne]

variable [CharZero k] [IsAlgClosed k] [IsFunctionField k K]

namespace Place

variable (P : Place k K) (hD : D ≠ 0) {φ : Fin (J + 1) → K} (independent : LinearIndependent k φ)
include hD independent

theorem exists_two_mul_le_ord (ramified : ∀ u ∈ wronskianQuotients D J φ,
      diff k u ≠ 0 → P.ordForm (diff k u) ≠ 0) :
    ∃ b, ∃ w ≠ 0, φ b * w ∈ span k (range φ) ∧ 2 * J ≤ P.ord w := by
  induction J with
  | zero => exact ⟨0, 1, one_ne_zero, subset_span (by simp), by simp⟩
  | succ J ih =>

  obtain ⟨b, least⟩ := Finite.exists_max fun i ↦ P.1 (φ i)
  have ne := independent.ne_zero b
  let ψ (i) := φ (b.succAbove i) / φ b
  have regular (i) : P.1 (ψ i) ≤ 1 := by simpa [ψ] using div_le_one_of_le₀ (least _) zero_le

  have derived : LinearIndependent k fun i ↦ D (ψ i) :=
    D.linearIndependent_apply_div (fun _ ↦ mem_range_of_derivation_eq_zero hD) independent b
  obtain ⟨a, g, g_ne, mem, many⟩ :=
    ih derived fun u hu ↦ ramified u (wronskianQuotients_subset ne hu)
  obtain ⟨c, Dv⟩ := (mem_span_range_iff_exists_fun k).1 mem
  let v := ∑ i, c i • ψ i

  have Dψ : D (ψ a) ≠ 0 := derived.ne_zero a
  have dψ : diff k (ψ a) ≠ 0 := diff_ne_zero_of_apply_ne_zero D Dψ
  have quotient : ψ a ∈ wronskianQuotients D (J + 1) φ :=
    ⟨1, by omega, ![b.succAbove a], ![b], by simp [ψ, Derivation.iterateWronskian]⟩
  have pos : 0 < P.ordForm (diff k (ψ a)) :=
    (P.ordForm_diff_nonneg (regular a)).lt_of_ne' (ramified _ quotient dψ)

  have g_eq : g = derivation k (ψ a) v := mul_left_cancel₀ Dψ <| by
    rw [← Dv, mul_comm, ← apply_eq_derivation_mul_apply dψ D v]
    simp [v]
  have dv : diff k v ≠ 0 := diff_ne_zero_of_apply_ne_zero _ (g_eq.symm.trans_ne g_ne)
  have hv : Transcendental k v := transcendental_of_diff_ne_zero dv
  rw [g_eq, P.ord_derivation dψ dv, P.ordForm_diff_eq_ord_sub_value hv] at many
  set e := P.value v
  set w := v - algebraMap k K e
  have combination : φ b * w = ∑ i, c i • φ (b.succAbove i) - e • φ b := by
    simp [w, v, ψ, mul_comm (φ b), sub_mul, Finset.sum_mul, ne, ← Algebra.smul_def]
  exact ⟨b, w, sub_algebraMap_ne_zero_of_transcendental hv e, combination ▸ sub_mem
    (sum_smul_mem _ c fun _ _ ↦ subset_span ⟨_, rfl⟩) (smul_mem _ e (subset_span ⟨b, rfl⟩)),
    by omega⟩

open IntermediateField Module in

theorem exists_wronskian_div_localCoordinate {E : Divisor k K} (mem : range φ ⊆ E.sections)
    (deg_lt : E.deg < 2 * J) : ∃ u ∈ wronskianQuotients D J φ,
      diff k u ≠ 0 ∧ P.ordForm (diff k u) = 0 := by

  by_contra! ramified
  obtain ⟨b, w, -, combination, many⟩ := P.exists_two_mul_le_ord hD independent ramified
  refine deg_lt.not_ge ?_
  calc 2 * J ≤ |P.ord w| := many.trans (le_abs_self _)
    _ ≤ finrank k⟮w⟯ K := P.abs_ord_le_finrank w
    _ ≤ E.deg := Divisor.finrank_le_deg_of_mul_mem (independent.ne_zero b) (mem ⟨b, rfl⟩)
      (span_le.2 mem combination)

end Place

end Curve
end

-- Merged module: Conjectures.CenterManuscripts.PlaneHighFiniteness.H15SmallRelation
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Curve/PlaneModel/SmallRelation.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open IntermediateField Module Size MvPolynomial Set

namespace Curve

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

abbrev planeGenerators (S : Set k) (x y : K) : Set K := algebraMap k K '' S ∪ range ![x, y]

theorem coord_mem_smallFractions {S : Set k} {x y : K} {g : ℕ} (hg : 0 < g) (l : Fin 2) :
    ![x, y] l ∈ smallFractions g (planeGenerators S x y) :=
  mem_smallFractions_of_mem_smallPolyValues (mem_smallPolyValues_self hg (.inr ⟨l, rfl⟩))

theorem pow_mul_pow_mem_smallPolyValues {S : Set K} {a b : K} {i j g : ℕ} (ha : a ∈ S)
    (hb : b ∈ S) (le : i + j ≤ g) : a ^ i * b ^ j ∈ smallPolyValues g S :=
  smallPolyValues_mono (by omega) subset_rfl <| mul_mem_smallPolyValues_add
    (pow_mem_smallPolyValues_mul (mem_smallPolyValues_self le_rfl ha) i)
    (pow_mem_smallPolyValues_mul (mem_smallPolyValues_self le_rfl hb) j)

theorem exists_isIrreducibleEquation_mem_smallPolysOver [IsFunctionField k K] {x y δ : K}
    {d g : ℕ} {S : Set k} {V : Set K} (hx : Transcendental k x)
    (degree : finrank k⟮x⟯ K + finrank k⟮y⟯ K ≤ d)
    (rel : HasSmallLinearRelations ((d + 1) ^ 2) (smallPolyValues g S) V) (ne : δ ≠ 0)
    (monomials : ∀ i j : ℕ,
      i + j ≤ finrank k⟮x⟯ K + finrank k⟮y⟯ K → δ * (x ^ i * y ^ j) ∈ V) :
    ∃ Q ∈ smallPolysOver (g + 3 * d) S (Fin 2), IsIrreducibleEquation Q x y := by

  obtain ⟨H, h⟩ := exists_isIrreducibleEquation hx y
  have H_le := h.totalDegree_le_finrank_add
  replace degree : H.totalDegree ≤ d := H_le.trans degree
  replace monomials (m) (hm : m ∈ H.support) : δ * aeval ![x, y] (monomial m (1 : k)) ∈ V := by
    simpa [aeval_monomial] using monomials _ _ (totalDegree_le_iff_fin_two.1 H_le m hm)
  obtain ⟨c, c_ne, coeff_mem⟩ := rel.exists_coeff_C_mul_mem (δ • (aeval ![x, y]).toLinearMap)
    h.irreducible.ne_zero (card_support_le_pow_of_totalDegree_le degree) monomials
    (by simp [ne, h.aeval_eq_zero_iff_dvd])
  exact ⟨C c * H, mem_smallPolysOver_of_totalDegree_le
    ((totalDegree_mul ..).trans (by simpa using degree)) (fun m _ ↦ coeff_mem m) (by simp; omega),
    h.C_mul c_ne⟩

open Polynomial Bivariate in

theorem IsIrreducibleEquation.mem_smallPolyRoots {G : MvPolynomial (Fin 2) k} {x y : K} {g : ℕ}
    {S : Set k} (h : IsIrreducibleEquation G x y) (hG : G ∈ smallPolysOver g S (Fin 2)) {L : Type*}
    [Field L] [Algebra k L] {a b : L} (root : aeval ![a, b] G = 0) :
    b ∈ smallPolyRoots g (algebraMap k L '' S ∪ {a}) := by
  obtain ⟨H, rfl⟩ := (equivMvPolynomial k).surjective G
  let r := H.map (Polynomial.aeval a).toRingHom
  have r_mem : r ∈ smallUnivariatePolys g (algebraMap k L '' S ∪ {a}) := by
    let φ := (mapRingHom (Polynomial.aeval a).toRingHom).comp (equivMvPolynomial k).symm.toRingHom
    simpa [φ, r] using map_mem_smallPolyValues φ
      (by simp +contextual [φ, MapsTo, or_imp, forall_and]) hG
  have r_root : r.IsRoot b := by
    rwa [aeval_equivMvPolynomial, aevalAeval_eq_eval₂, Polynomial.eval₂_eq_eval_map] at root
  refine ⟨r, r_mem, fun zero ↦ ?_, r_root⟩

  have dvd : .C (minpoly k a) ∣ H := (Polynomial.C_dvd_iff_dvd_coeff ..).2
    fun n ↦ minpoly.dvd k a (by simpa [r] using congr(($zero).coeff n))

  have primitive : H.IsPrimitive := (Irreducible.of_map h.irreducible).isPrimitive
    (by simpa [degreeOf_one_equivMvPolynomial] using h.degreeOf_ne_zero)
  exact minpoly.not_isUnit k a (primitive _ dvd)

namespace IsPlaneModel

variable {g : ℕ} {S : Set k} {x y t u : K} {G : MvPolynomial (Fin 2) k}
  (model : IsPlaneModel G x y) (hG : G ∈ smallPolysOver g S (Fin 2))
  (t_mem : t ∈ smallFractions g (planeGenerators S x y))
  (u_mem : u ∈ smallFractions g (planeGenerators S x y))
include model

theorem hasSmallLinearRelations {d : ℕ} (hG : G ∈ smallPolysOver d S (Fin 2)) :
    HasSmallLinearRelations ((d + 1) ^ 2) (smallPolyValues (8 * (d + 1) ^ 4) S)
      (smallPolyValues d (planeGenerators S x y)) := by
  refine ⟨zero_mem_smallPolyValues, fun m few w hw a (zero : ∑ i, a i • w i = 0) ↦ ?_⟩

  choose V small value using fun i ↦ mem_smallPolyValues_iff_exists_aeval.1 (hw i)
  obtain ⟨R, deg, eq⟩ : ∃ R, R.totalDegree ≤ d ∧ ∑ i, a i • V i = G * R :=
    exists_totalDegree_le_and_eq_mul_of_dvd ((model.aeval_eq_zero_iff_dvd _).1 (by simpa [value]))
      (le_add_right <| totalDegree_finsetSum_le fun i _ ↦
        (totalDegree_smul_le ..).trans (totalDegree_le_of_mem_smallPolysOver (small i)))

  let v : Fin m ⊕ R.support → _ := Sum.elim V fun e ↦ G * monomial e 1
  have relation : ∑ l, Sum.elim a (fun e : R.support ↦ -R.coeff e) l • v l = 0 := by
    simp [-Finset.univ_eq_attach, v, eq, ← mul_smul_comm, smul_monomial, ← Finset.mul_sum,
      R.support.sum_coe_sort fun e ↦ monomial e (R.coeff e)]
  have card : Fintype.card (Fin m ⊕ R.support) ≤ 2 * (d + 1) ^ 2 := by
    simpa [two_mul] using add_le_add few (card_support_le_pow_of_totalDegree_le deg)
  have v_mem : ∀ l, v l ∈ smallPolysOver (2 * (d + 1) ^ 2) S (Fin 2)
    | .inl i => smallPolysOver_mono (by nlinarith) subset_rfl (small i)
    | .inr e => smallPolysOver_mono (by nlinarith) subset_rfl <| mul_mem_smallPolyValues_add hG <|
      monomial_mem_smallPolysOver_add (one_mem_smallPolyValues (g := 0))
        ((le_totalDegree e.2).trans deg)

  have spanned := (hasSmallLinearRelations_smallPolysOver
    (g' := 8 * (d + 1) ^ 4) (by lia)).isSpannedBy_ker card v_mem relation
  refine Submodule.span_mono ?_
    (Submodule.apply_mem_span_image_of_mem_span (LinearMap.funLeft k k .inl) spanned)
  rintro _ ⟨c, ⟨c_zero : ∑ l, c l • v l = 0, c_mem⟩, rfl⟩
  refine ⟨(?_ : ∑ i, _ • w i = 0), fun _ ↦ c_mem _⟩
  simpa [v, value, model.aeval_eq_zero] using congr(aeval ![x, y] $c_zero)

variable [IsAlgClosed k]

theorem exists_linearIndependent_mem_sections (S : Set k) (n : ℕ) :
    ∃ E ≥ (0 : Divisor k K), E.deg < n + G.totalDegree ^ 2 ∧ ∃ μ : Fin (n + 1) → K,
      LinearIndependent k μ ∧ (∀ l, μ l ∈ E.sections) ∧
        ∀ l, μ l ∈ smallPolyValues n (planeGenerators S x y) := by

  have := model.isFunctionField
  have := model.finiteDimensional
  set N := finrank k⟮x⟯ K
  have : NeZero N := ⟨finrank_pos.ne'⟩
  let e (l : Fin (n + 1)) : ℕ × Fin N := Nat.divModEquiv N l
  have le (l) : (e l).1 * N + (e l).2 ≤ n := ((Nat.divModEquiv N).left_inv l).trans_le l.is_le
  let μ (l) := x ^ (e l).1 * y ^ ((e l).2 : ℕ)
  have powers : LinearIndependent k (x ^ · : ℕ → K) :=
    transcendental_iff_linearIndependent_pow.1 model.transcendental
  have independent : LinearIndependent k μ :=
    (powers.mul_of_forall_mem (S := k⟮x⟯.toSubalgebra) model.powers_independent
      (pow_mem (mem_adjoin_simple_self k x))).comp e
      ((Nat.divModEquiv N).injective.comp Fin.val_injective)
  let E := (n / N) • poles k x + (N - 1) • poles k y
  have lt : N - 1 < G.totalDegree :=
    (Nat.sub_one_lt (NeZero.ne N)).trans_le model.finrank_le_totalDegree
  have deg_le := calc E.deg
    _ = (n / N * N : ℕ) + (N - 1 : ℕ) * finrank k⟮y⟯ K := by simp [E, N, deg_poles_eq_finrank]
    _ ≤ n + (N - 1 : ℕ) * G.totalDegree := by
      grw [Nat.div_mul_le_self, model.finrank_snd_le_totalDegree]
    _ < n + G.totalDegree ^ 2 := mod_cast by nlinarith only [lt]
  refine ⟨E, by apply_rules [add_nonneg, nsmul_nonneg, poles_nonneg], deg_le, μ, independent,
    fun l ↦ ?_, fun l ↦ ?_⟩
  · exact Divisor.mul_mem_sections (pow_mem_sections_poles x (Nat.div_le_div_right l.is_le))
      (pow_mem_sections_poles y (Nat.le_sub_one_of_lt (Fin.is_lt _)))
  · exact pow_mul_pow_mem_smallPolyValues (by simp) (by simp) (by nlinarith [le l, NeZero.pos N])

theorem genus_lt_totalDegree_sq : genus k K < G.totalDegree ^ 2 := by

  have := model.isFunctionField
  obtain ⟨E, effective, deg_le, μ, independent, mem, -⟩ :=
    model.exists_linearIndependent_mem_sections ∅ (2 * genus k K)
  have many : 2 * genus k K + 1 ≤ E.ell := by
    simpa using Divisor.card_le_ell_of_linearIndependent independent mem
  have large : E.ell ≤ E.deg + 1 := E.ell_le_deg_add_one effective
  have riemannRoch : E.ell = E.deg + 1 - genus k K :=
    E.ell_eq_deg_add_one_sub_genus_of_le_deg (by omega)
  zify
  omega

include u_mem

theorem finrank_le_of_mem_smallFractions : finrank k⟮u⟯ K ≤ g * (2 * G.totalDegree) := by
  have := model.isFunctionField
  obtain ⟨_, hp, _, hq, unit, eq⟩ := u_mem
  obtain ⟨B, hB, rfl⟩ := mem_smallPolyValues_iff_exists_aeval.1 hp
  obtain ⟨A, hA, rfl⟩ := mem_smallPolyValues_iff_exists_aeval.1 hq
  calc finrank k⟮u⟯ K
      ≤ g * (finrank k⟮x⟯ K + finrank k⟮y⟯ K) :=
        finrank_le_of_aeval_mul_eq (totalDegree_le_of_mem_smallPolysOver hA)
          (totalDegree_le_of_mem_smallPolysOver hB) unit.ne_zero eq
    _ ≤ g * (2 * G.totalDegree) := by
      grw [model.finrank_le_totalDegree, model.finrank_snd_le_totalDegree, two_mul]

include hG t_mem

theorem exists_small_isIrreducibleEquation (ht : Transcendental k t) :
    ∃ H ∈ smallPolysOver ((2 * g) ^ 33) S (Fin 2), IsIrreducibleEquation H t u := by

  have := model.isFunctionField
  have G_le := totalDegree_le_of_mem_smallPolysOver hG
  have pos := model.totalDegree_pos.trans_le G_le
  have degree_le : finrank k⟮t⟯ K + finrank k⟮u⟯ K ≤ 2 * g * (2 * g) := by
    grw [model.finrank_le_of_mem_smallFractions t_mem,
      model.finrank_le_of_mem_smallFractions u_mem, G_le, ← two_mul, mul_assoc]

  obtain ⟨δ, -, unit, clears⟩ := exists_mapsTo_mul_smallPolyValues (I := .univ) (z := ![t, u])
    (by simpa using ⟨t_mem, u_mem⟩) (2 * g * (2 * g))
  set d := 2 * g * (2 * g) * (2 * g + 1) with d_eq
  have le_d : 2 * g * (2 * g) + g ≤ d := by nlinarith

  have cramer := model.hasSmallLinearRelations (d := d) (smallPolysOver_mono (by omega) le_rfl hG)
  obtain ⟨Q, small, hQ⟩ := exists_isIrreducibleEquation_mem_smallPolysOver ht (by omega) cramer
    unit.ne_zero fun i j le ↦
      clears (pow_mul_pow_mem_smallPolyValues (by simp) (by simp) (le.trans degree_le))
  refine ⟨Q, smallPolysOver_mono ?_ le_rfl small, hQ⟩
  have d_le : d + 1 ≤ (2 * g) ^ 5 := by nlinarith [pow_pos pos 2, pow_pos pos 3, pow_pos pos 4]
  calc 8 * (d + 1) ^ 4 + 3 * d ≤ 2 ^ 3 * (d + 1) ^ 6 := by lia
    _ ≤ (2 * g) ^ 3 * ((2 * g) ^ 5) ^ 6 := by gcongr; omega
    _ = (2 * g) ^ 33 := by ring

theorem mem_smallPolyRoots_of_mem_fibre {P : Place k K} {a b : k} (ha : P ∈ fibre k t a)
    (hb : P ∈ fibre k u b) (ne : t ≠ algebraMap k K a) :
    b ∈ smallPolyRoots ((2 * g) ^ 33) (insert a S) := by

  obtain ⟨H, H_mem, equation⟩ :=
    model.exists_small_isIrreducibleEquation hG t_mem u_mem (fibre.transcendental ha ne)
  have root : aeval ![a, b] H = 0 :=
    P.specializesOver_of_mem_fibre (Fin.forall_fin_two.2 ⟨ha, hb⟩) H equation.aeval_eq_zero
  simpa using equation.mem_smallPolyRoots H_mem root

end IsPlaneModel

end Curve
end

-- Merged module: Conjectures.CenterManuscripts.PlaneHighFiniteness.H16Monic
noncomputable section
/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Curve/Pointed/Monic.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open IntermediateField LaurentSeries Module Weierstrass WithZero
open scoped LaurentSeries Polynomial Polynomial.Bivariate


theorem Nat.Coprime.exists_mul_eq_mul_add_one {q k : ℕ} (coprime : q.Coprime k)
    (hq : 0 < q) (hk : 0 < k) :
    ∃ i j, q * j = k * i + 1 := by
  obtain ⟨i, euler⟩ :=
    (Nat.modEq_iff_exists_eq_add (Nat.one_le_pow _ _ hq)).1 (Nat.ModEq.pow_totient coprime).symm
  exact ⟨i, _, by rw [mul_pow_sub_one (Nat.totient_pos.2 hk).ne', euler, add_comm]⟩

namespace Curve

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {j k q n : ℕ}

namespace Place

variable (x : Place K L) (t u : L)

def poleOrders : Set ℕ := {k | ∃ f ∈ x.affineRing, x.1 f = exp (k : ℤ)}

def IsTangent : Prop := x ∈ fibre K (u / t) 1

structure IsMonic (k : ℕ) (f : L) : Prop where

  ord_eq : x.ord t = 1

  regular : f ∈ x.affineRing

  leading : x ∈ fibre K (f * t ^ k) 1

theorem isMonic_iff (k : ℕ) (f : L) : x.IsMonic t k f ↔
    x.ord t = 1 ∧ f ∈ x.affineRing ∧ x ∈ fibre K (f * t ^ k) 1 :=
  ⟨fun h ↦ ⟨h.ord_eq, h.regular, h.leading⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

structure IsWeierstrassPair (y f : L) (c : Term q k → K) : Prop where

  deg_eq : x.deg = 1
  pos_fst : 0 < q
  pos_snd : 0 < k
  coprime : q.Coprime k
  isMonic_fst : x.IsMonic t q y
  isMonic_snd : x.IsMonic t k f

  isRoot : IsRoot c y f

variable {x t u} {f h y : L} {ι : L →ₐ[K] K⸨X⸩} {μ : K}

theorem zero_mem_poleOrders : 0 ∈ x.poleOrders := ⟨1, one_mem _, by simp⟩

theorem mem_poleOrders_iff : k ∈ x.poleOrders ↔ ∃ f ∈ x.affineRing, x.ord f = -k := by
  refine ⟨fun ⟨f, regular, pole⟩ ↦ ⟨f, regular, x.ord_eq_neg_of_valuation_eq_exp pole⟩,
    fun ⟨f, regular, ord_eq⟩ ↦ ?_⟩
  obtain rfl | ne := eq_or_ne f 0
  · exact (by simpa using ord_eq : k = 0) ▸ zero_mem_poleOrders
  · exact ⟨f, regular, by simp [x.valuation_eq_exp_neg_ord ne, ord_eq]⟩

theorem isTangent_refl (ht : t ≠ 0) : x.IsTangent t t := by
  simp [IsTangent, mem_fibre, ht]

namespace IsTangent

variable (tangent : x.IsTangent t u)
include tangent

theorem ne_zero : t ≠ 0 := fun zero ↦ by simp [IsTangent, mem_fibre, zero] at tangent

theorem ord_eq : x.ord u = x.ord t := x.1.ord_congr <| by
  simpa [div_eq_one_iff_eq, tangent.ne_zero] using fibre.valuation_eq_one tangent one_ne_zero

theorem symm : x.IsTangent u t := by simpa [IsTangent] using inv_mem_fibre tangent one_ne_zero

theorem smul (hμ : μ ≠ 0) : x.IsTangent (μ • t) (μ • u) := by
  simpa [IsTangent, Algebra.smul_def, mul_div_mul_left, hμ] using tangent

end IsTangent

theorem exists_smul_mem_fibre (hx : x.deg = 1) (unit : x.1 f = 1) :
    ∃ c ≠ (0 : K), x ∈ fibre K (c • f) 1 :=
  have ne := x.value_ne_zero hx unit
  ⟨(x.value f)⁻¹, inv_ne_zero ne,
    by simpa [ne] using smul_mem_fibre (x.mem_fibre_value hx unit.le) (x.value f)⁻¹⟩

theorem exists_isTangent_smul (hx : x.deg = 1) (ht : x.ord t = 1) (hu : x.ord u = 1) :
    ∃ μ ≠ (0 : K), x.IsTangent (μ • t) u := by
  obtain ⟨μ, ne, value⟩ := exists_smul_mem_fibre (f := t / u) hx
    (by simp [x.valuation_eq_exp_neg_one_of_ord_eq_one, ht, hu])
  exact ⟨μ, ne, .symm (by rwa [IsTangent, smul_div_assoc])⟩

namespace IsExpansionAlong

variable (hι : x.IsExpansionAlong t ι)
include hι

theorem startsWith_derivative : StartsWith (derivative K (ι t)) 0 1 := by
  simpa [-derivative_apply] using hι.startsWith.derivative

theorem isTangent_iff : x.IsTangent t u ↔ StartsWith (ι u) 1 1 := by
  simp [hι.startsWith_iff, IsTangent]

theorem of_isTangent (tangent : x.IsTangent t u) : x.IsExpansionAlong u ι :=
  ⟨hι.valuation_map, hι.isTangent_iff.1 tangent⟩

theorem startsWith_smul {κ} (hκ : x.IsExpansionAlong (μ • t) κ) {m : ℤ} {c : K}
    (start : StartsWith (ι f) m c) : StartsWith (κ f) m (μ⁻¹ ^ m * c) := by
  have same : f / (μ • t) ^ m = μ⁻¹ ^ m • (f / t ^ m) := by
    simp [Algebra.smul_def, mul_zpow, div_eq_mul_inv, mul_assoc, mul_comm]
  rw [hκ.startsWith_iff, same]
  exact smul_mem_fibre (hι.startsWith_iff.1 start) _

theorem rescale_comp (b : Kˣ) : x.IsExpansionAlong (b.1⁻¹ • t) ((rescale b).comp ι) := by
  refine x.isExpansionAlong_of_zero_le_orderTop ?_ fun f hf ↦ ?_
  · simpa [algHom_smul] using (hι.startsWith.rescale_unit b).smul b.1⁻¹
  · exact le_orderTop_of_coeff_eq_zero (hι.valuation_le_exp_iff_le_orderTop.1 hf)

end IsExpansionAlong

theorem valuation_mul_pow (ht : x.ord t = 1) : x.1 (f * t ^ k) = x.1 f / exp (k : ℤ) := by
  simp [x.valuation_eq_exp_neg_one_of_ord_eq_one ht, ← exp_nsmul, div_eq_mul_inv]

theorem IsExpansionAlong.isMonic_iff (hι : x.IsExpansionAlong t ι) :
    x.IsMonic t k f ↔ f ∈ x.affineRing ∧ StartsWith (ι f) (-k) 1 := by
  simp [Place.isMonic_iff, hι.startsWith_iff, hι.ord_eq]

theorem IsExpansionAlong.isMonic_of_eq_mapRingHom (hι : x.IsExpansionAlong t ι) {E : Type*}
    [Field E] {ε : E →+* K} {s : E⸨X⸩} (regular : f ∈ x.affineRing)
    (series : ι f = mapRingHom ε s) (order : s.order = -k) (leading : s.leadingCoeff = 1) :
    x.IsMonic t k f :=
  hι.isMonic_iff.2 ⟨regular, by
    simpa [series] using ((startsWith_iff_order_eq one_ne_zero).2 ⟨order, leading⟩).map ε⟩

theorem isMonic_one (ht : x.ord t = 1) : x.IsMonic t 0 1 :=
  ⟨ht, one_mem _, by simp [mem_fibre]⟩

namespace IsMonic

variable (hf : x.IsMonic t k f)
include hf

theorem mul (hh : x.IsMonic t j h) : x.IsMonic t (k + j) (f * h) :=
  ⟨hf.ord_eq, mul_mem hf.regular hh.regular,
    by simpa [pow_add, mul_mul_mul_comm] using mul_mem_fibre hf.leading hh.leading⟩

theorem pow (j : ℕ) : x.IsMonic t (k * j) (f ^ j) :=
  ⟨hf.ord_eq, pow_mem hf.regular j, by simpa [mul_pow, pow_mul] using pow_mem_fibre hf.leading j⟩

theorem smul (hμ : μ ≠ 0) : x.IsMonic (μ⁻¹ • t) k (μ ^ k • f) :=
  ⟨(x.ord_smul (inv_ne_zero hμ) t).trans hf.ord_eq, Subalgebra.smul_mem _ hf.regular _,
    by simpa [smul_pow, smul_smul, hμ] using hf.leading⟩

theorem startsWith_smul (hι : x.IsExpansionAlong (μ • t) ι) : StartsWith (ι f) (-k) (μ ^ k) := by
  simpa [hι.startsWith_iff, smul_pow] using smul_mem_fibre hf.leading (μ ^ k)

theorem of_isTangent (tangent : x.IsTangent t u) : x.IsMonic u k f :=
  ⟨tangent.ord_eq.trans hf.ord_eq, hf.regular, by
    simpa [mul_assoc, ← mul_pow, mul_div_cancel₀ u tangent.ne_zero] using
      mul_mem_fibre hf.leading (pow_mem_fibre tangent k)⟩

theorem isTangent_div (hh : x.IsMonic t (k + 1) h) : x.IsTangent t (f / h) := by
  have ne : t ≠ 0 := fun zero ↦ by simpa [zero] using hf.ord_eq
  have quotient : f / h / t = f * t ^ k * (h * t ^ (k + 1))⁻¹ := by field
  simpa [IsTangent, quotient] using
    mul_mem_fibre hf.leading (inv_mem_fibre hh.leading one_ne_zero)

theorem valuation_eq : x.1 f = exp (k : ℤ) := by
  simpa [valuation_mul_pow hf.ord_eq, div_eq_one_iff_eq, -map_mul] using
    fibre.valuation_eq_one hf.leading one_ne_zero

theorem mem_poleOrders : k ∈ x.poleOrders := ⟨f, hf.regular, hf.valuation_eq⟩

theorem one_lt_valuation (hk : 0 < k) : 1 < x.1 f := by simpa [hf.valuation_eq, ← exp_zero]

theorem ne_of_mem (hk : 0 < k) {P : Place K L} (mem : P.1 f ≤ 1) : P ≠ x :=
  fun eq ↦ (hf.one_lt_valuation hk).not_ge (eq ▸ mem)

theorem transcendental (hk : 0 < k) : Transcendental K f :=
  x.transcendental_of_ord_ne_zero (x.one_lt_valuation_iff.1 (hf.one_lt_valuation hk)).ne

theorem add (regular : h ∈ x.affineRing) (lt : x.1 h < exp (k : ℤ)) : x.IsMonic t k (f + h) :=
  have small : x.1 (h * t ^ k) < 1 := by rwa [valuation_mul_pow hf.ord_eq, div_lt_one₀ exp_pos]
  ⟨hf.ord_eq, add_mem hf.regular regular,
    by simpa [mem_fibre, add_mul, add_sub_right_comm] using x.1.map_add_lt hf.leading small⟩

theorem valuation_sub_lt (hh : x.IsMonic t k h) : x.1 (f - h) < exp (k : ℤ) := by
  rw [← div_lt_one₀ exp_pos, ← valuation_mul_pow hf.ord_eq, sub_mul]
  simpa using x.1.map_sub_lt hf.leading hh.leading

theorem isMonic_iff_sub_mem :
    x.IsMonic t k h ↔ h - f ∈ Divisor.sections (.single x (k - 1 : ℤ)) := by
  rw [x.mem_sections_single_iff, ← lt_exp_iff_le_exp_sub_one]
  exact ⟨fun hh ↦ ⟨sub_mem hh.regular hf.regular, hh.valuation_sub_lt hf⟩,
    fun ⟨regular, lt⟩ ↦ by simpa using hf.add regular lt⟩

end IsMonic

namespace IsExpansionAlong

variable [IsFunctionField K L] (hι : x.IsExpansionAlong t ι) (regular : f ∈ x.affineRing)
include hι regular

theorem exists_order_eq : ∃ j ∈ x.poleOrders, (ι f).order = -j := by

  have nonpos : x.ord f ≤ 0 := le_of_not_gt fun pos ↦ by
    simp [eq_zero_of_mem_affineRing regular (x.valuation_lt_one_of_ord_pos pos)] at pos
  obtain ⟨j, eq⟩ := Int.exists_eq_neg_ofNat nonpos
  exact ⟨j, mem_poleOrders_iff.2 ⟨f, regular, eq⟩, (hι.order_map f).trans eq⟩

theorem eq_zero_of_startsWith {m : ℤ} {c : K} (start : StartsWith (ι f) m c)
    (gap : ∀ j ∈ x.poleOrders, -(j : ℤ) ≠ m) : c = 0 := by
  obtain ⟨j, hj, eq⟩ := hι.exists_order_eq regular
  exact by_contra fun ne ↦ gap j hj (eq.symm.trans (start.order_eq ne))

theorem eq_zero_of_coeff_poleOrders (zero : ∀ j ∈ x.poleOrders, (ι f).coeff (-j) = 0) : f = 0 := by
  obtain ⟨j, hj, eq⟩ := hι.exists_order_eq regular
  rw [← map_eq_zero ι, ← HahnSeries.coeff_order_eq_zero, eq, zero j hj]

end IsExpansionAlong

theorem IsMonic.isSeparating [IsFunctionField K L] [PerfectField K] (hf : x.IsMonic t k f)
    (tame : (k : K) ≠ 0) : IsSeparating K f :=
  isSeparating_iff_diff_ne_zero.2 <| x.diff_ne_zero_of_ord_ne_zero
    (by simpa [x.ord_eq_neg_of_valuation_eq_exp hf.valuation_eq] using tame)

section Rational

variable (hx : x.deg = 1)
include hx

theorem exists_isMonic_smul (ht : x.ord t = 1) (regular : f ∈ x.affineRing)
    (pole : x.1 f = exp (k : ℤ)) :
    ∃ c ≠ (0 : K), x.IsMonic t k (c • f) := by
  obtain ⟨c, ne, value⟩ := exists_smul_mem_fibre (f := f * t ^ k) hx
    (by rw [valuation_mul_pow ht, pole, div_self exp_ne_zero])
  exact ⟨c, ne, ht, Subalgebra.smul_mem _ regular c, by rwa [smul_mul_assoc]⟩

theorem exists_isMonic (ht : x.ord t = 1) : k ∈ x.poleOrders → ∃ f, x.IsMonic t k f :=
  fun ⟨_, regular, pole⟩ ↦ (exists_isMonic_smul hx ht regular pole).elim fun _ monic ↦ ⟨_, monic.2⟩

variable [IsFunctionField K L]

open Classical in

theorem ell_single_eq_add_ite (k : ℕ) : Divisor.ell (.single x k) =
    Divisor.ell (.single x (k - 1)) + if k ∈ x.poleOrders then 1 else 0 := by

  let D : Divisor K L := .single x k
  have le : D - .single x 1 ≤ D := sub_le_self _ (by simp)
  have le_add : (D.ell : ℤ) ≤ (D - .single x 1).ell + 1 := by
    simpa [hx] using Divisor.ell_le_ell_add_deg_sub le
  have jump : (D - .single x 1).ell < D.ell ↔ k ∈ x.poleOrders := by
    grind [Divisor.ell_sub_single_lt_iff, mem_sections_single_iff, poleOrders]
  rw [Finsupp.single_sub]
  grind [Divisor.ell_mono le]

section Perfect

variable [PerfectField K]

theorem ell_single_of_le {m : ℤ} (hm : 2 * genus K L - 1 ≤ m) :
    (Divisor.ell (.single x m) : ℤ) = m + 1 - genus K L := by
  have := x.isIntegrallyClosedIn_of_deg_eq_one hx
  simpa [hx] using
    Divisor.ell_eq_deg_add_one_sub_genus_of_le_deg (D := .single x m) (by simpa [hx] using hm)

theorem mem_poleOrders_of_le (hk : 2 * genus K L ≤ k) : k ∈ x.poleOrders := by
  grind [ell_single_eq_add_ite hx k, ell_single_of_le hx]

open Finset in

theorem encard_compl_poleOrders : x.poleOrdersᶜ.encard = genus K L := by

  classical
  set g := genus K L
  have count (k : ℕ) :
      Divisor.ell (.single x (k - 1)) + #{j ∈ range k | j ∉ x.poleOrders} = k := by
    induction k with
    | zero => simpa using Divisor.ell_eq_zero_of_deg_neg (by simp [hx])
    | succ k ih =>
      rw [Nat.cast_succ, add_sub_cancel_right, ell_single_eq_add_ite hx]
      grind [card_filter, sum_range_succ]
  have ell_eq : (Divisor.ell (.single x ((2 * g : ℕ) - 1)) : ℤ) = g := by
    grind [ell_single_of_le hx]
  have gaps : x.poleOrdersᶜ = ↑{j ∈ range (2 * g) | j ∉ x.poleOrders} := by
    ext j
    grind [mem_poleOrders_of_le hx (k := j)]
  rw [gaps, Set.encard_coe_eq_coe_finsetCard, Nat.cast_inj]
  grind [count (2 * g)]

theorem genus_eq_zero_of_one_mem_poleOrders (one : 1 ∈ x.poleOrders) : genus K L = 0 := by
  obtain ⟨τ, regular, pole⟩ := one
  have no_gap : x.poleOrders = Set.univ :=
    Set.eq_univ_of_forall fun j ↦ ⟨τ ^ j, pow_mem regular j, by simp [pole, ← exp_nsmul]⟩
  simpa [no_gap] using (encard_compl_poleOrders hx).symm

omit hx in

theorem Curve.exists_adjoin_eq_top_of_genus_eq_zero (hg : genus K L = 0) (hx : x.deg = 1) :
    ∃ t ∈ x.affineRing, x.1 t = exp 1 ∧ K⟮t⟯ = ⊤ :=
  have ⟨t, regular, pole⟩ := mem_poleOrders_of_le hx (k := 1) (by omega)
  ⟨t, regular, pole, finrank_eq_one_iff_eq_top.1 (x.finrank_adjoin_eq hx regular pole)⟩

end Perfect

namespace IsMonic

variable (hy : x.IsMonic t q y)
include hy

theorem finrank_eq : finrank K⟮y⟯ L = q := x.finrank_adjoin_eq hx hy.regular hy.valuation_eq

theorem adjoin_eq_top (hf : x.IsMonic t k f) (coprime : q.Coprime k) : K⟮y, f⟯ = ⊤ :=
  finrank_eq_one_iff_eq_top.1 <| Nat.eq_one_of_dvd_coprimes coprime
    (hy.finrank_eq hx ▸ finrank_dvd_of_le_left (adjoin.mono K _ _ (by simp)))
    (hf.finrank_eq hx ▸ finrank_dvd_of_le_left (adjoin.mono K _ _ (by simp)))

variable (hq : 0 < q) (hf : x.IsMonic t k f) (hk : 0 < k) (coprime : q.Coprime k)
include hq hf hk coprime

omit hk in

theorem exists_isMonicPlaneModel : ∃ G : K[X][Y], IsMonicPlaneModel G y f ∧ G.natDegree = q := by

  obtain ⟨G, monic, equation⟩ := exists_monic_isIrreducibleEquation (hy.transcendental hq)
    fun P finite ↦ hf.regular P (hy.ne_of_mem hq finite)
  have model : IsMonicPlaneModel G y f :=
    ⟨⟨equation, hy.adjoin_eq_top hx hf coprime⟩, monic⟩
  refine ⟨G, model, ?_⟩
  rw [← Polynomial.Bivariate.degreeOf_one_equivMvPolynomial, ← model.finrank_eq_degreeOf,
    hy.finrank_eq hx]

open Finset Polynomial in

theorem exists_isWeierstrassPair : ∃ c : Term q k → K, x.IsWeierstrassPair t y f c := by

  obtain ⟨G, model, degree⟩ := hy.exists_isMonicPlaneModel hx hq hf coprime
  let m (p : Fin q × ℕ) := f ^ (p.1 : ℕ) * y ^ p.2
  obtain ⟨d, eq⟩ : ∃ d : _ →₀ K, (d.sum fun p r ↦ r • m p) = y ^ k - f ^ q := by
    let M := Submodule.span K (.range m)

    have term (i : Fin q) (a : K[X]) : a.aeval y * f ^ (i : ℕ) ∈ M := by
      rw [aeval_eq_sum_range, sum_mul]
      exact sum_mem fun j _ ↦ by
        simpa [m, mul_comm] using M.smul_mem (a.coeff j) (Submodule.subset_span ⟨(i, j), rfl⟩)
    have relation : -f ^ q = ∑ i : Fin q, (G.coeff i).aeval y * f ^ (i : ℕ) := by
      simpa [degree, sum_range, neg_eq_iff_add_eq_zero, eval_finsetSum] using
        congr(aevalAeval y f $model.monic.as_sum).symm.trans model.aevalAeval_eq_zero
    rw [← Finsupp.mem_span_range_iff_exists_finsupp, sub_eq_add_neg, relation]
    exact add_mem (by simpa using term ⟨0, hq⟩ (X ^ k)) (sum_mem fun i _ ↦ term i _)

  let w (p : Fin q × ℕ) := p.1 * k + p.2 * q
  have distinct : w.Injective := coprime.mul_add_mul_injective
  have size {p} (hp : p ∈ d.support) : x.1 (d p • m p) = exp (w p : ℤ) := by
    simpa [x.valuation_smul (d.mem_support_iff.1 hp), m, w, mul_comm] using
      ((hf.pow p.1).mul (hy.pow p.2)).valuation_eq
  have small {p} (hp : p ∈ d.support) : p.1 * k + p.2 * q < k * q := by
    obtain ⟨r, hr, largest⟩ := d.support.exists_max_image w ⟨p, hp⟩
    have leading : x.1 (∑ s ∈ d.support, d s • m s) = x.1 (d r • m r) := by
      refine x.1.map_sum_eq_of_lt hr fun s hs ↦ ?_
      rw [mem_sdiff, notMem_singleton] at hs
      rw [size hs.1, size hr, exp_lt_exp]
      exact_mod_cast (largest s hs.1).lt_of_ne (distinct.ne hs.2)
    have lower : x.1 (y ^ k - f ^ q) < exp (k * q : ℕ).cast :=
      (mul_comm q k ▸ hy.pow k).valuation_sub_lt (hf.pow q)
    rw [← eq, Finsupp.sum, leading, size hr, exp_lt_exp] at lower
    exact (largest p hp).trans_lt (mod_cast lower)

  have mem : y ^ k - f ^ q ∈ Submodule.span K (.range fun p : Term q k ↦ m (p.1.1, p.1.2)) := by
    refine eq ▸ sum_mem fun p hp ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    have lt : p.2 < k := by nlinarith [small hp]
    exact ⟨⟨(p.1, ⟨p.2, lt⟩), small hp⟩, rfl⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 mem
  exact ⟨c, hx, hq, hk, coprime, hy, hf, add_eq_of_eq_sub' hc⟩

end IsMonic

end Rational
end Place
end Curve
end

-- Merged module: Conjectures.CenterManuscripts.PlaneHighFiniteness.H30Model
noncomputable section
/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Corollaries/Mordell/Model.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open Curve MvPolynomial IntermediateField Module


namespace PlaneModel

variable {k : Type} [Field k] {N m : ℕ} {G : MvPolynomial (Fin 2) k}

variable (N m G) in

def IsOrbifoldHyperbolic : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (_ : IsFunctionField k L) (t s : L),
    IsIrreducibleEquation G t s ∧ diff k t ≠ 0 ∧ finrank k⟮t⟯ L + finrank k⟮s⟯ L ≤ N ∧
      (m + 1) * (finrank k⟮t⟯ L + finrank k⟮s⟯ L) < m * finrank k⟮derivation k t s⟯ L

namespace IsOrbifoldHyperbolic

variable (h : IsOrbifoldHyperbolic N m G)
include h

theorem one_le : 1 ≤ m := by
  obtain ⟨L, _, _, _, t, s, -, -, -, lt_deg⟩ := h
  exact Nat.pos_of_mul_pos_right lt_deg.pos

theorem totalDegree_mem : G.totalDegree ∈ Set.Ioc 0 N := by
  obtain ⟨L, _, _, _, t, s, equation, -, deg_le, -⟩ := h
  exact ⟨equation.totalDegree_pos, equation.totalDegree_le_finrank_add.trans deg_le⟩

theorem pos : 0 < N := h.totalDegree_mem.1.trans_le h.totalDegree_mem.2

theorem ne_zero : G ≠ 0 := fun zero ↦ by simpa [zero] using h.totalDegree_mem.1

theorem totalDegree_le : G.totalDegree ≤ N := h.totalDegree_mem.2

theorem C_mul {c : k} (ne : c ≠ 0) : IsOrbifoldHyperbolic N m (C c * G) := by
  obtain ⟨L, _, _, _, t, s, equation, degrees⟩ := h
  exact ⟨L, _, _, ‹_›, t, s, equation.C_mul ne, degrees⟩

theorem independent_pderiv_pow {p e : ℕ} [Fact p.Prime] [CharP k p] [PerfectField k]
    (large : m * N * e < p) : IsIndependentMod (fun _ ↦ p + p / m + e) G (pderiv · G ^ p) := by

  intro x x_le relation
  obtain ⟨L, _, _, _, t, s, equation, dt, deg_le, lt_deg⟩ := h
  have : CharP L p := charP_of_injective_algebraMap' k p
  simp only [← equation.aeval_eq_zero_iff_dvd] at relation ⊢
  let γ (l) := aeval ![t, s] (x l)
  have quotient : γ 0 * derivation k t s ^ p = γ 1 := by
    rw [equation.derivation_eq_neg_pderiv_div_pderiv dt, div_pow, neg_pow, neg_one_pow_char,
      ← mul_div_assoc, div_eq_iff (pow_ne_zero p (equation.aeval_pderiv_ne_zero dt))]
    simp [dotProduct] at relation
    linear_combination -relation
  suffices zero : γ 0 = 0 from Fin.forall_fin_two.2 ⟨zero, by simpa [zero] using quotient.symm⟩

  by_contra ne
  set w := p + p / m + e
  set d := finrank k⟮t⟯ L + finrank k⟮s⟯ L
  have le : p * finrank k⟮derivation k t s⟯ L ≤ w * d := by
    rw [← finrank_adjoin_pow]
    exact finrank_le_of_aeval_mul_eq (x_le 0) (x_le 1) ne quotient

  have w_le : m * w ≤ (m + 1) * p + m * e := by linear_combination Nat.mul_div_le p m
  refine lt_irrefl _ <| calc
    m * (w * d) ≤ p * ((m + 1) * d) + m * N * e := by linear_combination d * w_le + m * e * deg_le
    _ < p * ((m + 1) * d + 1) := by linarith
    _ ≤ m * (w * d) := by grw [Nat.add_one_le_of_lt lt_deg, mul_left_comm, le]

end IsOrbifoldHyperbolic

end PlaneModel
end

-- Merged module: Conjectures.CenterManuscripts.PlaneHighFiniteness.H13LocalCoordinate
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Curve/PlaneModel/LocalCoordinate.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open Curve IntermediateField Module Size WithZero Set

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {t s : Ω}

theorem Size.inv_mem_smallFractions {V : Set Ω} {g : ℕ} (ht : t ∈ smallFractions g V) :
    t⁻¹ ∈ smallFractions g V := by
  rw [smallFractions_eq_div] at *
  obtain ⟨p, hp, q, hq, rfl⟩ := ht
  exact ⟨q, hq, p, hp, (inv_div ..).symm⟩

theorem Size.sum_mem_smallFractions {V : Set Ω} {g : ℕ} {ι : Type*} {u : ι → Ω}
    (hu : ∀ i, u i ∈ smallFractions g V) (I : Finset ι) :
    ∑ i ∈ I, u i ∈ smallFractions (I.card * (g + 1)) V := by
  induction I using Finset.cons_induction with
  | empty => exact mem_smallFractions_of_mem_smallPolyValues zero_mem_smallPolyValues
  | cons i I _ ih =>
    rw [Finset.sum_cons, Finset.card_cons]
    exact smallFractions_mono (by lia) subset_rfl (add_mem_smallFractions (hu i) ih)

namespace PlaneModel

theorem finrank_eq_card_support [IsAlgClosed k] [IsFunctionField k Ω]
    (simple : ∀ P : Place k Ω, -1 ≤ P.ord s) : finrank k⟮s⟯ Ω = (poles k s).support.card := by
  have one (P) (hP : P ∈ (poles k s).support) : poles k s P = 1 := by grind [poles_apply]
  zify
  simp [← deg_poles_eq_finrank, Divisor.deg_eq_sum, Place.deg_eq_one, Finset.sum_congr rfl one]

variable [CharZero k] {G : MvPolynomial (Fin 2) k} {x y : Ω} {δ : ℕ} {S : Set k}
  (model : IsPlaneModel G x y)
include model

theorem exists_derivation_mapsTo_smallPolyValues (hG : G ∈ smallPolysOver δ S (Fin 2)) :
    ∃ D : Derivation k Ω Ω, D ≠ 0 ∧
      MapsTo D (planeGenerators S x y) (smallPolyValues (2 * δ) (planeGenerators S x y)) := by
  have := model.isFunctionField
  have dx := model.transcendental.diff_ne_zero
  have simple := model.aeval_pderiv_ne_zero dx
  let g (l : Fin 2) := (G.pderiv l).aeval ![x, y]
  have small (l) : g l ∈ smallPolyValues (2 * δ) (planeGenerators S x y) :=
    mem_smallPolyValues_iff_exists_aeval.2 ⟨_, two_mul δ ▸ pderiv_mem_smallPolysOver_add hG l, rfl⟩
  let D := g 1 • derivation k x
  have D_x : D x = g 1 := by simp [D, derivation_self dx]
  have D_y : D y = -g 0 := by simp [D, g, model.derivation_eq_neg_pderiv_div_pderiv dx, field]
  refine ⟨D, fun zero ↦ simple (D_x.symm.trans (by simp [zero])), ?_⟩
  rintro _ (⟨c, -, rfl⟩ | ⟨l, rfl⟩)
  · simp [zero_mem_smallPolyValues]
  match l with
  | 0 => exact mem_of_eq_of_mem D_x (small 1)
  | 1 => exact mem_of_eq_of_mem D_y (neg_mem_smallPolyValues (small 0))

variable [IsAlgClosed k]

theorem card_support_divForm_diff_le {n : ℕ}
    (degree_le : G.totalDegree ≤ δ) (ht : Transcendental k t)
    (t_mem : t ∈ smallFractions n (planeGenerators S x y)) :
    (divForm (diff k t)).support.card ≤ 2 * δ ^ 2 + 6 * n * δ := by

  classical
  have := model.isFunctionField
  have subset : (divForm (diff k t)).support ⊆
      (divForm (diff k t))⁺.support ∪ (poles k t).support := fun P ↦ by
    have regular : 0 ≤ P.ord t → 0 ≤ P.ordForm (diff k t) :=
      fun le ↦ P.ordForm_diff_nonneg (P.valuation_le_one_iff.2 le)
    simp [posPart_def, poles_apply]
    omega
  grw [subset, Finset.card_union_le, card_support_poles_le]
  zify
  grw [Divisor.card_support_le_deg (posPart_nonneg _), deg_posPart_divForm_diff_le ht,
    model.finrank_le_of_mem_smallFractions t_mem, model.genus_lt_totalDegree_sq, degree_le]
  exact mod_cast by linarith

theorem exists_small_localCoordinate (hG : G ∈ smallPolysOver δ S (Fin 2)) (P : Place k Ω) :
    ∃ u ∈ smallFractions (9 * δ ^ 5) (planeGenerators S x y),
      diff k u ≠ 0 ∧ P.ordForm (diff k u) = 0 := by

  have := model.isFunctionField
  have degree_le := totalDegree_le_of_mem_smallPolysOver hG
  obtain ⟨E, -, deg_lt, μ, independent, mem, μ_small⟩ :=
    model.exists_linearIndependent_mem_sections S (δ ^ 2)
  obtain ⟨D, D_ne, hD⟩ := exists_derivation_mapsTo_smallPolyValues model hG
  obtain ⟨_, ⟨j, j_le, a, a', rfl⟩, coordinate⟩ :=
    P.exists_wronskian_div_localCoordinate D_ne independent (range_subset_iff.2 mem)
      (by grw [deg_lt, degree_le, two_mul, Nat.cast_pow])

  have sq_le : δ ^ 2 ≤ δ ^ 3 :=
    Nat.pow_le_pow_right (model.totalDegree_pos.trans_le degree_le) (by omega)
  have cube_le : δ ^ 3 ≤ 2 ^ (3 * δ) := by grw [δ.lt_two_pow_self.le, ← pow_mul']
  have entry (i : Fin j) (l) : D^[i] (μ l) ∈ smallPolyValues (8 * δ ^ 3) (planeGenerators S x y) :=
    smallPolyValues_mono (by grw [i.2.le, j_le]; linarith) subset_rfl <|
      iterate_derivation_mem_smallPolyValues (l := 3 * δ + 2) hD (μ_small l)
        (by grw [i.2.le, j_le, pow_add]; linarith)
  have wronskian (a : Fin j → _) :
      D.iterateWronskian (μ ∘ a) ∈ smallPolyValues (9 * δ ^ 5) (planeGenerators S x y) :=
    det_mem_smallPolyValues_of_le (fun i l ↦ entry i (a l))
      (by grw [Fintype.card_fin, j_le]; linarith [Nat.mul_le_mul_left (δ ^ 2) sq_le])
  exact ⟨_, smallFractions_eq_div.ge ⟨_, wronskian a, _, wronskian a', rfl⟩, coordinate⟩

theorem exists_small_simplePoles {n : ℕ} (degree_le : G.totalDegree ≤ δ)
    (dt : diff k t ≠ 0) (t_mem : t ∈ smallFractions n (planeGenerators S x y))
    {Z : Finset (Place k Ω)} (card_le : Z.card ≤ δ ^ 2) :
    ∃ r ∈ smallFractions (2 * n + δ + 4) (planeGenerators S x y), Transcendental k r ∧
      (∀ P : Place k Ω, -1 ≤ P.ord r) ∧ (∀ Q ∈ Z, r ∈ Q.ring) ∧
      ∀ Q ∈ Z, Q.ordForm (diff k t) = 0 → Q.ord r = 0 ∧ Q.ordForm (diff k r) = 0 := by

  classical
  have := model.isFunctionField
  let R := (divForm (diff k t)).support
  obtain ⟨e, e_le, notMem⟩ := ((R ∪ Z).image (·.value t)).finite_toSet.exists_natCast_notMem
  set w := t - e
  have no_zero (P) (hP : P ∈ R ∪ Z) : P.ord w ≤ 0 := le_of_not_gt fun zero ↦
    have value : P ∈ fibre k t e := by simpa [mem_fibre] using P.valuation_lt_one_of_ord_pos zero
    notMem (Finset.mem_image.2 ⟨P, hP, fibre.value_eq value⟩)

  have e_le_two_pow : e ≤ 2 ^ (n + δ + 3) := by
    grw [e_le, ncard_coe_finset, Finset.card_image_le, Finset.card_union_le, card_le,
      card_support_divForm_diff_le model degree_le (transcendental_of_diff_ne_zero dt) t_mem]
    nlinarith [(n + δ).sq_le_two_pow_succ, pow_add 2 (n + δ + 1) 2]
  have w_mem : w ∈ smallFractions (2 * n + δ + 4) (planeGenerators S x y) := by
    convert add_mem_smallFractions t_mem <| mem_smallFractions_of_mem_smallPolyValues <|
      neg_mem_smallPolyValues (natCast_mem_smallPolyValues_of_le_two_pow e_le_two_pow) using 2 <;>
    ring

  have dw : diff k w = diff k t := by simp [w]
  have order (P : Place k Ω) (ne : P.ord w ≠ 0) : P.ordForm (diff k t) = P.ord w - 1 :=
    dw ▸ P.ordForm_diff_of_ord_ne_zero ne
  have simple (P : Place k Ω) : P.ord w ≤ 1 := by grind [order P, no_zero P, divForm_apply]
  rw [← dw] at dt
  refine ⟨w⁻¹, inv_mem_smallFractions w_mem,
    mt IsAlgebraic.inv_iff.1 (transcendental_of_diff_ne_zero dt), by simpa using simple,
    fun Q hQ ↦ Q.valuation_le_one_iff.2 (by simp [no_zero, hQ]), fun Q hQ coordinate ↦ ?_⟩

  have unit : Q.ord w = 0 := by grind [order Q, no_zero Q]
  simp [Q.ordForm_diff_inv dt, dw, coordinate, unit]

theorem exists_small_forall_localCoordinate (hG : G ∈ smallPolysOver δ S (Fin 2))
    {Z : Finset (Place k Ω)} (card_le : Z.card ≤ δ ^ 2) :
    ∃ v ∈ smallFractions (32 * δ ^ 7) (planeGenerators S x y),
      diff k v ≠ 0 ∧ ∀ Q ∈ Z, Q.ordForm (diff k v) = 0 := by
  have := model.isFunctionField
  have degree_le := totalDegree_le_of_mem_smallPolysOver hG
  have δ_pos := model.totalDegree_pos.trans_le degree_le
  obtain rfl | ⟨P₀, hP₀⟩ := Z.eq_empty_or_nonempty
  · exact ⟨x, coord_mem_smallFractions (by positivity) 0, model.transcendental.diff_ne_zero,
      by simp⟩

  choose u u_mem du at_self using exists_small_localCoordinate model hG
  choose r r_mem hr _ regular coordinate using
    fun P ↦ exists_small_simplePoles model degree_le (du P) (u_mem P) card_le

  obtain ⟨c, c_le, nonzero⟩ :=
    Z.exists_nat_sum_mul_ne_zero (fun Q (P : Z) ↦ Q.value (derivation k (r Q) (r P)))
      fun Q hQ ↦ ⟨⟨Q, hQ⟩, by simp [derivation_self (hr Q).diff_ne_zero]⟩
  let v := ∑ P, c P * r P
  have slope (Q) (hQ : Q ∈ Z) : Q.value (derivation k (r Q) v) ≠ 0 := by
    simpa [v, ← nsmul_eq_mul] using nonzero Q hQ
  have dv : diff k v ≠ 0 := diff_ne_zero_of_apply_ne_zero _ (ne_zero_of_map (slope P₀ hP₀))
  refine ⟨v, ?_, dv, fun Q hQ ↦ le_antisymm ?_ ?_⟩
  ·
    have term (P : Z) := mul_mem_smallFractions (mem_smallFractions_of_mem_smallPolyValues
      (natCast_mem_smallPolyValues ((c_le P).trans card_le))) (r_mem P)
    refine smallFractions_mono ?_ subset_rfl (sum_mem_smallFractions term _)
    have pow_le (i : ℕ) (le : i ≤ 7 := by omega) : δ ^ i ≤ δ ^ 7 := Nat.pow_le_pow_right δ_pos le
    grw [Finset.card_univ, Fintype.card_coe, card_le]
    linarith [pow_le 2, pow_le 3, pow_le 4]
  ·
    have no_zero : Q.ord (derivation k (r Q) v) ≤ 0 := le_of_not_gt fun zero ↦
      slope Q hQ (Q.value_eq_zero (Q.valuation_lt_one_of_ord_pos zero))
    rwa [Q.ord_derivation (hr Q).diff_ne_zero dv, (coordinate Q Q hQ (at_self Q)).2,
      sub_zero] at no_zero
  ·
    exact Q.ordForm_diff_nonneg (Q.ring.sum_mem fun P _ ↦ mul_mem (natCast_mem ..) (regular P Q hQ))

end PlaneModel
end
