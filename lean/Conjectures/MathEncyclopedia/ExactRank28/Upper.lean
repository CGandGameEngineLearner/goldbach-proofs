import Mathlib
import Conjectures.MathEncyclopedia.ExactRank28.Filtration
import Conjectures.MathEncyclopedia.ExactRank28.Descent
import Conjectures.MathEncyclopedia.ExactRank28.Selmer

/-
SPDX-License-Identifier: Apache-2.0
Port for Lean4 v4.36.0. Changes include module layout, explicit types and replacement proofs.
Copyright 2026 Touko Ursin and upstream contributors.
Source ToukoUrsin/elkies-rank-28 735c85d71cfe76cd33e8e3d6c03b0d310c110da8,
including MichaelStollBayreuth/EllipticCurves and the Bach class group library.
AxiomMath/DedekindZetaZeroFree 15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4.
Project reference lsernau/abc-lean 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Distributed AS IS without warranties or conditions of any kind.
See the entry file for notices and license.
-/

-- EllipticCurves.MordellWeil
section
section

namespace WeierstrassCurve.Affine

variable {F : Type*} [Field F] {W : Affine F}

section Northcott

open Height

variable [AdmissibleAbsValues F] [Northcott (logHeight₁ (K := F))] [DecidableEq F]
  [W.toAffine.IsElliptic]

theorem fg_point (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R F]
    [IsFractionRing R F] [W.IsCharNeTwoNF]
    [(p : W.f.Factors) → Finite (ClassGroup (W.ringOfIntegersFactor R p))]
    [(p : W.f.Factors) → IsMulFG (W.ringOfIntegersFactor R p)ˣ] :
    IsAddFG W.Point := by
  have H₂ (P : W.Point) : 0 ≤ P.naiveHeight := by
    rw [Point.naiveHeight_eq_logHeight P]
    positivity
  obtain ⟨C, hC⟩ := approx_parallelogram_law W
  exact AddCommGroup.fg_of_descent' (W.finite_index_range_nsmulAddMonoidHom_two R) H₂ hC

theorem fg_point_of_variableChange (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R F]
    [IsFractionRing R F] (C : VariableChange F) [(C • W).IsCharNeTwoNF]
    [(p : (C • W).toAffine.f.Factors) →
      Finite (ClassGroup ((C • W).toAffine.ringOfIntegersFactor R p))]
    [(p : (C • W).toAffine.f.Factors) →
      IsMulFG ((C • W).toAffine.ringOfIntegersFactor R p)ˣ] :
    IsAddFG W.Point := by
  have := fg_point (W := (C • W).toAffine) R
  exact AddGroup.fg_of_surjective (f := (Point.equivVariableChange W C).toAddMonoidHom)
    (Point.equivVariableChange W C).surjective

end Northcott

section NumberField

open NumberField

variable {F : Type*} [Field F] [NumberField F] [DecidableEq F] {W : Affine F}
  [W.toAffine.IsElliptic]

theorem fg_point_of_numberField : IsAddFG W.Point := by
  have := invertibleOfNonzero (two_ne_zero (α := F))
  obtain ⟨C, hC⟩ := exists_variableChange_isCharNeTwoNF (W := W)
  have (p : (C • W).toAffine.f.Factors) :
      Finite (ClassGroup ((C • W).toAffine.ringOfIntegersFactor (𝓞 F) p)) :=
    NumberField.finite_classGroup_integralClosure F (AdjoinRoot (p : Polynomial F))
  have (p : (C • W).toAffine.f.Factors) :
      IsMulFG ((C • W).toAffine.ringOfIntegersFactor (𝓞 F) p)ˣ :=
    NumberField.fg_units_integralClosure F (AdjoinRoot (p : Polynomial F))
  exact fg_point_of_variableChange (𝓞 F) C

end NumberField

end WeierstrassCurve.Affine

end
end

-- Elkies28.Defs
section
open Polynomial WeierstrassCurve WeierstrassCurve.Affine

namespace Elkies28

def elkies28 : Affine ℚ where
  a₁ := 1
  a₂ := -1
  a₃ := 1
  a₄ := -20067762415575526585033208209338542750930230312178956502
  a₆ := 34481611795030556467032985690390720374855944359319180361266008296291939448732243429

def E : Affine ℚ where
  a₁ := 0
  a₂ := -3
  a₃ := 0
  a₄ := -321084198649208425360531331349416684014883684994863304024
  a₆ := 2206823154881955613890111084185006103990780438996427543121024530962684124718863579472

instance : E.IsCharNeTwoNF := ⟨rfl, rfl⟩

noncomputable def gZ : ℤ[X] :=
  X ^ 3 - 3 * X ^ 2 - 321084198649208425360531331349416684014883684994863304024 * X
    + 2206823154881955613890111084185006103990780438996427543121024530962684124718863579472

lemma gZ_monic : gZ.Monic := by
  unfold gZ
  monicity!

lemma f_eq_map : E.f = gZ.map (algebraMap ℤ ℚ) := by
  simp only [f, gZ, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_ofNat, show E.a₂ = -3 from rfl,
    show E.a₄ = -321084198649208425360531331349416684014883684994863304024 from rfl,
    show E.a₆ = 2206823154881955613890111084185006103990780438996427543121024530962684124718863579472 from rfl, map_neg, C_ofNat]
  ring

private lemma no_root_mod_23 : ∀ x : ZMod 23, ¬ (x ^ 3 + 20 * x ^ 2 + 12 * x + 11 = 0) := by
  decide

lemma irreducible_f : Irreducible E.f := by
  have : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  have key : gZ = (X ^ 3 + 20 * X ^ 2 + 12 * X + 11) +
      23 * (-X ^ 2 - 13960182549965583711327449189105073218038421086733187132 * X
        + 95948832820954591908265699312391569738729584304192501874827153520116701074733199107) := by
    unfold gZ
    ring
  have h23 : (23 : (ZMod 23)[X]) = 0 := by
    have : ((23 : ℕ) : (ZMod 23)[X]) = 0 := by
      rw [← Polynomial.C_eq_natCast, ZMod.natCast_self, C_0]
    exact_mod_cast this
  have hmod : gZ.map (Int.castRingHom (ZMod 23)) = X ^ 3 + 20 * X ^ 2 + 12 * X + 11 := by
    rw [key, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_ofNat, h23, zero_mul, add_zero]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_ofNat]
  have hirr : Irreducible (gZ.map (Int.castRingHom (ZMod 23))) := by
    rw [hmod]
    have hdeg : (X ^ 3 + 20 * X ^ 2 + 12 * X + 11 : (ZMod 23)[X]).natDegree = 3 := by
      compute_degree!
    refine irreducible_of_degree_le_three_of_not_isRoot ?_ fun x ↦ ?_
    · rw [hdeg]; decide
    · simp only [IsRoot.def, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]
      exact no_root_mod_23 x
  rw [f_eq_map]
  exact gZ_monic.irreducible_map_fraction_map_of_irreducible_map (Int.castRingHom (ZMod 23)) hirr

instance instFactIrreducible : Fact (Irreducible E.f) := ⟨irreducible_f⟩

abbrev K : Type := AdjoinRoot E.f

noncomputable abbrev θ : K := AdjoinRoot.root E.f

end Elkies28
end

-- Elkies28.Descent
section
open Polynomial IsDedekindDomain NumberField WeierstrassCurve WeierstrassCurve.Affine

namespace Subgroup

theorem card_le_mul_card_inf_comap {G G' : Type*} [Group G] [Group G'] (H : Subgroup G)
    (φ : G →* G') (L U : Subgroup G') [Finite L] (c : ℕ) (hL : H.map φ ≤ L)
    (hc : Nat.card L ≤ c * Nat.card (L ⊓ U : Subgroup G')) :
    Nat.card H ≤ c * Nat.card (H ⊓ U.comap φ : Subgroup G) := by
  have hfin : Finite (L ⊓ U : Subgroup G') :=
    Finite.of_injective _ (Subgroup.inclusion_injective inf_le_left)
  have hmul := Subgroup.relIndex_mul_card U L
  rw [inf_comm] at hmul
  have hne : U.relIndex L ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hmul
    exact Nat.card_pos.ne hmul
  have h3 : U.relIndex L ≤ c :=
    Nat.le_of_mul_le_mul_right (hmul.trans_le hc) Nat.card_pos
  have h2 : U.relIndex (H.map φ) ≤ U.relIndex L := Subgroup.relIndex_le_of_le_right hL hne
  have h1 : (U.comap φ).relIndex H = U.relIndex (H.map φ) := Subgroup.relIndex_comap U φ H
  calc Nat.card H = (U.comap φ).relIndex H * Nat.card (U.comap φ ⊓ H : Subgroup G) :=
        (Subgroup.relIndex_mul_card _ _).symm
    _ ≤ c * Nat.card (H ⊓ U.comap φ : Subgroup G) := by
        rw [inf_comm (U.comap φ) H, h1]
        exact Nat.mul_le_mul_right _ (h2.trans h3)

theorem card_le_prod_mul_card_inf_iInf_comap {G ι : Type*} [Group G] {G' : ι → Type*}
    [∀ i, Group (G' i)] (s : Finset ι) (φ : ∀ i, G →* G' i) (L U : ∀ i, Subgroup (G' i))
    (c : ι → ℕ) (H : Subgroup G) (hfin : ∀ i ∈ s, Finite (L i))
    (hL : ∀ i ∈ s, H.map (φ i) ≤ L i)
    (hc : ∀ i ∈ s, Nat.card (L i) ≤ c i * Nat.card (L i ⊓ U i : Subgroup (G' i))) :
    Nat.card H ≤ (∏ i ∈ s, c i) * Nat.card (H ⊓ ⨅ i ∈ s, (U i).comap (φ i) : Subgroup G) := by
  classical
  have key : ∀ (s : Finset ι) (H : Subgroup G), (∀ i ∈ s, Finite (L i)) →
      (∀ i ∈ s, H.map (φ i) ≤ L i) →
      (∀ i ∈ s, Nat.card (L i) ≤ c i * Nat.card (L i ⊓ U i : Subgroup (G' i))) →
      Nat.card H ≤ (∏ i ∈ s, c i) *
        Nat.card (H ⊓ ⨅ i ∈ s, (U i).comap (φ i) : Subgroup G) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro H _ _ _
      simp
    | insert a s ha ih =>
      intro H hfin hL hc
      have := hfin a (Finset.mem_insert_self a s)
      have h1 := card_le_mul_card_inf_comap H (φ a) (L a) (U a) (c a)
        (hL a (Finset.mem_insert_self a s)) (hc a (Finset.mem_insert_self a s))
      have h2 := ih (H ⊓ (U a).comap (φ a)) (fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ (Subgroup.map_mono inf_le_left).trans (hL i (Finset.mem_insert_of_mem hi)))
        (fun i hi ↦ hc i (Finset.mem_insert_of_mem hi))
      rw [Finset.prod_insert ha, Finset.iInf_insert, ← inf_assoc, mul_assoc]
      exact h1.trans (Nat.mul_le_mul_left _ h2)
  exact key s H hfin hL hc

end Subgroup

namespace WeierstrassCurve.Affine

variable {F : Type*} [Field F] [NumberField F] (W : Affine F) [W.IsElliptic] [W.IsCharNeTwoNF]


theorem finite_range_μ_adicCompletion (v : HeightOneSpectrum (𝓞 F)) [DecidableEq (HeightOneSpectrum.adicCompletion F v)] :
    Finite (μ (W := (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))))).range := by
  apply Nat.finite_of_card_ne_zero
  rw [W.card_range_μ_adicCompletion v, card_ker_nsmul_two]
  have : Finite (𝓞 F ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  exact mul_ne_zero (Nat.succ_ne_zero _) (pow_ne_zero _ Nat.card_pos.ne')

theorem card_le_one_mul_card_inf_of_le {G : Type*} [Group G] {L U : Subgroup G} (h : L ≤ U) :
    Nat.card L ≤ 1 * Nat.card (L ⊓ U : Subgroup G) := by
  rw [one_mul, inf_eq_left.mpr h]

variable [DecidableEq F]

open scoped Classical in

theorem card_selmerGroup₂_le_prod_mul_card_of_family {ι : Type*} (s : Finset ι)
    (w : ι → HeightOneSpectrum (𝓞 F))
    (hS : ∀ v ∈ W.discBadPrimes (𝓞 F), ∃ i ∈ s, w i = v) (c : ι → ℕ)
    (hc : ∀ i ∈ s, Nat.card (μ (W := (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F (w i)))))).range ≤
      c i * Nat.card ((μ (W := (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F (w i)))))).range ⊓ (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F (w i)))).selmerGroupA (HeightOneSpectrum.adicCompletionIntegers F (w i)) ∅ :
        Subgroup (Units.modPow (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F (w i)))).A 2))) :
    Nat.card (W.selmerGroup₂ (𝓞 F) (fun v : InfinitePlace F ↦ v.Completion)) ≤
      (∏ i ∈ s, c i) *
        Nat.card (W.selmerGroupA (𝓞 F) ∅ ⊓ (normM (W := W)).ker : Subgroup W.M) := by
  have hFC (p : W.f.Factors) : Finite (ClassGroup (W.ringOfIntegersFactor (𝓞 F) p)) :=
    NumberField.finite_classGroup_integralClosure F (AdjoinRoot (p : F[X]))
  have hFU (p : W.f.Factors) : IsMulFG (W.ringOfIntegersFactor (𝓞 F) p)ˣ :=
    NumberField.fg_units_integralClosure F (AdjoinRoot (p : F[X]))
  have hfinA : Finite (W.selmerGroupA (𝓞 F) ∅) :=
    W.finite_selmerGroupA (𝓞 F) ∅ Set.finite_empty
  have hfin2 : Finite (W.selmerGroupA (𝓞 F) ∅ ⊓ (normM (W := W)).ker : Subgroup W.M) :=
    Finite.of_injective _ (Subgroup.inclusion_injective inf_le_left)
  have key := Subgroup.card_le_prod_mul_card_inf_iInf_comap
    (G' := fun i : ι ↦ Units.modPow (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F (w i)))).A 2) s
    (fun i ↦ W.localRes (HeightOneSpectrum.adicCompletion F (w i))) (fun i ↦ (μ (W := (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F (w i)))))).range)
    (fun i ↦ (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F (w i)))).selmerGroupA (HeightOneSpectrum.adicCompletionIntegers F (w i)) ∅) c
    (W.selmerGroup₂ (𝓞 F) (fun v : InfinitePlace F ↦ v.Completion))
    (fun i _ ↦ W.finite_range_μ_adicCompletion (w i)) ?_ hc
  · refine key.trans (Nat.mul_le_mul_left _
      (Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective ?_)))
    intro m hm
    rw [Subgroup.mem_inf] at hm
    obtain ⟨hm1, hm2⟩ := hm
    have hA := W.selmerGroup₂_le_selmerGroupA_inf_ker hm1
    rw [Subgroup.mem_inf] at hA
    refine Subgroup.mem_inf.mpr ⟨W.mem_selmerGroupA_of_forall_localRes fun v _ ↦ ?_, hA.2⟩
    by_cases hv : ∃ i ∈ s, w i = v
    · obtain ⟨i, hi, rfl⟩ := hv
      simp only [Subgroup.mem_iInf, Subgroup.mem_comap] at hm2
      exact hm2 i hi
    · exact W.localRes_mem_selmerGroupA (fun h ↦ hv (hS v h)) hA.1
  · rintro i - _ ⟨m, hm, rfl⟩
    exact (W.mem_localCondition_iff (HeightOneSpectrum.adicCompletion F (w i))).mp
      (((W.mem_selmerGroup₂_iff (𝓞 F) _).mp hm).2.1 (w i))

open scoped Classical in

theorem card_selmerGroup₂_le_prod_mul_card (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hS : W.discBadPrimes (𝓞 F) ⊆ (S : Set (HeightOneSpectrum (𝓞 F))))
    (c : HeightOneSpectrum (𝓞 F) → ℕ)
    (hc : ∀ v ∈ S, Nat.card (μ (W := (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))))).range ≤
      c v * Nat.card ((μ (W := (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))))).range ⊓ (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).selmerGroupA (HeightOneSpectrum.adicCompletionIntegers F v) ∅ :
        Subgroup (Units.modPow (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).A 2))) :
    Nat.card (W.selmerGroup₂ (𝓞 F) (fun v : InfinitePlace F ↦ v.Completion)) ≤
      (∏ v ∈ S, c v) *
        Nat.card (W.selmerGroupA (𝓞 F) ∅ ⊓ (normM (W := W)).ker : Subgroup W.M) :=
  W.card_selmerGroup₂_le_prod_mul_card_of_family S (fun v ↦ v)
    (fun v hv ↦ ⟨v, hS hv, rfl⟩) c hc

end WeierstrassCurve.Affine
end

-- Elkies28.Units
section
open Polynomial IsDedekindDomain NumberField WeierstrassCurve WeierstrassCurve.Affine

namespace IsDedekindDomain

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K]

noncomputable def classGroupEmptyIntegerEquiv :
    ClassGroup ((∅ : Set (HeightOneSpectrum R)).integer K) ≃* ClassGroup R :=
  (SInteger.classGroupEquiv K (∅ : Set (HeightOneSpectrum R))).trans
    ((QuotientGroup.quotientMulEquivOfEq
      (by rw [Set.image_empty, Subgroup.closure_empty])).trans QuotientGroup.quotientBot)

theorem card_selmerGroup_empty_le_mul (n : ℕ) [NeZero n] [IsMulFG Rˣ] :
    Nat.card (selmerGroup (R := R) (K := K) (S := (∅ : Set (HeightOneSpectrum R))) (n := n)) ≤
      Nat.card (Units.modPow R n) *
        Nat.card (powMonoidHom n : ClassGroup R →* ClassGroup R).ker := by
  have hfg := fg_sUnit K (∅ : Set (HeightOneSpectrum R)) Set.finite_empty
  have hfi := Subgroup.finiteIndex_range_powMonoidHom_of_fg
    ((∅ : Set (HeightOneSpectrum R)).unit K) (NeZero.ne n)
  rw [← Subgroup.card_ker_mul_card_range (toSClassGroup K (∅ : Set (HeightOneSpectrum R)) n)]
  refine Nat.mul_le_mul ?_ (le_of_eq ?_)
  · rw [ker_toSClassGroup, ← range_sUnitModPowToSelmer]
    refine (Nat.card_le_card_of_surjective
      (sUnitModPowToSelmer K (∅ : Set (HeightOneSpectrum R)) n).rangeRestrict
      (sUnitModPowToSelmer K (∅ : Set (HeightOneSpectrum R)) n).rangeRestrict_surjective).trans_eq
        ?_
    exact Nat.card_congr
      (QuotientGroup.congrRangePowMonoidHom (unitsEquivEmptyUnit K (R := R)).symm n).toEquiv
  · rw [range_toSClassGroup]
    refine Nat.card_congr (Equiv.subtypeEquiv (classGroupEmptyIntegerEquiv K).toEquiv fun c ↦ ?_)
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, powMonoidHom_apply, powMonoidHom_apply,
      MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, ← map_pow, EmbeddingLike.map_eq_one_iff]

end IsDedekindDomain

theorem NumberField.finrank_additive_units_le_two_of_finrank_eq_three {L : Type*} [Field L]
    [NumberField L] (h3 : Module.finrank ℚ L = 3) :
    Module.finrank ℤ (Additive (𝓞 L)ˣ) ≤ 2 := by
  have h2 := InfinitePlace.card_add_two_mul_card_eq_rank L
  rw [h3] at h2
  rw [Units.finrank_eq]
  simp only [Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
  omega

namespace Elkies28

theorem isElliptic_E : E.IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  rw [E.Δ_eq_discr_f, E.discr_f, show E.a₂ = -3 from rfl,
    show E.a₄ = -321084198649208425360531331349416684014883684994863304024 from rfl,
    show E.a₆ = 2206823154881955613890111084185006103990780438996427543121024530962684124718863579472
      from rfl]
  norm_num

instance instIsEllipticE_descent : E.IsElliptic := isElliptic_E

noncomputable instance instUniqueFactors_descent : Unique E.f.Factors :=
  Polynomial.Factors.unique irreducible_f E.monic_f

noncomputable def p₀ : E.f.Factors := ⟨E.f, E.monic_f, irreducible_f, dvd_rfl⟩

lemma not_isSquare_neg_one : ¬ IsSquare (-1 : ℚ) := by
  rintro ⟨r, hr⟩
  nlinarith [mul_self_nonneg r]

lemma finrank_adjoinRoot_factor (p : E.f.Factors) :
    Module.finrank ℚ (AdjoinRoot (p : ℚ[X])) = 3 := by
  rw [AdjoinRoot.finrank_eq_natDegree p.ne_zero, Polynomial.Factors.coe_eq irreducible_f E.monic_f p,
    natDegree_f]

theorem card_selmerGroupFactor_empty_le (p : E.f.Factors) :
    Nat.card (E.selmerGroupFactor (𝓞 ℚ) ∅ p) ≤
      8 * Nat.card {c : ClassGroup (𝓞 (AdjoinRoot (p : ℚ[X]))) // c ^ 2 = 1} := by
  have hFU : IsMulFG (E.ringOfIntegersFactor (𝓞 ℚ) p)ˣ :=
    NumberField.fg_units_integralClosure ℚ (AdjoinRoot (p : ℚ[X]))
  have hchar : CharZero (E.ringOfIntegersFactor (𝓞 ℚ) p) := by
    have : CharZero (AdjoinRoot (p : ℚ[X])) :=
      charZero_of_injective_algebraMap (algebraMap ℚ (AdjoinRoot (p : ℚ[X]))).injective
    exact charZero_of_inj_zero fun n hn ↦ by
      have h0 := congrArg (algebraMap (E.ringOfIntegersFactor (𝓞 ℚ) p) (AdjoinRoot (p : ℚ[X]))) hn
      rw [map_natCast, map_zero] at h0
      exact_mod_cast h0
  have hSA : E.selmerGroupFactor (𝓞 ℚ) ∅ p =
      selmerGroup (R := E.ringOfIntegersFactor (𝓞 ℚ) p) (K := AdjoinRoot (p : ℚ[X]))
        (S := (∅ : Set (HeightOneSpectrum (E.ringOfIntegersFactor (𝓞 ℚ) p)))) (n := 2) := by
    change selmerGroup
      (S := HeightOneSpectrum.primesAbove (𝓞 ℚ) (E.ringOfIntegersFactor (𝓞 ℚ) p) ∅) (n := 2)
      = _
    rw [HeightOneSpectrum.primesAbove_empty]
  have hr : Module.finrank ℤ (Additive (E.ringOfIntegersFactor (𝓞 ℚ) p)ˣ) ≤ 2 :=
    (NumberField.finrank_additive_units_integralClosure ℚ _).trans_le
      (NumberField.finrank_additive_units_le_two_of_finrank_eq_three (finrank_adjoinRoot_factor p))
  let e : E.ringOfIntegersFactor (𝓞 ℚ) p ≃+* 𝓞 (AdjoinRoot (p : ℚ[X])) :=
    (IsIntegralClosure.equiv (𝓞 ℚ) (integralClosure (𝓞 ℚ) (AdjoinRoot (p : ℚ[X])))
      (AdjoinRoot (p : ℚ[X])) (𝓞 (AdjoinRoot (p : ℚ[X])))).toRingEquiv
  have hcl : Nat.card (powMonoidHom 2 : ClassGroup (E.ringOfIntegersFactor (𝓞 ℚ) p) →*
        ClassGroup (E.ringOfIntegersFactor (𝓞 ℚ) p)).ker =
      Nat.card {c : ClassGroup (𝓞 (AdjoinRoot (p : ℚ[X]))) // c ^ 2 = 1} := by
    refine Nat.card_congr (Equiv.subtypeEquiv (ClassGroup.mulEquiv e).toEquiv fun c ↦ ?_)
    rw [MonoidHom.mem_ker, powMonoidHom_apply, MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv,
      ← map_pow, EmbeddingLike.map_eq_one_iff]
  rw [hSA]
  refine (card_selmerGroup_empty_le_mul (AdjoinRoot (p : ℚ[X])) 2).trans ?_
  rw [Units.card_modPow_two _ (by rw [ringChar.eq_zero]; norm_num), hcl]
  refine Nat.mul_le_mul_right _ ?_
  calc 2 ^ (Module.finrank ℤ (Additive (E.ringOfIntegersFactor (𝓞 ℚ) p)ˣ) + 1)
      ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 8 := by norm_num

theorem card_selmerGroupA_empty_inf_ker_le :
    Nat.card (E.selmerGroupA (𝓞 ℚ) ∅ ⊓ (normM (W := E)).ker : Subgroup E.M) ≤
      4 * Nat.card {c : ClassGroup (𝓞 K) // c ^ 2 = 1} := by
  have hFC (p : E.f.Factors) : Finite (ClassGroup (E.ringOfIntegersFactor (𝓞 ℚ) p)) :=
    NumberField.finite_classGroup_integralClosure ℚ (AdjoinRoot (p : ℚ[X]))
  have hFU (p : E.f.Factors) : IsMulFG (E.ringOfIntegersFactor (𝓞 ℚ) p)ˣ :=
    NumberField.fg_units_integralClosure ℚ (AdjoinRoot (p : ℚ[X]))
  have hfinA : Finite (E.selmerGroupA (𝓞 ℚ) ∅) :=
    E.finite_selmerGroupA (𝓞 ℚ) ∅ Set.finite_empty
  have h1 := Subgroup.two_mul_card_inf_ker_le (normM (W := E))
    (E.neg_one_mem_selmerGroupA (𝓞 ℚ) ∅) (E.normM_neg_one_ne_one not_isSquare_neg_one)
  have h2 := E.card_selmerGroupA_le_prod (𝓞 ℚ) ∅ Set.finite_empty
  rw [Fintype.prod_unique, show (default : E.f.Factors) = p₀ from Subsingleton.elim _ _] at h2
  have h3 : Nat.card (E.selmerGroupFactor (𝓞 ℚ) ∅ p₀) ≤
      8 * Nat.card {c : ClassGroup (𝓞 K) // c ^ 2 = 1} :=
    card_selmerGroupFactor_empty_le p₀
  omega

end Elkies28
end

-- Elkies28.Local.Places
section
open IsDedekindDomain NumberField WithZero

namespace Elkies28

noncomputable def vp (p : ℕ) [hp : Fact p.Prime] : HeightOneSpectrum (𝓞 ℚ) :=
  (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp.out⟩

lemma vp_asIdeal (p : ℕ) [Fact p.Prime] : (vp p).asIdeal = Ideal.span {(p : 𝓞 ℚ)} := by
  show Ideal.map _ (Ideal.span {(p : ℤ)}) = _
  rw [Ideal.map_span, Set.image_singleton]
  simp

lemma exists_eq_vp (v : HeightOneSpectrum (𝓞 ℚ)) : ∃ (p : ℕ) (_ : Fact p.Prime), v = vp p :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv v).1, ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩,
    ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm_apply_apply v).symm⟩

lemma vp_injective {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (h : vp p = vp q) : p = q :=
  congrArg Subtype.val ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm.injective h)

lemma vp_ne {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (h : p ≠ q) : vp p ≠ vp q :=
  fun h' ↦ h (vp_injective h')

lemma intCast_mem_vp_iff (p : ℕ) [Fact p.Prime] (n : ℤ) :
    (n : 𝓞 ℚ) ∈ (vp p).asIdeal ↔ (p : ℤ) ∣ n := by
  rw [vp_asIdeal, Ideal.mem_span_singleton, ← map_dvd_iff Rat.ringOfIntegersEquiv, map_natCast,
    map_intCast, Int.cast_id]

lemma natCast_mem_vp_iff (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (n : 𝓞 ℚ) ∈ (vp p).asIdeal ↔ p ∣ n := by
  have h := intCast_mem_vp_iff p (n : ℤ)
  rwa [Int.cast_natCast, Int.natCast_dvd_natCast] at h

lemma two_mem_vp_iff (p : ℕ) [hp : Fact p.Prime] : (2 : 𝓞 ℚ) ∈ (vp p).asIdeal ↔ p = 2 := by
  have h := natCast_mem_vp_iff p 2
  rw [Nat.cast_ofNat] at h
  rw [h, Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two]

lemma two_notMem_vp {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) : (2 : 𝓞 ℚ) ∉ (vp p).asIdeal :=
  fun h ↦ hp ((two_mem_vp_iff p).mp h)

lemma valuation_intCast_le_one (p : ℕ) [Fact p.Prime] (n : ℤ) :
    (vp p).valuation ℚ (n : ℚ) ≤ 1 := by
  rw [← map_intCast (algebraMap (𝓞 ℚ) ℚ) n]
  exact (vp p).valuation_le_one _

lemma valuation_intCast_lt_one_iff (p : ℕ) [Fact p.Prime] (n : ℤ) :
    (vp p).valuation ℚ (n : ℚ) < 1 ↔ (p : ℤ) ∣ n := by
  have h := (vp p).valuation_lt_one_iff_mem (K := ℚ) (n : 𝓞 ℚ)
  rw [intCast_mem_vp_iff] at h
  rw [← h]
  exact iff_of_eq (congrArg (fun x : ℚ ↦ (vp p).valuation ℚ x < 1)
    (map_intCast (algebraMap (𝓞 ℚ) ℚ) n).symm)

lemma valuation_intCast_eq_one_iff (p : ℕ) [Fact p.Prime] (n : ℤ) :
    (vp p).valuation ℚ (n : ℚ) = 1 ↔ ¬ (p : ℤ) ∣ n := by
  rw [← valuation_intCast_lt_one_iff, not_lt]
  exact ⟨fun h ↦ h.ge, fun h ↦ le_antisymm (valuation_intCast_le_one p n) h⟩

lemma valuation_natCast_self (p : ℕ) [hp : Fact p.Prime] :
    (vp p).valuation ℚ (p : ℚ) = exp (-1 : ℤ) := by
  have h := (vp p).valuation_of_algebraMap (K := ℚ) (p : 𝓞 ℚ)
  rw [(vp p).intValuation_singleton (Nat.cast_ne_zero.mpr hp.out.ne_zero) (vp_asIdeal p)] at h
  rw [← h]
  exact congrArg _ (map_natCast (algebraMap (𝓞 ℚ) ℚ) p).symm

lemma valuation_intCast_of_eq_pow_mul (p : ℕ) [Fact p.Prime] {n m : ℤ} {k : ℕ}
    (h : n = (p : ℤ) ^ k * m) (hm : ¬ (p : ℤ) ∣ m) :
    (vp p).valuation ℚ (n : ℚ) = exp (-(k : ℤ)) := by
  rw [h, Int.cast_mul, Int.cast_pow, Int.cast_natCast, map_mul, map_pow, valuation_natCast_self,
    (valuation_intCast_eq_one_iff p m).mpr hm, mul_one, ← exp_nsmul]
  simp

lemma valuation_intCast (p : ℕ) [Fact p.Prime] {n : ℤ} (hn : n ≠ 0) :
    (vp p).valuation ℚ (n : ℚ) = exp (-(padicValInt p n : ℤ)) := by
  obtain ⟨m, hm⟩ := padicValInt_dvd (p := p) n
  refine valuation_intCast_of_eq_pow_mul p hm fun ⟨c, hc⟩ ↦ ?_
  have h1 : (p : ℤ) ^ (padicValInt p n + 1) ∣ n :=
    ⟨c, hm.trans (by rw [hc, pow_succ, mul_assoc])⟩
  rcases (padicValInt_dvd_iff _ _).mp h1 with h0 | h0
  · exact hn h0
  · lia

end Elkies28
end

-- Elkies28.Upper
section
open Polynomial IsDedekindDomain NumberField WeierstrassCurve WeierstrassCurve.Affine

namespace Elkies28

instance instIsAddFGPoint_descent : IsAddFG E.Point := fg_point_of_numberField

instance fact_prime_5_descent : Fact (Nat.Prime 5) := ⟨by norm_num⟩
instance fact_prime_7_descent : Fact (Nat.Prime 7) := ⟨by norm_num⟩
instance fact_prime_11_descent : Fact (Nat.Prime 11) := ⟨by norm_num⟩
instance fact_prime_13_descent : Fact (Nat.Prime 13) := ⟨by norm_num⟩
instance fact_prime_17_descent : Fact (Nat.Prime 17) := ⟨by norm_num⟩
instance fact_prime_19_descent : Fact (Nat.Prime 19) := ⟨by norm_num⟩

lemma discr_f_E_eq : E.f.discr =
    algebraMap (𝓞 ℚ) ℚ (2 ^ 23 * 3 ^ 6 * 5 ^ 6 * 7 ^ 4 * 11 ^ 2 * 13 ^ 4 * 17 ^ 5 * 19 ^ 3) *
    algebraMap (𝓞 ℚ) ℚ (48463 * 20650099 * 315574902691581877528345013999136728634663121 *
      376018840263193489397987439236873583997122096511452343225772113000611087671413) := by
  rw [E.discr_f, show E.a₂ = -3 from rfl,
    show E.a₄ = -321084198649208425360531331349416684014883684994863304024 from rfl,
    show E.a₆ = 2206823154881955613890111084185006103990780438996427543121024530962684124718863579472
      from rfl]
  simp only [map_mul, map_pow, map_ofNat]
  norm_num

lemma squarefree_cofactor
    (hsqf : Squarefree (48463 * 20650099 * 315574902691581877528345013999136728634663121 *
      376018840263193489397987439236873583997122096511452343225772113000611087671413 : ℤ)) :
    Squarefree (48463 * 20650099 * 315574902691581877528345013999136728634663121 *
      376018840263193489397987439236873583997122096511452343225772113000611087671413 : 𝓞 ℚ) := by
  have h := hsqf.map (Rat.ringOfIntegersEquiv.symm : ℤ ≃+* 𝓞 ℚ).toMulEquiv
  simpa only [RingEquiv.toMulEquiv_eq_coe, RingEquiv.coe_toMulEquiv, map_mul, map_ofNat] using h

theorem notMem_discBadPrimes
    (hsqf : Squarefree (48463 * 20650099 * 315574902691581877528345013999136728634663121 *
      376018840263193489397987439236873583997122096511452343225772113000611087671413 : ℤ))
    (v : HeightOneSpectrum (𝓞 ℚ)) (hv : (9699690 : 𝓞 ℚ) ∉ v.asIdeal) :
    v ∉ E.discBadPrimes (𝓞 ℚ) := by
  intro hmem
  rw [discBadPrimes] at hmem
  rcases hmem with ((hd | hd) | hd) | hd <;>
    simp only [Set.mem_ofPred_eq, HeightOneSpectrum.Support, Set.mem_ofPred_eq] at hd
  · apply hd
    have hA : (2 ^ 23 * 3 ^ 6 * 5 ^ 6 * 7 ^ 4 * 11 ^ 2 * 13 ^ 4 * 17 ^ 5 * 19 ^ 3 : 𝓞 ℚ) ∉ v.asIdeal := by
      intro hA
      apply hv
      apply v.isPrime.mem_of_pow_mem 23
      have hk : (9699690 : 𝓞 ℚ) ^ 23 = (2 ^ 23 * 3 ^ 6 * 5 ^ 6 * 7 ^ 4 * 11 ^ 2 * 13 ^ 4 * 17 ^ 5 * 19 ^ 3) *
          (3 ^ 17 * 5 ^ 17 * 7 ^ 19 * 11 ^ 21 * 13 ^ 19 * 17 ^ 18 * 19 ^ 20) := by
        norm_num
      rw [hk]
      exact Ideal.mul_mem_right _ _ hA
    rw [discr_f_E_eq, map_mul (v.valuation ℚ), v.valuation_eq_one_iff_notMem.mpr hA, one_mul]
    exact v.exp_neg_one_le_valuation_algebraMap
      (v.notMem_pow_two_of_squarefree (squarefree_cofactor hsqf))
  · refine absurd hd (not_lt.mpr ?_)
    rw [show E.a₂ = algebraMap (𝓞 ℚ) ℚ (-3) by rw [map_neg, map_ofNat]; rfl]
    exact v.valuation_le_one _
  · refine absurd hd (not_lt.mpr ?_)
    rw [show E.a₄ = algebraMap (𝓞 ℚ) ℚ
      (-321084198649208425360531331349416684014883684994863304024) by
        rw [map_neg, map_ofNat]; rfl]
    exact v.valuation_le_one _
  · refine absurd hd (not_lt.mpr ?_)
    rw [show E.a₆ = algebraMap (𝓞 ℚ) ℚ
      2206823154881955613890111084185006103990780438996427543121024530962684124718863579472 by
        rw [map_ofNat]; rfl]
    exact v.valuation_le_one _

lemma eq_of_prime_of_dvd {p : ℕ} (hp : p.Prime) (h : p ∣ 9699690) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 := by
  have h' : p ∣ 2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 := h
  simp only [Nat.Prime.dvd_mul hp] at h'
  rcases h' with ((((((h | h) | h) | h) | h) | h) | h) | h
  all_goals
    have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h
    omega

noncomputable def badPlace : Fin 8 → HeightOneSpectrum (𝓞 ℚ) :=
  ![vp 2, vp 3, vp 5, vp 7, vp 11, vp 13, vp 17, vp 19]

def badIndex : Fin 8 → ℕ := ![1, 4, 2, 2, 2, 2, 1, 1]

lemma prod_badIndex : ∏ i : Fin 8, badIndex i = 2 ^ 6 := by
  simp [Fin.prod_univ_eight, badIndex]

theorem exists_badPlace_eq_of_mem_discBadPrimes
    (hsqf : Squarefree (48463 * 20650099 * 315574902691581877528345013999136728634663121 *
      376018840263193489397987439236873583997122096511452343225772113000611087671413 : ℤ))
    (v : HeightOneSpectrum (𝓞 ℚ)) (hv : v ∈ E.discBadPrimes (𝓞 ℚ)) :
    ∃ i ∈ (Finset.univ : Finset (Fin 8)), badPlace i = v := by
  obtain ⟨p, hp, rfl⟩ := exists_eq_vp v
  have hdvd : p ∣ 9699690 := by
    by_contra hnd
    refine notMem_discBadPrimes hsqf (vp p) (fun hmem ↦ hnd ?_) hv
    have h := (natCast_mem_vp_iff p 9699690).mp (by rwa [Nat.cast_ofNat])
    exact h
  rcases eq_of_prime_of_dvd hp.out hdvd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨0, Finset.mem_univ _, rfl⟩, ⟨1, Finset.mem_univ _, rfl⟩, ⟨2, Finset.mem_univ _, rfl⟩,
    ⟨3, Finset.mem_univ _, rfl⟩, ⟨4, Finset.mem_univ _, rfl⟩, ⟨5, Finset.mem_univ _, rfl⟩,
    ⟨6, Finset.mem_univ _, rfl⟩, ⟨7, Finset.mem_univ _, rfl⟩]


open scoped Classical in

theorem card_selmerGroup₂_le
    (hcl : Nat.card {c : ClassGroup (𝓞 K) // c ^ 2 = 1} ≤ 2 ^ 20)
    (hsqf : Squarefree (48463 * 20650099 * 315574902691581877528345013999136728634663121 *
      376018840263193489397987439236873583997122096511452343225772113000611087671413 : ℤ))
    (h2 : (μ (W := (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 2)))))).range ≤ ((WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 2))))).selmerGroupA ((HeightOneSpectrum.adicCompletionIntegers ℚ (vp 2))) ∅)
    (h3 : Nat.card ↥(μ (W := (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 3)))))).range ≤
      4 * Nat.card ↥((μ (W := (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 3)))))).range ⊓ ((WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 3))))).selmerGroupA ((HeightOneSpectrum.adicCompletionIntegers ℚ (vp 3))) ∅))
    (h5 : Nat.card ↥(μ (W := (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 5)))))).range ≤
      2 * Nat.card ↥((μ (W := (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 5)))))).range ⊓ ((WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 5))))).selmerGroupA ((HeightOneSpectrum.adicCompletionIntegers ℚ (vp 5))) ∅))
    (h7 : Nat.card ↥(μ (W := (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 7)))))).range ≤
      2 * Nat.card ↥((μ (W := (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 7)))))).range ⊓ ((WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 7))))).selmerGroupA ((HeightOneSpectrum.adicCompletionIntegers ℚ (vp 7))) ∅))
    (h11 : Nat.card ↥(μ (W := (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 11)))))).range ≤
      2 * Nat.card ↥((μ (W := (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 11)))))).range ⊓ ((WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 11))))).selmerGroupA ((HeightOneSpectrum.adicCompletionIntegers ℚ (vp 11))) ∅))
    (h13 : Nat.card ↥(μ (W := (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 13)))))).range ≤
      2 * Nat.card ↥((μ (W := (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 13)))))).range ⊓ ((WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 13))))).selmerGroupA ((HeightOneSpectrum.adicCompletionIntegers ℚ (vp 13))) ∅))
    (h17 : (μ (W := (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 17)))))).range ≤ ((WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 17))))).selmerGroupA ((HeightOneSpectrum.adicCompletionIntegers ℚ (vp 17))) ∅)
    (h19 : (μ (W := (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 19)))))).range ≤ ((WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 19))))).selmerGroupA ((HeightOneSpectrum.adicCompletionIntegers ℚ (vp 19))) ∅) :
    Nat.card (E.selmerGroup₂ (𝓞 ℚ) (fun v : InfinitePlace ℚ ↦ v.Completion)) ≤ 2 ^ 28 := by
  have key := E.card_selmerGroup₂_le_prod_mul_card_of_family (Finset.univ : Finset (Fin 8))
    badPlace (exists_badPlace_eq_of_mem_discBadPrimes hsqf) badIndex ?_
  · rw [prod_badIndex] at key
    refine key.trans ?_
    calc 2 ^ 6 * Nat.card (E.selmerGroupA (𝓞 ℚ) ∅ ⊓ (normM (W := E)).ker : Subgroup E.M)
        ≤ 2 ^ 6 * (4 * 2 ^ 20) :=
          Nat.mul_le_mul_left _ (card_selmerGroupA_empty_inf_ker_le.trans
            (Nat.mul_le_mul_left _ hcl))
      _ = 2 ^ 28 := by norm_num
  · intro i _
    fin_cases i
    · exact card_le_one_mul_card_inf_of_le h2
    · exact h3
    · exact h5
    · exact h7
    · exact h11
    · exact h13
    · exact card_le_one_mul_card_inf_of_le h17
    · exact card_le_one_mul_card_inf_of_le h19

open scoped Classical in

theorem finrank_point_le
    (hcl : Nat.card {c : ClassGroup (𝓞 K) // c ^ 2 = 1} ≤ 2 ^ 20)
    (hsqf : Squarefree (48463 * 20650099 * 315574902691581877528345013999136728634663121 *
      376018840263193489397987439236873583997122096511452343225772113000611087671413 : ℤ))
    (h2 : (μ (W := (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 2)))))).range ≤ ((WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 2))))).selmerGroupA ((HeightOneSpectrum.adicCompletionIntegers ℚ (vp 2))) ∅)
    (h3 : Nat.card ↥(μ (W := (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 3)))))).range ≤
      4 * Nat.card ↥((μ (W := (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 3)))))).range ⊓ ((WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 3))))).selmerGroupA ((HeightOneSpectrum.adicCompletionIntegers ℚ (vp 3))) ∅))
    (h5 : Nat.card ↥(μ (W := (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 5)))))).range ≤
      2 * Nat.card ↥((μ (W := (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 5)))))).range ⊓ ((WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 5))))).selmerGroupA ((HeightOneSpectrum.adicCompletionIntegers ℚ (vp 5))) ∅))
    (h7 : Nat.card ↥(μ (W := (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 7)))))).range ≤
      2 * Nat.card ↥((μ (W := (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 7)))))).range ⊓ ((WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 7))))).selmerGroupA ((HeightOneSpectrum.adicCompletionIntegers ℚ (vp 7))) ∅))
    (h11 : Nat.card ↥(μ (W := (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 11)))))).range ≤
      2 * Nat.card ↥((μ (W := (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 11)))))).range ⊓ ((WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 11))))).selmerGroupA ((HeightOneSpectrum.adicCompletionIntegers ℚ (vp 11))) ∅))
    (h13 : Nat.card ↥(μ (W := (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 13)))))).range ≤
      2 * Nat.card ↥((μ (W := (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 13)))))).range ⊓ ((WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 13))))).selmerGroupA ((HeightOneSpectrum.adicCompletionIntegers ℚ (vp 13))) ∅))
    (h17 : (μ (W := (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 17)))))).range ≤ ((WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 17))))).selmerGroupA ((HeightOneSpectrum.adicCompletionIntegers ℚ (vp 17))) ∅)
    (h19 : (μ (W := (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 19)))))).range ≤ ((WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 19))))).selmerGroupA ((HeightOneSpectrum.adicCompletionIntegers ℚ (vp 19))) ∅) :
    Module.finrank ℤ E.Point ≤ 28 := by
  have hFC (p : E.f.Factors) : Finite (ClassGroup (E.ringOfIntegersFactor (𝓞 ℚ) p)) :=
    NumberField.finite_classGroup_integralClosure ℚ (AdjoinRoot (p : ℚ[X]))
  have hFU (p : E.f.Factors) : IsMulFG (E.ringOfIntegersFactor (𝓞 ℚ) p)ˣ :=
    NumberField.fg_units_integralClosure ℚ (AdjoinRoot (p : ℚ[X]))
  have hfin : Finite (E.selmerGroup₂ (𝓞 ℚ) (fun v : InfinitePlace ℚ ↦ v.Completion)) :=
    E.finite_selmerGroup₂
  have h := E.pow_rank_le_card_of_range_μ_le (E.range_μ_le_selmerGroup₂ (𝓞 ℚ)
    (fun v : InfinitePlace ℚ ↦ v.Completion))
  have hker : 0 < Nat.card (nsmulAddMonoidHom (α := E.Point) 2).ker := by
    rw [card_ker_nsmul_two]
    exact Nat.succ_pos _
  have hpow : 2 ^ Module.finrank ℤ E.Point ≤ 2 ^ 28 :=
    (Nat.le_mul_of_pos_right _ hker).trans
      (h.trans (card_selmerGroup₂_le hcl hsqf h2 h3 h5 h7 h11 h13 h17 h19))
  exact (Nat.pow_le_pow_iff_right one_lt_two).mp hpow

end Elkies28
end

-- Elkies28.Local.SimpleRoot
section
open Polynomial IsDedekindDomain

namespace WeierstrassCurve.Affine

section Arith

open WithZero

private lemma exp_sum' {ι : Type*} (s : Finset ι) (g : ι → ℤ) :
    exp (∑ q ∈ s, g q) = ∏ q ∈ s, exp (g q) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.prod_cons, exp_add, ih]

private lemma sum_mul_log_eq' {ι : Type*} [Fintype ι] {t : ι → ℤᵐ⁰} (ht : ∀ q, t q ≠ 0)
    (e : ι → ℕ) {c : ℤᵐ⁰} (hprod : ∏ q, t q ^ e q = c) :
    ∑ q, (e q : ℤ) * log (t q) = log c := by
  have h : ∏ q, t q ^ e q = exp (∑ q, (e q : ℤ) * log (t q)) := by
    rw [exp_sum']
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    rw [show ((e q : ℤ) * log (t q)) = e q • log (t q) by rw [nsmul_eq_mul], exp_nsmul,
      exp_log (ht q)]
  rw [← hprod, h, log_exp]

private lemma two_dvd_sum_sub {ι : Type*} [Fintype ι] (e : ι → ℕ) (l : ι → ℤ) (q₀ : ι)
    (hev : ∀ q, q ≠ q₀ → (2 : ℤ) ∣ l q) :
    (2 : ℤ) ∣ (∑ q, (e q : ℤ) * l q) - (e q₀ : ℤ) * l q₀ := by
  classical
  rw [← Finset.add_sum_erase _ (fun q ↦ (e q : ℤ) * l q) (Finset.mem_univ q₀), add_sub_cancel_left]
  exact Finset.dvd_sum fun q hq ↦ (hev q (Finset.mem_erase.mp hq).1).mul_left _

private lemma eq_one_of_exp_pow {a b : ℕ} (h : exp (-1 : ℤ) = (exp (-1 : ℤ) ^ a) ^ b) :
    b = 1 := by
  have h2 := congrArg log h
  rw [← pow_mul, log_exp, log_pow, log_exp, nsmul_eq_mul] at h2
  have h3 : ((a * b : ℕ) : ℤ) = 1 := by linarith
  have h4 : a * b = 1 := by exact_mod_cast h3
  exact Nat.dvd_one.mp (Dvd.intro_left a h4)

end Arith

section General

variable {K : Type*} [Field K] (W : Affine K)

private lemma mk_eq_algebraMap_eval {p : K[X]} {a : K} (hp : p = X - C a) (g : K[X]) :
    AdjoinRoot.mk p g = algebraMap K (AdjoinRoot p) (g.eval a) := by
  subst hp
  have h : AdjoinRoot.mk (X - C a) g = AdjoinRoot.mk (X - C a) (C (g.eval a)) :=
    AdjoinRoot.mk_eq_mk.mpr X_sub_C_dvd_sub_C_eval
  rw [h]
  rfl

private lemma le_one_of_root_cubic' {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (u : Valuation K Γ) {a b c t : K} (ha : u a ≤ 1) (hb : u b ≤ 1) (hc : u c ≤ 1)
    (heq : t ^ 3 + a * t ^ 2 + b * t + c = 0) : u t ≤ 1 := by
  have hp : (X ^ 3 + C a * X ^ 2 + C b * X + C c).Monic := by monicity!
  have hdeg : (X ^ 3 + C a * X ^ 2 + C b * X + C c).natDegree = 3 := by compute_degree!
  refine u.le_one_of_root_monic hp (fun i hi ↦ ?_) (by rw [hdeg]; norm_num) (by simpa using heq)
  rw [hdeg] at hi
  interval_cases i <;> simp [ha, hb, hc]

private lemma map_root_le_one {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} (hW : W.IsIntegralAt u) {x : K} (hx : W.f.eval x = 0) : u x ≤ 1 := by
  rw [eval_f] at hx
  exact le_one_of_root_cubic' u hW.a₂ hW.a₄ hW.a₆ hx

private lemma map_torsion_eq_one {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} (hW : W.IsIntegralAt u) {ρ x : K} (hρ : W.f.eval ρ = 0)
    (hρ' : u ((derivative W.f).eval ρ) = 1) (hx : W.f.eval x = 0) :
    u ((C x - X + W.fCofactor x).eval ρ) = 1 := by
  have hd : (derivative W.f).eval ρ = 3 * ρ ^ 2 + 2 * W.a₂ * ρ + W.a₄ := by
    rw [derivative_f]
    simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
  have he : (C x - X + W.fCofactor x).eval ρ =
      x - ρ + (ρ ^ 2 + (x + W.a₂) * ρ + (x ^ 2 + W.a₂ * x + W.a₄)) := by
    simp only [fCofactor, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]
  rw [hd] at hρ'
  rw [he]
  by_cases hne : x = ρ
  · subst hne
    have h1 : x - x + (x ^ 2 + (x + W.a₂) * x + (x ^ 2 + W.a₂ * x + W.a₄)) =
        3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ := by ring
    rw [h1]
    exact hρ'
  · have hxr : u x ≤ 1 := W.map_root_le_one hW hx
    have hρr : u ρ ≤ 1 := W.map_root_le_one hW hρ
    have h0 : ρ ^ 2 + (x + W.a₂) * ρ + (x ^ 2 + W.a₂ * x + W.a₄) = 0 := by
      rw [eval_f] at hρ hx
      have h2 : (x - ρ) * (ρ ^ 2 + (x + W.a₂) * ρ + (x ^ 2 + W.a₂ * x + W.a₄)) = 0 := by
        linear_combination hx - hρ
      exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hne)
    rw [h0, add_zero]
    have hfac : (x - ρ) * (-(2 * ρ + x + W.a₂)) = 3 * ρ ^ 2 + 2 * W.a₂ * ρ + W.a₄ := by
      linear_combination (-1 : K) * h0
    have hmem : 2 * ρ + x + W.a₂ ∈ u.integer := add_mem (add_mem (mul_mem (ofNat_mem _ 2) hρr) hxr) hW.a₂
    refine u.eq_one_of_mul_eq_one (u.map_sub_le hxr hρr) ?_ (by rw [hfac]; exact hρ')
    rw [Valuation.map_neg]
    exact hmem

private lemma eval_fCofactor_eq {ρ r : K} (hr : (W.fCofactor ρ).eval r = 0) :
    r ^ 2 + (ρ + W.a₂) * r + (ρ ^ 2 + W.a₂ * ρ + W.a₄) = 0 := by
  have h := hr
  simp only [fCofactor, eval_add, eval_mul, eval_pow, eval_C, eval_X] at h
  exact h

private lemma fCofactor_eq_mul_of_root {ρ r : K} (hr : (W.fCofactor ρ).eval r = 0) :
    W.fCofactor ρ = (X - C r) * (X - C (-(ρ + W.a₂) - r)) := by
  have h0 := W.eval_fCofactor_eq hr
  have hc : ρ ^ 2 + W.a₂ * ρ + W.a₄ = r * (-(ρ + W.a₂) - r) := by linear_combination h0
  simp only [fCofactor]
  rw [hc]
  simp only [map_mul, map_sub, map_neg, map_add]
  ring

private lemma discr_f_eq_sq_of_roots {ρ r : K} (hρ : W.f.eval ρ = 0)
    (hr : (W.fCofactor ρ).eval r = 0) :
    W.f.discr = ((2 * r + ρ + W.a₂) * (3 * ρ ^ 2 + 2 * W.a₂ * ρ + W.a₄)) ^ 2 := by
  have h0 := W.eval_fCofactor_eq hr
  rw [W.discr_f_eq_discr_fCofactor_mul_sq hρ, W.discr_fCofactor]
  linear_combination (-4 * (3 * ρ ^ 2 + 2 * W.a₂ * ρ + W.a₄) ^ 2) * h0

end General

section NumberField

open NumberField

variable {F : Type*} [Field F] [NumberField F] (W : Affine F)


open AdjoinRoot IsDedekindDomain.HeightOneSpectrum WithZero

variable (v : HeightOneSpectrum (𝓞 F))

noncomputable local instance instFintypeFactorsBC : Fintype (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors :=
  have : Finite (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors := Polynomial.Factors.finite (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f_ne_zero
  Fintype.ofFinite _



private lemma isIntegralAt_adicCompletion' (hW : W.IsIntegralAt (v.valuation F))
    (P : HeightOneSpectrum (HeightOneSpectrum.adicCompletionIntegers F v)) : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).IsIntegralAt (P.valuation (HeightOneSpectrum.adicCompletion F v)) :=
  have key (z : F) : P.valuation (HeightOneSpectrum.adicCompletion F v) (algebraMap F (HeightOneSpectrum.adicCompletion F v) z) = v.valuation F z :=
    v.valuation_adicCompletion_algebraMap P z
  ⟨(key W.a₁).trans_le hW.a₁, (key W.a₂).trans_le hW.a₂, (key W.a₃).trans_le hW.a₃,
    (key W.a₄).trans_le hW.a₄, (key W.a₆).trans_le hW.a₆⟩

private lemma isIntegralAt_valued (hW : W.IsIntegralAt (v.valuation F)) :
    (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).IsIntegralAt (Valued.v : Valuation (HeightOneSpectrum.adicCompletion F v) ℤᵐ⁰) :=
  have key (z : F) : Valued.v (algebraMap F (HeightOneSpectrum.adicCompletion F v) z) = v.valuation F z :=
    v.valuedAdicCompletion_eq_valuation' z
  ⟨(key W.a₁).trans_le hW.a₁, (key W.a₂).trans_le hW.a₂, (key W.a₃).trans_le hW.a₃,
    (key W.a₄).trans_le hW.a₄, (key W.a₆).trans_le hW.a₆⟩

variable [W.IsElliptic] [W.IsCharNeTwoNF]

private noncomputable def fPrime (q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors) :
    HeightOneSpectrum ((WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).ringOfIntegersFactor (HeightOneSpectrum.adicCompletionIntegers F v) q) := by
  have hFD : FiniteDimensional (HeightOneSpectrum.adicCompletion F v) (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X])) :=
    (AdjoinRoot.powerBasis' q.monic).finite
  have : Algebra.IsAlgebraic (HeightOneSpectrum.adicCompletion F v) (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X])) := .of_finite ..
  have : CharZero (HeightOneSpectrum.adicCompletion F v) :=
    charZero_of_injective_algebraMap (algebraMap F (HeightOneSpectrum.adicCompletion F v)).injective
  have hsep : Algebra.IsSeparable (HeightOneSpectrum.adicCompletion F v) (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X])) := inferInstance
  have hDed : IsDedekindDomain (integralClosure (HeightOneSpectrum.adicCompletionIntegers F v) (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X]))) :=
    (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).isDedekindDomain_ringOfIntegersFactor (HeightOneSpectrum.adicCompletionIntegers F v) q
  exact IsDiscreteValuationRing.maximalIdeal _

private lemma eq_fPrime {q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors}
    (w w' : HeightOneSpectrum ((WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).ringOfIntegersFactor (HeightOneSpectrum.adicCompletionIntegers F v) q)) : w = w' := by
  have hFD : FiniteDimensional (HeightOneSpectrum.adicCompletion F v) (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X])) :=
    (AdjoinRoot.powerBasis' q.monic).finite
  have : Algebra.IsAlgebraic (HeightOneSpectrum.adicCompletion F v) (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X])) := .of_finite ..
  have : CharZero (HeightOneSpectrum.adicCompletion F v) :=
    charZero_of_injective_algebraMap (algebraMap F (HeightOneSpectrum.adicCompletion F v)).injective
  have hsep : Algebra.IsSeparable (HeightOneSpectrum.adicCompletion F v) (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X])) := inferInstance
  have hDed : IsDedekindDomain (integralClosure (HeightOneSpectrum.adicCompletionIntegers F v) (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X]))) :=
    (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).isDedekindDomain_ringOfIntegersFactor (HeightOneSpectrum.adicCompletionIntegers F v) q
  rw [w.eq_maximalIdeal, w'.eq_maximalIdeal]

private lemma valued_norm_projFactor' (q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors)
    (w : HeightOneSpectrum ((WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).ringOfIntegersFactor (HeightOneSpectrum.adicCompletionIntegers F v) q))
    {z : AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X])} (hz : z ≠ 0) :
    Valued.v (Algebra.norm (HeightOneSpectrum.adicCompletion F v) z) =
      w.valuation (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X])) z ^ w.asIdeal.inertiaDeg (HeightOneSpectrum.adicCompletionIntegers F v) := by
  have hFD : FiniteDimensional (HeightOneSpectrum.adicCompletion F v) (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X])) :=
    (AdjoinRoot.powerBasis' q.monic).finite
  have : Algebra.IsAlgebraic (HeightOneSpectrum.adicCompletion F v) (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X])) := .of_finite ..
  have : CharZero (HeightOneSpectrum.adicCompletion F v) :=
    charZero_of_injective_algebraMap (algebraMap F (HeightOneSpectrum.adicCompletion F v)).injective
  have hsep : Algebra.IsSeparable (HeightOneSpectrum.adicCompletion F v) (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X])) := inferInstance
  have hDed : IsDedekindDomain (integralClosure (HeightOneSpectrum.adicCompletionIntegers F v) (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X]))) :=
    (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).isDedekindDomain_ringOfIntegersFactor (HeightOneSpectrum.adicCompletionIntegers F v) q
  have hFrac : IsFractionRing (integralClosure (HeightOneSpectrum.adicCompletionIntegers F v) (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X])))
      (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X])) :=
    isFractionRing_ringOfIntegersFactor (W := (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v)))) (HeightOneSpectrum.adicCompletionIntegers F v) q
  exact valued_norm_eq_pow_inertiaDeg (K := F) v (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X])) w hz

private lemma mk_derivative_ne_zero' (q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors) :
    AdjoinRoot.mk (q : (HeightOneSpectrum.adicCompletion F v)[X]) (derivative (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f) ≠ 0 := by
  rw [Ne, AdjoinRoot.mk_eq_zero]
  intro hdvd
  obtain ⟨a, b, hab⟩ := separable_f (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v)))
  exact q.prime.not_isUnit <| isUnit_of_dvd_one <|
    hab ▸ dvd_add (q.dvd.mul_left a) (hdvd.mul_left b)

private lemma prod_valuation_deriv' :
    ∏ q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors, (W.fPrime v q).valuation (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X]))
        (AdjoinRoot.mk (q : (HeightOneSpectrum.adicCompletion F v)[X]) (derivative (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f))
        ^ (W.fPrime v q).asIdeal.inertiaDeg (HeightOneSpectrum.adicCompletionIntegers F v) =
      v.valuation F W.f.discr := by
  have : CharZero (HeightOneSpectrum.adicCompletion F v) :=
    charZero_of_injective_algebraMap (algebraMap F (HeightOneSpectrum.adicCompletion F v)).injective
  calc ∏ q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors, (W.fPrime v q).valuation (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X]))
        (AdjoinRoot.mk (q : (HeightOneSpectrum.adicCompletion F v)[X]) (derivative (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f))
        ^ (W.fPrime v q).asIdeal.inertiaDeg (HeightOneSpectrum.adicCompletionIntegers F v)
      = ∏ q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors, Valued.v (Algebra.norm (HeightOneSpectrum.adicCompletion F v) (projFactor (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f_ne_zero
          (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).squarefree_f q (AdjoinRoot.mk (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f (derivative (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f)))) := by
        refine Finset.prod_congr rfl fun q _ ↦ ?_
        rw [projFactor_mk,
          W.valued_norm_projFactor' v q (W.fPrime v q) (W.mk_derivative_ne_zero' v q)]
    _ = Valued.v (Algebra.norm (HeightOneSpectrum.adicCompletion F v) (AdjoinRoot.mk (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f (derivative (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f))) := by
        rw [norm_eq_prod_norm_projFactor (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f_ne_zero (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).squarefree_f, map_prod]
    _ = v.valuation F W.f.discr := by
        rw [(WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).norm_mk_derivative_f three_ne_zero, Valuation.map_neg,
          W.baseChange_discr_f (HeightOneSpectrum.adicCompletion F v)]
        exact v.valuedAdicCompletion_eq_valuation' _

omit [W.IsElliptic] [W.IsCharNeTwoNF] in

private lemma under_valuation_eq (q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors)
    (w : HeightOneSpectrum ((WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).ringOfIntegersFactor (HeightOneSpectrum.adicCompletionIntegers F v) q)) (c : (HeightOneSpectrum.adicCompletion F v)) :
    (w.under (HeightOneSpectrum.adicCompletionIntegers F v)).valuation (HeightOneSpectrum.adicCompletion F v) c = Valued.v c := by
  rw [(w.under (HeightOneSpectrum.adicCompletionIntegers F v)).eq_maximalIdeal, valuation_maximalIdeal_adicCompletionIntegers]

private lemma valuation_algebraMap_eq_one' (q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors)
    (w : HeightOneSpectrum ((WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).ringOfIntegersFactor (HeightOneSpectrum.adicCompletionIntegers F v) q)) {c : (HeightOneSpectrum.adicCompletion F v)}
    (hc : Valued.v c = 1) :
    w.valuation (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X]))
      (algebraMap (HeightOneSpectrum.adicCompletion F v) (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X])) c) = 1 :=
  (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).valuation_algebraMap_eq_one (HeightOneSpectrum.adicCompletionIntegers F v) q (w := w) ((W.under_valuation_eq v q w c).trans hc)

private lemma inertiaDeg_eq_one_of_linear (q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors) {r : (HeightOneSpectrum.adicCompletion F v)}
    (hq : (q : (HeightOneSpectrum.adicCompletion F v)[X]) = X - C r) :
    (W.fPrime v q).asIdeal.inertiaDeg (HeightOneSpectrum.adicCompletionIntegers F v) = 1 := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer F
  have hcv : Valued.v (algebraMap F (HeightOneSpectrum.adicCompletion F v) π) = exp (-1 : ℤ) :=
    (v.valuedAdicCompletion_eq_valuation' π).trans hπ
  have hc0 : algebraMap F (HeightOneSpectrum.adicCompletion F v) π ≠ 0 := by
    intro h
    rw [h, map_zero] at hcv
    exact exp_ne_zero hcv.symm
  have hdeg : (q : (HeightOneSpectrum.adicCompletion F v)[X]).natDegree = 1 := by rw [hq, natDegree_X_sub_C]
  have h1 := W.valued_norm_projFactor' v q (W.fPrime v q)
    ((map_ne_zero (algebraMap (HeightOneSpectrum.adicCompletion F v) (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X])))).mpr hc0)
  rw [Algebra.norm_algebraMap, AdjoinRoot.finrank_eq_natDegree q.ne_zero, hdeg, pow_one,
    ← (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).valuation_algebraMap_eq (HeightOneSpectrum.adicCompletionIntegers F v) q (W.fPrime v q), W.under_valuation_eq v q, hcv] at h1
  exact eq_one_of_exp_pow h1

private noncomputable def par (q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors) : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).M →* Multiplicative (ZMod 2) :=
  ((W.fPrime v q).valuationOfNeZeroMod 2).comp
    ((Pi.evalMonoidHom (fun p : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors ↦ Units.modPow (AdjoinRoot (p : (HeightOneSpectrum.adicCompletion F v)[X])) 2) q).comp
      (AdjoinRoot.modPowEquivPiFactors (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f_ne_zero (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).squarefree_f 2).toMonoidHom)

private lemma par_mk_toAdd (q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors) (a : ((WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).A)ˣ) :
    W.par v q (QuotientGroup.mk a : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).M) = 1 ↔ (2 : ℤ) ∣ Multiplicative.toAdd
      ((W.fPrime v q).valuationOfNeZero
        (Units.map (projFactor (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f_ne_zero (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).squarefree_f q).toMonoidHom a)) := by
  have h1 : W.par v q (QuotientGroup.mk a : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).M) = (W.fPrime v q).valuationOfNeZeroMod 2
      (QuotientGroup.mk
        (Units.map (projFactor (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f_ne_zero (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).squarefree_f q).toMonoidHom a)) :=
    congrArg ((W.fPrime v q).valuationOfNeZeroMod 2)
      (AdjoinRoot.modPowEquivPiFactors_mk (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f_ne_zero (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).squarefree_f 2 a q)
  rw [h1]
  exact (W.fPrime v q).valuationOfNeZeroMod_mk_eq_one_iff 2 _

private lemma par_mk (q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors) (a : ((WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).A)ˣ) :
    W.par v q (QuotientGroup.mk a : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).M) = 1 ↔
      (2 : ℤ) ∣ log ((W.fPrime v q).valuation (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X]))
        (projFactor (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f_ne_zero (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).squarefree_f q (a : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).A))) := by
  rw [W.par_mk_toAdd v q a]
  have h2 : (((W.fPrime v q).valuationOfNeZero
      (Units.map (projFactor (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f_ne_zero (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).squarefree_f q).toMonoidHom a) :
        Multiplicative ℤ) : ℤᵐ⁰) =
      (W.fPrime v q).valuation (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X]))
        (projFactor (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f_ne_zero (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).squarefree_f q (a : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).A)) :=
    (W.fPrime v q).valuationOfNeZero_eq _
  rw [← h2]
  exact Iff.rfl

private lemma mem_selmerGroupA_iff_par (m : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).M) :
    m ∈ (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).selmerGroupA (HeightOneSpectrum.adicCompletionIntegers F v) ∅ ↔ ∀ q, W.par v q m = 1 := by
  rw [mem_selmerGroupA_iff]
  refine forall_congr' fun q ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := (IsDedekindDomain.mem_selmerGroupAbove_iff (HeightOneSpectrum.adicCompletionIntegers F v) _ _ ∅ 2 _).mp h
    exact h' (W.fPrime v q) fun hc ↦
      Set.notMem_empty _ ((HeightOneSpectrum.mem_primesAbove_iff _ _ _ _).mp hc)
  · refine (IsDedekindDomain.mem_selmerGroupAbove_iff (HeightOneSpectrum.adicCompletionIntegers F v) _ _ ∅ 2 _).mpr fun w _ ↦ ?_
    rw [W.eq_fPrime v w (W.fPrime v q)]
    exact h

private lemma two_dvd_sum_of_normM (a : ((WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).A)ˣ)
    (h : normM (W := (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v)))) (QuotientGroup.mk a : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).M) = 1) :
    (2 : ℤ) ∣ ∑ q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors, ((W.fPrime v q).asIdeal.inertiaDeg (HeightOneSpectrum.adicCompletionIntegers F v) : ℤ) *
      log ((W.fPrime v q).valuation (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X]))
        (projFactor (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f_ne_zero (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).squarefree_f q (a : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).A))) := by
  obtain ⟨c, hc⟩ : ∃ c : (HeightOneSpectrum.adicCompletion F v), c ^ 2 = Algebra.norm (HeightOneSpectrum.adicCompletion F v) (a : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).A) := by
    have h1 : (QuotientGroup.mk a : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).M) = (a.isUnit.unit : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).M) :=
      congrArg _ (Units.ext rfl)
    rw [h1, normM, Units.modPow.map_unit, Units.modPow.unit_eq_one_iff] at h
    exact h
  have hu (q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors) :
      projFactor (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f_ne_zero (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).squarefree_f q (a : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).A) ≠ 0 :=
    (a.isUnit.map (projFactor (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f_ne_zero (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).squarefree_f q)).ne_zero
  have hprod : ∏ q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors, (W.fPrime v q).valuation (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X]))
      (projFactor (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f_ne_zero (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).squarefree_f q (a : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).A))
        ^ (W.fPrime v q).asIdeal.inertiaDeg (HeightOneSpectrum.adicCompletionIntegers F v) = Valued.v c ^ 2 := by
    calc ∏ q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors, (W.fPrime v q).valuation (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X]))
          (projFactor (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f_ne_zero (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).squarefree_f q (a : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).A))
            ^ (W.fPrime v q).asIdeal.inertiaDeg (HeightOneSpectrum.adicCompletionIntegers F v)
        = ∏ q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors, Valued.v (Algebra.norm (HeightOneSpectrum.adicCompletion F v)
          (projFactor (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f_ne_zero (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).squarefree_f q (a : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).A))) :=
        Finset.prod_congr rfl fun q _ ↦
          (W.valued_norm_projFactor' v q (W.fPrime v q) (hu q)).symm
      _ = Valued.v (Algebra.norm (HeightOneSpectrum.adicCompletion F v) (a : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).A)) := by
        rw [norm_eq_prod_norm_projFactor (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f_ne_zero (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).squarefree_f, map_prod]
      _ = Valued.v c ^ 2 := by rw [← hc, map_pow]
  have hsum := sum_mul_log_eq'
    (t := fun q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors ↦ (W.fPrime v q).valuation (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X]))
      (projFactor (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f_ne_zero (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).squarefree_f q (a : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).A)))
    (fun q ↦ ((W.fPrime v q).valuation _).ne_zero_iff.mpr (hu q))
    (fun q ↦ (W.fPrime v q).asIdeal.inertiaDeg (HeightOneSpectrum.adicCompletionIntegers F v)) hprod
  rw [log_pow, nsmul_eq_mul, Nat.cast_ofNat] at hsum
  exact Dvd.intro _ hsum.symm

private lemma par_eq_one_of_forall_ne {m : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).M} (hm : m ∈ (normM (W := (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))))).ker)
    (q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors) (he : ¬ (2 : ℤ) ∣ ((W.fPrime v q).asIdeal.inertiaDeg (HeightOneSpectrum.adicCompletionIntegers F v) : ℤ))
    (h : ∀ q', q' ≠ q → W.par v q' m = 1) : W.par v q m = 1 := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective m
  have hN := W.two_dvd_sum_of_normM v a (MonoidHom.mem_ker.mp hm)
  have hG := two_dvd_sum_sub
    (fun q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors ↦ (W.fPrime v q).asIdeal.inertiaDeg (HeightOneSpectrum.adicCompletionIntegers F v))
    (fun q ↦ log ((W.fPrime v q).valuation (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X]))
      (projFactor (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f_ne_zero (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).squarefree_f q (a : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).A)))) q
    (fun q' hq' ↦ (W.par_mk v q' a).mp (h q' hq'))
  have h2 := dvd_sub hN hG
  rw [sub_sub_cancel] at h2
  exact (W.par_mk v q a).mpr ((Int.prime_two.dvd_or_dvd h2).resolve_left he)

private lemma not_two_dvd_inertiaDeg {k : ℕ}
    (hd : v.valuation F W.f.discr = exp (-(2 * (k : ℤ) + 1))) (q₀ : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors)
    (h1 : ∀ q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors, q ≠ q₀ →
      (W.fPrime v q).valuation (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X]))
        (AdjoinRoot.mk (q : (HeightOneSpectrum.adicCompletion F v)[X]) (derivative (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f)) = 1) :
    ¬ (2 : ℤ) ∣ ((W.fPrime v q₀).asIdeal.inertiaDeg (HeightOneSpectrum.adicCompletionIntegers F v) : ℤ) := by
  intro he
  have hsum := sum_mul_log_eq'
    (t := fun q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors ↦ (W.fPrime v q).valuation (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X]))
      (AdjoinRoot.mk (q : (HeightOneSpectrum.adicCompletion F v)[X]) (derivative (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f)))
    (fun q ↦ ((W.fPrime v q).valuation _).ne_zero_iff.mpr (W.mk_derivative_ne_zero' v q))
    (fun q ↦ (W.fPrime v q).asIdeal.inertiaDeg (HeightOneSpectrum.adicCompletionIntegers F v)) ((W.prod_valuation_deriv' v).trans hd)
  rw [log_exp] at hsum
  have hG := two_dvd_sum_sub
    (fun q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors ↦ (W.fPrime v q).asIdeal.inertiaDeg (HeightOneSpectrum.adicCompletionIntegers F v))
    (fun q ↦ log ((W.fPrime v q).valuation (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X]))
      (AdjoinRoot.mk (q : (HeightOneSpectrum.adicCompletion F v)[X]) (derivative (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f)))) q₀
    (fun q hq ↦ by rw [h1 q hq, log_one]; exact dvd_zero _)
  rw [hsum] at hG
  have h3 := dvd_add hG (he.mul_right (log ((W.fPrime v q₀).valuation
    (AdjoinRoot (q₀ : (HeightOneSpectrum.adicCompletion F v)[X])) (AdjoinRoot.mk (q₀ : (HeightOneSpectrum.adicCompletion F v)[X]) (derivative (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f)))))
  rw [sub_add_cancel] at h3
  omega

private lemma parRootμ [DecidableEq (HeightOneSpectrum.adicCompletion F v)] (hW : W.IsIntegralAt (v.valuation F)) {ρ : (HeightOneSpectrum.adicCompletion F v)}
    (hρ : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.eval ρ = 0) (hρ' : Valued.v ((derivative (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f).eval ρ) = 1)
    (q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors) (hq : (q : (HeightOneSpectrum.adicCompletion F v)[X]) = X - C ρ) {m : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).M}
    (hm : m ∈ (μ (W := (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))))).range) : W.par v q m = 1 := by
  obtain ⟨P, rfl⟩ := hm
  obtain ⟨P, rfl⟩ := Multiplicative.ofAdd.surjective P
  rw [μ_apply]
  match P with
  | 0 => rw [μ₀_zero, map_one]
  | .some x y h =>
    rw [μ₀_some]
    rcases eq_or_ne ((WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.eval x) 0 with hx | hx
    · rw [μX_of_eval_f_eq_zero hx]
      refine (W.par_mk v q _).mpr ?_
      have hval : (W.fPrime v q).valuation (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X]))
          (projFactor (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f_ne_zero (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).squarefree_f q
            (AdjoinRoot.mk (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f (C x - X + (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).fCofactor x))) = 1 := by
        rw [AdjoinRoot.projFactor_mk, mk_eq_algebraMap_eval hq]
        exact W.valuation_algebraMap_eq_one' v q _
          ((WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).map_torsion_eq_one (W.isIntegralAt_valued v hW) hρ hρ' hx)
      change (2 : ℤ) ∣ log ((W.fPrime v q).valuation (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X]))
          (projFactor (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f_ne_zero (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).squarefree_f q
            (AdjoinRoot.mk (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f (C x - X + (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).fCofactor x))))
      rw [hval, log_one]
      exact dvd_zero _
    · rw [μX_of_eval_f_ne_zero hx]
      refine (W.par_mk_toAdd v q _).mpr ?_
      refine (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).even_valuationOfNeZero_sub_root (HeightOneSpectrum.adicCompletionIntegers F v) q h.1 hx _
        ((WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).projFactor_mk_C_sub_X x q) (W.fPrime v q)
        (W.isIntegralAt_adicCompletion' v hW _) ?_
      rw [← (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).mk_derivative_f (q : (HeightOneSpectrum.adicCompletion F v)[X]), mk_eq_algebraMap_eval hq]
      exact W.valuation_algebraMap_eq_one' v q _ hρ'

private lemma key [DecidableEq (HeightOneSpectrum.adicCompletion F v)] (hW : W.IsIntegralAt (v.valuation F)) {ρ : (HeightOneSpectrum.adicCompletion F v)}
    (hρ : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.eval ρ = 0) (hρ' : Valued.v ((derivative (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f).eval ρ) = 1) :
    (∃ q₀ : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors, ∀ m ∈ (μ (W := (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))))).range, W.par v q₀ m = 1 →
      m ∈ (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).selmerGroupA (HeightOneSpectrum.adicCompletionIntegers F v) ∅) ∧
    (∀ k : ℕ, v.valuation F W.f.discr = exp (-(2 * (k : ℤ) + 1)) →
      (μ (W := (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))))).range ≤ (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).selmerGroupA (HeightOneSpectrum.adicCompletionIntegers F v) ∅) := by
  have hroot (q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors) (hq : (q : (HeightOneSpectrum.adicCompletion F v)[X]) = X - C ρ) {m : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).M}
      (hm : m ∈ (μ (W := (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))))).range) : W.par v q m = 1 :=
    W.parRootμ v hW hρ hρ' q hq hm
  have hcl (q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors) (hq : (q : (HeightOneSpectrum.adicCompletion F v)[X]) ≠ X - C ρ) :
      (q : (HeightOneSpectrum.adicCompletion F v)[X]) ∣ (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).fCofactor ρ := (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).dvd_fCofactor_of_ne hρ q hq
  by_cases hex : ∃ r, ((WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).fCofactor ρ).eval r = 0
  ·
    obtain ⟨r, hr⟩ := hex
    have hfac := (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).fCofactor_eq_mul_of_root hr
    have hdvd : X - C r ∣ (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f :=
      (dvd_iff_isRoot.mpr hr).trans ⟨X - C ρ, (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f_eq_mul_of_eval_eq_zero hρ⟩
    obtain ⟨q₁, hq₁⟩ : ∃ q₁ : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors, (q₁ : (HeightOneSpectrum.adicCompletion F v)[X]) = X - C r :=
      ⟨⟨X - C r, monic_X_sub_C r, irreducible_X_sub_C r, hdvd⟩, rfl⟩
    have hcl' (q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors) (hq : (q : (HeightOneSpectrum.adicCompletion F v)[X]) ≠ X - C ρ) :
        q = q₁ ∨ (q : (HeightOneSpectrum.adicCompletion F v)[X]) = X - C (-(ρ + (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).a₂) - r) := by
      have h := hcl q hq
      rw [hfac] at h
      rcases q.prime.dvd_or_dvd h with h | h
      · exact .inl (Subtype.ext ((eq_of_monic_of_associated q.monic (monic_X_sub_C r)
          (q.irreducible.associated_of_dvd (irreducible_X_sub_C r) h)).trans hq₁.symm))
      · exact .inr (eq_of_monic_of_associated q.monic (monic_X_sub_C _)
          (q.irreducible.associated_of_dvd (irreducible_X_sub_C _) h))
    refine ⟨⟨q₁, fun m hm h1 ↦ ?_⟩, fun k hd ↦ ?_⟩
    · rw [W.mem_selmerGroupA_iff_par v]
      intro q
      by_cases hq : (q : (HeightOneSpectrum.adicCompletion F v)[X]) = X - C ρ
      · exact hroot q hq hm
      rcases hcl' q hq with hq1 | hq2
      · rw [hq1]
        exact h1
      refine W.par_eq_one_of_forall_ne v (range_μ_le_ker_normM hm) q ?_ fun q' hq' ↦ ?_
      · rw [W.inertiaDeg_eq_one_of_linear v q hq2]
        norm_num
      · by_cases h2 : (q' : (HeightOneSpectrum.adicCompletion F v)[X]) = X - C ρ
        · exact hroot q' h2 hm
        rcases hcl' q' h2 with h3 | h3
        · rw [h3]
          exact h1
        · exact absurd (Subtype.ext (h3.trans hq2.symm)) hq'
    ·
      exfalso
      have h1 : Valued.v (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.discr = exp (-(2 * (k : ℤ) + 1)) := by
        rw [W.baseChange_discr_f (HeightOneSpectrum.adicCompletion F v), ← hd]
        exact v.valuedAdicCompletion_eq_valuation' _
      rw [(WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).discr_f_eq_sq_of_roots hρ hr, map_pow] at h1
      have h2 := congrArg log h1
      rw [log_pow, log_exp, nsmul_eq_mul, Nat.cast_ofNat] at h2
      omega
  ·
    have hirr : Irreducible ((WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).fCofactor ρ) := by
      refine irreducible_of_degree_le_three_of_not_isRoot ?_ fun x hx ↦ hex ⟨x, hx⟩
      rw [natDegree_fCofactor]
      decide
    obtain ⟨q₀, hq₀⟩ : ∃ q₀ : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors, (q₀ : (HeightOneSpectrum.adicCompletion F v)[X]) = (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).fCofactor ρ :=
      ⟨⟨(WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).fCofactor ρ, (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).monic_fCofactor ρ, hirr,
        ⟨X - C ρ, (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f_eq_mul_of_eval_eq_zero hρ⟩⟩, rfl⟩
    have hcl' (q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors) (hq : (q : (HeightOneSpectrum.adicCompletion F v)[X]) ≠ X - C ρ) : q = q₀ :=
      Subtype.ext ((eq_of_monic_of_associated q.monic ((WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).monic_fCofactor ρ)
        (q.irreducible.associated_of_dvd hirr (hcl q hq))).trans hq₀.symm)
    have hb : ∀ m ∈ (μ (W := (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))))).range, W.par v q₀ m = 1 →
        m ∈ (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).selmerGroupA (HeightOneSpectrum.adicCompletionIntegers F v) ∅ := fun m hm h1 ↦ by
      rw [W.mem_selmerGroupA_iff_par v]
      intro q
      by_cases hq : (q : (HeightOneSpectrum.adicCompletion F v)[X]) = X - C ρ
      · exact hroot q hq hm
      · rw [hcl' q hq]
        exact h1
    refine ⟨⟨q₀, hb⟩, fun k hd m hm ↦ hb m hm ?_⟩
    refine W.par_eq_one_of_forall_ne v (range_μ_le_ker_normM hm) q₀ ?_ fun q' hq' ↦ ?_
    · refine W.not_two_dvd_inertiaDeg v hd q₀ fun q hq ↦ ?_
      have hq2 : (q : (HeightOneSpectrum.adicCompletion F v)[X]) = X - C ρ := by
        by_contra h
        exact hq (hcl' q h)
      rw [mk_eq_algebraMap_eval hq2]
      exact W.valuation_algebraMap_eq_one' v q _ hρ'
    · have hq2 : (q' : (HeightOneSpectrum.adicCompletion F v)[X]) = X - C ρ := by
        by_contra h
        exact hq' (hcl' q' h)
      exact hroot q' hq2 hm

theorem card_range_μ_le_two_mul_of_simple_root {v : HeightOneSpectrum (𝓞 F)}
    [DecidableEq (HeightOneSpectrum.adicCompletion F v)] (hW : W.IsIntegralAt (v.valuation F)) {ρ : (HeightOneSpectrum.adicCompletion F v)}
    (hρ : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.eval ρ = 0) (hρ' : Valued.v ((derivative (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f).eval ρ) = 1) :
    Nat.card ↥(μ (W := (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))))).range ≤
      2 * Nat.card ↥((μ (W := (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))))).range ⊓ (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).selmerGroupA (HeightOneSpectrum.adicCompletionIntegers F v) ∅) := by
  obtain ⟨q₀, hq₀⟩ := (W.key v hW hρ hρ').1
  have hinf : (μ (W := (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))))).range ⊓ (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).selmerGroupA (HeightOneSpectrum.adicCompletionIntegers F v) ∅ =
      (μ (W := (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))))).range ⊓ (W.par v q₀).ker := by
    ext m
    simp only [Subgroup.mem_inf, MonoidHom.mem_ker]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, (W.mem_selmerGroupA_iff_par v m).mp h2 q₀⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, hq₀ m h1 h2⟩⟩
  rw [hinf]
  set φ := (W.par v q₀).domRestrict (μ (W := (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))))).range
  have hT : Nat.card ↥((μ (W := (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))))).range ⊓ (W.par v q₀).ker) = Nat.card φ.ker := by
    change _ = Nat.card ((W.par v q₀).ker.subgroupOf (μ (W := (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))))).range)
    rw [← Subgroup.inf_subgroupOf_left]
    exact (Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv).symm
  have hr : Nat.card φ.range ≤ 2 := by
    have h := Subgroup.card_le_card_group (H := φ.range)
    rwa [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at h
  calc Nat.card ↥(μ (W := (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))))).range = Nat.card φ.ker * Nat.card φ.range :=
        (Subgroup.card_ker_mul_card_range φ).symm
    _ ≤ Nat.card φ.ker * 2 := Nat.mul_le_mul_left _ hr
    _ = 2 * Nat.card ↥((μ (W := (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))))).range ⊓ (W.par v q₀).ker) := by rw [hT, mul_comm]

theorem range_μ_le_selmerGroupA_empty_of_simple_root {v : HeightOneSpectrum (𝓞 F)}
    [DecidableEq (HeightOneSpectrum.adicCompletion F v)] (hW : W.IsIntegralAt (v.valuation F)) {ρ : (HeightOneSpectrum.adicCompletion F v)}
    (hρ : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.eval ρ = 0) (hρ' : Valued.v ((derivative (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f).eval ρ) = 1) {k : ℕ}
    (hd : v.valuation F W.f.discr = WithZero.exp (-(2 * (k : ℤ) + 1))) :
    (μ (W := (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))))).range ≤ (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).selmerGroupA (HeightOneSpectrum.adicCompletionIntegers F v) ∅ :=
  (W.key v hW hρ hρ').2 k hd

end NumberField

end WeierstrassCurve.Affine
end

-- Elkies28.Local.Bad
section
open Polynomial WeierstrassCurve WeierstrassCurve.Affine IsDedekindDomain NumberField WithZero

namespace Elkies28


private lemma gZ_eval (a : ℤ) : gZ.eval a = a ^ 3 - 3 * a ^ 2 - 321084198649208425360531331349416684014883684994863304024 * a
    + 2206823154881955613890111084185006103990780438996427543121024530962684124718863579472 := by
  simp only [gZ, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat]

lemma gZ_derivative_eval (a : ℤ) : (derivative gZ).eval a =
    3 * a ^ 2 - 6 * a - 321084198649208425360531331349416684014883684994863304024 := by
  simp [gZ]
  ring

private lemma discr_f_E : E.f.discr =
    ((916934470036767889844159096776454877259154028088522485107820294076097417291031964038238480296259732769745142969143654792799004352159040588166071604599786332094464000000 : ℤ) : ℚ) := by
  rw [E.discr_f, show E.a₂ = -3 from rfl,
    show E.a₄ = -321084198649208425360531331349416684014883684994863304024 from rfl,
    show E.a₆ = 2206823154881955613890111084185006103990780438996427543121024530962684124718863579472 from rfl]
  norm_num

private lemma card_roots_le_three {K : Type*} [Field K] (W : Affine K) :
    Nat.card {x : K // W.f.eval x = 0} ≤ 3 := by
  classical
  have e : {x : K // W.f.eval x = 0} ≃ ↥W.f.roots.toFinset :=
    Equiv.subtypeEquivRight fun x ↦ by
      rw [Multiset.mem_toFinset, mem_roots W.f_ne_zero, IsRoot.def]
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  calc W.f.roots.toFinset.card ≤ Multiset.card W.f.roots := Multiset.toFinset_card_le _
    _ ≤ W.f.natDegree := W.f.card_roots'
    _ = 3 := W.natDegree_f

section Generic

variable (p : ℕ) [Fact p.Prime]

lemma isIntegralAt_E : E.IsIntegralAt ((vp p).valuation ℚ) := by
  refine isIntegralAt_of_isCharNeTwoNF ?_ ?_ ?_
  · have h := valuation_intCast_le_one p (-3)
    have e : ((-3 : ℤ) : ℚ) = E.a₂ := by
      rw [show E.a₂ = -3 from rfl]; norm_num
    rw [e] at h
    exact h
  · have h := valuation_intCast_le_one p (-321084198649208425360531331349416684014883684994863304024)
    have e : ((-321084198649208425360531331349416684014883684994863304024 : ℤ) : ℚ) = E.a₄ := by
      rw [show E.a₄ = -321084198649208425360531331349416684014883684994863304024 from rfl]; norm_num
    rw [e] at h
    exact h
  · have h := valuation_intCast_le_one p 2206823154881955613890111084185006103990780438996427543121024530962684124718863579472
    have e : ((2206823154881955613890111084185006103990780438996427543121024530962684124718863579472 : ℤ) : ℚ) = E.a₆ := by
      rw [show E.a₆ = 2206823154881955613890111084185006103990780438996427543121024530962684124718863579472 from rfl]; norm_num
    rw [e] at h
    exact h

lemma valuation_discr_f_E {k : ℕ} {m : ℤ}
    (h : (916934470036767889844159096776454877259154028088522485107820294076097417291031964038238480296259732769745142969143654792799004352159040588166071604599786332094464000000 : ℤ) = (p : ℤ) ^ k * m) (hm : ¬ (p : ℤ) ∣ m) :
    (vp p).valuation ℚ E.f.discr = exp (-(k : ℤ)) := by
  rw [discr_f_E]
  exact valuation_intCast_of_eq_pow_mul p h hm

private lemma valued_intCast (n : ℤ) :
    Valued.v ((n : (HeightOneSpectrum.adicCompletionIntegers ℚ (vp p))) : (HeightOneSpectrum.adicCompletion ℚ (vp p))) = (vp p).valuation ℚ (n : ℚ) := by
  have h : Valued.v (algebraMap ℚ ((HeightOneSpectrum.adicCompletion ℚ (vp p))) (n : ℚ)) = (vp p).valuation ℚ (n : ℚ) :=
    (vp p).valuedAdicCompletion_eq_valuation' _
  rw [map_intCast] at h
  exact h

private lemma isUnit_intCast_iff (n : ℤ) : IsUnit (n : (HeightOneSpectrum.adicCompletionIntegers ℚ (vp p))) ↔ ¬ (p : ℤ) ∣ n := by
  have h := HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one (a := (n : (HeightOneSpectrum.adicCompletionIntegers ℚ (vp p))))
  have h2 : Valued.v ((n : (HeightOneSpectrum.adicCompletionIntegers ℚ (vp p))) : (HeightOneSpectrum.adicCompletion ℚ (vp p))) = (vp p).valuation ℚ (n : ℚ) := valued_intCast p n
  exact h.trans ((iff_of_eq (congrArg (· = 1) h2)).trans (valuation_intCast_eq_one_iff p n))

private lemma intCast_mem_maximalIdeal_iff (n : ℤ) :
    (n : (HeightOneSpectrum.adicCompletionIntegers ℚ (vp p))) ∈ IsLocalRing.maximalIdeal ((HeightOneSpectrum.adicCompletionIntegers ℚ (vp p))) ↔ (p : ℤ) ∣ n := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_intCast_iff, not_not]

theorem exists_simple_root (a₀ : ℤ) (h0 : (p : ℤ) ∣ gZ.eval a₀)
    (h1 : ¬ (p : ℤ) ∣ (derivative gZ).eval a₀) :
    ∃ ρ : (HeightOneSpectrum.adicCompletion ℚ (vp p)), ((WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp p))))).f.eval ρ = 0 ∧ Valued.v ((derivative ((WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp p))))).f).eval ρ) = 1 := by
  set G : ((HeightOneSpectrum.adicCompletionIntegers ℚ (vp p)))[X] := gZ.map (Int.castRingHom ((HeightOneSpectrum.adicCompletionIntegers ℚ (vp p)))) with hG
  have hGm : G.Monic := gZ_monic.map _
  have hf : ((WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp p))))).f = G.map (algebraMap ((HeightOneSpectrum.adicCompletionIntegers ℚ (vp p))) ((HeightOneSpectrum.adicCompletion ℚ (vp p)))) := by
    rw [E.baseChange_f ((HeightOneSpectrum.adicCompletion ℚ (vp p))), f_eq_map, hG, Polynomial.map_map, Polynomial.map_map]
    exact congrArg (fun φ ↦ gZ.map φ) (RingHom.ext_int _ _)
  have e0 : G.eval (a₀ : (HeightOneSpectrum.adicCompletionIntegers ℚ (vp p))) = ((gZ.eval a₀ : ℤ) : (HeightOneSpectrum.adicCompletionIntegers ℚ (vp p))) :=
    eval_intCast_map (Int.castRingHom ((HeightOneSpectrum.adicCompletionIntegers ℚ (vp p)))) gZ a₀
  have e1 : (derivative G).eval (a₀ : (HeightOneSpectrum.adicCompletionIntegers ℚ (vp p))) = (((derivative gZ).eval a₀ : ℤ) : (HeightOneSpectrum.adicCompletionIntegers ℚ (vp p))) := by
    rw [hG, derivative_map]
    exact eval_intCast_map (Int.castRingHom ((HeightOneSpectrum.adicCompletionIntegers ℚ (vp p)))) (derivative gZ) a₀
  have hu0 : IsUnit ((derivative G).eval (a₀ : (HeightOneSpectrum.adicCompletionIntegers ℚ (vp p)))) := by
    rw [e1]
    exact (isUnit_intCast_iff p _).mpr h1
  obtain ⟨a, ha, haa⟩ := HenselianLocalRing.is_henselian G hGm (a₀ : (HeightOneSpectrum.adicCompletionIntegers ℚ (vp p)))
    (by rw [e0]; exact (intCast_mem_maximalIdeal_iff p _).mpr h0) hu0
  have hu : IsUnit ((derivative G).eval a) := by
    by_contra hnu
    have hm : (derivative G).eval a ∈ IsLocalRing.maximalIdeal ((HeightOneSpectrum.adicCompletionIntegers ℚ (vp p))) :=
      (IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr hnu)
    have hd : (derivative G).eval a - (derivative G).eval (a₀ : (HeightOneSpectrum.adicCompletionIntegers ℚ (vp p))) ∈
        IsLocalRing.maximalIdeal ((HeightOneSpectrum.adicCompletionIntegers ℚ (vp p))) := by
      obtain ⟨c, hc⟩ := sub_dvd_eval_sub a (a₀ : (HeightOneSpectrum.adicCompletionIntegers ℚ (vp p))) (derivative G)
      rw [hc]
      exact Ideal.mul_mem_right c _ haa
    have h3 := sub_mem hm hd
    rw [sub_sub_cancel] at h3
    exact mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp h3) hu0
  refine ⟨algebraMap ((HeightOneSpectrum.adicCompletionIntegers ℚ (vp p))) ((HeightOneSpectrum.adicCompletion ℚ (vp p))) a, ?_, ?_⟩
  · rw [hf, eval_map, eval₂_at_apply, show G.eval a = 0 from ha, map_zero]
  · rw [hf, derivative_map, eval_map, eval₂_at_apply]
    exact HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mp hu

theorem card_range_μ_le_two_mul_of_root [E.IsElliptic] [DecidableEq ((HeightOneSpectrum.adicCompletion ℚ (vp p)))] (a₀ : ℤ)
    (h0 : (p : ℤ) ∣ gZ.eval a₀) (h1 : ¬ (p : ℤ) ∣ (derivative gZ).eval a₀) :
    Nat.card ↥(μ (W := (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp p)))))).range ≤
      2 * Nat.card ↥((μ (W := (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp p)))))).range ⊓ ((WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp p))))).selmerGroupA ((HeightOneSpectrum.adicCompletionIntegers ℚ (vp p))) ∅) := by
  obtain ⟨ρ, hρ, hρ'⟩ := exists_simple_root p a₀ h0 h1
  exact card_range_μ_le_two_mul_of_simple_root E (isIntegralAt_E p) hρ hρ'

theorem range_μ_le_unramified_of_root [E.IsElliptic] [DecidableEq ((HeightOneSpectrum.adicCompletion ℚ (vp p)))] (a₀ : ℤ)
    (h0 : (p : ℤ) ∣ gZ.eval a₀) (h1 : ¬ (p : ℤ) ∣ (derivative gZ).eval a₀) {k : ℕ} {m : ℤ}
    (h : (916934470036767889844159096776454877259154028088522485107820294076097417291031964038238480296259732769745142969143654792799004352159040588166071604599786332094464000000 : ℤ) = (p : ℤ) ^ (2 * k + 1) * m) (hm : ¬ (p : ℤ) ∣ m) :
    (μ (W := (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp p)))))).range ≤ ((WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp p))))).selmerGroupA ((HeightOneSpectrum.adicCompletionIntegers ℚ (vp p))) ∅ := by
  obtain ⟨ρ, hρ, hρ'⟩ := exists_simple_root p a₀ h0 h1
  refine range_μ_le_selmerGroupA_empty_of_simple_root E (isIntegralAt_E p) hρ hρ' (k := k) ?_
  have hk : ((2 * k + 1 : ℕ) : ℤ) = 2 * (k : ℤ) + 1 := by push_cast; ring
  rw [valuation_discr_f_E p h hm, hk]

end Generic

theorem range_μ_le_unramified_two [E.IsElliptic] [DecidableEq ((HeightOneSpectrum.adicCompletion ℚ (vp 2)))] :
    (μ (W := (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 2)))))).range ≤ ((WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 2))))).selmerGroupA ((HeightOneSpectrum.adicCompletionIntegers ℚ (vp 2))) ∅ :=
  range_μ_le_unramified_of_root 2 1 (by rw [gZ_eval]; norm_num)
    (by rw [gZ_derivative_eval]; norm_num) (k := 11)
    (m := 109307106737705217581291091057831630380052808295312224043347870597374131356600757126598176991493670078485625144141156052684665245075111459275015783858273784171875)
    (by norm_num) (by norm_num)

theorem card_range_μ_le_three [E.IsElliptic] [DecidableEq ((HeightOneSpectrum.adicCompletion ℚ (vp 3)))] :
    Nat.card ↥(μ (W := (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 3)))))).range ≤
      4 * Nat.card ↥((μ (W := (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 3)))))).range ⊓ ((WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 3))))).selmerGroupA ((HeightOneSpectrum.adicCompletionIntegers ℚ (vp 3))) ∅) := by
  have hc : Nat.card ↥(μ (W := (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 3)))))).range = Nat.card {x : (HeightOneSpectrum.adicCompletion ℚ (vp 3)) // ((WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 3))))).f.eval x = 0} + 1 := by
    rw [E.card_range_μ_adicCompletion_of_two_notMem (v := vp 3) (two_notMem_vp (by norm_num)),
      ((WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 3))))).card_ker_nsmul_two]
  have h3 := card_roots_le_three ((WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 3)))))
  have hfin : Finite ↥(μ (W := (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 3)))))).range := Nat.finite_of_card_ne_zero (by rw [hc]; omega)
  have hfin' : Finite ↥((μ (W := (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 3)))))).range ⊓ ((WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 3))))).selmerGroupA ((HeightOneSpectrum.adicCompletionIntegers ℚ (vp 3))) ∅) :=
    Finite.of_injective _ (Subgroup.inclusion_injective inf_le_left)
  have hpos : 0 < Nat.card ↥((μ (W := (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 3)))))).range ⊓ ((WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 3))))).selmerGroupA ((HeightOneSpectrum.adicCompletionIntegers ℚ (vp 3))) ∅) := Nat.card_pos
  omega

theorem card_range_μ_le_five [Fact (Nat.Prime 5)] [E.IsElliptic] [DecidableEq ((HeightOneSpectrum.adicCompletion ℚ (vp 5)))] :
    Nat.card ↥(μ (W := (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 5)))))).range ≤
      2 * Nat.card ↥((μ (W := (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 5)))))).range ⊓ ((WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 5))))).selmerGroupA ((HeightOneSpectrum.adicCompletionIntegers ℚ (vp 5))) ∅) :=
  card_range_μ_le_two_mul_of_root 5 2 (by rw [gZ_eval]; norm_num)
    (by rw [gZ_derivative_eval]; norm_num)

theorem card_range_μ_le_seven [Fact (Nat.Prime 7)] [E.IsElliptic] [DecidableEq ((HeightOneSpectrum.adicCompletion ℚ (vp 7)))] :
    Nat.card ↥(μ (W := (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 7)))))).range ≤
      2 * Nat.card ↥((μ (W := (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 7)))))).range ⊓ ((WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 7))))).selmerGroupA ((HeightOneSpectrum.adicCompletionIntegers ℚ (vp 7))) ∅) :=
  card_range_μ_le_two_mul_of_root 7 3 (by rw [gZ_eval]; norm_num)
    (by rw [gZ_derivative_eval]; norm_num)

theorem card_range_μ_le_eleven [Fact (Nat.Prime 11)] [E.IsElliptic] [DecidableEq ((HeightOneSpectrum.adicCompletion ℚ (vp 11)))] :
    Nat.card ↥(μ (W := (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 11)))))).range ≤
      2 * Nat.card ↥((μ (W := (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 11)))))).range ⊓ ((WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 11))))).selmerGroupA ((HeightOneSpectrum.adicCompletionIntegers ℚ (vp 11))) ∅) :=
  card_range_μ_le_two_mul_of_root 11 9 (by rw [gZ_eval]; norm_num)
    (by rw [gZ_derivative_eval]; norm_num)

theorem card_range_μ_le_thirteen [Fact (Nat.Prime 13)] [E.IsElliptic] [DecidableEq ((HeightOneSpectrum.adicCompletion ℚ (vp 13)))] :
    Nat.card ↥(μ (W := (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 13)))))).range ≤
      2 * Nat.card ↥((μ (W := (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 13)))))).range ⊓ ((WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 13))))).selmerGroupA ((HeightOneSpectrum.adicCompletionIntegers ℚ (vp 13))) ∅) :=
  card_range_μ_le_two_mul_of_root 13 7 (by rw [gZ_eval]; norm_num)
    (by rw [gZ_derivative_eval]; norm_num)

theorem range_μ_le_unramified_17 [Fact (Nat.Prime 17)] [E.IsElliptic] [DecidableEq ((HeightOneSpectrum.adicCompletion ℚ (vp 17)))] :
    (μ (W := (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 17)))))).range ≤ ((WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 17))))).selmerGroupA ((HeightOneSpectrum.adicCompletionIntegers ℚ (vp 17))) ∅ :=
  range_μ_le_unramified_of_root 17 6 (by rw [gZ_eval]; norm_num)
    (by rw [gZ_derivative_eval]; norm_num) (k := 2)
    (m := 645793534163488217365663652590686863014482464141475152151111199279996096290705306265517217787608000502688047436568369063081003475814142260922101031723466752000000)
    (by norm_num) (by norm_num)

theorem range_μ_le_unramified_19 [Fact (Nat.Prime 19)] [E.IsElliptic] [DecidableEq ((HeightOneSpectrum.adicCompletion ℚ (vp 19)))] :
    (μ (W := (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 19)))))).range ≤ ((WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp 19))))).selmerGroupA ((HeightOneSpectrum.adicCompletionIntegers ℚ (vp 19))) ∅ :=
  range_μ_le_unramified_of_root 19 4 (by rw [gZ_eval]; norm_num)
    (by rw [gZ_derivative_eval]; norm_num) (k := 1)
    (m := 133683404291699648614106880999628936763253248008240630574109971435500425323083826219308715599396374510824485051631965999824902223670949203698217175185856004096000000)
    (by norm_num) (by norm_num)

end Elkies28
end

-- Elkies28.Local
section

end

-- Elkies28.UpperLocal
section
open NumberField

namespace Elkies28

theorem finrank_point_le_of_classGroup
    (hcl : Nat.card {c : ClassGroup (𝓞 K) // c ^ 2 = 1} ≤ 2 ^ 20)
    (hsqf : Squarefree (48463 * 20650099 * 315574902691581877528345013999136728634663121 *
      376018840263193489397987439236873583997122096511452343225772113000611087671413 : ℤ)) :
    Module.finrank ℤ E.Point ≤ 28 := by
  classical
  exact finrank_point_le hcl hsqf range_μ_le_unramified_two card_range_μ_le_three card_range_μ_le_five
    card_range_μ_le_seven card_range_μ_le_eleven card_range_μ_le_thirteen range_μ_le_unramified_17
    range_μ_le_unramified_19

end Elkies28
end
