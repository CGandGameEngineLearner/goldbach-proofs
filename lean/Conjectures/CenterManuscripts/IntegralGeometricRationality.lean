import Mathlib
import Conjectures.CenterManuscripts.IntegralGeometricRationality.Engine

namespace IntegralGeometricRationalityProof

open scoped Classical Polynomial.Bivariate
open IntegralGeometricRationalityAux

/-! ## Section 5: Nullstellensatz, root transport, and general system certificates -/

private def hasSol (Ω : Type) [Field Ω] [Algebra ℚ Ω] (eqs : List SPoly) : Prop :=
  ∃ x : ℕ → Ω, ∀ e ∈ eqs, MvPolynomial.aeval x (toMvPoly e) = 0

private lemma weak_nullstellensatz {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosed Ω]
    (S : Finset (MvPolynomial ℕ ℚ)) :
    Ideal.span (S : Set (MvPolynomial ℕ ℚ)) ≠ ⊤ ↔
      ∃ x : ℕ → Ω, ∀ f ∈ S, MvPolynomial.aeval x f = 0 := by
  let I := Ideal.span (S : Set (MvPolynomial ℕ ℚ))
  constructor
  · intro hi
    let W := S.biUnion MvPolynomial.vars
    let ρ : ↥W → ℕ := Subtype.val
    let J := Ideal.comap (MvPolynomial.rename (R := ℚ) ρ) I
    have hj : J ≠ ⊤ := Ideal.comap_ne_top _ hi
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal J hj
    obtain ⟨y, hy⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal Ω hM
    let x : ℕ → Ω := fun i => if h : i ∈ W then y ⟨i, h⟩ else 0
    have hex : x ∘ ρ = y := by
      funext i
      simp [x, ρ]
    refine ⟨x, fun f hf => ?_⟩
    obtain ⟨q, hq⟩ := MvPolynomial.exists_rename_eq_of_vars_subset_range f ρ Subtype.val_injective
      (fun i hi => ⟨⟨i, Finset.mem_biUnion.mpr ⟨f, hf, hi⟩⟩, rfl⟩)
    have hmem : q ∈ M := hle (show MvPolynomial.rename ρ q ∈ I from
      hq.symm ▸ (Ideal.subset_span hf))
    rw [hy, MvPolynomial.mem_vanishingIdeal_singleton_iff] at hmem
    rw [← hq, MvPolynomial.aeval_rename, hex]
    exact hmem
  · rintro ⟨x, hx⟩ htop
    have h1 : (1 : MvPolynomial ℕ ℚ) ∈ I := by
      change (1 : MvPolynomial ℕ ℚ) ∈ Ideal.span (S : Set (MvPolynomial ℕ ℚ))
      rw [htop]
      trivial
    have hzero : ∀ p ∈ I, MvPolynomial.aeval x p = 0 := by
      intro p hp
      refine Submodule.span_induction (fun f hf => hx f hf) (map_zero _)
        (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
        (fun r a _ ha => by rw [smul_eq_mul, map_mul, ha, mul_zero]) hp
    have := hzero 1 h1
    rw [map_one] at this
    exact one_ne_zero this

private lemma lift_alg_hom_two {L Ω1 Ω2 : Type} [Field L] [Field Ω1] [Field Ω2]
    [IsAlgClosed Ω2] [Algebra L Ω1] [Algebra L Ω2] [Algebra.IsAlgebraic L Ω1] :
    ∃ σ : Ω1 →+* Ω2, ∀ x : L, σ (algebraMap L Ω1 x) = algebraMap L Ω2 x := by
  let f : Ω1 →ₐ[L] Ω2 := IsAlgClosed.lift
  exact ⟨f.toRingHom, fun x => f.commutes x⟩

private lemma lift_alg_hom_aux {L Ω : Type} [Field L] [Field Ω] [IsAlgClosed Ω]
    [Algebra ℚ L] [Algebra ℚ Ω] [Algebra L Ω] [IsScalarTower ℚ L Ω]
    [Algebra.IsAlgebraic L Ω] (φ : L →ₐ[ℚ] Ω) :
    ∃ σ : Ω →+* Ω,
      (∀ q : ℚ, σ (algebraMap ℚ Ω q) = algebraMap ℚ Ω q) ∧
      (∀ x : L, σ (algebraMap L Ω x) = φ x) := by
  obtain ⟨σ, hσ⟩ := @lift_alg_hom_two L Ω Ω _ _ _ _ ‹Algebra L Ω› φ.toRingHom.toAlgebra ‹Algebra.IsAlgebraic L Ω›
  refine ⟨σ, fun q => ?_, fun x => ?_⟩
  · conv_lhs => rw [IsScalarTower.algebraMap_apply ℚ L Ω q]
    rw [hσ (algebraMap ℚ L q)]
    exact φ.commutes q
  · exact hσ x

private lemma exists_root_transport {K : Type} [Field K] [NumberField K]
    (a : K) (l : AType) (hmin : minpoly ℚ a = polQ l)
    (α' : AlgebraicClosure K) (hroot : Polynomial.aeval α' (polQ l) = 0) :
    ∃ σ : AlgebraicClosure K →+* AlgebraicClosure K,
      (∀ q : ℚ, σ (algebraMap ℚ (AlgebraicClosure K) q) = algebraMap ℚ (AlgebraicClosure K) q) ∧
      σ α' = algebraMap K (AlgebraicClosure K) a := by
  let Ω := AlgebraicClosure K
  let α : Ω := algebraMap K Ω a
  have : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.of_finite ℚ K
  have : Algebra.IsAlgebraic K Ω := AlgebraicClosure.isAlgebraic K
  have halg_Ω_Q : Algebra.IsAlgebraic ℚ Ω := Algebra.IsAlgebraic.trans ℚ K Ω
  have hint_a : IsIntegral ℚ a := Algebra.IsIntegral.isIntegral a
  have hint_α' : IsIntegral ℚ α' := (halg_Ω_Q.isAlgebraic α').isIntegral
  have hmin_irred : Irreducible (polQ l) := hmin ▸ minpoly.irreducible hint_a
  have hmin_monic : (polQ l).Monic := hmin ▸ minpoly.monic hint_a
  have hmin_α' : minpoly ℚ α' = polQ l :=
    (minpoly.eq_of_irreducible_of_monic hmin_irred hroot hmin_monic).symm
  have hroot_α : Polynomial.aeval α (polQ l) = 0 := by
    have h1 : Polynomial.aeval α (polQ l) = algebraMap K Ω (Polynomial.aeval a (polQ l)) :=
      Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℚ K Ω) a (polQ l)
    rw [h1, ← hmin, minpoly.aeval, map_zero]
  let L := IntermediateField.adjoin ℚ ({α'} : Set Ω)
  let pb : PowerBasis ℚ L := IntermediateField.adjoin.powerBasis hint_α'
  have hgen_min : minpoly ℚ pb.gen = polQ l := by
    have hval_gen : (algebraMap L Ω) pb.gen = α' := by
      change (IntermediateField.val L) pb.gen = α'
      rw [IntermediateField.adjoin.powerBasis_gen]
      rfl
    have hsub : minpoly ℚ pb.gen = minpoly ℚ α' := by
      rw [← minpoly.algebraMap_eq (B' := Ω) (FaithfulSMul.algebraMap_injective L Ω) pb.gen, hval_gen]
    rw [hsub, hmin_α']
  let φ : L →ₐ[ℚ] Ω := pb.lift α (by rw [hgen_min]; exact hroot_α)
  have hφ_gen : φ pb.gen = α := pb.lift_gen α (by rw [hgen_min]; exact hroot_α)
  have : Algebra.IsAlgebraic L Ω := Algebra.IsAlgebraic.tower_top (K := ℚ) (L := L) (A := Ω)
  obtain ⟨σ, hσQ, hσL⟩ := lift_alg_hom_aux φ
  refine ⟨σ, hσQ, ?_⟩
  have hα' : α' = algebraMap L Ω pb.gen := by
    rw [IntermediateField.adjoin.powerBasis_gen]
    rfl
  rw [hα', hσL, hφ_gen]

private lemma list_sum_range {M : Type} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]
    simp

private lemma exists_spDot_of_mem_span (eqs : List SPoly)
    (htop : Ideal.span ((eqs.map toMvPoly).toFinset : Set (MvPolynomial ℕ ℚ)) = ⊤) :
    ∃ qs : List SPoly, qs.length = eqs.length ∧ spEq (spDot qs eqs) spOne = true := by
  let S : Finset (MvPolynomial ℕ ℚ) := (eqs.map toMvPoly).toFinset
  have h1_mem : (1 : MvPolynomial ℕ ℚ) ∈ Submodule.span (MvPolynomial ℕ ℚ) (S : Set (MvPolynomial ℕ ℚ)) := by
    change (1 : MvPolynomial ℕ ℚ) ∈ Ideal.span (S : Set (MvPolynomial ℕ ℚ))
    rw [htop]; trivial
  rw [Submodule.mem_span_finset] at h1_mem
  rcases h1_mem with ⟨cf_map, _, hcf_sum⟩
  let P (m : ℕ) : Prop := ∀ m' < m, toMvPoly (eqs.getD m' []) ≠ toMvPoly (eqs.getD m [])
  let coeffAt (m : ℕ) : MvPolynomial ℕ ℚ :=
    if P m then cf_map (toMvPoly (eqs.getD m [])) else 0
  have hsum_eq : ((List.range eqs.length).map (fun m => coeffAt m * toMvPoly (eqs.getD m []))).sum = 1 := by
    rw [list_sum_range, ← hcf_sum]
    have hfirst : ∀ e ∈ S, ∃! m, m < eqs.length ∧ toMvPoly (eqs.getD m []) = e ∧
        ∀ m' < m, toMvPoly (eqs.getD m' []) ≠ e := by
      intro e he
      have hex : ∃ m, m < eqs.length ∧ toMvPoly (eqs.getD m []) = e := by
        rw [List.mem_toFinset, List.mem_map] at he
        rcases he with ⟨s, hs, rfl⟩
        obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hs
        exact ⟨m, hm, by simp [List.getD_eq_getElem?_getD, hm]⟩
      let m0 := Nat.find hex
      have hm0 := Nat.find_spec hex
      refine ⟨m0, ⟨hm0.1, hm0.2, fun m' hm' hEq =>
        Nat.find_min hex hm' ⟨lt_trans hm' hm0.1, hEq⟩⟩, ?_⟩
      rintro m ⟨hm, hme, hmin_m⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Nat.find_min hex hlt ⟨hm, hme⟩
      · exact hmin_m m0 hgt hm0.2
    have hfilter : ∑ i ∈ Finset.range eqs.length, coeffAt i * toMvPoly (eqs.getD i []) =
        ∑ i ∈ (Finset.range eqs.length).filter P, coeffAt i * toMvPoly (eqs.getD i []) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun m hm hnot => ?_
      simp only [Finset.mem_filter] at hnot
      have hneg : ¬ P m := fun h => hnot ⟨hm, h⟩
      dsimp only [coeffAt]
      rw [ite_eq_right_iff.mpr (fun h => absurd h hneg), zero_mul]
    rw [hfilter]
    refine Finset.sum_nbij (fun m => toMvPoly (eqs.getD m [])) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm
      exact List.mem_toFinset.mpr (List.mem_map_of_mem (by simp [List.getD_eq_getElem?_getD, hm.1]))
    · intro m1 hm1 m2 hm2 heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hm1 hm2
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hm2.2 m1 hlt heq
      · exact hm1.2 m2 hgt heq.symm
    · intro e he
      rw [Finset.mem_coe] at he
      obtain ⟨m, ⟨hm, hme, hmin_m⟩, _⟩ := hfirst e he
      refine ⟨m, Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hm, fun m' hm' => by rw [hme]; exact hmin_m m' hm'⟩), hme⟩
    · intro m hm
      simp only [Finset.mem_filter] at hm
      dsimp only [coeffAt]
      rw [ite_eq_left_iff.mpr (fun h => absurd hm.2 h), smul_eq_mul]
  choose toSp htoSp using exists_toMvPoly
  let qs : List SPoly := (List.range eqs.length).map (fun m => toSp (coeffAt m))
  refine ⟨qs, by simp [qs], ?_⟩
  rw [spEq_iff, toMvPoly_dot, toMvPoly_one, show qs.length = eqs.length by simp [qs]]
  trans ((List.range eqs.length).map (fun m => coeffAt m * toMvPoly (eqs.getD m []))).sum
  · congr 1
    apply List.map_congr_left
    intro m hm
    rw [List.mem_range] at hm
    have hget : qs.getD m [] = toSp (coeffAt m) := by simp [qs, List.getD_eq_getElem?_getD, hm]
    rw [hget, htoSp]
  · exact hsum_eq

private lemma checkNoZero_sound {Ω : Type} [Field Ω] [Algebra ℚ Ω]
    (eqs : List SPoly) (qs : CertNoZero) (hck : checkNoZero eqs qs = true) :
    ¬ hasSol Ω eqs := by
  simp only [checkNoZero, Bool.and_eq_true, decide_eq_true_eq, spEq_iff, toMvPoly_dot,
    toMvPoly_one] at hck
  rcases hck with ⟨hlen, hdot⟩
  rintro ⟨x, hx⟩
  have h1 := congrArg (MvPolynomial.aeval x) hdot
  rw [map_one, map_list_sum, List.map_map] at h1
  simp only [Function.comp_def] at h1
  have h0 : ((List.range qs.length).map (fun m =>
      MvPolynomial.aeval x (toMvPoly (qs.getD m []) * toMvPoly (eqs.getD m [])))).sum = 0 := by
    apply List.sum_eq_zero
    intro y hy
    rw [List.mem_map] at hy
    rcases hy with ⟨m, hm, rfl⟩
    rw [List.mem_range] at hm
    have hm' : m < eqs.length := by omega
    have hmem : eqs.getD m [] ∈ eqs := by simp [List.getD_eq_getElem?_getD, hm']
    rw [map_mul, hx _ hmem, mul_zero]
  rw [h0] at h1
  exact zero_ne_one h1

private lemma checkNoZero_complete {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosed Ω]
    (eqs : List SPoly) (hno : ¬ hasSol Ω eqs) :
    ∃ qs : CertNoZero, checkNoZero eqs qs = true := by
  let S : Finset (MvPolynomial ℕ ℚ) := (eqs.map toMvPoly).toFinset
  have htop : Ideal.span (S : Set (MvPolynomial ℕ ℚ)) = ⊤ := by
    by_contra hntop
    obtain ⟨x, hx⟩ := (weak_nullstellensatz (Ω := Ω) S).mp hntop
    exact hno ⟨x, fun e he => hx (toMvPoly e) (List.mem_toFinset.mpr (List.mem_map_of_mem he))⟩
  obtain ⟨qs, hlen, hdot⟩ := exists_spDot_of_mem_span eqs htop
  exact ⟨qs, by simp [checkNoZero, hlen, hdot]⟩

private lemma le_foldl_max (l : List ℕ) (acc a : ℕ) (h : a ≤ acc ∨ a ∈ l) :
    a ≤ l.foldl max acc := by
  induction l generalizing acc with
  | nil =>
    rcases h with hle | hmem
    · exact hle
    · simp at hmem
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    rcases h with hle | hmem
    · exact ih (max acc hd) (Or.inl (le_trans hle (le_max_left _ _)))
    · simp only [List.mem_cons] at hmem
      rcases hmem with rfl | htl
      · exact ih (max acc a) (Or.inl (le_max_right _ _))
      · exact ih (max acc hd) (Or.inr htl)

private lemma checkHasZero_sound {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosed Ω]
    (eqs : List SPoly) (cz : CertZero) (hck : checkHasZero eqs cz = true) :
    hasSol Ω eqs := by
  rcases cz with ⟨⟨m, g⟩, ⟨As, Qs⟩⟩
  simp only [checkHasZero, Bool.and_eq_true, decide_eq_true_eq, fracIsZero_iff, fracVal_add,
    fracVal_neg, fracVal_one, add_neg_eq_zero, List.all_eq_true, List.mem_range, spEq_iff] at hck
  rcases hck with ⟨⟨⟨⟨hm1, hglen⟩, hglead⟩, hqlen⟩, hall⟩
  obtain ⟨hg_deg, hg_monic⟩ := polF_monic_of_cert g m hglen hglead
  have hg_pos : 0 < (Polynomial.map (algebraMap ℚ Ω) (polF g)).degree := by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap ℚ Ω).injective,
      Polynomial.degree_eq_natDegree hg_monic.ne_zero, hg_deg]
    exact WithBot.coe_pos.mpr hm1
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_root (Polynomial.map (algebraMap ℚ Ω) (polF g)) (ne_of_gt hg_pos)
  have hβ_root : Polynomial.aeval β (polF g) = 0 := by
    rwa [Polynomial.aeval_def, ← Polynomial.eval_map]
  refine ⟨fun k => Polynomial.aeval β (polF (As.getD k [])), fun e he => ?_⟩
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem he
  have heq := hall idx hidx
  have hget : eqs.getD idx [] = eqs[idx] := by simp [List.getD_eq_getElem?_getD, hidx]
  rw [hget, toMvPoly_mul] at heq
  have hev := congrArg (MvPolynomial.aeval (fun _ : ℕ => β)) heq
  rw [toMvPoly_spSubst, ← Polynomial.aeval_algHom_apply (MvPolynomial.aeval (fun _ : ℕ => β))
    (MvPolynomial.X 0), MvPolynomial.aeval_X, aeval_polSubst, map_mul, aeval_toMvPoly_spOfListF,
    hβ_root, zero_mul] at hev
  exact hev

private lemma checkHasZero_complete {K : Type} [Field K] [NumberField K]
    (eqs : List SPoly) (hsol : hasSol (AlgebraicClosure K) eqs) :
    ∃ cz : CertZero, checkHasZero eqs cz = true := by
  let Ω := AlgebraicClosure K
  have : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.of_finite ℚ K
  have : Algebra.IsAlgebraic K Ω := AlgebraicClosure.isAlgebraic K
  have halg_Ω : Algebra.IsAlgebraic ℚ Ω := Algebra.IsAlgebraic.trans ℚ K Ω
  rcases hsol with ⟨x, hx⟩
  let N : ℕ := (eqs.flatten.map (fun t => t.2.length)).foldl max 0
  have hN : ∀ e ∈ eqs, ∀ t ∈ e, t.2.length ≤ N := by
    intro e he t ht
    refine le_foldl_max _ 0 t.2.length (Or.inr ?_)
    exact List.mem_map.mpr ⟨t, List.mem_flatten.mpr ⟨e, he, ht⟩, rfl⟩
  let Sfin : Finset Ω := (Finset.range N).image x
  let L := IntermediateField.adjoin ℚ (Sfin : Set Ω)
  have : FiniteDimensional ℚ L :=
    IntermediateField.finiteDimensional_adjoin (fun z _ => (halg_Ω.isAlgebraic z).isIntegral)
  obtain ⟨β_L, hβ_gen⟩ := Field.exists_primitive_element ℚ L
  let β : Ω := β_L.1
  have hβ_int : IsIntegral ℚ β := (halg_Ω.isAlgebraic β).isIntegral
  let gpoly : Polynomial ℚ := minpoly ℚ β
  have hg_monic : gpoly.Monic := minpoly.monic hβ_int
  have hg_deg_pos : 1 ≤ gpoly.natDegree := minpoly.natDegree_pos hβ_int
  have hrep : ∀ z ∈ Sfin, ∃ q : Polynomial ℚ, Polynomial.aeval β q = z := by
    intro z hz
    let zL : L := ⟨z, IntermediateField.subset_adjoin ℚ (Sfin : Set Ω) hz⟩
    have hmem : zL ∈ IntermediateField.adjoin ℚ ({β_L} : Set L) := by
      rw [hβ_gen]; trivial
    have hβL_alg : IsAlgebraic ℚ β_L := (Algebra.IsAlgebraic.of_finite ℚ L).isAlgebraic β_L
    have hmem_ad : zL ∈ Algebra.adjoin ℚ ({β_L} : Set L) := by
      have hsub := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hβL_alg
      change zL ∈ (IntermediateField.adjoin ℚ ({β_L} : Set L)).toSubalgebra at hmem
      rwa [hsub] at hmem
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem_ad
    rcases hmem_ad with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have := congrArg (IntermediateField.val L) hq
    simpa [β, zL, Polynomial.aeval_algHom_apply] using this
  let m := gpoly.natDegree
  let g : List Frac := (List.range (m + 1)).map (fun k => ofRat (gpoly.coeff k))
  have hglen : g.length = m + 1 := by simp [g]
  have hglead : fracVal (g.getD m fracZero) = 1 := by
    have hgd : g.getD m fracZero = ofRat (gpoly.coeff m) := by simp [g, List.getD_eq_getElem?_getD]
    rw [hgd, fracVal_ofRat]
    exact hg_monic.leadingCoeff
  have hpolF_g : polF g = gpoly := by
    ext k
    rw [polF_coeff, hglen]
    by_cases hk : k < m + 1
    · rw [ite_eq_left_iff.mpr (fun h => absurd hk h)]
      have hgd : g.getD k fracZero = ofRat (gpoly.coeff k) := by
        simp [g, List.getD_eq_getElem?_getD, hk]
      rw [hgd, fracVal_ofRat]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hk)]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  have hex_v : ∀ k : ℕ, ∃ v : List Frac, k < N → Polynomial.aeval β (polF v) = x k := by
    intro k
    by_cases hk : k < N
    · obtain ⟨q, hq⟩ := hrep (x k) (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩)
      obtain ⟨v, hv⟩ := exists_listF_of_poly q
      exact ⟨v, fun _ => by rw [hv, hq]⟩
    · exact ⟨[], fun h => absurd h hk⟩
  choose fv hfv using hex_v
  let As : List (List Frac) := (List.range N).map fv
  have hAs_eq : ∀ k < N, Polynomial.aeval β (polF (As.getD k [])) = x k := by
    intro k hk
    have hgd : As.getD k [] = fv k := by simp [As, List.getD_eq_getElem?_getD, hk]
    rw [hgd]
    exact hfv k hk
  have hex_q : ∀ idx : Fin eqs.length, ∃ qS : SPoly,
      spEq (spSubst eqs[idx.1] As) (spMul (spOfListF g) qS) = true := by
    intro idx
    let e := eqs[idx.1]
    have he_mem : e ∈ eqs := List.getElem_mem idx.2
    have hval0 : Polynomial.aeval β (polSubst e As) = 0 := by
      rw [aeval_polSubst, aeval_toMvPoly_eq_of_eq_lt e N (hN e he_mem) x _ hAs_eq]
      exact hx e he_mem
    obtain ⟨qP, hqP⟩ := minpoly.dvd ℚ β hval0
    obtain ⟨qS, hqS⟩ := exists_toMvPoly (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial ℕ ℚ) qP)
    refine ⟨qS, ?_⟩
    rw [spEq_iff, toMvPoly_spSubst, toMvPoly_mul, toMvPoly_spOfListF, hpolF_g, hqS, hqP, map_mul]
  choose fQ hfQ using hex_q
  let Qs : List SPoly := (List.finRange eqs.length).map fQ
  refine ⟨((m, g), (As, Qs)), ?_⟩
  simp only [checkHasZero, Bool.and_eq_true, decide_eq_true_eq, fracIsZero_iff, fracVal_add,
    fracVal_neg, fracVal_one, add_neg_eq_zero, List.all_eq_true, List.mem_range]
  refine ⟨⟨⟨⟨hg_deg_pos, hglen⟩, hglead⟩, by simp [Qs]⟩, fun idx hidx => ?_⟩
  have hge : eqs.getD idx [] = eqs[idx] := by simp [List.getD_eq_getElem?_getD, hidx]
  have hgq : Qs.getD idx [] = fQ ⟨idx, hidx⟩ := by simp [Qs, List.getD_eq_getElem?_getD, hidx]
  rw [hge, hgq]
  exact hfQ ⟨idx, hidx⟩

/-! ## Section 6: Luroth normalization and degree bound over any algebraically closed field -/

private noncomputable def atGen (Ω F : Type*) [Field Ω] [Field F] [Algebra Ω F] (x : F) :
    Polynomial Ω →ₐ[Ω] IntermediateField.adjoin Ω ({x} : Set F) :=
  Polynomial.aeval (IntermediateField.AdjoinSimple.gen Ω x)

private lemma atGen_inj {Ω F : Type*} [Field Ω] [Field F] [Algebra Ω F] {x : F}
    (hx : Transcendental Ω x) : Function.Injective (atGen Ω F x) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_contra hne
  have h0 : Polynomial.aeval x p = 0 := by
    have := congrArg (IntermediateField.val (IntermediateField.adjoin Ω ({x} : Set F))) hp
    simpa [atGen, Polynomial.aeval_algHom_apply] using this
  exact hx ⟨p, hne, h0⟩

private lemma atGen_eval {Ω F : Type*} [Field Ω] [Field F] [Algebra Ω F]
    (x y : F) (p : Polynomial (Polynomial Ω)) :
    Polynomial.aeval y (p.map (atGen Ω F x).toRingHom) = Polynomial.aevalAeval x y p := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => rw [Polynomial.map_add, map_add, map_add, ihp, ihq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      map_mul, map_pow, Polynomial.aevalAeval_C, Polynomial.aevalAeval_Y]
    congr 1
    change (IntermediateField.val (IntermediateField.adjoin Ω ({x} : Set F))) (atGen Ω F x a) =
      Polynomial.aeval x a
    simp [atGen]

private lemma bound_simple {Ω F : Type*} [Field Ω] [Field F] [Algebra Ω F]
    {x y : F} (hx : Transcendental Ω x)
    (hg : ∀ L : IntermediateField Ω F, x ∈ L → y ∈ L → L = ⊤)
    (p : Polynomial (Polynomial Ω)) (hp : p ≠ 0) (he : Polynomial.aevalAeval x y p = 0) :
    Module.finrank (IntermediateField.adjoin Ω ({x} : Set F)) F ≤ p.natDegree := by
  let q := p.map (atGen Ω F x).toRingHom
  have hq : q ≠ 0 := (Polynomial.map_ne_zero_iff (atGen_inj hx)).mpr hp
  have hz : Polynomial.aeval y q = 0 := (atGen_eval x y p).trans he
  have hi : IsIntegral (IntermediateField.adjoin Ω ({x} : Set F)) y :=
    isAlgebraic_iff_isIntegral.mp ⟨q, hq, hz⟩
  have ht : IntermediateField.adjoin (IntermediateField.adjoin Ω ({x} : Set F)) ({y} : Set F) = ⊤ := by
    let E := IntermediateField.adjoin (IntermediateField.adjoin Ω ({x} : Set F)) ({y} : Set F)
    have h := hg (E.restrictScalars Ω)
      (E.algebraMap_mem (IntermediateField.AdjoinSimple.gen Ω x))
      (IntermediateField.mem_adjoin_simple_self _ _)
    exact top_unique fun a _ => show a ∈ E.restrictScalars Ω by rw [h]; trivial
  have h := IntermediateField.adjoin.finrank hi
  rw [ht, IntermediateField.finrank_top'] at h
  rw [h]
  exact (Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ _ hq hz)).trans
    Polynomial.natDegree_map_le

private lemma coord_deg_bound {Ω : Type*} [Field Ω] [IsAlgClosed Ω]
    (x y : RatFunc Ω) (hg : ∀ L : IntermediateField Ω (RatFunc Ω), x ∈ L → y ∈ L → L = ⊤)
    (p : Polynomial (Polynomial Ω)) (hp : p ≠ 0) (he : Polynomial.aevalAeval x y p = 0) :
    max x.num.natDegree x.denom.natDegree ≤ p.natDegree := by
  by_cases h : Transcendental Ω x
  · rw [← RatFunc.finrank_eq_max_natDegree]
    exact bound_simple h hg p hp he
  · have alg : IsAlgebraic Ω x := not_not.mp h
    have hm := mem_algebraicClosure_iff.mpr alg
    rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic
      (algebraicClosure Ω (RatFunc Ω))] at hm
    obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp hm
    simp [RatFunc.algebraMap_eq_C]

private lemma rel_move {Ω F M : Type*} [Field Ω] [Field F] [Field M]
    [Algebra Ω F] [Algebra Ω M] (g : F →ₐ[Ω] M) (x y : F)
    (p : Polynomial (Polynomial Ω)) :
    Polynomial.aevalAeval (g x) (g y) p = g (Polynomial.aevalAeval x y p) := by
  have h : Polynomial.aevalAeval (R := Ω) (g x) (g y) = g.comp (Polynomial.aevalAeval x y) := by
    apply (Polynomial.aevalAevalEquiv Ω M).symm.injective
    simp [Polynomial.aevalAevalEquiv, Polynomial.aevalAeval]
  exact DFunLike.congr_fun h p

private noncomputable def biPF {Ω : Type} [Field Ω] [Algebra ℚ Ω]
    (α : Ω) (pf : PFType) : Polynomial (Polynomial Ω) :=
  (pf.map (fun t =>
    Polynomial.C (Polynomial.C (Polynomial.aeval α (polF t.1)) * Polynomial.X ^ t.2.1) *
    Polynomial.X ^ t.2.2)).sum

private lemma aevalAeval_biPF {Ω M : Type} [Field Ω] [Algebra ℚ Ω] [CommRing M] [Algebra Ω M]
    (α : Ω) (pf : PFType) (u v : M) :
    Polynomial.aevalAeval u v (biPF α pf) = MvPolynomial.aeval ![u, v] (evalPF α pf) := by
  unfold biPF evalPF
  rw [map_list_sum, map_list_sum, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_def, map_mul, map_pow, Polynomial.aevalAeval_C, Polynomial.aevalAeval_Y,
    Polynomial.aeval_C, Polynomial.aeval_X, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one]

private lemma equivMvPolynomial_biPF {Ω : Type} [Field Ω] [Algebra ℚ Ω]
    (α : Ω) (pf : PFType) :
    Polynomial.Bivariate.equivMvPolynomial Ω (biPF α pf) = evalPF α pf := by
  unfold biPF evalPF
  rw [map_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_def, map_mul, map_pow, Polynomial.Bivariate.equivMvPolynomial_C_C,
    Polynomial.Bivariate.equivMvPolynomial_C_X, Polynomial.Bivariate.equivMvPolynomial_X]

private lemma biPF_deg_le {Ω : Type} [Field Ω] [Algebra ℚ Ω]
    (α : Ω) (pf : PFType) :
    (biPF α pf).natDegree ≤ maxDeg pf ∧
    (Polynomial.Bivariate.swap (biPF α pf)).natDegree ≤ maxDeg pf := by
  have hle := maxDeg_le pf
  set D := maxDeg pf
  have hgen : ∀ (l : PFType), (∀ t ∈ l, t.2.1 ≤ D ∧ t.2.2 ≤ D) →
      (biPF α l).natDegree ≤ D ∧ (Polynomial.Bivariate.swap (biPF α l)).natDegree ≤ D := by
    intro l
    induction l with
    | nil => intro _; simp [biPF]
    | cons hd tl ih =>
      intro hl
      have hhd := hl hd (by simp)
      have htl := ih (fun t ht => hl t (by simp [ht]))
      have hcons : biPF α (hd :: tl) =
          Polynomial.C (Polynomial.C (Polynomial.aeval α (polF hd.1)) * Polynomial.X ^ hd.2.1) *
          Polynomial.X ^ hd.2.2 + biPF α tl := by simp [biPF]
      rw [hcons, map_add]
      constructor
      · refine Polynomial.natDegree_add_le_of_degree_le ?_ htl.1
        refine Polynomial.natDegree_mul_le.trans ?_
        simp only [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_pow]
        exact hhd.2
      · refine Polynomial.natDegree_add_le_of_degree_le ?_ htl.2
        have hswap : Polynomial.Bivariate.swap
            (Polynomial.C (Polynomial.C (Polynomial.aeval α (polF hd.1)) * Polynomial.X ^ hd.2.1) *
             Polynomial.X ^ hd.2.2) =
            (Polynomial.C (Polynomial.C (Polynomial.aeval α (polF hd.1))) *
              Polynomial.X ^ hd.2.1) * (Polynomial.C Polynomial.X) ^ hd.2.2 := by
          rw [Polynomial.C_mul, Polynomial.C_pow, map_mul, map_mul, map_pow, map_pow,
            Polynomial.Bivariate.swap_C_C, Polynomial.Bivariate.swap_X, Polynomial.Bivariate.swap_Y]
        rw [hswap]
        refine Polynomial.natDegree_mul_le.trans ?_
        have h1 : (Polynomial.C (Polynomial.C (Polynomial.aeval α (polF hd.1))) *
            (Polynomial.X : Polynomial (Polynomial Ω)) ^ hd.2.1).natDegree ≤ hd.2.1 := by
          refine Polynomial.natDegree_mul_le.trans ?_
          simp only [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_pow]
          exact le_rfl
        have h2 : ((Polynomial.C (Polynomial.X : Polynomial Ω)) ^ hd.2.2).natDegree = 0 := by
          rw [← map_pow, Polynomial.natDegree_C]
        omega
  exact hgen pf hle

private lemma luroth_normalize {Ω : Type} [Field Ω] [Algebra ℚ Ω]
    (α : Ω) (pf : PFType)
    (hpar : ∃ x y : RatFunc Ω, MvPolynomial.aeval ![x, y] (evalPF α pf) = 0 ∧
      ¬ (IsAlgebraic Ω x ∧ IsAlgebraic Ω y)) :
    ∃ x y : RatFunc Ω,
      Polynomial.aevalAeval x y (biPF α pf) = 0 ∧
      ¬ (IsAlgebraic Ω x ∧ IsAlgebraic Ω y) ∧
      ∀ L : IntermediateField Ω (RatFunc Ω), x ∈ L → y ∈ L → L = ⊤ := by
  rcases hpar with ⟨a, b, hz, hv⟩
  let E := IntermediateField.adjoin Ω ({a, b} : Set (RatFunc Ω))
  have ha : a ∈ E := IntermediateField.subset_adjoin Ω _ (by simp)
  have hb : b ∈ E := IntermediateField.subset_adjoin Ω _ (by simp)
  have hn : E ≠ ⊥ := by
    intro he
    rw [he] at ha hb
    obtain ⟨i, hi⟩ := IntermediateField.mem_bot.mp ha
    obtain ⟨j, hj⟩ := IntermediateField.mem_bot.mp hb
    exact hv ⟨hi ▸ isAlgebraic_algebraMap i, hj ▸ isAlgebraic_algebraMap j⟩
  let e := RatFunc.Luroth.algEquiv hn
  let g : RatFunc Ω →ₐ[Ω] RatFunc Ω := E.val.comp e.toAlgHom
  let x := e.symm ⟨a, ha⟩
  let y := e.symm ⟨b, hb⟩
  have hx : g x = a := by
    change (e (e.symm ⟨a, ha⟩)).val = a
    rw [e.apply_symm_apply]
  have hy : g y = b := by
    change (e (e.symm ⟨b, hb⟩)).val = b
    rw [e.apply_symm_apply]
  refine ⟨x, y, ?_, ?_, ?_⟩
  · refine g.injective (show g (Polynomial.aevalAeval x y (biPF α pf)) = g 0 from ?_)
    rw [← rel_move, hx, hy, aevalAeval_biPF, map_zero]
    exact hz
  · intro ⟨u, v⟩
    apply hv
    rw [← hx, ← hy, isAlgebraic_algHom_iff g g.injective, isAlgebraic_algHom_iff g g.injective]
    exact ⟨u, v⟩
  · intro L h₁ h₂
    have hle : E ≤ IntermediateField.map g L := by
      apply IntermediateField.adjoin_le_iff.mpr
      rintro _ (rfl | rfl)
      · exact L.mem_map.mpr ⟨x, h₁, hx⟩
      · exact L.mem_map.mpr ⟨y, h₂, hy⟩
    apply top_unique
    intro z _
    have hgz : g z ∈ E := (e z).property
    obtain ⟨w, hw, he⟩ := L.mem_map.mp (hle hgz)
    exact g.injective he ▸ hw

private lemma exists_eval_ne_zero {Ω : Type} [Field Ω] [CharZero Ω]
    (q : Polynomial Ω) (hq : q ≠ 0) : ∃ u : Ω, q.eval u ≠ 0 := by
  have hfin : {u : Ω | q.eval u = 0}.Finite := by
    have hsub : {u : Ω | q.eval u = 0} ⊆ (q.roots.toFinset : Set Ω) := by
      intro u hu
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq, Polynomial.IsRoot]
      exact hu
    exact (q.roots.toFinset.finite_toSet).subset hsub
  obtain ⟨u, hu⟩ := (Set.infinite_univ.sdiff hfin).nonempty
  exact ⟨u, hu.2⟩

private lemma map_eval_poly {R S : Type*} [CommRing R] [CommRing S]
    (σ : R →+* S) (P : Polynomial R) (t : R) :
    σ (P.eval t) = (P.map σ).eval (σ t) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval_add, map_add, Polynomial.map_add, Polynomial.eval_add, hp, hq]
  | monomial n a => rw [Polynomial.eval_monomial, map_mul, map_pow, Polynomial.map_monomial, Polynomial.eval_monomial]

private lemma cond_transport {Ω : Type} [CommRing Ω] (σ : Ω →+* Ω)
    (px dx py dy : Polynomial Ω) (v1 v2 v3 v4 v5 v6 : Ω)
    (h : v6 * (dx.eval v1 * (dy.eval v2 *
      ((px.eval v1 * dx.eval v3 + -(px.eval v3 * dx.eval v1)) +
       v5 * (py.eval v2 * dy.eval v4 + -(py.eval v4 * dy.eval v2))))) = 1) :
    σ v6 * ((dx.map σ).eval (σ v1) * ((dy.map σ).eval (σ v2) *
      (((px.map σ).eval (σ v1) * (dx.map σ).eval (σ v3) + -((px.map σ).eval (σ v3) * (dx.map σ).eval (σ v1))) +
       σ v5 * ((py.map σ).eval (σ v2) * (dy.map σ).eval (σ v4) + -((py.map σ).eval (σ v4) * (dy.map σ).eval (σ v2)))))) = 1 := by
  have h1 := congrArg σ h
  simp only [map_mul, map_add, map_neg, map_one, map_eval_poly] at h1
  exact h1

private lemma list_sum_mul {R : Type*} [Semiring R] (l : List R) (a : R) :
    l.sum * a = (l.map (fun x => x * a)).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih => simp [add_mul, ih]

private lemma ratFunc_map_C {Ω : Type*} [Field Ω] (c : Ω) :
    algebraMap (Polynomial Ω) (RatFunc Ω) (Polynomial.C c) = algebraMap Ω (RatFunc Ω) c := by
  rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]

private lemma gap_eq_zero_of_const {Ω : Type*} [CommRing Ω]
    (P Q : Polynomial Ω) (c a b : Ω) (h : P = Polynomial.C c * Q) :
    P.eval a * Q.eval b + -(P.eval b * Q.eval a) = 0 := by
  rw [h]; simp only [Polynomial.eval_mul, Polynomial.eval_C]; ring

private lemma cond_contradiction {Ω : Type*} [CommRing Ω] [Nontrivial Ω]
    (px dx py dy : Polynomial Ω) (v1 v2 v3 v4 v5 v6 cx cy : Ω)
    (hcx : px = Polynomial.C cx * dx) (hcy : py = Polynomial.C cy * dy)
    (h : v6 * (dx.eval v1 * (dy.eval v2 *
      ((px.eval v1 * dx.eval v3 + -(px.eval v3 * dx.eval v1)) +
       v5 * (py.eval v2 * dy.eval v4 + -(py.eval v4 * dy.eval v2))))) = 1) : False := by
  rw [gap_eq_zero_of_const px dx cx v1 v3 hcx, gap_eq_zero_of_const py dy cy v2 v4 hcy,
    mul_zero, zero_add, mul_zero, mul_zero, mul_zero] at h
  exact zero_ne_one h

private lemma exists_nonconst_point {Ω : Type} [Field Ω] [CharZero Ω]
    (x : RatFunc Ω) (hna : ¬ IsAlgebraic Ω x) (u : Ω) (hu : x.denom.eval u ≠ 0) :
    ∃ w : Ω, x.num.eval u * x.denom.eval w + -(x.num.eval w * x.denom.eval u) ≠ 0 := by
  set P := x.num
  set Q := x.denom
  have hx_div : x = algebraMap (Polynomial Ω) (RatFunc Ω) P / algebraMap (Polynomial Ω) (RatFunc Ω) Q :=
    (RatFunc.num_div_denom x).symm
  let g : Polynomial Ω := Polynomial.C (P.eval u) * Q - Polynomial.C (Q.eval u) * P
  have hg_ne : g ≠ 0 := by
    intro h0
    apply hna
    have heq : Polynomial.C (P.eval u) * Q = Polynomial.C (Q.eval u) * P := sub_eq_zero.mp h0
    have heq_rf := congrArg (algebraMap (Polynomial Ω) (RatFunc Ω)) heq
    simp only [map_mul, ratFunc_map_C] at heq_rf
    have hdx_rf : algebraMap (Polynomial Ω) (RatFunc Ω) Q ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Ω) (RatFunc Ω))).mpr (RatFunc.denom_ne_zero x)
    have hdu_rf : algebraMap Ω (RatFunc Ω) (Q.eval u) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap Ω (RatFunc Ω)).injective).mpr hu
    have hx_eq : x = algebraMap Ω (RatFunc Ω) (P.eval u / Q.eval u) := by
      rw [hx_div, div_eq_iff hdx_rf, map_div₀]
      apply mul_left_cancel₀ hdu_rf
      rw [← heq_rf]
      field_simp [hdu_rf]
    rw [hx_eq]
    exact isAlgebraic_algebraMap _
  obtain ⟨w, hw⟩ := exists_eval_ne_zero g hg_ne
  refine ⟨w, ?_⟩
  have hgw : g.eval w = P.eval u * Q.eval w - Q.eval u * P.eval w := by
    simp [g, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
  rw [hgw] at hw
  intro h0; apply hw; linear_combination h0

private lemma alg_const_of_isAlgebraic {Ω : Type*} [Field Ω] [IsAlgClosed Ω]
    (P Q : Polynomial Ω) (hQ : Q ≠ 0)
    (halg : IsAlgebraic Ω (algebraMap (Polynomial Ω) (RatFunc Ω) P / algebraMap (Polynomial Ω) (RatFunc Ω) Q)) :
    ∃ c0 : Ω, P = Polynomial.C c0 * Q := by
  have hm := mem_algebraicClosure_iff.mpr halg
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic
    (algebraicClosure Ω (RatFunc Ω))] at hm
  obtain ⟨c0, hc0⟩ := IntermediateField.mem_bot.mp hm
  refine ⟨c0, ?_⟩
  have hQrf : algebraMap (Polynomial Ω) (RatFunc Ω) Q ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Ω) (RatFunc Ω))).mpr hQ
  have heq_rf : algebraMap (Polynomial Ω) (RatFunc Ω) P =
      algebraMap (Polynomial Ω) (RatFunc Ω) (Polynomial.C c0 * Q) := by
    rw [map_mul, ratFunc_map_C, hc0, div_mul_cancel₀ _ hQrf]
  exact IsFractionRing.injective (Polynomial Ω) (RatFunc Ω) heq_rf

private lemma clear_sum_transport {Ω : Type} [Field Ω] [Algebra ℚ Ω]
    (σ : Ω →+* Ω) (hσQ : ∀ q : ℚ, σ (algebraMap ℚ Ω q) = algebraMap ℚ Ω q)
    (α' α : Ω) (hσα : σ α' = α) (pf : PFType) (D : ℕ)
    (px dx py dy : Polynomial Ω)
    (hclear : (pf.map (fun t =>
      Polynomial.C (Polynomial.aeval α' (polF t.1)) *
      (px ^ t.2.1 * dx ^ (D - t.2.1) * (py ^ t.2.2 * dy ^ (D - t.2.2))))).sum = 0) :
    (pf.map (fun t =>
      Polynomial.C (Polynomial.aeval α (polF t.1)) *
      ((px.map σ) ^ t.2.1 * (dx.map σ) ^ (D - t.2.1) *
       ((py.map σ) ^ t.2.2 * (dy.map σ) ^ (D - t.2.2))))).sum = 0 := by
  have hm := congrArg (Polynomial.mapRingHom σ) hclear
  rw [map_zero, map_list_sum, List.map_map] at hm
  rw [← hm]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_def, Polynomial.coe_mapRingHom, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_C]
  have hhom : σ.comp (algebraMap ℚ Ω) = algebraMap ℚ Ω := RingHom.ext hσQ
  have hcoeff : σ (Polynomial.aeval α' (polF t.1)) = Polynomial.aeval α (polF t.1) := by
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂, hhom, hσα]
  rw [hcoeff]

private lemma evalPF_zero_of_clear_sum {Ω : Type} [Field Ω] [Algebra ℚ Ω]
    (α : Ω) (pf : PFType) (D : ℕ) (hdeg_le : ∀ t ∈ pf, t.2.1 ≤ D ∧ t.2.2 ≤ D)
    (px dx py dy : Polynomial Ω) (hdx_ne : dx ≠ 0) (hdy_ne : dy ≠ 0)
    (hclear : (pf.map (fun t =>
      Polynomial.C (Polynomial.aeval α (polF t.1)) *
      (px ^ t.2.1 * dx ^ (D - t.2.1) * (py ^ t.2.2 * dy ^ (D - t.2.2))))).sum = 0) :
    MvPolynomial.aeval
      ![algebraMap (Polynomial Ω) (RatFunc Ω) px / algebraMap (Polynomial Ω) (RatFunc Ω) dx,
        algebraMap (Polynomial Ω) (RatFunc Ω) py / algebraMap (Polynomial Ω) (RatFunc Ω) dy]
      (evalPF α pf) = 0 := by
  have hdx_rf : algebraMap (Polynomial Ω) (RatFunc Ω) dx ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Ω) (RatFunc Ω))).mpr hdx_ne
  have hdy_rf : algebraMap (Polynomial Ω) (RatFunc Ω) dy ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Ω) (RatFunc Ω))).mpr hdy_ne
  have hrf := congrArg (algebraMap (Polynomial Ω) (RatFunc Ω)) hclear
  rw [map_zero, map_list_sum, List.map_map] at hrf
  have hdenom_ne : (algebraMap (Polynomial Ω) (RatFunc Ω) dx) ^ D *
      (algebraMap (Polynomial Ω) (RatFunc Ω) dy) ^ D ≠ 0 :=
    mul_ne_zero (pow_ne_zero D hdx_rf) (pow_ne_zero D hdy_rf)
  apply mul_right_cancel₀ hdenom_ne
  rw [zero_mul, ← hrf]
  unfold evalPF
  rw [map_list_sum, List.map_map, list_sum_mul, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t ht
  have htd := hdeg_le t ht
  simp only [Function.comp_def, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [ratFunc_map_C, div_pow, div_pow]
  have hpowx : (algebraMap (Polynomial Ω) (RatFunc Ω) dx) ^ D =
      (algebraMap (Polynomial Ω) (RatFunc Ω) dx) ^ t.2.1 *
      (algebraMap (Polynomial Ω) (RatFunc Ω) dx) ^ (D - t.2.1) := by
    rw [← pow_add, Nat.add_sub_cancel' htd.1]
  have hpowy : (algebraMap (Polynomial Ω) (RatFunc Ω) dy) ^ D =
      (algebraMap (Polynomial Ω) (RatFunc Ω) dy) ^ t.2.2 *
      (algebraMap (Polynomial Ω) (RatFunc Ω) dy) ^ (D - t.2.2) := by
    rw [← pow_add, Nat.add_sub_cancel' htd.2]
  rw [hpowx, hpowy]
  field_simp [hdx_rf, hdy_rf]

private lemma clear_sum_zero_of_evalPF {Ω : Type} [Field Ω] [Algebra ℚ Ω]
    (α : Ω) (pf : PFType) (D : ℕ) (hdeg_le : ∀ t ∈ pf, t.2.1 ≤ D ∧ t.2.2 ≤ D)
    (x y : RatFunc Ω) (hxy : MvPolynomial.aeval ![x, y] (evalPF α pf) = 0) :
    (pf.map (fun t =>
      Polynomial.C (Polynomial.aeval α (polF t.1)) *
      (x.num ^ t.2.1 * x.denom ^ (D - t.2.1) * (y.num ^ t.2.2 * y.denom ^ (D - t.2.2))))).sum = 0 := by
  set px := x.num
  set dx := x.denom
  set py := y.num
  set dy := y.denom
  have hx_div : x = algebraMap (Polynomial Ω) (RatFunc Ω) px / algebraMap (Polynomial Ω) (RatFunc Ω) dx :=
    (RatFunc.num_div_denom x).symm
  have hy_div : y = algebraMap (Polynomial Ω) (RatFunc Ω) py / algebraMap (Polynomial Ω) (RatFunc Ω) dy :=
    (RatFunc.num_div_denom y).symm
  have hdx_rf : algebraMap (Polynomial Ω) (RatFunc Ω) dx ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Ω) (RatFunc Ω))).mpr (RatFunc.denom_ne_zero x)
  have hdy_rf : algebraMap (Polynomial Ω) (RatFunc Ω) dy ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Ω) (RatFunc Ω))).mpr (RatFunc.denom_ne_zero y)
  apply IsFractionRing.injective (Polynomial Ω) (RatFunc Ω)
  rw [map_zero, map_list_sum, List.map_map]
  have hmul0 : MvPolynomial.aeval ![x, y] (evalPF α pf) *
      ((algebraMap (Polynomial Ω) (RatFunc Ω) dx) ^ D *
       (algebraMap (Polynomial Ω) (RatFunc Ω) dy) ^ D) = 0 := by
    rw [hxy, zero_mul]
  rw [← hmul0]
  unfold evalPF
  rw [map_list_sum, List.map_map, list_sum_mul, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t ht
  have htd := hdeg_le t ht
  simp only [Function.comp_def, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [ratFunc_map_C, hx_div, hy_div, div_pow, div_pow]
  have hpowx : (algebraMap (Polynomial Ω) (RatFunc Ω) dx) ^ D =
      (algebraMap (Polynomial Ω) (RatFunc Ω) dx) ^ t.2.1 *
      (algebraMap (Polynomial Ω) (RatFunc Ω) dx) ^ (D - t.2.1) := by
    rw [← pow_add, Nat.add_sub_cancel' htd.1]
  have hpowy : (algebraMap (Polynomial Ω) (RatFunc Ω) dy) ^ D =
      (algebraMap (Polynomial Ω) (RatFunc Ω) dy) ^ t.2.2 *
      (algebraMap (Polynomial Ω) (RatFunc Ω) dy) ^ (D - t.2.2) := by
    rw [← pow_add, Nat.add_sub_cancel' htd.2]
  rw [hpowx, hpowy]
  field_simp [hdx_rf, hdy_rf]

private lemma aeval_condEq {Ω : Type} [CommRing Ω] [Algebra ℚ Ω] (val : ℕ → Ω) (D : ℕ) :
    MvPolynomial.aeval val (toMvPoly (condEq D)) =
      val 6 * ((toTPoly val (dxTP D)).eval (val 1) * ((toTPoly val (dyTP D)).eval (val 2) *
        (((toTPoly val (pxTP D)).eval (val 1) * (toTPoly val (dxTP D)).eval (val 3) +
          -((toTPoly val (pxTP D)).eval (val 3) * (toTPoly val (dxTP D)).eval (val 1))) +
         val 5 * ((toTPoly val (pyTP D)).eval (val 2) * (toTPoly val (dyTP D)).eval (val 4) +
          -((toTPoly val (pyTP D)).eval (val 4) * (toTPoly val (dyTP D)).eval (val 2)))))) + -1 := by
  unfold condEq
  simp only [toMvPoly_add, toMvPoly_mul, toMvPoly_neg, toMvPoly_one, toMvPoly_var,
    map_add, map_mul, map_neg, map_one, MvPolynomial.aeval_X, aeval_toMvPoly_evalTP]

/-! ## Section 7: Equivalence between hasSol (ratSys) and Par -/

private lemma ratSys_mp {K : Type} [Field K] [NumberField K]
    (a : K) (l : AType) (hmin : minpoly ℚ a = polQ l) (p : PType)
    (hsol : hasSol (AlgebraicClosure K) (ratSys (convA l) (convP p))) :
    ∃ x y : RatFunc (AlgebraicClosure K),
      MvPolynomial.aeval ![x, y] (evalPF (algebraMap K (AlgebraicClosure K) a) (convP p)) = 0 ∧
      ¬ (IsAlgebraic (AlgebraicClosure K) x ∧ IsAlgebraic (AlgebraicClosure K) y) := by
  let Ω := AlgebraicClosure K
  let α : Ω := algebraMap K Ω a
  let lf := convA l
  let pf := convP p
  let D := maxDeg pf
  have hdeg_le := maxDeg_le pf
  rcases hsol with ⟨val, hval⟩
  have hroot' : Polynomial.aeval (val 0) (polF lf) = 0 := by
    have h0 := hval (spOfListF lf) (by simp [ratSys, lf])
    rwa [aeval_toMvPoly_spOfListF] at h0
  have hcond := hval (condEq D) (by simp [ratSys, pf, D])
  have hclear : toTPoly val (clearedPoly pf D) = 0 :=
    (toTPoly_eq_zero_iff val _).mpr (fun e he => hval e (by simp [ratSys, pf, D, he]))
  let px := toTPoly val (pxTP D)
  let dx := toTPoly val (dxTP D)
  let py := toTPoly val (pyTP D)
  let dy := toTPoly val (dyTP D)
  have hcond_eq : val 6 * (dx.eval (val 1) * (dy.eval (val 2) *
      ((px.eval (val 1) * dx.eval (val 3) + -(px.eval (val 3) * dx.eval (val 1))) +
       val 5 * (py.eval (val 2) * dy.eval (val 4) + -(py.eval (val 4) * dy.eval (val 2)))))) = 1 := by
    rw [aeval_condEq, add_neg_eq_zero] at hcond
    exact hcond
  have hroot'_Q : Polynomial.aeval (val 0) (polQ l) = 0 := by rwa [← polF_convA]
  obtain ⟨σ, hσQ, hσα⟩ := exists_root_transport a l hmin (val 0) hroot'_Q
  let px' := px.map σ
  let dx' := dx.map σ
  let py' := py.map σ
  let dy' := dy.map σ
  have hcond' : σ (val 6) * (dx'.eval (σ (val 1)) * (dy'.eval (σ (val 2)) *
      ((px'.eval (σ (val 1)) * dx'.eval (σ (val 3)) + -(px'.eval (σ (val 3)) * dx'.eval (σ (val 1)))) +
       σ (val 5) * (py'.eval (σ (val 2)) * dy'.eval (σ (val 4)) + -(py'.eval (σ (val 4)) * dy'.eval (σ (val 2))))))) = 1 :=
    cond_transport σ px dx py dy (val 1) (val 2) (val 3) (val 4) (val 5) (val 6) hcond_eq
  have hdx'_ne : dx' ≠ 0 := by
    intro hz
    rw [hz, Polynomial.eval_zero, zero_mul, mul_zero] at hcond'
    exact zero_ne_one hcond'
  have hdy'_ne : dy' ≠ 0 := by
    intro hz
    rw [hz, Polynomial.eval_zero, zero_mul, mul_zero, mul_zero] at hcond'
    exact zero_ne_one hcond'
  let x : RatFunc Ω := algebraMap (Polynomial Ω) (RatFunc Ω) px' / algebraMap (Polynomial Ω) (RatFunc Ω) dx'
  let y : RatFunc Ω := algebraMap (Polynomial Ω) (RatFunc Ω) py' / algebraMap (Polynomial Ω) (RatFunc Ω) dy'
  refine ⟨x, y, ?_, ?_⟩
  · rw [toTPoly_clearedPoly] at hclear
    have hclear_map := clear_sum_transport σ hσQ (val 0) α hσα pf D px dx py dy hclear
    exact evalPF_zero_of_clear_sum α pf D hdeg_le px' dx' py' dy' hdx'_ne hdy'_ne hclear_map
  · rintro ⟨hx_alg, hy_alg⟩
    obtain ⟨cx, hcx⟩ := alg_const_of_isAlgebraic px' dx' hdx'_ne hx_alg
    obtain ⟨cy, hcy⟩ := alg_const_of_isAlgebraic py' dy' hdy'_ne hy_alg
    exact cond_contradiction px' dx' py' dy' (σ (val 1)) (σ (val 2)) (σ (val 3)) (σ (val 4))
      (σ (val 5)) (σ (val 6)) cx cy hcx hcy hcond'

private lemma toTPoly_varBlock {Ω : Type} [CommRing Ω] [Algebra ℚ Ω]
    (val : ℕ → Ω) (D : ℕ) (idx : ℕ → ℕ) (P : Polynomial Ω)
    (hdeg : P.natDegree ≤ D) (hval : ∀ k < D + 1, val (idx k) = P.coeff k) :
    toTPoly val ((List.range (D + 1)).map (fun k => spVar (idx k))) = P := by
  ext k
  rw [toTPoly_coeff]
  by_cases hk : k < D + 1
  · have hgd : ((List.range (D + 1)).map (fun i => spVar (idx i))).getD k [] = spVar (idx k) := by
      simp [List.getD_eq_getElem?_getD, hk]
    rw [hgd, toMvPoly_var, MvPolynomial.aeval_X, hval k hk]
  · have hL : ((List.range (D + 1)).map (fun i => spVar (idx i))).length ≤ k := by
      simp only [List.length_map, List.length_range]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hL, Option.getD_none, toMvPoly_nil, map_zero]
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

private noncomputable def mkRatVal {Ω : Type} [CommRing Ω]
    (D : ℕ) (α u v w z c inv : Ω) (px dx py dy : Polynomial Ω) : ℕ → Ω
  | 0 => α
  | 1 => u
  | 2 => v
  | 3 => w
  | 4 => z
  | 5 => c
  | 6 => inv
  | n + 7 =>
    if n < D + 1 then px.coeff n
    else if n < 2 * (D + 1) then dx.coeff (n - (D + 1))
    else if n < 3 * (D + 1) then py.coeff (n - 2 * (D + 1))
    else if n < 4 * (D + 1) then dy.coeff (n - 3 * (D + 1))
    else 0

private lemma mkRatVal_px {Ω : Type} [CommRing Ω] [Algebra ℚ Ω]
    (D : ℕ) (α u v w z c inv : Ω) (px dx py dy : Polynomial Ω) (hdeg : px.natDegree ≤ D) :
    toTPoly (mkRatVal D α u v w z c inv px dx py dy) (pxTP D) = px := by
  refine toTPoly_varBlock _ D pxIdx px hdeg fun k hk => ?_
  rw [show pxIdx k = k + 7 by unfold pxIdx; omega]
  simp only [mkRatVal]
  rw [if_pos hk]

private lemma mkRatVal_dx {Ω : Type} [CommRing Ω] [Algebra ℚ Ω]
    (D : ℕ) (α u v w z c inv : Ω) (px dx py dy : Polynomial Ω) (hdeg : dx.natDegree ≤ D) :
    toTPoly (mkRatVal D α u v w z c inv px dx py dy) (dxTP D) = dx := by
  refine toTPoly_varBlock _ D (dxIdx D) dx hdeg fun k hk => ?_
  rw [show dxIdx D k = (D + 1 + k) + 7 by unfold dxIdx; omega]
  simp only [mkRatVal]
  rw [if_neg (by omega), if_pos (by omega)]
  congr 1; omega

private lemma mkRatVal_py {Ω : Type} [CommRing Ω] [Algebra ℚ Ω]
    (D : ℕ) (α u v w z c inv : Ω) (px dx py dy : Polynomial Ω) (hdeg : py.natDegree ≤ D) :
    toTPoly (mkRatVal D α u v w z c inv px dx py dy) (pyTP D) = py := by
  refine toTPoly_varBlock _ D (pyIdx D) py hdeg fun k hk => ?_
  rw [show pyIdx D k = (2 * (D + 1) + k) + 7 by unfold pyIdx; omega]
  simp only [mkRatVal]
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  congr 1; omega

private lemma mkRatVal_dy {Ω : Type} [CommRing Ω] [Algebra ℚ Ω]
    (D : ℕ) (α u v w z c inv : Ω) (px dx py dy : Polynomial Ω) (hdeg : dy.natDegree ≤ D) :
    toTPoly (mkRatVal D α u v w z c inv px dx py dy) (dyTP D) = dy := by
  refine toTPoly_varBlock _ D (dyIdx D) dy hdeg fun k hk => ?_
  rw [show dyIdx D k = (3 * (D + 1) + k) + 7 by unfold dyIdx; omega]
  simp only [mkRatVal]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  congr 1; omega

private lemma ratSys_mpr {K : Type} [Field K] [NumberField K]
    (a : K) (l : AType) (hmin : minpoly ℚ a = polQ l) (p : PType)
    (habs : Irreducible (evalPF (algebraMap K (AlgebraicClosure K) a) (convP p)))
    (hpar : ∃ x y : RatFunc (AlgebraicClosure K),
      MvPolynomial.aeval ![x, y] (evalPF (algebraMap K (AlgebraicClosure K) a) (convP p)) = 0 ∧
      ¬ (IsAlgebraic (AlgebraicClosure K) x ∧ IsAlgebraic (AlgebraicClosure K) y)) :
    hasSol (AlgebraicClosure K) (ratSys (convA l) (convP p)) := by
  let Ω := AlgebraicClosure K
  let α : Ω := algebraMap K Ω a
  let pf := convP p
  let D := maxDeg pf
  have hdeg_le := maxDeg_le pf
  obtain ⟨x, y, hxy_bi, hxy_nc, hxy_gen⟩ := luroth_normalize α pf hpar
  have hbi_ne : biPF α pf ≠ 0 := by
    intro h0
    exact habs.ne_zero (by rw [← equivMvPolynomial_biPF α pf, h0, map_zero])
  have hbi_deg := biPF_deg_le α pf
  have hx_deg : max x.num.natDegree x.denom.natDegree ≤ D :=
    (coord_deg_bound x y hxy_gen (biPF α pf) hbi_ne hxy_bi).trans hbi_deg.1
  have hy_deg : max y.num.natDegree y.denom.natDegree ≤ D :=
    (coord_deg_bound y x (fun L h1 h2 => hxy_gen L h2 h1)
      (Polynomial.Bivariate.swap (biPF α pf))
      (mt (map_eq_zero_iff _ Polynomial.Bivariate.swap.injective).mp hbi_ne)
      ((Polynomial.Bivariate.aevalAeval_swap y x _).trans hxy_bi)).trans hbi_deg.2
  let px := x.num
  let dx := x.denom
  let py := y.num
  let dy := y.denom
  have hpx_deg : px.natDegree ≤ D := le_trans (le_max_left _ _) hx_deg
  have hdx_deg : dx.natDegree ≤ D := le_trans (le_max_right _ _) hx_deg
  have hpy_deg : py.natDegree ≤ D := le_trans (le_max_left _ _) hy_deg
  have hdy_deg : dy.natDegree ≤ D := le_trans (le_max_right _ _) hy_deg
  have hdx_ne : dx ≠ 0 := RatFunc.denom_ne_zero x
  have hdy_ne : dy ≠ 0 := RatFunc.denom_ne_zero y
  obtain ⟨u, hu⟩ := exists_eval_ne_zero dx hdx_ne
  obtain ⟨v, hv⟩ := exists_eval_ne_zero dy hdy_ne
  have hpoints : ∃ w z c : Ω,
      dx.eval u * (dy.eval v *
        ((px.eval u * dx.eval w + -(px.eval w * dx.eval u)) +
         c * (py.eval v * dy.eval z + -(py.eval z * dy.eval v)))) ≠ 0 := by
    by_cases hx_alg : IsAlgebraic Ω x
    · have hy_na : ¬ IsAlgebraic Ω y := fun hy_alg => hxy_nc ⟨hx_alg, hy_alg⟩
      obtain ⟨z, hgz⟩ := exists_nonconst_point y hy_na v hv
      refine ⟨u, z, 1, ?_⟩
      have hgx0 : px.eval u * dx.eval u + -(px.eval u * dx.eval u) = 0 := add_neg_cancel _
      rw [hgx0, zero_add, one_mul]
      exact mul_ne_zero hu (mul_ne_zero hv hgz)
    · obtain ⟨w, hgw⟩ := exists_nonconst_point x hx_alg u hu
      refine ⟨w, v, 0, ?_⟩
      rw [zero_mul, add_zero]
      exact mul_ne_zero hu (mul_ne_zero hv hgw)
  rcases hpoints with ⟨w, z, c, hprod_ne⟩
  let prodVal := dx.eval u * (dy.eval v *
    ((px.eval u * dx.eval w + -(px.eval w * dx.eval u)) +
     c * (py.eval v * dy.eval z + -(py.eval z * dy.eval v))))
  let val : ℕ → Ω := mkRatVal D α u v w z c prodVal⁻¹ px dx py dy
  have hpx_eq : toTPoly val (pxTP D) = px := mkRatVal_px D α u v w z c prodVal⁻¹ px dx py dy hpx_deg
  have hdx_eq : toTPoly val (dxTP D) = dx := mkRatVal_dx D α u v w z c prodVal⁻¹ px dx py dy hdx_deg
  have hpy_eq : toTPoly val (pyTP D) = py := mkRatVal_py D α u v w z c prodVal⁻¹ px dx py dy hpy_deg
  have hdy_eq : toTPoly val (dyTP D) = dy := mkRatVal_dy D α u v w z c prodVal⁻¹ px dx py dy hdy_deg
  have hv0 : val 0 = α := rfl
  have hv1 : val 1 = u := rfl
  have hv2 : val 2 = v := rfl
  have hv3 : val 3 = w := rfl
  have hv4 : val 4 = z := rfl
  have hv5 : val 5 = c := rfl
  have hv6 : val 6 = prodVal⁻¹ := rfl
  refine ⟨val, fun e he => ?_⟩
  simp only [ratSys, List.mem_cons] at he
  rcases he with rfl | rfl | hmem
  · rw [aeval_toMvPoly_spOfListF, hv0, polF_convA]
    have h1 : Polynomial.aeval α (polQ l) = algebraMap K Ω (Polynomial.aeval a (polQ l)) :=
      Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℚ K Ω) a (polQ l)
    rw [h1, ← hmin, minpoly.aeval, map_zero]
  · rw [aeval_condEq, show maxDeg pf = D from rfl, hpx_eq, hdx_eq, hpy_eq, hdy_eq,
      hv1, hv2, hv3, hv4, hv5, hv6]
    change prodVal⁻¹ * prodVal + -1 = 0
    rw [inv_mul_cancel₀ hprod_ne, add_neg_cancel]
  · refine (toTPoly_eq_zero_iff val _).mp ?_ e hmem
    rw [toTPoly_clearedPoly, show maxDeg pf = D from rfl, hpx_eq, hdx_eq, hpy_eq, hdy_eq, hv0]
    exact clear_sum_zero_of_evalPF α pf D hdeg_le x y (by rwa [← aevalAeval_biPF])

private lemma hasSol_ratSys_iff_Par {K : Type} [Field K] [NumberField K]
    (a : K) (l : AType) (hmin : minpoly ℚ a = polQ l) (p : PType)
    (habs : Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (evalPF a (convP p)))) :
    hasSol (AlgebraicClosure K) (ratSys (convA l) (convP p)) ↔
      ∃ x y : RatFunc (AlgebraicClosure K),
        MvPolynomial.aeval ![x, y]
          (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (evalPF a (convP p))) = 0 ∧
        ¬ (IsAlgebraic (AlgebraicClosure K) x ∧ IsAlgebraic (AlgebraicClosure K) y) := by
  have hmap : MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (evalPF a (convP p)) =
      evalPF (algebraMap K (AlgebraicClosure K) a) (convP p) :=
    map_evalPF (algebraMap K (AlgebraicClosure K)) (fun _ => rfl) a (convP p)
  rw [hmap] at habs ⊢
  exact ⟨ratSys_mp a l hmin p, ratSys_mpr a l hmin p habs⟩

/-! ## Section 8: Partrec search assembly -/

set_option synthInstance.maxSize 2048 in
private lemma partrec_search :
    ∃ f : AType × PType →. Bool, Partrec f ∧
      ∀ u, (∃ c : Cert, verify u c = true) →
        ∃ c : Cert, c.1 ∈ f u ∧ verify u c = true := by
  let decC : ℕ → Cert := fun n => (Encodable.decode (α := Cert) n).getD default
  have hdec : Computable decC := (Primrec.option_getD_default.comp Primrec.decode).to_comp
  have htest : Computable₂ (fun u n => verify u (decC n)) :=
    (computable_verify.comp Computable.fst (hdec.comp Computable.snd)).to₂
  let s : AType × PType →. Cert := fun u => (Nat.rfind (fun n => verify u (decC n))).map decC
  have hs : Partrec s := (Partrec.rfind htest.partrec₂).map (hdec.comp Computable.snd).to₂
  let f : AType × PType →. Bool := fun u => (s u).map Prod.fst
  have hf : Partrec f := hs.map (Computable.fst.comp Computable.snd).to₂
  refine ⟨f, hf, ?_⟩
  rintro u ⟨c, hc⟩
  have hdec_enc : decC (Encodable.encode c) = c := by
    dsimp [decC]
    rw [Encodable.encodek]
    rfl
  have he : verify u (decC (Encodable.encode c)) = true := by
    rw [hdec_enc]; exact hc
  obtain ⟨n, hn, _⟩ := Nat.rfind_min' (p := fun n => verify u (decC n)) (m := Encodable.encode c) he
  have hspec : verify u (decC n) = true := (Part.mem_some_iff.mp (Nat.rfind_spec hn)).symm
  exact ⟨decC n, Part.mem_map Prod.fst (Part.mem_map decC hn), hspec⟩

lemma main_proof :
    ∃ f : AType × PType →. Bool, Partrec f ∧
      ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : AType),
        (minpoly ℚ a = polQ l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤) →
        ∀ p : PType,
          Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (evalPF a (convP p))) →
          ∃ b ∈ f (l, p),
            (b = true ↔
              ∃ x y : RatFunc (AlgebraicClosure K),
                MvPolynomial.aeval ![x, y]
                  (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (evalPF a (convP p))) = 0 ∧
                ¬ (IsAlgebraic (AlgebraicClosure K) x ∧ IsAlgebraic (AlgebraicClosure K) y)) := by
  obtain ⟨f, hf, hf_spec⟩ := partrec_search
  refine ⟨f, hf, ?_⟩
  intro K _ _ a l hval p habs
  let Ω := AlgebraicClosure K
  have : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.of_finite ℚ K
  have : Algebra.IsAlgebraic K Ω := AlgebraicClosure.isAlgebraic K
  have : Algebra.IsAlgebraic ℚ Ω := Algebra.IsAlgebraic.trans ℚ K Ω
  have hex : ∃ c : Cert, verify (l, p) c = true := by
    by_cases hsol : hasSol Ω (ratSys (convA l) (convP p))
    · obtain ⟨cz, hcz⟩ := checkHasZero_complete (K := K) _ hsol
      exact ⟨(true, cz, default), hcz⟩
    · obtain ⟨qs, hqs⟩ := checkNoZero_complete (Ω := Ω) _ hsol
      exact ⟨(false, default, qs), hqs⟩
  obtain ⟨c, hc_mem, hc_ok⟩ := hf_spec (l, p) hex
  refine ⟨c.1, hc_mem, ?_⟩
  rw [← hasSol_ratSys_iff_Par a l hval.1 p habs]
  cases hc1 : c.1 with
  | true =>
    simp only [true_iff]
    have hcz : checkHasZero (ratSys (convA l) (convP p)) c.2.1 = true := by
      simpa [verify, verifyF, hc1] using hc_ok
    exact checkHasZero_sound (Ω := Ω) _ _ hcz
  | false =>
    simp only [Bool.false_eq_true, false_iff]
    have hqs : checkNoZero (ratSys (convA l) (convP p)) c.2.2 = true := by
      simpa [verify, verifyF, hc1] using hc_ok
    exact checkNoZero_sound (Ω := Ω) _ _ hqs

end IntegralGeometricRationalityProof

theorem Conjectures.CenterManuscripts.IntegralGeometricRationality : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let H := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let h : MvPolynomial (Fin 2) K := (p.map (fun t => MvPolynomial.C (val a t.1) * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum; h; let Abs := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (H a p)); let Par := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let L := AlgebraicClosure K; let f := MvPolynomial.map (algebraMap K L) (H a p); ∃ x y : RatFunc L, MvPolynomial.aeval ![x,y] f = 0 ∧ ¬ (IsAlgebraic L x ∧ IsAlgebraic L y); ∃ f : A × P →. Bool, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, Abs a p → ∃ b ∈ f (l,p), (b = true ↔ Par a p)) := by
  classical
  dsimp only
  obtain ⟨f, hf, hspec⟩ := IntegralGeometricRationalityProof.main_proof
  refine ⟨f, hf, ?_⟩
  intro K _ _ a l hval p habs
  have hH_eq : (p.map (fun t => MvPolynomial.C (Polynomial.aeval a
      ((t.1.zipIdx.map (fun s => Polynomial.C s.1 * Polynomial.X ^ s.2 : ℚ × ℕ → Polynomial ℚ)).sum)) *
      MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum =
      IntegralGeometricRationalityAux.evalPF a (IntegralGeometricRationalityAux.convP p) :=
    (IntegralGeometricRationalityAux.evalPF_convP a p).symm
  rw [hH_eq] at habs ⊢
  exact hspec K a l hval p habs
