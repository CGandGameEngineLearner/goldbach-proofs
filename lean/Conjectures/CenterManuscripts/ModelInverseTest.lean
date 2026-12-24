import Mathlib
import Conjectures.CenterManuscripts.ModelInverseTest.Engine

namespace ModelInverseTestProof

open scoped Classical
open ModelInverseTestAux

abbrev K := AlgebraicClosure ℚ

private noncomputable def evK (l : PolyList) (u : K × K) : K :=
  MvPolynomial.aeval ![u.1, u.2] (polyZ l)

private def UK (l : PolyList) (p : MapTriple) : Set (K × K) :=
  {u : K × K | evK l u = 0 ∧ evK p.1 u ≠ 0}

private noncomputable def actK (p : MapTriple) (u : K × K) : K × K :=
  (evK p.2.1 u / evK p.1 u, evK p.2.2 u / evK p.1 u)

private def isoK (l w : PolyList) (p q : MapTriple) : Prop :=
  (UK l p).Nonempty ∧
  (UK w q).Nonempty ∧
  (∀ u ∈ UK l p, actK p u ∈ UK w q ∧ actK q (actK p u) = u) ∧
  (∀ u ∈ UK w q, actK q u ∈ UK l p ∧ actK p (actK q u) = u)

private def hasSol (eqs : List SPoly) : Prop :=
  ∃ x : ℕ → K, ∀ e ∈ eqs, MvPolynomial.aeval x (toMvPoly e) = 0

/-! ## Section 5: Nullstellensatz and general system certificates -/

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

private lemma checkNoZero_sound (eqs : List SPoly) (qs : CertNoZero)
    (hck : checkNoZero eqs qs = true) : ¬ hasSol eqs := by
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

private lemma checkNoZero_complete (eqs : List SPoly) (hno : ¬ hasSol eqs) :
    ∃ qs : CertNoZero, checkNoZero eqs qs = true := by
  let S : Finset (MvPolynomial ℕ ℚ) := (eqs.map toMvPoly).toFinset
  have htop : Ideal.span (S : Set (MvPolynomial ℕ ℚ)) = ⊤ := by
    by_contra hntop
    obtain ⟨x, hx⟩ := (weak_nullstellensatz (Ω := K) S).mp hntop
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

private lemma checkHasZero_sound (eqs : List SPoly) (cz : CertZero)
    (hck : checkHasZero eqs cz = true) : hasSol eqs := by
  rcases cz with ⟨⟨m, g⟩, ⟨As, Qs⟩⟩
  simp only [checkHasZero, Bool.and_eq_true, decide_eq_true_eq, fracIsZero_iff, fracVal_add,
    fracVal_neg, fracVal_one, add_neg_eq_zero, List.all_eq_true, List.mem_range, spEq_iff] at hck
  rcases hck with ⟨⟨⟨⟨hm1, hglen⟩, hglead⟩, hqlen⟩, hall⟩
  obtain ⟨hg_deg, hg_monic⟩ := polF_monic_of_cert g m hglen hglead
  have hg_pos : 0 < (Polynomial.map (algebraMap ℚ K) (polF g)).degree := by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap ℚ K).injective,
      Polynomial.degree_eq_natDegree hg_monic.ne_zero, hg_deg]
    exact WithBot.coe_pos.mpr hm1
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_root (Polynomial.map (algebraMap ℚ K) (polF g)) (ne_of_gt hg_pos)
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

private lemma checkHasZero_complete (eqs : List SPoly) (hsol : hasSol eqs) :
    ∃ cz : CertZero, checkHasZero eqs cz = true := by
  rcases hsol with ⟨x, hx⟩
  let N : ℕ := (eqs.flatten.map (fun t => t.2.length)).foldl max 0
  have hN : ∀ e ∈ eqs, ∀ t ∈ e, t.2.length ≤ N := by
    intro e he t ht
    refine le_foldl_max _ 0 t.2.length (Or.inr ?_)
    exact List.mem_map.mpr ⟨t, List.mem_flatten.mpr ⟨e, he, ht⟩, rfl⟩
  let Sfin : Finset K := (Finset.range N).image x
  let L := IntermediateField.adjoin ℚ (Sfin : Set K)
  have halg : Algebra.IsAlgebraic ℚ K := AlgebraicClosure.isAlgebraic ℚ
  have : FiniteDimensional ℚ L :=
    IntermediateField.finiteDimensional_adjoin (fun z _ => (halg.isAlgebraic z).isIntegral)
  obtain ⟨β_L, hβ_gen⟩ := Field.exists_primitive_element ℚ L
  let β : K := β_L.1
  have hβ_int : IsIntegral ℚ β := (halg.isAlgebraic β).isIntegral
  let gpoly : Polynomial ℚ := minpoly ℚ β
  have hg_monic : gpoly.Monic := minpoly.monic hβ_int
  have hg_deg_pos : 1 ≤ gpoly.natDegree := minpoly.natDegree_pos hβ_int
  have hrep : ∀ z ∈ Sfin, ∃ q : Polynomial ℚ, Polynomial.aeval β q = z := by
    intro z hz
    let zL : L := ⟨z, IntermediateField.subset_adjoin ℚ (Sfin : Set K) hz⟩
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

/-! ## Section 6: Equivalence between isoK and the 10 polynomial systems -/

private lemma hasSol_sysNonempty_iff (l : PolyList) (p : MapTriple) :
    hasSol (sysNonempty l p) ↔ (UK l p).Nonempty := by
  constructor
  · rintro ⟨val, hval⟩
    have h0 := hval (spOfPoly01 l) (by simp [sysNonempty])
    have h1 := hval (spAdd (spMul (spVar 2) (spOfPoly01 p.1)) (spNeg spOne)) (by simp [sysNonempty])
    rw [aeval_toMvPoly_spOfPoly01] at h0
    rw [toMvPoly_add, toMvPoly_mul, toMvPoly_var, toMvPoly_neg, toMvPoly_one, map_add, map_mul,
      map_neg, map_one, MvPolynomial.aeval_X, aeval_toMvPoly_spOfPoly01, add_neg_eq_zero] at h1
    refine ⟨(val 0, val 1), h0, ?_⟩
    intro hz
    change val 2 * evK p.1 (val 0, val 1) = 1 at h1
    rw [hz, mul_zero] at h1
    exact zero_ne_one h1
  · rintro ⟨u, hu0, hu1⟩
    let val : ℕ → K := fun k => match k with
      | 0 => u.1
      | 1 => u.2
      | 2 => (evK p.1 u)⁻¹
      | _ => 0
    refine ⟨val, fun e he => ?_⟩
    simp only [sysNonempty, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · rw [aeval_toMvPoly_spOfPoly01]; exact hu0
    · rw [toMvPoly_add, toMvPoly_mul, toMvPoly_var, toMvPoly_neg, toMvPoly_one, map_add, map_mul,
        map_neg, map_one, MvPolynomial.aeval_X, aeval_toMvPoly_spOfPoly01]
      change (evK p.1 u)⁻¹ * evK p.1 u + -1 = 0
      rw [inv_mul_cancel₀ hu1, add_neg_cancel]

private lemma baseEqs_sat_iff (l : PolyList) (p : MapTriple) (val : ℕ → K) :
    (∀ e ∈ baseEqs l p, MvPolynomial.aeval val (toMvPoly e) = 0) ↔
      (val 0, val 1) ∈ UK l p ∧
      val 2 = (evK p.1 (val 0, val 1))⁻¹ ∧
      (val 3, val 4) = actK p (val 0, val 1) := by
  constructor
  · intro h
    have h0 := h (spOfPoly01 l) (by simp [baseEqs])
    have h1 := h (spAdd (spMul (spVar 2) (spOfPoly01 p.1)) (spNeg spOne)) (by simp [baseEqs])
    have h2 := h (spAdd (spMul (spOfPoly01 p.1) (spVar 3)) (spNeg (spOfPoly01 p.2.1))) (by simp [baseEqs])
    have h3 := h (spAdd (spMul (spOfPoly01 p.1) (spVar 4)) (spNeg (spOfPoly01 p.2.2))) (by simp [baseEqs])
    rw [aeval_toMvPoly_spOfPoly01] at h0
    rw [toMvPoly_add, toMvPoly_mul, toMvPoly_var, toMvPoly_neg, toMvPoly_one, map_add, map_mul,
      map_neg, map_one, MvPolynomial.aeval_X, aeval_toMvPoly_spOfPoly01, add_neg_eq_zero] at h1
    rw [toMvPoly_add, toMvPoly_mul, toMvPoly_var, toMvPoly_neg, map_add, map_mul, map_neg,
      MvPolynomial.aeval_X, aeval_toMvPoly_spOfPoly01, aeval_toMvPoly_spOfPoly01, add_neg_eq_zero] at h2 h3
    have hne : evK p.1 (val 0, val 1) ≠ 0 := by
      intro hz
      change val 2 * evK p.1 (val 0, val 1) = 1 at h1
      rw [hz, mul_zero] at h1
      exact zero_ne_one h1
    have hv2 : val 2 = (evK p.1 (val 0, val 1))⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      exact h1
    have hv3 : val 3 = evK p.2.1 (val 0, val 1) / evK p.1 (val 0, val 1) := by
      rw [eq_div_iff hne, mul_comm]; exact h2
    have hv4 : val 4 = evK p.2.2 (val 0, val 1) / evK p.1 (val 0, val 1) := by
      rw [eq_div_iff hne, mul_comm]; exact h3
    exact ⟨⟨h0, hne⟩, hv2, Prod.ext hv3 hv4⟩
  · rintro ⟨⟨hu0, hne⟩, hv2, hv34⟩ e he
    have hv3 : val 3 = evK p.2.1 (val 0, val 1) / evK p.1 (val 0, val 1) := congrArg Prod.fst hv34
    have hv4 : val 4 = evK p.2.2 (val 0, val 1) / evK p.1 (val 0, val 1) := congrArg Prod.snd hv34
    simp only [baseEqs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · rw [aeval_toMvPoly_spOfPoly01]; exact hu0
    · rw [toMvPoly_add, toMvPoly_mul, toMvPoly_var, toMvPoly_neg, toMvPoly_one, map_add, map_mul,
        map_neg, map_one, MvPolynomial.aeval_X, aeval_toMvPoly_spOfPoly01, hv2]
      change (evK p.1 (val 0, val 1))⁻¹ * evK p.1 (val 0, val 1) + -1 = 0
      rw [inv_mul_cancel₀ hne, add_neg_cancel]
    · rw [toMvPoly_add, toMvPoly_mul, toMvPoly_var, toMvPoly_neg, map_add, map_mul, map_neg,
        MvPolynomial.aeval_X, aeval_toMvPoly_spOfPoly01, aeval_toMvPoly_spOfPoly01, hv3]
      change evK p.1 (val 0, val 1) * (evK p.2.1 (val 0, val 1) / evK p.1 (val 0, val 1)) +
        -evK p.2.1 (val 0, val 1) = 0
      rw [mul_div_cancel₀ _ hne, add_neg_cancel]
    · rw [toMvPoly_add, toMvPoly_mul, toMvPoly_var, toMvPoly_neg, map_add, map_mul, map_neg,
        MvPolynomial.aeval_X, aeval_toMvPoly_spOfPoly01, aeval_toMvPoly_spOfPoly01, hv4]
      change evK p.1 (val 0, val 1) * (evK p.2.2 (val 0, val 1) / evK p.1 (val 0, val 1)) +
        -evK p.2.2 (val 0, val 1) = 0
      rw [mul_div_cancel₀ _ hne, add_neg_cancel]

private noncomputable def mkVal (u : K × K) (p : MapTriple) (v5 : K) : ℕ → K
  | 0 => u.1
  | 1 => u.2
  | 2 => (evK p.1 u)⁻¹
  | 3 => (actK p u).1
  | 4 => (actK p u).2
  | 5 => v5
  | _ => 0

private lemma dirSystems_noSol_iff (l w : PolyList) (p q : MapTriple) :
    (∀ sys ∈ dirSystems l w p q, ¬ hasSol sys) ↔
      ∀ u ∈ UK l p, actK p u ∈ UK w q ∧ actK q (actK p u) = u := by
  let b := baseEqs l p
  let s1 := b ++ [spAdd (spMul (spVar 5) (spOfPoly34 w)) (spNeg spOne)]
  let s2 := b ++ [spOfPoly34 q.1]
  let s3 := b ++ [spAdd (spMul (spVar 5)
    (spAdd (spOfPoly34 q.2.1) (spNeg (spMul (spVar 0) (spOfPoly34 q.1))))) (spNeg spOne)]
  let s4 := b ++ [spAdd (spMul (spVar 5)
    (spAdd (spOfPoly34 q.2.2) (spNeg (spMul (spVar 1) (spOfPoly34 q.1))))) (spNeg spOne)]
  have hlist : (∀ sys ∈ dirSystems l w p q, ¬ hasSol sys) ↔
      ¬ hasSol s1 ∧ ¬ hasSol s2 ∧ ¬ hasSol s3 ∧ ¬ hasSol s4 := by
    simp [dirSystems, b, s1, s2, s3, s4]
  rw [hlist]
  have hs1 : ¬ hasSol s1 ↔ ∀ u ∈ UK l p, evK w (actK p u) = 0 := by
    constructor
    · intro hno u hu
      by_contra hne
      refine hno ⟨mkVal u p (evK w (actK p u))⁻¹, fun e he => ?_⟩
      simp only [s1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with hb | rfl
      · exact (baseEqs_sat_iff l p (mkVal u p _)).mpr ⟨hu, rfl, rfl⟩ e hb
      · rw [toMvPoly_add, toMvPoly_mul, toMvPoly_var, toMvPoly_neg, toMvPoly_one, map_add, map_mul,
          map_neg, map_one, MvPolynomial.aeval_X, aeval_toMvPoly_spOfPoly34]
        change (evK w (actK p u))⁻¹ * evK w (actK p u) + -1 = 0
        rw [inv_mul_cancel₀ hne, add_neg_cancel]
    · rintro hall ⟨val, hval⟩
      have hb := (baseEqs_sat_iff l p val).mp (fun e he => hval e (by simp [s1, b, he]))
      have hex := hval (spAdd (spMul (spVar 5) (spOfPoly34 w)) (spNeg spOne)) (by simp [s1])
      rw [toMvPoly_add, toMvPoly_mul, toMvPoly_var, toMvPoly_neg, toMvPoly_one, map_add, map_mul,
        map_neg, map_one, MvPolynomial.aeval_X, aeval_toMvPoly_spOfPoly34, add_neg_eq_zero] at hex
      have hw0 : evK w (val 3, val 4) = 0 := by rw [hb.2.2]; exact hall (val 0, val 1) hb.1
      change val 5 * evK w (val 3, val 4) = 1 at hex
      rw [hw0, mul_zero] at hex
      exact zero_ne_one hex
  have hs2 : ¬ hasSol s2 ↔ ∀ u ∈ UK l p, evK q.1 (actK p u) ≠ 0 := by
    constructor
    · intro hno u hu hz
      refine hno ⟨mkVal u p 0, fun e he => ?_⟩
      simp only [s2, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with hb | rfl
      · exact (baseEqs_sat_iff l p (mkVal u p 0)).mpr ⟨hu, rfl, rfl⟩ e hb
      · rw [aeval_toMvPoly_spOfPoly34]; exact hz
    · rintro hall ⟨val, hval⟩
      have hb := (baseEqs_sat_iff l p val).mp (fun e he => hval e (by simp [s2, b, he]))
      have hex := hval (spOfPoly34 q.1) (by simp [s2])
      rw [aeval_toMvPoly_spOfPoly34] at hex
      have hne := hall (val 0, val 1) hb.1
      rw [← hb.2.2] at hne
      exact hne hex
  have hs3 : ¬ hasSol s3 ↔ ∀ u ∈ UK l p, evK q.2.1 (actK p u) + -(u.1 * evK q.1 (actK p u)) = 0 := by
    constructor
    · intro hno u hu
      by_contra hne
      refine hno ⟨mkVal u p (evK q.2.1 (actK p u) + -(u.1 * evK q.1 (actK p u)))⁻¹, fun e he => ?_⟩
      simp only [s3, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with hb | rfl
      · exact (baseEqs_sat_iff l p (mkVal u p _)).mpr ⟨hu, rfl, rfl⟩ e hb
      · rw [toMvPoly_add, toMvPoly_mul, toMvPoly_var, toMvPoly_add, toMvPoly_neg, toMvPoly_mul,
          toMvPoly_var, toMvPoly_neg, toMvPoly_one, map_add, map_mul, map_add, map_neg, map_mul,
          map_neg, map_one, MvPolynomial.aeval_X, MvPolynomial.aeval_X, aeval_toMvPoly_spOfPoly34,
          aeval_toMvPoly_spOfPoly34]
        change (evK q.2.1 (actK p u) + -(u.1 * evK q.1 (actK p u)))⁻¹ *
          (evK q.2.1 (actK p u) + -(u.1 * evK q.1 (actK p u))) + -1 = 0
        rw [inv_mul_cancel₀ hne, add_neg_cancel]
    · rintro hall ⟨val, hval⟩
      have hb := (baseEqs_sat_iff l p val).mp (fun e he => hval e (by simp [s3, b, he]))
      have hex := hval (spAdd (spMul (spVar 5)
        (spAdd (spOfPoly34 q.2.1) (spNeg (spMul (spVar 0) (spOfPoly34 q.1))))) (spNeg spOne))
        (by simp [s3])
      rw [toMvPoly_add, toMvPoly_mul, toMvPoly_var, toMvPoly_add, toMvPoly_neg, toMvPoly_mul,
        toMvPoly_var, toMvPoly_neg, toMvPoly_one, map_add, map_mul, map_add, map_neg, map_mul,
        map_neg, map_one, MvPolynomial.aeval_X, MvPolynomial.aeval_X, aeval_toMvPoly_spOfPoly34,
        aeval_toMvPoly_spOfPoly34, add_neg_eq_zero] at hex
      have h0 := hall (val 0, val 1) hb.1
      rw [← hb.2.2] at h0
      change val 5 * (evK q.2.1 (val 3, val 4) + -(val 0 * evK q.1 (val 3, val 4))) = 1 at hex
      rw [h0, mul_zero] at hex
      exact zero_ne_one hex
  have hs4 : ¬ hasSol s4 ↔ ∀ u ∈ UK l p, evK q.2.2 (actK p u) + -(u.2 * evK q.1 (actK p u)) = 0 := by
    constructor
    · intro hno u hu
      by_contra hne
      refine hno ⟨mkVal u p (evK q.2.2 (actK p u) + -(u.2 * evK q.1 (actK p u)))⁻¹, fun e he => ?_⟩
      simp only [s4, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with hb | rfl
      · exact (baseEqs_sat_iff l p (mkVal u p _)).mpr ⟨hu, rfl, rfl⟩ e hb
      · rw [toMvPoly_add, toMvPoly_mul, toMvPoly_var, toMvPoly_add, toMvPoly_neg, toMvPoly_mul,
          toMvPoly_var, toMvPoly_neg, toMvPoly_one, map_add, map_mul, map_add, map_neg, map_mul,
          map_neg, map_one, MvPolynomial.aeval_X, MvPolynomial.aeval_X, aeval_toMvPoly_spOfPoly34,
          aeval_toMvPoly_spOfPoly34]
        change (evK q.2.2 (actK p u) + -(u.2 * evK q.1 (actK p u)))⁻¹ *
          (evK q.2.2 (actK p u) + -(u.2 * evK q.1 (actK p u))) + -1 = 0
        rw [inv_mul_cancel₀ hne, add_neg_cancel]
    · rintro hall ⟨val, hval⟩
      have hb := (baseEqs_sat_iff l p val).mp (fun e he => hval e (by simp [s4, b, he]))
      have hex := hval (spAdd (spMul (spVar 5)
        (spAdd (spOfPoly34 q.2.2) (spNeg (spMul (spVar 1) (spOfPoly34 q.1))))) (spNeg spOne))
        (by simp [s4])
      rw [toMvPoly_add, toMvPoly_mul, toMvPoly_var, toMvPoly_add, toMvPoly_neg, toMvPoly_mul,
        toMvPoly_var, toMvPoly_neg, toMvPoly_one, map_add, map_mul, map_add, map_neg, map_mul,
        map_neg, map_one, MvPolynomial.aeval_X, MvPolynomial.aeval_X, aeval_toMvPoly_spOfPoly34,
        aeval_toMvPoly_spOfPoly34, add_neg_eq_zero] at hex
      have h0 := hall (val 0, val 1) hb.1
      rw [← hb.2.2] at h0
      change val 5 * (evK q.2.2 (val 3, val 4) + -(val 1 * evK q.1 (val 3, val 4))) = 1 at hex
      rw [h0, mul_zero] at hex
      exact zero_ne_one hex
  rw [hs1, hs2, hs3, hs4]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩ u hu
    have hq1 : evK q.1 (actK p u) ≠ 0 := h2 u hu
    refine ⟨⟨h1 u hu, hq1⟩, Prod.ext ?_ ?_⟩
    · change evK q.2.1 (actK p u) / evK q.1 (actK p u) = u.1
      rw [div_eq_iff hq1]
      exact add_neg_eq_zero.mp (h3 u hu)
    · change evK q.2.2 (actK p u) / evK q.1 (actK p u) = u.2
      rw [div_eq_iff hq1]
      exact add_neg_eq_zero.mp (h4 u hu)
  · intro hall
    refine ⟨fun u hu => (hall u hu).1.1, fun u hu => (hall u hu).1.2, fun u hu => ?_, fun u hu => ?_⟩
    · have hq1 := (hall u hu).1.2
      have h1 : evK q.2.1 (actK p u) / evK q.1 (actK p u) = u.1 := congrArg Prod.fst (hall u hu).2
      rw [div_eq_iff hq1] at h1
      rw [h1, add_neg_cancel]
    · have hq1 := (hall u hu).1.2
      have h2 : evK q.2.2 (actK p u) / evK q.1 (actK p u) = u.2 := congrArg Prod.snd (hall u hu).2
      rw [div_eq_iff hq1] at h2
      rw [h2, add_neg_cancel]

private lemma isoK_iff_systems (inp : Inp) :
    isoK inp.1 inp.2.1 inp.2.2.1 inp.2.2.2 ↔
      hasSol (sysNonempty inp.1 inp.2.2.1) ∧
      hasSol (sysNonempty inp.2.1 inp.2.2.2) ∧
      ∀ sys ∈ allUniversalSystems inp, ¬ hasSol sys := by
  unfold isoK allUniversalSystems
  simp only [List.mem_append]
  rw [hasSol_sysNonempty_iff, hasSol_sysNonempty_iff,
    ← dirSystems_noSol_iff inp.1 inp.2.1 inp.2.2.1 inp.2.2.2,
    ← dirSystems_noSol_iff inp.2.1 inp.1 inp.2.2.2 inp.2.2.1]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, fun s hs => hs.elim (h3 s) (h4 s)⟩,
    fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun s hs => h3 s (Or.inl hs), fun s hs => h3 s (Or.inr hs)⟩⟩

/-! ## Section 7: Soundness, completeness, and Computable assembly -/

private lemma checkTrue_sound (inp : Inp) (ct : CertTrue)
    (hck : checkTrue inp ct = true) :
    isoK inp.1 inp.2.1 inp.2.2.1 inp.2.2.2 := by
  rw [isoK_iff_systems]
  simp only [checkTrue, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hck
  rcases hck with ⟨⟨⟨h1, h2⟩, hlen⟩, hall⟩
  refine ⟨checkHasZero_sound _ _ h1, checkHasZero_sound _ _ h2, fun sys hsys => ?_⟩
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hsys
  have hck_i := hall idx hidx
  have hget : (allUniversalSystems inp).getD idx [] = (allUniversalSystems inp)[idx] := by
    simp [List.getD_eq_getElem?_getD, hidx]
  rw [hget] at hck_i
  exact checkNoZero_sound _ _ hck_i

private lemma checkTrue_complete (inp : Inp)
    (hiso : isoK inp.1 inp.2.1 inp.2.2.1 inp.2.2.2) :
    ∃ ct : CertTrue, checkTrue inp ct = true := by
  rw [isoK_iff_systems] at hiso
  rcases hiso with ⟨h1, h2, hall⟩
  obtain ⟨cz1, hcz1⟩ := checkHasZero_complete _ h1
  obtain ⟨cz2, hcz2⟩ := checkHasZero_complete _ h2
  let usys := allUniversalSystems inp
  have hex_i : ∀ idx : Fin usys.length, ∃ qs : CertNoZero, checkNoZero usys[idx.1] qs = true :=
    fun idx => checkNoZero_complete _ (hall usys[idx.1] (List.getElem_mem idx.2))
  choose fqs hfqs using hex_i
  let qss : List CertNoZero := (List.finRange usys.length).map fqs
  refine ⟨((cz1, cz2), qss), ?_⟩
  simp only [checkTrue, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine ⟨⟨⟨hcz1, hcz2⟩, by simp [qss, usys]⟩, fun idx hidx => ?_⟩
  have hgs : usys.getD idx [] = usys[idx] := by simp [usys, List.getD_eq_getElem?_getD, hidx]
  have hgq : qss.getD idx [] = fqs ⟨idx, hidx⟩ := by simp [qss, usys, List.getD_eq_getElem?_getD, hidx]
  change checkNoZero (usys.getD idx []) (qss.getD idx []) = true
  rw [hgs, hgq]
  exact hfqs ⟨idx, hidx⟩

private lemma checkFalse_sound (inp : Inp) (cf : CertFalse)
    (hck : checkFalse inp cf = true) :
    ¬ isoK inp.1 inp.2.1 inp.2.2.1 inp.2.2.2 := by
  rw [isoK_iff_systems]
  rcases cf with ⟨tag, qs, cz⟩
  dsimp only [checkFalse] at hck
  split_ifs at hck with ht0 ht1
  · rintro ⟨h1, _, _⟩
    exact checkNoZero_sound _ _ hck h1
  · rintro ⟨_, h2, _⟩
    exact checkNoZero_sound _ _ hck h2
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hck
    rcases hck with ⟨hlt, hcz⟩
    rintro ⟨_, _, hall⟩
    have hmem : (allUniversalSystems inp).getD (tag - 2) [] ∈ allUniversalSystems inp := by
      simp [List.getD_eq_getElem?_getD, hlt]
    exact hall _ hmem (checkHasZero_sound _ _ hcz)

private lemma checkFalse_complete (inp : Inp)
    (hnot : ¬ isoK inp.1 inp.2.1 inp.2.2.1 inp.2.2.2) :
    ∃ cf : CertFalse, checkFalse inp cf = true := by
  rw [isoK_iff_systems] at hnot
  by_cases h1 : hasSol (sysNonempty inp.1 inp.2.2.1)
  · by_cases h2 : hasSol (sysNonempty inp.2.1 inp.2.2.2)
    · have hex : ∃ sys ∈ allUniversalSystems inp, hasSol sys := by
        by_contra hnone
        push Not at hnone
        exact hnot ⟨h1, h2, hnone⟩
      rcases hex with ⟨sys, hmem, hsol⟩
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hmem
      obtain ⟨cz, hcz⟩ := checkHasZero_complete _ hsol
      refine ⟨(idx + 2, [], cz), ?_⟩
      dsimp only [checkFalse]
      have hne0 : idx + 2 ≠ 0 := by omega
      have hne1 : idx + 2 ≠ 1 := by omega
      simp only [hne0, hne1, ↓reduceIte, Nat.add_sub_cancel, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨hidx, ?_⟩
      have hget : (allUniversalSystems inp).getD idx [] = (allUniversalSystems inp)[idx] := by
        simp [List.getD_eq_getElem?_getD, hidx]
      rw [hget]
      exact hcz
    · obtain ⟨qs, hqs⟩ := checkNoZero_complete _ h2
      refine ⟨(1, qs, default), ?_⟩
      simpa [checkFalse] using hqs
  · obtain ⟨qs, hqs⟩ := checkNoZero_complete _ h1
    refine ⟨(0, qs, default), ?_⟩
    simpa [checkFalse] using hqs

private noncomputable def decideIso (inp : Inp) : Bool :=
  decide (isoK inp.1 inp.2.1 inp.2.2.1 inp.2.2.2)

set_option synthInstance.maxSize 2048 in
lemma main_proof :
    ∃ f : Inp → Bool, Computable f ∧
      ∀ l w p q, (f (l, w, p, q) = true ↔ isoK l w p q) := by
  let decC : ℕ → Cert := fun n => (Encodable.decode (α := Cert) n).getD default
  have hdec : Primrec decC := Primrec.option_getD_default.comp Primrec.decode
  have htest : Primrec₂ (fun inp n => verify inp (decC n)) :=
    primrec_verify.comp Primrec.fst (hdec.comp Primrec.snd)
  have hout : Primrec (fun t : Inp × ℕ => (decC t.2).1) :=
    Primrec.fst.comp (hdec.comp Primrec.snd)
  have hpart : Partrec (fun inp : Inp =>
      (Nat.rfind (fun n => verify inp (decC n))).map (fun n => (decC n).1)) :=
    (Partrec.rfind htest.to_comp.partrec₂).map hout.to_comp.to₂
  have hcomp : Computable decideIso := by
    change Partrec (fun inp : Inp => Part.some (decideIso inp))
    refine hpart.of_eq fun inp => ?_
    have hex : ∃ c : Cert, verify inp c = true := by
      by_cases hiso : isoK inp.1 inp.2.1 inp.2.2.1 inp.2.2.2
      · obtain ⟨ct, hct⟩ := checkTrue_complete inp hiso
        exact ⟨(true, ct, default), hct⟩
      · obtain ⟨cf, hcf⟩ := checkFalse_complete inp hiso
        exact ⟨(false, default, cf), hcf⟩
    rcases hex with ⟨c, hc⟩
    have hdec_enc : decC (Encodable.encode c) = c := by
      dsimp [decC]
      rw [Encodable.encodek]
      rfl
    have he : verify inp (decC (Encodable.encode c)) = true := by
      rw [hdec_enc]; exact hc
    obtain ⟨n, hn, _⟩ := Nat.rfind_min' (p := fun n => verify inp (decC n))
      (m := Encodable.encode c) he
    have hspec : verify inp (decC n) = true := (Part.mem_some_iff.mp (Nat.rfind_spec hn)).symm
    have heq_b : (decC n).1 = decideIso inp := by
      cases hb : (decC n).1 with
      | true =>
        have hct : checkTrue inp (decC n).2.1 = true := by simpa [verify, hb] using hspec
        have hiso := checkTrue_sound inp (decC n).2.1 hct
        simp [decideIso, hiso]
      | false =>
        have hcf : checkFalse inp (decC n).2.2 = true := by simpa [verify, hb] using hspec
        have hnot := checkFalse_sound inp (decC n).2.2 hcf
        simp [decideIso, hnot]
    have hmem : decideIso inp ∈
        (Nat.rfind (fun n => verify inp (decC n))).map (fun n => (decC n).1) := by
      have hm := Part.mem_map (fun n => (decC n).1) hn
      rwa [heq_b] at hm
    exact Part.eq_some_iff.mpr hmem
  refine ⟨decideIso, hcomp, fun l w p q => ?_⟩
  simp [decideIso]

end ModelInverseTestProof

theorem Conjectures.CenterManuscripts.ModelInverseTest : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let par := fun l => ∃ x y : RatFunc K, MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y); let one := fun l => absq l ∧ ¬ high l ∧ ¬ par l; let bad := fun l (u : ℚ × ℚ) => u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly l)) = 0; let M := List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ); let ev := fun (l : List (ℤ × ℕ × ℕ)) (u : K × K) => MvPolynomial.aeval ![u.1,u.2] (poly l); let U := fun l (p : M) => {u : K × K | ev l u = 0 ∧ ev p.1 u ≠ 0}; let act := fun (p : M) (u : K × K) => (ev p.2.1 u / ev p.1 u, ev p.2.2 u / ev p.1 u); let iso := fun l w p q => (U l p).Nonempty ∧ (U w q).Nonempty ∧ (∀ u ∈ U l p, act p u ∈ U w q ∧ act q (act p u) = u) ∧ (∀ u ∈ U w q, act q u ∈ U l p ∧ act p (act q u) = u); ∃ f : List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ) × M × M → Bool, Computable f ∧ ∀ l w p q, (f (l,w,p,q) = true ↔ iso l w p q)) := by
  classical
  dsimp only
  exact ModelInverseTestProof.main_proof
