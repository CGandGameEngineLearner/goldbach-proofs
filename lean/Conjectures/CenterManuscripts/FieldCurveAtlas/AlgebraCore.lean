import Mathlib
import Conjectures.CenterManuscripts.FieldCurveAtlas.Engine
import Conjectures.CenterManuscripts.FieldCurveAtlas.Soundness

namespace FieldCurveAtlasAlg

open scoped Classical
open FieldCurveAtlasAux FieldCurveAtlasSound

/-! ## Section 1: Lifting K-polynomials to SPoly and dividing by minpoly -/

lemma exists_af_of_K {K : Type} [Field K] [NumberField K] (a : K) (l : AType)
    (hv : validA a l) (x : K) :
    ∃ v : AFType, Polynomial.aeval a (polF v) = x ∧ allRedAF v = true := by
  have hmem : x ∈ Algebra.adjoin ℚ ({a} : Set K) := by rw [hv.2]; trivial
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  rcases hmem with ⟨q, rfl⟩
  obtain ⟨v, hv_pol, hv_red⟩ := exists_af_of_poly q
  exact ⟨v, congrArg (Polynomial.aeval a) hv_pol, hv_red⟩

noncomputable def evalKN {K : Type} [Field K] [Algebra ℚ K] (a : K) (n : ℕ) :
    MvPolynomial ℕ ℚ →+* MvPolynomial (Fin n) K :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap ℚ K))
    (fun k => if k = 0 then MvPolynomial.C a
      else if h : k - 1 < n then MvPolynomial.X ⟨k - 1, h⟩ else 0)

lemma evalKN_spOfAF {K : Type} [Field K] [Algebra ℚ K] (a : K) (n : ℕ) (v : AFType) :
    evalKN a n (toMvPoly (spOfAF v)) = MvPolynomial.C (Polynomial.aeval a (polF v)) := by
  rw [toMvPoly_spOfAF, Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
  have h1 : (evalKN a n).comp (algebraMap ℚ (MvPolynomial ℕ ℚ)) =
      MvPolynomial.C.comp (algebraMap ℚ K) :=
    RingHom.ext fun r => MvPolynomial.eval₂Hom_C _ _ r
  have h2 : evalKN a n (MvPolynomial.X 0) = MvPolynomial.C a := by
    simp [evalKN]
  rw [h1, h2, ← Polynomial.hom_eval₂]

lemma evalKN_spVar_succ {K : Type} [Field K] [Algebra ℚ K] (a : K) (n : ℕ)
    (i : ℕ) (hi : i < n) :
    evalKN a n (toMvPoly (spVar (i + 1))) = MvPolynomial.X ⟨i, hi⟩ := by
  rw [toMvPoly_var]
  simp [evalKN, hi]

lemma evalKN_spOfPF {K : Type} [Field K] [Algebra ℚ K] (a : K) (p : PFType) :
    evalKN a 2 (toMvPoly (spOfPF p)) =
      (p.map (fun t => MvPolynomial.C (Polynomial.aeval a (polF t.1)) *
        MvPolynomial.X (0 : Fin 2) ^ t.2.1 * MvPolynomial.X (1 : Fin 2) ^ t.2.2)).sum := by
  unfold spOfPF
  rw [toMvPoly_flatten, map_list_sum, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_def, toMvPoly_mul, map_mul, evalKN_spOfAF]
  have hmon : monToFinsupp [0, t.2.1, t.2.2] = Finsupp.single 1 t.2.1 + Finsupp.single 2 t.2.2 := by
    ext k
    rw [monToFinsupp_apply, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
    match k with
    | 0 => simp
    | 1 => simp
    | 2 => simp
    | k + 3 => simp
  have hmon_ev : evalKN a 2 (toMvPoly [(fracOne, [0, t.2.1, t.2.2])]) =
      MvPolynomial.X (0 : Fin 2) ^ t.2.1 * MvPolynomial.X (1 : Fin 2) ^ t.2.2 := by
    unfold toMvPoly evalKN
    simp only [List.map_singleton, List.sum_singleton, hmon, fracVal_one,
      MvPolynomial.eval₂Hom_monomial, map_one, one_mul]
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    simp [Finsupp.prod_single_index]
  rw [hmon_ev, mul_assoc]

lemma eval_evalKN {K : Type} [Field K] [Algebra ℚ K] (a : K) (n : ℕ)
    (u : Fin n → K) (P : MvPolynomial ℕ ℚ) :
    MvPolynomial.eval u (evalKN a n P) =
      MvPolynomial.aeval (fun k => if k = 0 then a else if h : k - 1 < n then u ⟨k - 1, h⟩ else 0) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [evalKN]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p k hp =>
    simp only [map_mul, hp, evalKN, MvPolynomial.eval₂Hom_X', MvPolynomial.aeval_X]
    congr 1
    split_ifs <;> simp

lemma evalKN_spOfNF {K : Type} [Field K] [Algebra ℚ K] (a : K) (n : ℕ)
    (f : NFType) (hf : okNF n f = true) :
    evalKN a n (toMvPoly (spOfNF f)) =
      (f.map (fun t => MvPolynomial.C (Polynomial.aeval a (polF t.1)) *
        (t.2.map (fun i => if h : i < n then (MvPolynomial.X ⟨i, h⟩ : MvPolynomial (Fin n) K) else 0)).prod)).sum := by
  unfold spOfNF
  rw [toMvPoly_flatten, map_list_sum, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t ht
  simp only [Function.comp_def, toMvPoly_mul, map_mul, evalKN_spOfAF]
  congr 1
  unfold spProdVarsShift
  have hok_t : ∀ i ∈ t.2, i < n := by
    unfold okNF at hf
    intro i hi
    exact decide_eq_true_eq.mp ((List.all_eq_true.mp ((List.all_eq_true.mp hf) t ht)) i hi)
  have gen : ∀ (idxs : List ℕ) (acc : SPoly),
      (∀ i ∈ idxs, i < n) →
      evalKN a n (toMvPoly (idxs.foldl (fun p i => spMul p (spVar (i + 1))) acc)) =
        evalKN a n (toMvPoly acc) *
          (idxs.map (fun i => if h : i < n then (MvPolynomial.X ⟨i, h⟩ : MvPolynomial (Fin n) K) else 0)).prod := by
    intro idxs
    induction idxs with
    | nil => intro acc _; simp
    | cons hd tl ih =>
      intro acc hlt
      simp only [List.foldl_cons, List.map_cons, List.prod_cons]
      have hhd : hd < n := hlt hd (by simp)
      rw [ih _ (fun i hi => hlt i (by simp [hi])), toMvPoly_mul, map_mul,
        evalKN_spVar_succ a n hd hhd, dif_pos hhd, mul_assoc]
  simpa [toMvPoly_one] using gen t.2 spOne hok_t

lemma evalKN_spOfNF_convN {K : Type} [Field K] [NumberField K] (a : K) (n : ℕ)
    (f : NType) (hf : ∀ t ∈ f, ∀ i ∈ t.2, i < n) :
    evalKN a n (toMvPoly (spOfNF (convN f))) = polyA a n f := by
  have hok : okNF n (convN f) = true := by
    unfold okNF convN
    simp only [List.all_eq_true, List.mem_map, decide_eq_true_eq]
    rintro _ ⟨t, ht, rfl⟩ i hi
    exact hf t ht i hi
  rw [evalKN_spOfNF a n (convN f) hok]
  unfold convN polyA
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_def, polF_convA, valA]

lemma exists_pf_of_mvpoly {K : Type} [Field K] [NumberField K] (a : K) (l : AType)
    (hv : validA a l) (P : MvPolynomial (Fin 2) K) :
    ∃ p : PFType, allRedPF p = true ∧ evalKN a 2 (toMvPoly (spOfPF p)) = P := by
  choose mkA hmkA_val hmkA_red using exists_af_of_K a l hv
  let supp := P.support.toList
  refine ⟨supp.map (fun μ => (mkA (P.coeff μ), μ 0, μ 1)), ?_, ?_⟩
  · unfold allRedPF
    simp only [List.all_eq_true, List.mem_map]
    rintro _ ⟨μ, _, rfl⟩
    exact hmkA_red (P.coeff μ)
  · rw [evalKN_spOfPF, List.map_map]
    have hfn : (fun μ : Fin 2 →₀ ℕ =>
        MvPolynomial.C (Polynomial.aeval a (polF (mkA (P.coeff μ)))) *
          (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ (μ 0) *
          (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) ^ (μ 1)) =
        (fun μ : Fin 2 →₀ ℕ => MvPolynomial.monomial μ (P.coeff μ)) := by
      funext μ
      rw [hmkA_val, MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_two, mul_assoc]
    change (supp.map (fun μ : Fin 2 →₀ ℕ =>
        MvPolynomial.C (Polynomial.aeval a (polF (mkA (P.coeff μ)))) *
          (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ (μ 0) *
          (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) ^ (μ 1))).sum = P
    rw [hfn]
    have hsum : (supp.map (fun μ => MvPolynomial.monomial μ (P.coeff μ))).sum =
        ∑ μ ∈ P.support, MvPolynomial.monomial μ (P.coeff μ) := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe]
      change ((P.support.toList : Multiset (Fin 2 →₀ ℕ)).map
        (fun μ => MvPolynomial.monomial μ (P.coeff μ))).sum = _
      rw [Finset.coe_toList]
      rfl
    rw [hsum]
    exact P.as_sum.symm

lemma exists_nf_of_mvpoly {K : Type} [Field K] [NumberField K] (a : K) (l : AType)
    (hv : validA a l) (n : ℕ) (P : MvPolynomial (Fin n) K) :
    ∃ f : NFType, okNF n f = true ∧ evalKN a n (toMvPoly (spOfNF f)) = P := by
  choose mkA hmkA_val _ using exists_af_of_K a l hv
  let mkIdxs : (Fin n →₀ ℕ) → List ℕ := fun μ =>
    ((List.finRange n).map (fun i => List.replicate (μ i) i.1)).flatten
  have hok_idxs : ∀ μ i, i ∈ mkIdxs μ → i < n := by
    intro μ i hi
    simp only [mkIdxs, List.mem_flatten, List.mem_map, exists_exists_and_eq_and] at hi
    rcases hi with ⟨j, _, hj⟩
    rw [List.mem_replicate] at hj
    rw [hj.2]
    exact j.2
  have hprod_idxs : ∀ μ : Fin n →₀ ℕ,
      ((mkIdxs μ).map (fun i => if h : i < n then (MvPolynomial.X ⟨i, h⟩ : MvPolynomial (Fin n) K) else 0)).prod =
        MvPolynomial.monomial μ 1 := by
    intro μ
    have h1 : ((mkIdxs μ).map (fun i => if h : i < n then (MvPolynomial.X ⟨i, h⟩ : MvPolynomial (Fin n) K) else 0)).prod =
        ∏ j : Fin n, (MvPolynomial.X j : MvPolynomial (Fin n) K) ^ (μ j) := by
      unfold mkIdxs
      rw [List.map_flatten, List.prod_flatten, List.map_map, List.map_map]
      have hcongr : ((List.finRange n).map
          ((List.prod ∘ List.map (fun i => if h : i < n then (MvPolynomial.X ⟨i, h⟩ : MvPolynomial (Fin n) K) else 0)) ∘
            fun j => List.replicate (μ j) j.1)) =
          (List.finRange n).map (fun j => (MvPolynomial.X j : MvPolynomial (Fin n) K) ^ (μ j)) := by
        apply List.map_congr_left
        intro j _
        simp only [Function.comp_def, List.map_replicate, List.prod_replicate, j.2, ↓reduceDIte]
      have hcongr' : ((List.finRange n).map (fun x =>
          ((List.replicate (μ x) x.1).map
            (fun i => if h : i < n then (MvPolynomial.X ⟨i, h⟩ : MvPolynomial (Fin n) K) else 0)).prod)) =
          (List.finRange n).map (fun j => (MvPolynomial.X j : MvPolynomial (Fin n) K) ^ (μ j)) := by
        simpa only [Function.comp_def] using hcongr
      rw [show ((List.finRange n).map ((List.prod ∘ List.map fun i => if h : i < n then (MvPolynomial.X ⟨i, h⟩ : MvPolynomial (Fin n) K) else 0) ∘
          fun j => List.replicate (μ j) j.1)) = _ from hcongr]
      rw [← Multiset.prod_coe, ← Multiset.map_coe]
      change (((List.finRange n : Multiset (Fin n)).map (fun j => (MvPolynomial.X j : MvPolynomial (Fin n) K) ^ (μ j))).prod) = _
      have hcoe : (List.finRange n : Multiset (Fin n)) = (Finset.univ : Finset (Fin n)).val := by
        rw [Fin.univ_def]
      rw [hcoe]
      rfl
    rw [h1]
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  let supp := P.support.toList
  let f : NFType := supp.map (fun μ => (mkA (P.coeff μ), mkIdxs μ))
  have hok_f : okNF n f = true := by
    unfold okNF f
    simp only [List.all_eq_true, List.mem_map, decide_eq_true_eq]
    rintro _ ⟨μ, _, rfl⟩ i hi
    exact hok_idxs μ i hi
  refine ⟨f, hok_f, ?_⟩
  rw [evalKN_spOfNF a n f hok_f]
  unfold f
  rw [List.map_map]
  have hfn : (fun μ : Fin n →₀ ℕ =>
      MvPolynomial.C (Polynomial.aeval a (polF (mkA (P.coeff μ)))) *
        ((mkIdxs μ).map (fun i => if h : i < n then (MvPolynomial.X ⟨i, h⟩ : MvPolynomial (Fin n) K) else 0)).prod) =
      (fun μ : Fin n →₀ ℕ => MvPolynomial.monomial μ (P.coeff μ)) := by
    funext μ
    rw [hmkA_val, hprod_idxs, MvPolynomial.C_mul_monomial, mul_one]
  change (supp.map (fun μ : Fin n →₀ ℕ =>
      MvPolynomial.C (Polynomial.aeval a (polF (mkA (P.coeff μ)))) *
        ((mkIdxs μ).map (fun i => if h : i < n then (MvPolynomial.X ⟨i, h⟩ : MvPolynomial (Fin n) K) else 0)).prod)).sum = P
  rw [hfn]
  have hsum : (supp.map (fun μ => MvPolynomial.monomial μ (P.coeff μ))).sum =
      ∑ μ ∈ P.support, MvPolynomial.monomial μ (P.coeff μ) := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe]
    change ((P.support.toList : Multiset (Fin n →₀ ℕ)).map
      (fun μ => MvPolynomial.monomial μ (P.coeff μ))).sum = _
    rw [Finset.coe_toList]
    rfl
  rw [hsum]
  exact P.as_sum.symm

lemma exists_dvd_minpoly_mvpoly {K : Type} [Field K] [NumberField K] (a : K) (l : AType)
    (hv : validA a l) (n : ℕ) (P : MvPolynomial ℕ ℚ)
    (hvars : ∀ μ ∈ P.support, ∀ k, n < k → μ k = 0)
    (hzero : evalKN a n P = 0) :
    ∃ H : SPoly, toMvPoly H * toMvPoly (spOfAF (convA l)) = P := by
  let proj : (ℕ →₀ ℕ) → (Fin n →₀ ℕ) := fun μ =>
    Finsupp.equivFunOnFinite.symm (fun i : Fin n => μ (i.1 + 1))
  let emb : (Fin n →₀ ℕ) → (ℕ →₀ ℕ) := fun ν =>
    ∑ i : Fin n, Finsupp.single (i.1 + 1) (ν i)
  have hemb_apply : ∀ (ν : Fin n →₀ ℕ) (k : ℕ),
      emb ν k = if k = 0 then 0 else if h : k - 1 < n then ν ⟨k - 1, h⟩ else 0 := by
    intro ν k
    unfold emb
    have hsum_app : ∀ (s : Finset (Fin n)), (∑ i ∈ s, Finsupp.single (i.1 + 1) (ν i)) k =
        ∑ i ∈ s, Finsupp.single (i.1 + 1) (ν i) k := by
      intro s
      refine Finset.induction_on s (by simp) fun a s ha ih => ?_
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]
    rw [hsum_app]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [↓reduceIte]
      exact Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne (Nat.succ_ne_zero i.1).symm
    · simp only [hk0, ↓reduceIte]
      by_cases hk1 : k - 1 < n
      · simp only [hk1, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨k - 1, hk1⟩]
        · simp [Finsupp.single_apply, Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)]
        · intro i _ hne
          apply Finsupp.single_eq_of_ne
          intro heq
          apply hne
          exact Fin.ext (by omega : i.1 = k - 1)
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hk1, ↓reduceDIte]
        refine Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne (by omega)
  have hdecomp : ∀ μ ∈ P.support, μ = Finsupp.single 0 (μ 0) + emb (proj μ) := by
    intro μ hμ
    ext k
    rw [Finsupp.add_apply, Finsupp.single_apply, hemb_apply]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hne0 : 0 ≠ k := fun h => hk0 h.symm
      simp only [hne0, hk0, ↓reduceIte, zero_add]
      split_ifs with hk1
      · change μ k = μ ((k - 1) + 1)
        rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)]
      · exact hvars μ hμ k (by omega)
  let S_ν : Finset (Fin n →₀ ℕ) := P.support.image proj
  let qPoly : (Fin n →₀ ℕ) → Polynomial ℚ := fun ν =>
    ∑ μ ∈ P.support.filter (fun μ => proj μ = ν), Polynomial.C (P.coeff μ) * Polynomial.X ^ (μ 0)
  have hP_eq : P = ∑ ν ∈ S_ν, Polynomial.aeval (MvPolynomial.X 0) (qPoly ν) * MvPolynomial.monomial (emb ν) 1 := by
    rw [P.as_sum, ← Finset.sum_fiberwise_of_maps_to (g := proj) (fun μ hμ => Finset.mem_image_of_mem proj hμ)]
    refine Finset.sum_congr rfl fun ν _ => ?_
    unfold qPoly
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    rw [Finset.mem_filter] at hμ
    simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, MvPolynomial.algebraMap_eq]
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
      MvPolynomial.monomial_mul_monomial, mul_one, ← hμ.2, ← hdecomp μ hμ.1]
  have heval_coeff : ∀ ν ∈ S_ν, Polynomial.aeval a (qPoly ν) = 0 := by
    intro ν hν
    have hcoeff0 : (evalKN a n P).coeff ν = 0 := by rw [hzero]; simp
    rw [hP_eq, map_sum, MvPolynomial.coeff_sum] at hcoeff0
    have hterm : ∀ ν' ∈ S_ν,
        (evalKN a n (Polynomial.aeval (MvPolynomial.X 0) (qPoly ν') * MvPolynomial.monomial (emb ν') 1)).coeff ν =
        if ν' = ν then Polynomial.aeval a (qPoly ν') else 0 := by
      intro ν' _
      rw [map_mul]
      have h1 : evalKN a n (Polynomial.aeval (MvPolynomial.X 0) (qPoly ν')) =
          MvPolynomial.C (Polynomial.aeval a (qPoly ν')) := by
        rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
        have hc : (evalKN a n).comp (algebraMap ℚ (MvPolynomial ℕ ℚ)) = MvPolynomial.C.comp (algebraMap ℚ K) :=
          RingHom.ext fun r => MvPolynomial.eval₂Hom_C _ _ r
        have hx : evalKN a n (MvPolynomial.X 0) = MvPolynomial.C a := by simp [evalKN]
        rw [hc, hx, ← Polynomial.hom_eval₂]
      have h2 : evalKN a n (MvPolynomial.monomial (emb ν') 1) = MvPolynomial.monomial ν' 1 := by
        unfold evalKN
        rw [MvPolynomial.eval₂Hom_monomial, map_one, one_mul, MvPolynomial.monomial_eq, map_one, one_mul]
        conv_rhs => rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        have hsub : (emb ν').support ⊆ Finset.image (fun i : Fin n => i.1 + 1) Finset.univ := by
          intro k hk
          rw [Finsupp.mem_support_iff, hemb_apply] at hk
          split_ifs at hk with hk0 hk1
          · exact absurd rfl hk
          · exact Finset.mem_image.mpr ⟨⟨k - 1, hk1⟩, Finset.mem_univ _, Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)⟩
          · exact absurd rfl hk
        rw [Finsupp.prod_of_support_subset _ hsub _ (fun _ _ => pow_zero _),
          Finset.prod_image (fun i _ j _ h => Fin.ext (Nat.succ.inj h))]
        refine Finset.prod_congr rfl fun i _ => ?_
        simp only [Nat.succ_ne_zero, ↓reduceIte, hemb_apply, Nat.succ_eq_add_one,
          Nat.add_sub_cancel, i.2, ↓reduceDIte]
      rw [h1, h2, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S_ν ν] at hcoeff0
    simpa [hν] using hcoeff0
  have hdvd : ∀ ν ∈ S_ν, ∃ h : Polynomial ℚ, qPoly ν = h * polF (convA l) := by
    intro ν hν
    have h1 : minpoly ℚ a ∣ qPoly ν := minpoly.dvd ℚ a (heval_coeff ν hν)
    rcases h1 with ⟨h, hh⟩
    exact ⟨h, by rw [polF_convA, ← hv.1, mul_comm]; exact hh⟩
  choose hPoly hhPoly using hdvd
  let H_mv : MvPolynomial ℕ ℚ :=
    ∑ ν ∈ S_ν.attach, Polynomial.aeval (MvPolynomial.X 0) (hPoly ν.1 ν.2) * MvPolynomial.monomial (emb ν.1) 1
  obtain ⟨H, hH⟩ := exists_toMvPoly H_mv
  refine ⟨H, ?_⟩
  rw [hH, toMvPoly_spOfAF, hP_eq]
  unfold H_mv
  rw [Finset.sum_mul, ← Finset.sum_attach S_ν]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [hhPoly ν.1 ν.2, map_mul]
  ring

/-! ## Section 2: General bidirectional elimination over any field K -/

lemma exists_denom_clear_poly {R E : Type} [CommRing R] [IsDomain R] [Field E]
    [Algebra R E] [IsFractionRing R E] (q : Polynomial E) :
    ∃ c : R, c ≠ 0 ∧ ∃ q' : Polynomial R,
      Polynomial.map (algebraMap R E) q' = Polynomial.C (algebraMap R E c) * q := by
  have hterm : ∀ i : ℕ, ∃ a b : R, b ≠ 0 ∧ algebraMap R E b * q.coeff i = algebraMap R E a := by
    intro i
    obtain ⟨a, b, hb, hdiv⟩ := IsFractionRing.div_surjective (A := R) (q.coeff i)
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have hbE : algebraMap R E b ≠ 0 := by
      intro h0
      exact hb0 (IsFractionRing.injective R E (by simpa using h0))
    refine ⟨a, b, hb0, ?_⟩
    rw [← hdiv, mul_div_cancel₀ _ hbE]
  choose a b hb hab using hterm
  let S := q.support
  let c : R := ∏ j ∈ S, b j
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => hb j)
  let q' : Polynomial R :=
    ∑ i ∈ S, Polynomial.C ((∏ j ∈ S.erase i, b j) * a i) * Polynomial.X ^ i
  refine ⟨c, hc, q', ?_⟩
  ext i
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
  have hq'_sum : q'.coeff i =
      ∑ k ∈ S, (Polynomial.C ((∏ j ∈ S.erase k, b j) * a k) * Polynomial.X ^ k).coeff i := by
    unfold q'
    rw [← Polynomial.lcoeff_apply, map_sum]
    rfl
  by_cases hi : i ∈ S
  · have hc_eq : c = (∏ j ∈ S.erase i, b j) * b i := by
      unfold c
      rw [mul_comm]
      exact (Finset.mul_prod_erase S b hi).symm
    have hq'_coeff : q'.coeff i = (∏ j ∈ S.erase i, b j) * a i := by
      rw [hq'_sum]
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq S i]
      simp only [hi, ↓reduceIte]
    rw [hq'_coeff, hc_eq, map_mul, map_mul, mul_assoc, hab i]
  · have hqi0 : q.coeff i = 0 := by
      by_contra hne
      exact hi (Polynomial.mem_support_iff.mpr hne)
    have hq'_coeff : q'.coeff i = 0 := by
      rw [hq'_sum]
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq S i]
      simp only [hi, ↓reduceIte]
    rw [hq'_coeff, hqi0, map_zero, mul_zero]

lemma elim_poly_poly_field {K : Type} [Field K] (f g : Polynomial (Polynomial K))
    (hf : Irreducible f) (hndvd : ¬ (f ∣ g)) :
    ∃ u v : Polynomial (Polynomial K), ∃ d : Polynomial K,
      d ≠ 0 ∧ u * f + v * g = Polynomial.C d := by
  let R := Polynomial K
  let E := FractionRing R
  by_cases hdeg : f.natDegree = 0
  · have hC : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
    have hne : f.coeff 0 ≠ 0 := by
      intro h0
      apply hf.ne_zero
      rw [hC, h0, map_zero]
    exact ⟨1, 0, f.coeff 0, hne, by simpa using hC⟩
  · have hdeg_pos : 0 < f.natDegree := Nat.pos_of_ne_zero hdeg
    have hprim : f.IsPrimitive := by
      have hf_eq := Polynomial.eq_C_content_mul_primPart f
      rcases hf.isUnit_or_isUnit hf_eq with huc | hup
      · intro r hr
        rcases huc with ⟨u, hu⟩
        have hrp : Polynomial.C r ∣ f.primPart := by
          rcases hr with ⟨w, hw⟩
          refine ⟨(u⁻¹ : (Polynomial R)ˣ) * w, ?_⟩
          have h1 : (u⁻¹ : (Polynomial R)ˣ) * f = f.primPart := by
            conv_lhs => rw [hf_eq, ← hu]
            simp
          rw [← h1, hw]
          ring
        exact Polynomial.isPrimitive_primPart f r hrp
      · exfalso
        have hp0 : f.primPart.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hup
        have hle : f.natDegree ≤ f.primPart.natDegree := by
          conv_lhs => rw [hf_eq]
          exact Polynomial.natDegree_C_mul_le f.content f.primPart
        omega
    have hfE : Irreducible (Polynomial.map (algebraMap R E) f) :=
      (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hprim).mp hf
    have hndvdE : ¬ (Polynomial.map (algebraMap R E) f ∣ Polynomial.map (algebraMap R E) g) := by
      rintro ⟨q, hq⟩
      obtain ⟨c, hc, q', hq'⟩ := exists_denom_clear_poly (R := R) (E := E) q
      have heqE : Polynomial.map (algebraMap R E) (Polynomial.C c * g) =
          Polynomial.map (algebraMap R E) (f * q') := by
        rw [Polynomial.map_mul, Polynomial.map_C, hq, Polynomial.map_mul, hq']
        ring
      have heqR : Polynomial.C c * g = f * q' :=
        Polynomial.map_injective (algebraMap R E) (IsFractionRing.injective R E) heqE
      have hdvd : f ∣ Polynomial.C c * g := ⟨q', heqR⟩
      have hprime : Prime f := UniqueFactorizationMonoid.irreducible_iff_prime.mp hf
      rcases hprime.dvd_or_dvd hdvd with hfc | hfg
      · have hCc0 : (Polynomial.C c : Polynomial R) ≠ 0 := by
          intro h0; exact hc (Polynomial.C_eq_zero.mp h0)
        have hle : f.natDegree ≤ (Polynomial.C c : Polynomial R).natDegree :=
          Polynomial.natDegree_le_of_dvd hfc hCc0
        rw [Polynomial.natDegree_C] at hle
        omega
      · exact hndvd hfg
    have hcop : IsCoprime (Polynomial.map (algebraMap R E) f) (Polynomial.map (algebraMap R E) g) :=
      (hfE.isCoprime_or_dvd _).resolve_right hndvdE
    rcases hcop with ⟨a, b, hab⟩
    obtain ⟨c1, hc1, a', ha'⟩ := exists_denom_clear_poly (R := R) (E := E) a
    obtain ⟨c2, hc2, b', hb'⟩ := exists_denom_clear_poly (R := R) (E := E) b
    refine ⟨Polynomial.C c2 * a', Polynomial.C c1 * b', c1 * c2, mul_ne_zero hc1 hc2, ?_⟩
    apply Polynomial.map_injective (algebraMap R E) (IsFractionRing.injective R E)
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, Polynomial.map_C, ha', hb']
    have hcalc : Polynomial.C (algebraMap R E c2) * (Polynomial.C (algebraMap R E c1) * a) *
        Polynomial.map (algebraMap R E) f +
        Polynomial.C (algebraMap R E c1) * (Polynomial.C (algebraMap R E c2) * b) *
        Polynomial.map (algebraMap R E) g =
        Polynomial.C (algebraMap R E (c1 * c2)) *
          (a * Polynomial.map (algebraMap R E) f + b * Polynomial.map (algebraMap R E) g) := by
      rw [map_mul, map_mul]
      ring
    rw [hcalc, hab, mul_one]

noncomputable def fwdPolyPolyK (K : Type) [Field K] :
    MvPolynomial (Fin 2) K →ₐ[K] Polynomial (Polynomial K) :=
  MvPolynomial.aeval ![(Polynomial.X : Polynomial (Polynomial K)), Polynomial.C Polynomial.X]

noncomputable def bwdPolyPolyK (K : Type) [Field K] :
    Polynomial (Polynomial K) →ₐ[K] MvPolynomial (Fin 2) K where
  toRingHom := Polynomial.eval₂RingHom
    (Polynomial.aeval (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K)).toRingHom
    (MvPolynomial.X (0 : Fin 2))
  commutes' r := by
    rw [Polynomial.algebraMap_apply, Polynomial.algebraMap_apply]
    change Polynomial.eval₂ (Polynomial.aeval (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K)).toRingHom
      (MvPolynomial.X (0 : Fin 2)) (Polynomial.C (Polynomial.C ((algebraMap K K) r))) =
      algebraMap K (MvPolynomial (Fin 2) K) r
    rw [Polynomial.eval₂_C]
    simp [Polynomial.aeval_C]

lemma bwdPolyPolyK_C {K : Type} [Field K] (p : Polynomial K) :
    bwdPolyPolyK K (Polynomial.C p) =
      Polynomial.aeval (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) p := by
  change Polynomial.eval₂ (Polynomial.aeval (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K)).toRingHom
    (MvPolynomial.X (0 : Fin 2)) (Polynomial.C p) = _
  rw [Polynomial.eval₂_C]
  rfl

lemma bwdPolyPolyK_X {K : Type} [Field K] :
    bwdPolyPolyK K Polynomial.X = MvPolynomial.X (0 : Fin 2) := by
  change Polynomial.eval₂ (Polynomial.aeval (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K)).toRingHom
    (MvPolynomial.X (0 : Fin 2)) Polynomial.X = _
  exact Polynomial.eval₂_X _ _

noncomputable def equivPolyPolyK (K : Type) [Field K] :
    MvPolynomial (Fin 2) K ≃ₐ[K] Polynomial (Polynomial K) :=
  AlgEquiv.ofAlgHom (fwdPolyPolyK K) (bwdPolyPolyK K)
    (by
      apply AlgHom.toRingHom_injective
      apply Polynomial.ringHom_ext
      · intro p
        change fwdPolyPolyK K (bwdPolyPolyK K (Polynomial.C p)) = Polynomial.C p
        rw [bwdPolyPolyK_C, ← Polynomial.aeval_algHom_apply (fwdPolyPolyK K)]
        have hX1 : fwdPolyPolyK K (MvPolynomial.X (1 : Fin 2)) = Polynomial.C Polynomial.X := by
          simp [fwdPolyPolyK]
        rw [hX1]
        let f1 : Polynomial K →ₐ[K] Polynomial (Polynomial K) :=
          Polynomial.aeval (Polynomial.C Polynomial.X)
        let f2 : Polynomial K →ₐ[K] Polynomial (Polynomial K) := Polynomial.CAlgHom
        have hfeq : f1 = f2 := by apply Polynomial.algHom_ext; simp [f1, f2]
        exact congrArg (fun φ => φ p) hfeq
      · change fwdPolyPolyK K (bwdPolyPolyK K Polynomial.X) = Polynomial.X
        rw [bwdPolyPolyK_X]
        simp [fwdPolyPolyK])
    (by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · change bwdPolyPolyK K (fwdPolyPolyK K (MvPolynomial.X (0 : Fin 2))) = MvPolynomial.X (0 : Fin 2)
        have hX0 : fwdPolyPolyK K (MvPolynomial.X (0 : Fin 2)) = Polynomial.X := by simp [fwdPolyPolyK]
        rw [hX0, bwdPolyPolyK_X]
      · change bwdPolyPolyK K (fwdPolyPolyK K (MvPolynomial.X (1 : Fin 2))) = MvPolynomial.X (1 : Fin 2)
        have hX1 : fwdPolyPolyK K (MvPolynomial.X (1 : Fin 2)) = Polynomial.C Polynomial.X := by
          simp [fwdPolyPolyK]
        rw [hX1, bwdPolyPolyK_C, Polynomial.aeval_X])

lemma elim_mvpoly_K_Y {K : Type} [Field K] (P Q : MvPolynomial (Fin 2) K)
    (hP : Irreducible P) (hndvd : ¬ (P ∣ Q)) :
    ∃ A B : MvPolynomial (Fin 2) K, ∃ R : Polynomial K,
      R ≠ 0 ∧ A * P + B * Q = Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) R := by
  have hP' : Irreducible (equivPolyPolyK K P) :=
    (MulEquiv.irreducible_iff (equivPolyPolyK K).toMulEquiv).mpr hP
  have hndvd' : ¬ (equivPolyPolyK K P ∣ equivPolyPolyK K Q) := by
    rintro ⟨q, hq⟩
    apply hndvd
    refine ⟨(equivPolyPolyK K).symm q, ?_⟩
    apply (equivPolyPolyK K).injective
    simpa [map_mul] using hq
  obtain ⟨u, v, d, hd, huv⟩ := elim_poly_poly_field (equivPolyPolyK K P) (equivPolyPolyK K Q) hP' hndvd'
  refine ⟨(equivPolyPolyK K).symm u, (equivPolyPolyK K).symm v, d, hd, ?_⟩
  have h1 := congrArg (equivPolyPolyK K).symm huv
  simp only [map_add, map_mul, AlgEquiv.symm_apply_apply] at h1
  rw [h1]
  exact bwdPolyPolyK_C d

lemma elim_mvpoly_K_X {K : Type} [Field K] (P Q : MvPolynomial (Fin 2) K)
    (hP : Irreducible P) (hndvd : ¬ (P ∣ Q)) :
    ∃ A B : MvPolynomial (Fin 2) K, ∃ R : Polynomial K,
      R ≠ 0 ∧ A * P + B * Q = Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) R := by
  let sw := MvPolynomial.renameEquiv K (Equiv.swap (0 : Fin 2) 1)
  have hP' : Irreducible (sw P) := (MulEquiv.irreducible_iff sw.toMulEquiv).mpr hP
  have hndvd' : ¬ (sw P ∣ sw Q) := by
    rintro ⟨q, hq⟩
    apply hndvd
    refine ⟨sw.symm q, ?_⟩
    apply sw.injective
    simpa [map_mul] using hq
  obtain ⟨A', B', R, hR, hAB⟩ := elim_mvpoly_K_Y (sw P) (sw Q) hP' hndvd'
  refine ⟨sw.symm A', sw.symm B', R, hR, ?_⟩
  have h1 := congrArg sw.symm hAB
  simp only [map_add, map_mul, AlgEquiv.symm_apply_apply] at h1
  rw [h1]
  have h2 : sw.symm.toAlgHom (Polynomial.aeval (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) R) =
      Polynomial.aeval (sw.symm.toAlgHom (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K)) R :=
    (Polynomial.aeval_algHom_apply sw.symm.toAlgHom _ R).symm
  have hX1 : sw.symm.toAlgHom (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) = MvPolynomial.X (0 : Fin 2) := by
    simp [sw]
  rw [← hX1]
  exact h2

/-! ## Section 3: Commutative algebra of dim <= 1 (Going-Up, trdeg <= 1, plane models) -/

lemma comap_ideal_map_field {K L : Type} [Field K] [Field L] [Algebra K L]
    (n : ℕ) (S : Set (MvPolynomial (Fin n) K)) :
    Ideal.comap (MvPolynomial.map (algebraMap K L))
      (Ideal.span (MvPolynomial.map (algebraMap K L) '' S)) = Ideal.span S := by
  apply le_antisymm
  · intro f hf
    obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap K L)
      (LinearMap.ker_eq_bot.mpr (algebraMap K L).injective)
    have hπ1 : ∀ r : K, π (algebraMap K L r) = r := fun r =>
      LinearMap.congr_fun hπ r
    let πP : MvPolynomial (Fin n) L →ₗ[K] MvPolynomial (Fin n) K :=
      { toFun := fun g => ∑ μ ∈ g.support, MvPolynomial.monomial μ (π (g.coeff μ))
        map_add' := fun g1 g2 => by
          ext μ
          rw [MvPolynomial.coeff_add, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
          simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
          have h0 : ∀ h : MvPolynomial (Fin n) L,
              (if μ ∈ h.support then π (h.coeff μ) else 0) = π (h.coeff μ) := by
            intro h
            split_ifs with hm
            · rfl
            · have hc0 : h.coeff μ = 0 := by
                by_contra hne; exact hm (MvPolynomial.mem_support_iff.mpr hne)
              rw [hc0, map_zero]
          rw [h0 (g1 + g2), h0 g1, h0 g2, MvPolynomial.coeff_add, map_add]
        map_smul' := fun r g => by
          ext μ
          simp only [RingHom.id_apply]
          rw [MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
          simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
          have h0 : ∀ h : MvPolynomial (Fin n) L,
              (if μ ∈ h.support then π (h.coeff μ) else 0) = π (h.coeff μ) := by
            intro h
            split_ifs with hm
            · rfl
            · have hc0 : h.coeff μ = 0 := by
                by_contra hne; exact hm (MvPolynomial.mem_support_iff.mpr hne)
              rw [hc0, map_zero]
          rw [h0 (r • g), h0 g, MvPolynomial.coeff_smul, map_smul, smul_eq_mul] }
    have hπP_coeff : ∀ (g : MvPolynomial (Fin n) L) (μ : Fin n →₀ ℕ),
        (πP g).coeff μ = π (g.coeff μ) := by
      intro g μ
      change (∑ ν ∈ g.support, MvPolynomial.monomial ν (π (g.coeff ν))).coeff μ = π (g.coeff μ)
      rw [MvPolynomial.coeff_sum]
      simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
      split_ifs with hm
      · rfl
      · have hc0 : g.coeff μ = 0 := by
          by_contra hne; exact hm (MvPolynomial.mem_support_iff.mpr hne)
        rw [hc0, map_zero]
    have hπP_map : ∀ h : MvPolynomial (Fin n) K, πP (MvPolynomial.map (algebraMap K L) h) = h := by
      intro h
      ext μ
      rw [hπP_coeff, MvPolynomial.coeff_map, hπ1]
    have hπP_mul : ∀ (g : MvPolynomial (Fin n) L) (h : MvPolynomial (Fin n) K),
        πP (g * MvPolynomial.map (algebraMap K L) h) = πP g * h := by
      intro g h
      ext μ
      rw [hπP_coeff, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, map_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [MvPolynomial.coeff_map, hπP_coeff]
      have hsmul : g.coeff p.1 * algebraMap K L (h.coeff p.2) = h.coeff p.2 • g.coeff p.1 := by
        rw [Algebra.smul_def, mul_comm]
      rw [hsmul, map_smul, smul_eq_mul, mul_comm]
    let I : Ideal (MvPolynomial (Fin n) L) :=
      { carrier := { g | ∀ r : MvPolynomial (Fin n) L, πP (r * g) ∈ Ideal.span S },
        zero_mem' := fun r => by simp, add_mem' := fun {x y} hx hy r => by
          rw [mul_add, map_add]
          exact Ideal.add_mem _ (hx r) (hy r),
        smul_mem' := fun c x hx r => by
          rw [smul_eq_mul, ← mul_assoc]
          exact hx (r * c) }
    have hle : Ideal.span (MvPolynomial.map (algebraMap K L) '' S) ≤ I := by
      rw [Ideal.span_le]
      rintro _ ⟨h, hh, rfl⟩ r
      rw [hπP_mul]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span hh)
    have hfI : MvPolynomial.map (algebraMap K L) f ∈ I := hle (Ideal.mem_comap.mp hf)
    have h1 := hfI 1
    rw [one_mul, hπP_map] at h1
    exact h1
  · intro f hf
    rw [Ideal.mem_comap, ← Ideal.map_span]
    exact Ideal.mem_map_of_mem _ hf

lemma isIntegral_mvPoly_map {K L : Type} [Field K] [Field L] [Algebra K L]
    [Algebra.IsIntegral K L] (n : ℕ) :
    (MvPolynomial.map (algebraMap K L) : MvPolynomial (Fin n) K →+* MvPolynomial (Fin n) L).IsIntegral := by
  letI : Algebra (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) L) :=
    (MvPolynomial.map (algebraMap K L)).toAlgebra
  intro g
  change IsIntegral (MvPolynomial (Fin n) K) g
  induction g using MvPolynomial.induction_on with
  | C c =>
    obtain ⟨p, hp_monic, hp_eval⟩ := Algebra.IsIntegral.isIntegral (R := K) c
    refine ⟨p.map MvPolynomial.C, hp_monic.map MvPolynomial.C, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) L)).comp MvPolynomial.C =
        MvPolynomial.C.comp (algebraMap K L) := by
      apply RingHom.ext
      intro r
      change MvPolynomial.map (algebraMap K L) (MvPolynomial.C r) = MvPolynomial.C (algebraMap K L r)
      exact MvPolynomial.map_C _ _
    rw [hcomp, ← Polynomial.hom_eval₂]
    have h0 : Polynomial.eval₂ (algebraMap K L) c p = 0 := hp_eval
    rw [h0, map_zero]
  | add p q hp hq => exact hp.add hq
  | mul_X p i hp =>
    have hXi : IsIntegral (MvPolynomial (Fin n) K) (MvPolynomial.X i : MvPolynomial (Fin n) L) := by
      have hX : (MvPolynomial.X i : MvPolynomial (Fin n) L) =
          algebraMap (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) L) (MvPolynomial.X i) := by
        change _ = MvPolynomial.map (algebraMap K L) (MvPolynomial.X i)
        exact (MvPolynomial.map_X _ _).symm
      rw [hX]
      exact isIntegral_algebraMap
    exact hp.mul hXi

lemma no_prime_chain_two {K : Type} [Field K] (n : ℕ)
    (S : Set (MvPolynomial (Fin n) K))
    (hdim : ringKrullDim (MvPolynomial (Fin n) (AlgebraicClosure K) ⧸
      Ideal.span (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) '' S)) ≤ 1)
    (P0 P1 P2 : Ideal (MvPolynomial (Fin n) K))
    (hP0 : P0.IsPrime) (hP1 : P1.IsPrime) (hP2 : P2.IsPrime)
    (hS0 : Ideal.span S ≤ P0) (h01 : P0 < P1) (h12 : P1 < P2) : False := by
  let L := AlgebraicClosure K
  let J_K : Ideal (MvPolynomial (Fin n) K) := Ideal.span S
  let J_L : Ideal (MvPolynomial (Fin n) L) :=
    Ideal.span (MvPolynomial.map (algebraMap K L) '' S)
  let φ : (MvPolynomial (Fin n) K ⧸ J_K) →+* (MvPolynomial (Fin n) L ⧸ J_L) :=
    Ideal.quotientMap J_L (MvPolynomial.map (algebraMap K L))
      (fun x hx => by
        show MvPolynomial.map (algebraMap K L) x ∈ J_L
        rw [show J_L = J_K.map (MvPolynomial.map (algebraMap K L)) from (Ideal.map_span _ _).symm]
        exact Ideal.mem_map_of_mem _ hx)
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    apply sub_eq_zero.mp
    have hx : φ (x - y) = 0 := by rw [RingHom.map_sub, hxy, sub_self]
    obtain ⟨f, hf_eq⟩ := Ideal.Quotient.mk_surjective (x - y)
    rw [← hf_eq] at hx ⊢
    change Ideal.Quotient.mk J_L (MvPolynomial.map (algebraMap K L) f) = 0 at hx
    rw [Ideal.Quotient.eq_zero_iff_mem] at hx ⊢
    have hf : f ∈ Ideal.comap (MvPolynomial.map (algebraMap K L)) J_L := hx
    rwa [comap_ideal_map_field] at hf
  have hφ_int : φ.IsIntegral := by
    intro y
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨p, hp_monic, hp_eval⟩ := isIntegral_mvPoly_map (K := K) (L := L) n g
    refine ⟨p.map (Ideal.Quotient.mk J_K), hp_monic.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : φ.comp (Ideal.Quotient.mk J_K) =
        (Ideal.Quotient.mk J_L).comp (MvPolynomial.map (algebraMap K L)) := by
      apply RingHom.ext
      intro f
      rfl
    rw [hcomp, ← Polynomial.hom_eval₂]
    have h0 : Polynomial.eval₂ (MvPolynomial.map (algebraMap K L)) g p = 0 := hp_eval
    rw [h0, map_zero]
  let mkK := Ideal.Quotient.mk J_K
  let q0 := P0.map mkK
  let q1 := P1.map mkK
  let q2 := P2.map mkK
  have hker : RingHom.ker mkK = J_K := Ideal.mk_ker
  have hq0 : q0.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [hker]; exact hS0)
  have hq1 : q1.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by rw [hker]; exact le_trans hS0 (le_of_lt h01))
  have hq2 : q2.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by rw [hker]; exact le_trans hS0 (le_trans (le_of_lt h01) (le_of_lt h12)))
  have hcomap_q : ∀ P : Ideal (MvPolynomial (Fin n) K), J_K ≤ P → Ideal.comap mkK (P.map mkK) = P := by
    intro P hJP
    rw [Ideal.comap_map_of_surjective mkK Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      hker, sup_eq_left.mpr hJP]
  have hq01 : q0 < q1 := by
    refine lt_of_le_of_ne (Ideal.map_mono (le_of_lt h01)) fun heq => ne_of_lt h01 ?_
    have h1 := congrArg (Ideal.comap mkK) heq
    rw [hcomap_q P0 hS0, hcomap_q P1 (le_trans hS0 (le_of_lt h01))] at h1
    exact h1
  have hq12 : q1 < q2 := by
    refine lt_of_le_of_ne (Ideal.map_mono (le_of_lt h12)) fun heq => ne_of_lt h12 ?_
    have h1 := congrArg (Ideal.comap mkK) heq
    rw [hcomap_q P1 (le_trans hS0 (le_of_lt h01)),
      hcomap_q P2 (le_trans hS0 (le_trans (le_of_lt h01) (le_of_lt h12)))] at h1
    exact h1
  letI : Algebra (MvPolynomial (Fin n) K ⧸ J_K) (MvPolynomial (Fin n) L ⧸ J_L) := φ.toAlgebra
  haveI : Algebra.IsIntegral (MvPolynomial (Fin n) K ⧸ J_K) (MvPolynomial (Fin n) L ⧸ J_L) := ⟨hφ_int⟩
  haveI : q0.IsPrime := hq0
  haveI : q1.IsPrime := hq1
  haveI : q2.IsPrime := hq2
  have hbot : (⊥ : Ideal (MvPolynomial (Fin n) L ⧸ J_L)).under (MvPolynomial (Fin n) K ⧸ J_K) ≤ q0 := by
    intro x hx
    have hx0 : φ x = 0 := Ideal.mem_bot.mp hx
    have : x = 0 := hφ_inj (by rw [hx0, map_zero])
    rw [this]; exact q0.zero_mem
  obtain ⟨Q0, _, hQ0p, hQ0u⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral (R := MvPolynomial (Fin n) K ⧸ J_K)
      (S := MvPolynomial (Fin n) L ⧸ J_L) q0 ⊥ hbot
  obtain ⟨Q1, hQ01_le, hQ1p, hQ1u⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral (R := MvPolynomial (Fin n) K ⧸ J_K)
      (S := MvPolynomial (Fin n) L ⧸ J_L) q1 Q0 (by rw [hQ0u]; exact le_of_lt hq01)
  obtain ⟨Q2, hQ12_le, hQ2p, hQ2u⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral (R := MvPolynomial (Fin n) K ⧸ J_K)
      (S := MvPolynomial (Fin n) L ⧸ J_L) q2 Q1 (by rw [hQ1u]; exact le_of_lt hq12)
  have hQ01 : Q0 < Q1 := lt_of_le_of_ne hQ01_le fun heq => ne_of_lt hq01 (by rw [← hQ0u, ← hQ1u, heq])
  have hQ12 : Q1 < Q2 := lt_of_le_of_ne hQ12_le fun heq => ne_of_lt hq12 (by rw [← hQ1u, ← hQ2u, heq])
  have hspec := Order.krullDim_le_one_iff.mp hdim ⟨Q1, hQ1p⟩
  rcases hspec with hmin | hmax
  · exact not_le_of_gt hQ01 (hmin (show (⟨Q0, hQ0p⟩ : PrimeSpectrum _) ≤ ⟨Q1, hQ1p⟩ from le_of_lt hQ01))
  · exact not_le_of_gt hQ12 (hmax (show (⟨Q1, hQ1p⟩ : PrimeSpectrum _) ≤ ⟨Q2, hQ2p⟩ from le_of_lt hQ12))

lemma exists_eval_ne_zero_fin {K : Type} [Field K] [Infinite K] :
    ∀ (m : ℕ) (f : MvPolynomial (Fin m) K), f ≠ 0 → ∃ c : Fin m → K, MvPolynomial.eval c f ≠ 0
  | 0, f, hf => by
    refine ⟨Fin.elim0, ?_⟩
    intro h0
    apply hf
    ext μ
    have hμ : μ = 0 := by ext i; exact Fin.elim0 i
    subst hμ
    have hev : MvPolynomial.eval Fin.elim0 f = f.coeff 0 := by
      rw [MvPolynomial.eval_eq']
      rw [Finset.sum_eq_single (0 : Fin 0 →₀ ℕ)]
      · simp
      · intro b _ hb; exfalso; apply hb; ext i; exact Fin.elim0 i
      · intro hnot
        have : f.coeff 0 = 0 := by
          by_contra hne; exact hnot (MvPolynomial.mem_support_iff.mpr hne)
        rw [this]; simp
    simp [← hev, h0]
  | m + 1, f, hf => by
    let g : Polynomial (MvPolynomial (Fin m) K) := MvPolynomial.finSuccEquiv K m f
    have hg0 : g ≠ 0 := fun h => hf ((MvPolynomial.finSuccEquiv K m).map_eq_zero_iff.mp h)
    have hex_k : ∃ k : ℕ, g.coeff k ≠ 0 := by
      by_contra hall
      push_neg at hall
      apply hg0
      exact Polynomial.ext_iff.mpr fun k => by simpa using hall k
    obtain ⟨k, hk⟩ := hex_k
    obtain ⟨c', hc'⟩ := exists_eval_ne_zero_fin m (g.coeff k) hk
    let u : Polynomial K := g.map (MvPolynomial.eval c')
    have hu0 : u ≠ 0 := by
      intro h0
      have hck : u.coeff k = 0 := by rw [h0]; simp
      rw [Polynomial.coeff_map] at hck
      exact hc' hck
    obtain ⟨x0, hx0⟩ := Infinite.exists_notMem_finset u.roots.toFinset
    have hux0 : u.eval x0 ≠ 0 := by
      intro h0
      apply hx0
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hu0]
      exact h0
    refine ⟨Fin.cons x0 c', ?_⟩
    have heval : ∀ p : MvPolynomial (Fin (m + 1)) K,
        MvPolynomial.eval (Fin.cons x0 c') p =
          ((MvPolynomial.finSuccEquiv K m p).map (MvPolynomial.eval c')).eval x0 := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C r => simp [MvPolynomial.finSuccEquiv_apply]
      | add p1 p2 hp1 hp2 => simp only [map_add, Polynomial.map_add, Polynomial.eval_add, hp1, hp2]
      | mul_X p1 i hp1 =>
        simp only [map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp1]
        congr 1
        refine Fin.cases ?_ ?_ i
        · simp [MvPolynomial.finSuccEquiv_X_zero]
        · intro j
          simp [MvPolynomial.finSuccEquiv_X_succ]
    rw [heval f]
    exact hux0

lemma exists_eval_ne_zero_fintype {K ι : Type} [Field K] [Infinite K] [Fintype ι] [DecidableEq ι]
    (f : MvPolynomial ι K) (hf : f ≠ 0) :
    ∃ c : ι → K, MvPolynomial.eval c f ≠ 0 := by
  let e := Fintype.equivFin ι
  let eqv := MvPolynomial.renameEquiv K e
  have hf' : eqv f ≠ 0 := fun h => hf (eqv.map_eq_zero_iff.mp h)
  obtain ⟨c, hc⟩ := exists_eval_ne_zero_fin (Fintype.card ι) (eqv f) hf'
  refine ⟨c ∘ e, ?_⟩
  have h1 : MvPolynomial.eval (c ∘ e) f = MvPolynomial.eval c (eqv f) := by
    change MvPolynomial.eval (c ∘ e) f = MvPolynomial.eval c (MvPolynomial.rename e f)
    rw [MvPolynomial.eval_rename]
  rw [h1]
  exact hc

noncomputable def fwdInsert (K : Type) [Field K] {n : ℕ} (T : Finset (Fin n)) (k : Fin n) :
    MvPolynomial (insert k T : Finset (Fin n)) K →ₐ[K] Polynomial (MvPolynomial T K) :=
  MvPolynomial.aeval fun i : (insert k T : Finset (Fin n)) =>
    if h : (i : Fin n) = k then Polynomial.X
    else Polynomial.C (MvPolynomial.X ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩)

noncomputable def bwdInsert (K : Type) [Field K] {n : ℕ} (T : Finset (Fin n)) (k : Fin n) :
    Polynomial (MvPolynomial T K) →ₐ[K] MvPolynomial (insert k T : Finset (Fin n)) K where
  toRingHom := Polynomial.eval₂RingHom
    (MvPolynomial.aeval fun i : T =>
      (MvPolynomial.X ⟨i.1, Finset.mem_insert_of_mem i.2⟩ :
        MvPolynomial (insert k T : Finset (Fin n)) K)).toRingHom
    (MvPolynomial.X ⟨k, Finset.mem_insert_self k T⟩)
  commutes' := fun r => by
    rw [Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
    change Polynomial.eval₂ _ _ (Polynomial.C (MvPolynomial.C r)) = MvPolynomial.C r
    rw [Polynomial.eval₂_C]
    simp

lemma bwdInsert_C (K : Type) [Field K] {n : ℕ} (T : Finset (Fin n)) (k : Fin n)
    (p : MvPolynomial T K) :
    bwdInsert K T k (Polynomial.C p) =
      MvPolynomial.aeval (fun i : T =>
        (MvPolynomial.X ⟨i.1, Finset.mem_insert_of_mem i.2⟩ :
          MvPolynomial (insert k T : Finset (Fin n)) K)) p := by
  change Polynomial.eval₂ _ _ (Polynomial.C p) = _
  rw [Polynomial.eval₂_C]
  rfl

lemma bwdInsert_X (K : Type) [Field K] {n : ℕ} (T : Finset (Fin n)) (k : Fin n) :
    bwdInsert K T k Polynomial.X = MvPolynomial.X ⟨k, Finset.mem_insert_self k T⟩ := by
  change Polynomial.eval₂ _ _ Polynomial.X = _
  exact Polynomial.eval₂_X _ _

set_option maxHeartbeats 800000 in
lemma bwdInsert_fwdInsert (K : Type) [Field K] {n : ℕ} (T : Finset (Fin n)) (k : Fin n)
    (f : MvPolynomial (insert k T : Finset (Fin n)) K) :
    bwdInsert K T k (fwdInsert K T k f) = f := by
  induction f using MvPolynomial.induction_on with
  | C r =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes]
  | add f1 f2 h1 h2 =>
    change (bwdInsert K T k).toRingHom ((fwdInsert K T k).toRingHom (f1 + f2)) = f1 + f2
    rw [RingHom.map_add, RingHom.map_add]
    exact congrArg₂ (· + ·) h1 h2
  | mul_X f1 i h1 =>
    have hX_step : bwdInsert K T k (fwdInsert K T k (MvPolynomial.X i)) = MvPolynomial.X i := by
      have hX : fwdInsert K T k (MvPolynomial.X i) =
          if h : (i : Fin n) = k then Polynomial.X
          else Polynomial.C (MvPolynomial.X ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩) :=
        MvPolynomial.aeval_X _ i
      rw [hX]
      split_ifs with h
      · rw [bwdInsert_X]
        congr 1; exact Subtype.ext h.symm
      · rw [bwdInsert_C, MvPolynomial.aeval_X]
    change (bwdInsert K T k).toRingHom ((fwdInsert K T k).toRingHom (f1 * MvPolynomial.X i)) = f1 * MvPolynomial.X i
    rw [RingHom.map_mul, RingHom.map_mul]
    exact congrArg₂ (· * ·) h1 hX_step

lemma fwdInsert_injective (K : Type) [Field K] {n : ℕ} (T : Finset (Fin n)) (k : Fin n) :
    Function.Injective (fwdInsert K T k) :=
  Function.LeftInverse.injective (bwdInsert_fwdInsert K T k)

lemma eval_fwdInsert {K : Type} [Field K] {n : ℕ} {A : Type} [CommRing A] [Algebra K A]
    (z : Fin n → A) (T : Finset (Fin n)) (k : Fin n)
    (f : MvPolynomial (insert k T : Finset (Fin n)) K) :
    Polynomial.eval₂ (MvPolynomial.aeval (fun i : T => z i.1)).toRingHom (z k)
        (fwdInsert K T k f) =
      MvPolynomial.aeval (fun i : (insert k T : Finset (Fin n)) => z i.1) f := by
  induction f using MvPolynomial.induction_on with
  | C r =>
    have h1 : fwdInsert K T k (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) := by
      change MvPolynomial.aeval _ (MvPolynomial.C r) = _
      rw [MvPolynomial.aeval_C]
      rfl
    rw [h1, Polynomial.eval₂_C]
    simp
  | add p q hp hq =>
    rw [map_add, map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Polynomial.eval₂_mul, hp]
    congr 1
    have hX : fwdInsert K T k (MvPolynomial.X i) =
        if h : (i : Fin n) = k then Polynomial.X
        else Polynomial.C (MvPolynomial.X ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩) :=
      MvPolynomial.aeval_X _ i
    rw [hX, MvPolynomial.aeval_X]
    split_ifs with h
    · rw [Polynomial.eval₂_X, h]
    · rw [Polynomial.eval₂_C]
      simp

set_option maxHeartbeats 800000 in
private lemma exists_transcendental_and_alg_over_E {K : Type} [Field K] [CharZero K]
    (n : ℕ) (P : Ideal (MvPolynomial (Fin n) K)) (hP : P.IsPrime) (hnotmax : ¬ P.IsMaximal)
    (hno2 : ∀ P1 P2 : Ideal (MvPolynomial (Fin n) K),
      P1.IsPrime → P2.IsPrime → P < P1 → P1 < P2 → False) :
    haveI : P.IsPrime := hP
    let π : MvPolynomial (Fin n) K →ₐ[K] (MvPolynomial (Fin n) K ⧸ P) := Ideal.Quotient.mkₐ K P
    let ι : (MvPolynomial (Fin n) K ⧸ P) →ₐ[K] FractionRing (MvPolynomial (Fin n) K ⧸ P) :=
      IsScalarTower.toAlgHom K _ _
    let zf : Fin n → FractionRing (MvPolynomial (Fin n) K ⧸ P) := fun i => ι (π (MvPolynomial.X i))
    ∃ i0 : Fin n, ¬ IsAlgebraic K (π (MvPolynomial.X i0)) ∧
      ∀ j : Fin n, IsAlgebraic (IntermediateField.adjoin K ({zf i0} : Set _)) (zf j) := by
  haveI : P.IsPrime := hP
  let R := MvPolynomial (Fin n) K
  let A := R ⧸ P
  let F := FractionRing A
  let π : R →ₐ[K] A := Ideal.Quotient.mkₐ K P
  let ι : A →ₐ[K] F := IsScalarTower.toAlgHom K A F
  have hι_inj : Function.Injective ι := IsFractionRing.injective A F
  let z : Fin n → A := fun i => π (MvPolynomial.X i)
  let zf : Fin n → F := fun i => ι (z i)
  have hex_i0 : ∃ i0 : Fin n, ¬ IsAlgebraic K (z i0) := by
    by_contra hall
    push_neg at hall
    have hint_A : Algebra.IsIntegral K A := by
      constructor
      intro a
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
      change IsIntegral K (π f)
      induction f using MvPolynomial.induction_on with
      | C r =>
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
        exact isIntegral_algebraMap
      | add f1 f2 hf1 hf2 => rw [map_add]; exact hf1.add hf2
      | mul_X f1 i hf1 =>
        rw [map_mul]
        exact hf1.mul ((isAlgebraic_iff_isIntegral (K := K)).mp (hall i))
    have hinjKA : Function.Injective (algebraMap K A) := (algebraMap K A).injective
    have hfieldA : IsField A :=
      (Algebra.IsIntegral.isField_iff_isField hinjKA).mp (Field.toIsField K)
    exact hnotmax ((Ideal.Quotient.maximal_ideal_iff_isField_quotient P).mpr hfieldA)
  obtain ⟨i0, hi0_trans⟩ := hex_i0
  have haeval_i0_inj : Function.Injective (Polynomial.aeval (z i0) : Polynomial K →ₐ[K] A) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hp0
    exact hi0_trans ⟨p, hp0, hp⟩
  have haeval_zf0_inj : Function.Injective (Polynomial.aeval (zf i0) : Polynomial K →ₐ[K] F) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    apply haeval_i0_inj
    apply hι_inj
    rw [map_zero, ← Polynomial.aeval_algHom_apply ι]
    simpa [zf] using hp
  let E : IntermediateField K F := IntermediateField.adjoin K ({zf i0} : Set F)
  refine ⟨i0, hi0_trans, ?_⟩
  intro j
  by_contra hj_not_alg
  have hji0 : j ≠ i0 := by
    intro heq
    rw [heq] at hj_not_alg
    have hmem : zf i0 ∈ E := IntermediateField.mem_adjoin_simple_self K (zf i0)
    exact hj_not_alg ⟨Polynomial.X - Polynomial.C ⟨zf i0, hmem⟩,
      Polynomial.X_sub_C_ne_zero _, by
        rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
        exact sub_self (zf i0)⟩
  let AlgIndep (T : Finset (Fin n)) : Prop :=
    Function.Injective (MvPolynomial.aeval (fun i : T => z i.1) : MvPolynomial T K →ₐ[K] A)
  have hpair_indep : AlgIndep ({i0, j} : Finset (Fin n)) := by
    dsimp only [AlgIndep]
    rw [injective_iff_map_eq_zero]
    intro f hf
    by_contra hf0
    have hji0_not : j ∉ ({i0} : Finset (Fin n)) := by simp [hji0]
    have hset : ({i0, j} : Finset (Fin n)) = insert j {i0} := by
      ext x; simp [or_comm]
    let e_fwd : ({i0, j} : Finset (Fin n)) → (insert j ({i0} : Finset (Fin n)) : Finset (Fin n)) :=
      fun x => ⟨x.1, hset ▸ x.2⟩
    let e_bwd : (insert j ({i0} : Finset (Fin n)) : Finset (Fin n)) → ({i0, j} : Finset (Fin n)) :=
      fun x => ⟨x.1, hset.symm ▸ x.2⟩
    let f1 : MvPolynomial (insert j ({i0} : Finset (Fin n)) : Finset (Fin n)) K :=
      MvPolynomial.rename e_fwd f
    have hf1_ne : f1 ≠ 0 := by
      intro h0
      apply hf0
      have h1 := congrArg (MvPolynomial.rename e_bwd) h0
      rw [map_zero] at h1
      change (MvPolynomial.rename e_bwd) (MvPolynomial.rename e_fwd f) = 0 at h1
      rw [MvPolynomial.rename_rename] at h1
      have hid : e_bwd ∘ e_fwd = id := by ext x; rfl
      rw [hid, MvPolynomial.rename_id] at h1
      exact h1
    let g : Polynomial (MvPolynomial ({i0} : Finset (Fin n)) K) :=
      fwdInsert K {i0} j f1
    have hg0 : g ≠ 0 := fun h => hf1_ne (fwdInsert_injective K {i0} j (h.trans (map_zero (fwdInsert K {i0} j)).symm))
    let φ0 : MvPolynomial ({i0} : Finset (Fin n)) K →ₐ[K] E :=
      MvPolynomial.aeval (fun _ => (⟨zf i0, IntermediateField.mem_adjoin_simple_self K (zf i0)⟩ : E))
    have hφ0_inj : Function.Injective φ0 := by
      rw [injective_iff_map_eq_zero]
      intro u hu
      let u1 : Polynomial K := MvPolynomial.aeval (fun _ : ({i0} : Finset (Fin n)) => Polynomial.X) u
      have hu1 : Polynomial.aeval (zf i0) u1 = 0 := by
        have hcomp : ∀ v : MvPolynomial ({i0} : Finset (Fin n)) K,
            Polynomial.aeval (zf i0)
              (MvPolynomial.aeval (fun _ : ({i0} : Finset (Fin n)) => (Polynomial.X : Polynomial K)) v) =
              (φ0 v : F) := by
          intro v
          induction v using MvPolynomial.induction_on with
          | C r => simp [φ0]
          | add v1 v2 h1 h2 => simp [map_add, h1, h2]
          | mul_X v1 x h1 => simp [map_mul, h1, φ0]
        rw [hcomp u, hu]; rfl
      have hu1_0 : u1 = 0 := haeval_zf0_inj (by rw [hu1, map_zero])
      have hinv : MvPolynomial.aeval (fun _ => Polynomial.X) u = 0 := hu1_0
      have hback : ∀ v : MvPolynomial ({i0} : Finset (Fin n)) K,
          Polynomial.aeval (MvPolynomial.X ⟨i0, Finset.mem_singleton_self i0⟩ :
            MvPolynomial ({i0} : Finset (Fin n)) K)
            (MvPolynomial.aeval (fun _ : ({i0} : Finset (Fin n)) => (Polynomial.X : Polynomial K)) v) = v := by
        intro v
        induction v using MvPolynomial.induction_on with
        | C r => simp
        | add v1 v2 h1 h2 => simp [map_add, h1, h2]
        | mul_X v1 x h1 =>
          have hx : x = ⟨i0, Finset.mem_singleton_self i0⟩ :=
            Subtype.ext (Finset.mem_singleton.mp x.2)
          subst hx
          simp [map_mul, h1]
      rw [← hback u, hinv, map_zero]
    let gE : Polynomial E := g.map φ0.toRingHom
    have hgE0 : gE ≠ 0 := by
      intro h0
      apply hg0
      exact Polynomial.map_injective φ0.toRingHom hφ0_inj (h0.trans (Polynomial.map_zero _).symm)
    have hgE_eval : Polynomial.aeval (zf j) gE = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : (algebraMap E F).comp φ0.toRingHom =
          ι.toRingHom.comp (MvPolynomial.aeval (fun i : ({i0} : Finset (Fin n)) => z i.1)).toRingHom := by
        apply RingHom.ext
        intro v
        induction v using MvPolynomial.induction_on with
        | C r =>
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            MvPolynomial.aeval_C, φ0, ι, AlgHom.commutes]
          change (algebraMap K F) r = (algebraMap K F) r
          rfl
        | add v1 v2 h1 h2 =>
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add] at h1 h2 ⊢
          rw [h1, h2]
        | mul_X v1 x h1 =>
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul] at h1 ⊢
          rw [h1]
          have hx : (x : Fin n) = i0 := Finset.mem_singleton.mp x.2
          simp [φ0, hx, zf]
      rw [hcomp, show zf j = ι.toRingHom (z j) from rfl, ← Polynomial.hom_eval₂]
      have hev := eval_fwdInsert z {i0} j f1
      change ι (Polynomial.eval₂ (MvPolynomial.aeval (fun i : ({i0} : Finset (Fin n)) => z i.1)).toRingHom
        (z j) g) = 0
      rw [hev]
      have hf1_eval : MvPolynomial.aeval (fun i : (insert j ({i0} : Finset (Fin n)) : Finset (Fin n)) => z i.1) f1 =
          MvPolynomial.aeval (fun i : ({i0, j} : Finset (Fin n)) => z i.1) f := by
        simp only [f1]
        rw [MvPolynomial.aeval_rename]
        rfl
      rw [hf1_eval, hf, map_zero]
    exact hj_not_alg ⟨gE, hgE0, hgE_eval⟩
  let cand : Finset (Finset (Fin n)) :=
    Finset.univ.powerset.filter (fun T => AlgIndep T ∧ 2 ≤ T.card)
  have hcand_ne : cand.Nonempty := by
    refine ⟨{i0, j}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hpair_indep, ?_⟩⟩
    rw [Finset.card_pair hji0.symm]
  obtain ⟨T, hT_mem, hT_max⟩ := Finset.exists_max_image cand Finset.card hcand_ne
  have hT_indep : AlgIndep T := (Finset.mem_filter.mp hT_mem).2.1
  have hT_card : 2 ≤ T.card := (Finset.mem_filter.mp hT_mem).2.2
  let B := MvPolynomial T K
  let φ_T : B →ₐ[K] A := MvPolynomial.aeval (fun i : T => z i.1)
  have hφT_inj : Function.Injective φ_T := hT_indep
  have hex_pk : ∀ k : Fin n, ∃ pk : Polynomial B, pk ≠ 0 ∧ Polynomial.eval₂ φ_T.toRingHom (z k) pk = 0 := by
    intro k
    by_cases hk : k ∈ T
    · refine ⟨Polynomial.X - Polynomial.C (MvPolynomial.X ⟨k, hk⟩), Polynomial.X_sub_C_ne_zero _, ?_⟩
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
      change z k - MvPolynomial.aeval (fun i : T => z i.1) (MvPolynomial.X ⟨k, hk⟩) = 0
      rw [MvPolynomial.aeval_X, sub_self]
    · have hnot : ¬ AlgIndep (insert k T) := by
        intro hind
        have hmem : insert k T ∈ cand :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hind,
            le_trans hT_card (Finset.card_le_card (Finset.subset_insert k T))⟩
        have hle := hT_max (insert k T) hmem
        rw [Finset.card_insert_of_notMem hk] at hle
        omega
      have hex0 : ∃ f : MvPolynomial (insert k T : Finset (Fin n)) K,
          f ≠ 0 ∧ MvPolynomial.aeval (fun i : (insert k T : Finset (Fin n)) => z i.1) f = 0 := by
        by_contra hno
        push_neg at hno
        apply hnot
        dsimp only [AlgIndep]
        rw [injective_iff_map_eq_zero]
        intro f hf
        by_contra hf0
        exact hno f hf0 hf
      obtain ⟨f, hf0, hfev⟩ := hex0
      refine ⟨fwdInsert K T k f,
        fun h0 => hf0 (fwdInsert_injective K T k (h0.trans (map_zero (fwdInsert K T k)).symm)), ?_⟩
      rw [eval_fwdInsert z T k f, hfev]
  choose pk hpk_ne hpk_ev using hex_pk
  let d : B := ∏ k : Fin n, (pk k).leadingCoeff
  have hd_ne : d ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro k _
    exact Polynomial.leadingCoeff_ne_zero.mpr (hpk_ne k)
  have hφTd_ne : φ_T d ≠ 0 := fun h0 => hd_ne (hφT_inj (by rw [h0, map_zero]))
  let S_B := Localization.Away d
  let S_A := Localization.Away (φ_T d)
  let ψ : S_B →+* S_A :=
    IsLocalization.map S_A φ_T.toRingHom (by
      intro x hx
      rw [Submonoid.mem_powers_iff] at hx
      rcases hx with ⟨m, rfl⟩
      rw [Submonoid.mem_comap, Submonoid.mem_powers_iff]
      exact ⟨m, (map_pow φ_T d m).symm⟩)
  have hψ_map : ∀ b : B, ψ (algebraMap B S_B b) = algebraMap A S_A (φ_T b) :=
    fun b => IsLocalization.map_eq (S := S_B) (Q := S_A)
      (hy := by
        intro x hx
        rw [Submonoid.mem_powers_iff] at hx
        rcases hx with ⟨m, rfl⟩
        rw [Submonoid.mem_comap, Submonoid.mem_powers_iff]
        exact ⟨m, (map_pow φ_T d m).symm⟩) b
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers d) u
    have h0 : ψ (algebraMap B S_B b) = 0 := by
      have hspec := IsLocalization.mk'_spec S_B b s
      have h1 := congrArg ψ hspec
      rw [map_mul, hu, zero_mul] at h1
      exact h1.symm
    rw [hψ_map] at h0
    have h0' : algebraMap A S_A (φ_T b) = algebraMap A S_A 0 := h0.trans (map_zero _).symm
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers (φ_T d)) S_A).mp h0'
    have hc2 := c.2
    rw [Submonoid.mem_powers_iff] at hc2
    obtain ⟨r, hr⟩ := hc2
    rw [← hr, mul_zero] at hc
    have hφTb : φ_T b = 0 := (mul_eq_zero.mp hc).resolve_left (pow_ne_zero r hφTd_ne)
    have hb0 : b = 0 := hφT_inj (by rw [hφTb, map_zero])
    dsimp only
    rw [hb0, IsLocalization.mk'_zero]
  have hψ_int : ψ.IsIntegral := by
    letI : Algebra S_B S_A := ψ.toAlgebra
    have hSB_inj : Function.Injective (algebraMap B S_B) :=
      IsLocalization.injective S_B (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hd_ne))
    haveI : Nontrivial S_B :=
      ⟨⟨0, 1, fun h => zero_ne_one (hSB_inj (by rw [map_zero, map_one, h]))⟩⟩
    have hint_z : ∀ k : Fin n, IsIntegral S_B (algebraMap A S_A (z k)) := by
      intro k
      let lc : B := (pk k).leadingCoeff
      have hlc_dvd : lc ∣ d := Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
      rcases hlc_dvd with ⟨w, hw⟩
      have hlc_unit : IsUnit (algebraMap B S_B lc) := by
        have hd_inv : algebraMap B S_B d * IsLocalization.mk' S_B 1 ⟨d, Submonoid.mem_powers d⟩ = 1 := by
          rw [mul_comm, IsLocalization.mk'_spec, map_one]
        exact isUnit_iff_exists_inv.mpr
          ⟨algebraMap B S_B w * IsLocalization.mk' S_B 1 ⟨d, Submonoid.mem_powers d⟩, by
            rw [← mul_assoc, ← map_mul, ← hw]; exact hd_inv⟩
      obtain ⟨u, hu⟩ := hlc_unit
      let qk : Polynomial S_B := Polynomial.C (u⁻¹ : S_Bˣ).1 * (pk k).map (algebraMap B S_B)
      have hqk_monic : qk.Monic := by
        have hlc_q : qk.leadingCoeff = 1 := by
          rw [Polynomial.leadingCoeff, Polynomial.natDegree_C_mul (Units.ne_zero u⁻¹),
            Polynomial.coeff_C_mul, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_map_of_injective hSB_inj]
          change (u⁻¹ : S_Bˣ).1 * algebraMap B S_B lc = 1
          rw [← hu]; exact Units.inv_mul u
        exact hlc_q
      refine ⟨qk, hqk_monic, ?_⟩
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_map]
      have hcomp : ψ.comp (algebraMap B S_B) = (algebraMap A S_A).comp φ_T.toRingHom := by
        apply RingHom.ext
        intro b
        exact hψ_map b
      change ψ (u⁻¹ : S_Bˣ).1 * Polynomial.eval₂ (ψ.comp (algebraMap B S_B)) (algebraMap A S_A (z k)) (pk k) = 0
      rw [hcomp, ← Polynomial.hom_eval₂, hpk_ev k, map_zero, mul_zero]
    have hint_algA : ∀ a : A, IsIntegral S_B (algebraMap A S_A a) := by
      intro a
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
      change IsIntegral S_B (algebraMap A S_A (π f))
      induction f using MvPolynomial.induction_on with
      | C r =>
        have h1 : algebraMap A S_A (π (MvPolynomial.C r)) =
            algebraMap S_B S_A (algebraMap B S_B (MvPolynomial.C r)) := by
          change algebraMap A S_A (π (MvPolynomial.C r)) = ψ (algebraMap B S_B (MvPolynomial.C r))
          rw [IsLocalization.map_eq]
          congr 1
          change π (MvPolynomial.C r) = φ_T (MvPolynomial.C r)
          rw [← MvPolynomial.algebraMap_eq, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes]
        rw [h1]
        exact isIntegral_algebraMap
      | add f1 f2 hf1 hf2 =>
        rw [map_add π, RingHom.map_add (algebraMap A S_A)]
        exact hf1.add hf2
      | mul_X f1 i hf1 =>
        rw [map_mul π, RingHom.map_mul (algebraMap A S_A)]
        exact hf1.mul (hint_z i)
    intro y
    change IsIntegral S_B y
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (φ_T d)) y
    have hs2 := s.2
    rw [Submonoid.mem_powers_iff] at hs2
    obtain ⟨m, hm⟩ := hs2
    let dm : Submonoid.powers d := ⟨d ^ m, pow_mem (Submonoid.mem_powers d) m⟩
    have hy_eq : IsLocalization.mk' S_A a s =
        algebraMap A S_A a * algebraMap S_B S_A (IsLocalization.mk' S_B 1 dm) := by
      apply (IsLocalization.mk'_eq_iff_eq_mul (S := S_A)).mpr
      have hinv : algebraMap S_B S_A (IsLocalization.mk' S_B 1 dm) *
          algebraMap A S_A (s : A) = 1 := by
        change ψ (IsLocalization.mk' S_B 1 dm) * algebraMap A S_A (s : A) = 1
        have hs_eq : (s : A) = φ_T (dm : B) := by
          change (s : A) = φ_T (d ^ m)
          rw [← hm, map_pow]
        rw [hs_eq, ← hψ_map (dm : B), ← map_mul, IsLocalization.mk'_spec, map_one, map_one]
      rw [mul_assoc, hinv, mul_one]
    dsimp only
    rw [hy_eq]
    exact (hint_algA a).mul isIntegral_algebraMap
  obtain ⟨c, hc⟩ := exists_eval_ne_zero_fintype d hd_ne
  obtain ⟨t0, ht0, t1, ht1, ht01⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le Nat.one_lt_two hT_card)
  let t0' : T := ⟨t0, ht0⟩
  let t1' : T := ⟨t1, ht1⟩
  have ht01' : t0' ≠ t1' := fun h => ht01 (congrArg Subtype.val h)
  let ev1 : B →ₐ[K] B := MvPolynomial.aeval fun t : T =>
    if t = t0' then MvPolynomial.C (c t0') else MvPolynomial.X t
  let ev2 : B →ₐ[K] K := MvPolynomial.aeval c
  let I0 : Ideal B := ⊥
  let I1 : Ideal B := RingHom.ker ev1.toRingHom
  let I2 : Ideal B := RingHom.ker ev2.toRingHom
  have hI0p : I0.IsPrime := ⟨bot_ne_top, fun {x y} h => by simpa [I0, Ideal.mem_bot] using h⟩
  have hI1p : I1.IsPrime := RingHom.ker_isPrime ev1.toRingHom
  have hI2p : I2.IsPrime := RingHom.ker_isPrime ev2.toRingHom
  have hI01 : I0 < I1 := by
    refine lt_of_le_of_ne bot_le fun heq => ?_
    have hmem : MvPolynomial.X t0' - MvPolynomial.C (c t0') ∈ I1 := by
      show ev1 (MvPolynomial.X t0' - MvPolynomial.C (c t0')) = 0
      rw [map_sub]
      change MvPolynomial.aeval (fun t : T => if t = t0' then MvPolynomial.C (c t0') else MvPolynomial.X t) (MvPolynomial.X t0') -
        MvPolynomial.aeval (fun t : T => if t = t0' then MvPolynomial.C (c t0') else MvPolynomial.X t) (MvPolynomial.C (c t0')) = 0
      rw [MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      simp only [↓reduceIte, sub_self]
    rw [← heq] at hmem
    have h0 : MvPolynomial.X t0' - MvPolynomial.C (c t0') = (0 : B) := Ideal.mem_bot.mp hmem
    have hc0 := congrArg (fun p : B => p.coeff (Finsupp.single t0' 1)) h0
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_X', MvPolynomial.coeff_C] at hc0
    have hne0 : (0 : T →₀ ℕ) ≠ Finsupp.single t0' 1 := (Finsupp.single_ne_zero.mpr one_ne_zero).symm
    simp [hne0] at hc0
  have hI12_le : I1 ≤ I2 := by
    intro f hf
    show ev2 f = 0
    have hcomp : ∀ u : B, ev2 (ev1 u) = ev2 u := by
      intro u
      induction u using MvPolynomial.induction_on with
      | C r =>
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes]
      | add u1 u2 h1 h2 => simp [map_add, h1, h2]
      | mul_X u1 t h1 =>
        simp only [map_mul, h1]
        congr 1
        by_cases ht : t = t0'
        · subst ht
          change ev2 (MvPolynomial.aeval _ (MvPolynomial.X t0')) = ev2 (MvPolynomial.X t0')
          rw [MvPolynomial.aeval_X, if_pos rfl]
          change MvPolynomial.aeval c (MvPolynomial.C (c t0')) = MvPolynomial.aeval c (MvPolynomial.X t0')
          rw [MvPolynomial.aeval_C, MvPolynomial.aeval_X, Algebra.algebraMap_self, RingHom.id_apply]
        · change ev2 (MvPolynomial.aeval _ (MvPolynomial.X t)) = ev2 (MvPolynomial.X t)
          rw [MvPolynomial.aeval_X, if_neg ht]
    have hf' : ev1 f = 0 := hf
    rw [← hcomp f, hf', map_zero]
  have hI12 : I1 < I2 := by
    refine lt_of_le_of_ne hI12_le fun heq => ?_
    have hmem : MvPolynomial.X t1' - MvPolynomial.C (c t1') ∈ I2 := by
      show ev2 (MvPolynomial.X t1' - MvPolynomial.C (c t1')) = 0
      rw [map_sub]
      change MvPolynomial.aeval c (MvPolynomial.X t1') - MvPolynomial.aeval c (MvPolynomial.C (c t1')) = 0
      rw [MvPolynomial.aeval_X, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    rw [← heq] at hmem
    have h0 : ev1 (MvPolynomial.X t1' - MvPolynomial.C (c t1')) = 0 := hmem
    rw [map_sub] at h0
    change MvPolynomial.aeval (fun t : T => if t = t0' then MvPolynomial.C (c t0') else MvPolynomial.X t) (MvPolynomial.X t1') -
      MvPolynomial.aeval (fun t : T => if t = t0' then MvPolynomial.C (c t0') else MvPolynomial.X t) (MvPolynomial.C (c t1')) = 0 at h0
    rw [MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq] at h0
    simp only [ht01'.symm, ↓reduceIte] at h0
    have hc0 := congrArg (fun p : B => p.coeff (Finsupp.single t1' 1)) h0
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_X', MvPolynomial.coeff_C] at hc0
    have hne0 : (0 : T →₀ ℕ) ≠ Finsupp.single t1' 1 := (Finsupp.single_ne_zero.mpr one_ne_zero).symm
    simp [hne0] at hc0
  have hd_not_I2 : d ∉ I2 := by
    intro hd2
    have h0 : MvPolynomial.aeval c d = 0 := hd2
    rw [MvPolynomial.aeval_def] at h0
    exact hc h0
  have hdisj2 : Disjoint (Submonoid.powers d : Set B) (I2 : Set B) := by
    rw [Set.disjoint_left]
    rintro _ ⟨m, rfl⟩ hm
    exact hd_not_I2 (hI2p.mem_of_pow_mem m hm)
  have hdisj1 : Disjoint (Submonoid.powers d : Set B) (I1 : Set B) :=
    hdisj2.mono_right (le_of_lt hI12)
  have hdisj0 : Disjoint (Submonoid.powers d : Set B) (I0 : Set B) :=
    hdisj1.mono_right (le_of_lt hI01)
  let q0 : Ideal S_B := I0.map (algebraMap B S_B)
  let q1 : Ideal S_B := I1.map (algebraMap B S_B)
  let q2 : Ideal S_B := I2.map (algebraMap B S_B)
  have hq0p : q0.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers d) S_B I0 hI0p hdisj0
  have hq1p : q1.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers d) S_B I1 hI1p hdisj1
  have hq2p : q2.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers d) S_B I2 hI2p hdisj2
  have hq01 : q0 < q1 := by
    refine lt_of_le_of_ne (Ideal.map_mono (le_of_lt hI01)) fun heq => ne_of_lt hI01 ?_
    have h1 := congrArg (Ideal.under B) heq
    rw [IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers d) S_B hI0p hdisj0,
      IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers d) S_B hI1p hdisj1] at h1
    exact h1
  have hq12 : q1 < q2 := by
    refine lt_of_le_of_ne (Ideal.map_mono (le_of_lt hI12)) fun heq => ne_of_lt hI12 ?_
    have h1 := congrArg (Ideal.under B) heq
    rw [IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers d) S_B hI1p hdisj1,
      IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers d) S_B hI2p hdisj2] at h1
    exact h1
  letI : Algebra S_B S_A := ψ.toAlgebra
  haveI : Algebra.IsIntegral S_B S_A := ⟨hψ_int⟩
  haveI : q0.IsPrime := hq0p
  haveI : q1.IsPrime := hq1p
  haveI : q2.IsPrime := hq2p
  have hbotS : (⊥ : Ideal S_A).under S_B ≤ q0 := by
    intro x hx
    have hx0 : ψ x = 0 := Ideal.mem_bot.mp hx
    have : x = 0 := hψ_inj (by rw [hx0, map_zero])
    rw [this]; exact q0.zero_mem
  obtain ⟨Q0, _, hQ0p, hQ0u⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral (R := S_B) (S := S_A) q0 ⊥ hbotS
  obtain ⟨Q1, hQ01_le, hQ1p, hQ1u⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral (R := S_B) (S := S_A) q1 Q0
      (by rw [hQ0u]; exact le_of_lt hq01)
  obtain ⟨Q2, hQ12_le, hQ2p, hQ2u⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral (R := S_B) (S := S_A) q2 Q1
      (by rw [hQ1u]; exact le_of_lt hq12)
  have hQ01 : Q0 < Q1 := lt_of_le_of_ne hQ01_le fun heq => ne_of_lt hq01 (by rw [← hQ0u, ← hQ1u, heq])
  have hQ12 : Q1 < Q2 := lt_of_le_of_ne hQ12_le fun heq => ne_of_lt hq12 (by rw [← hQ1u, ← hQ2u, heq])
  let J0 : Ideal A := Q0.under A
  let J1 : Ideal A := Q1.under A
  let J2 : Ideal A := Q2.under A
  have hJ0p : J0.IsPrime := Ideal.IsPrime.comap (algebraMap A S_A)
  have hJ1p : J1.IsPrime := Ideal.IsPrime.comap (algebraMap A S_A)
  have hJ2p : J2.IsPrime := Ideal.IsPrime.comap (algebraMap A S_A)
  have hJ01 : J0 < J1 := by
    refine lt_of_le_of_ne (Ideal.comap_mono (le_of_lt hQ01)) fun heq => ne_of_lt hQ01 ?_
    have h1 := congrArg (Ideal.map (algebraMap A S_A)) heq
    rw [IsLocalization.map_under (Submonoid.powers (φ_T d)) S_A Q0,
      IsLocalization.map_under (Submonoid.powers (φ_T d)) S_A Q1] at h1
    exact h1
  have hJ12 : J1 < J2 := by
    refine lt_of_le_of_ne (Ideal.comap_mono (le_of_lt hQ12)) fun heq => ne_of_lt hQ12 ?_
    have h1 := congrArg (Ideal.map (algebraMap A S_A)) heq
    rw [IsLocalization.map_under (Submonoid.powers (φ_T d)) S_A Q1,
      IsLocalization.map_under (Submonoid.powers (φ_T d)) S_A Q2] at h1
    exact h1
  let P1 : Ideal R := J1.comap π.toRingHom
  let P2 : Ideal R := J2.comap π.toRingHom
  have hP1p : P1.IsPrime := Ideal.IsPrime.comap π.toRingHom
  have hP2p : P2.IsPrime := Ideal.IsPrime.comap π.toRingHom
  have hPP1 : P < P1 := by
    refine lt_of_le_of_ne (fun r hr => ?_) fun heq => ?_
    · show π r ∈ J1
      have h0 : π r = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hr
      rw [h0]; exact J1.zero_mem
    · have hJ0_ne : J1 ≠ ⊥ := ne_bot_of_gt hJ01
      obtain ⟨a, haJ1, ha0⟩ := J1.ne_bot_iff.mp hJ0_ne
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
      have hrP1 : r ∈ P1 := haJ1
      rw [← heq] at hrP1
      exact ha0 ((Ideal.Quotient.eq_zero_iff_mem).mpr hrP1)
  have hP12 : P1 < P2 := by
    refine lt_of_le_of_ne (Ideal.comap_mono (le_of_lt hJ12)) fun heq => ?_
    have hmap : ∀ J : Ideal A, (J.comap π.toRingHom).map π.toRingHom = J :=
      fun J => Ideal.map_comap_of_surjective π.toRingHom Ideal.Quotient.mk_surjective J
    have h1 := congrArg (Ideal.map π.toRingHom) heq
    rw [hmap J1, hmap J2] at h1
    exact ne_of_lt hJ12 h1
  exact hno2 P1 P2 hP1p hP2p hPP1 hP12

set_option maxHeartbeats 800000 in
theorem exists_plane_model_of_nonmaximal_prime {K : Type} [Field K] [CharZero K]
    (n : ℕ) (P : Ideal (MvPolynomial (Fin n) K)) (hP : P.IsPrime) (hnotmax : ¬ P.IsMaximal)
    (hno2 : ∀ P1 P2 : Ideal (MvPolynomial (Fin n) K),
      P1.IsPrime → P2.IsPrime → P < P1 → P1 < P2 → False) :
    ∃ (p q : MvPolynomial (Fin 2) K) (gs : Fin n → MvPolynomial (Fin 2) K)
      (h0 h1 : MvPolynomial (Fin n) K),
      Irreducible p ∧
      ¬ (p ∣ q) ∧
      MvPolynomial.aeval ![h0, h1] p ∈ P ∧
      MvPolynomial.aeval ![h0, h1] q ∉ P ∧
      (∀ k : Fin n,
        MvPolynomial.aeval ![h0, h1] (gs k) - MvPolynomial.X k * MvPolynomial.aeval ![h0, h1] q ∈ P) ∧
      (∀ F : MvPolynomial (Fin 2) K, MvPolynomial.aeval ![h0, h1] F ∈ P → p ∣ F) := by
  haveI : P.IsPrime := hP
  let R := MvPolynomial (Fin n) K
  let A := R ⧸ P
  let F := FractionRing A
  let π : R →ₐ[K] A := Ideal.Quotient.mkₐ K P
  let ι : A →ₐ[K] F := IsScalarTower.toAlgHom K A F
  have hι_inj : Function.Injective ι := IsFractionRing.injective A F
  let z : Fin n → A := fun i => π (MvPolynomial.X i)
  let zf : Fin n → F := fun i => ι (z i)
  obtain ⟨i0, hi0_trans, hall_alg_E⟩ :=
    exists_transcendental_and_alg_over_E n P hP hnotmax hno2
  have haeval_i0_inj : Function.Injective (Polynomial.aeval (z i0) : Polynomial K →ₐ[K] A) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hp0
    exact hi0_trans ⟨p, hp0, hp⟩
  have haeval_zf0_inj : Function.Injective (Polynomial.aeval (zf i0) : Polynomial K →ₐ[K] F) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    apply haeval_i0_inj
    apply hι_inj
    rw [map_zero, ← Polynomial.aeval_algHom_apply ι]
    simpa [zf] using hp
  let E : IntermediateField K F := IntermediateField.adjoin K ({zf i0} : Set F)
  -- Step 3: Primitive element in A over E = K(zf i0)
  have hadj_top : IntermediateField.adjoin E (Set.range zf) = ⊤ := by
    rw [eq_top_iff]
    intro w _
    obtain ⟨r, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := A) w
    have hmemA : ∀ a : A, ι a ∈ IntermediateField.adjoin E (Set.range zf) := by
      intro a
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
      change ι (π f) ∈ IntermediateField.adjoin E (Set.range zf)
      induction f using MvPolynomial.induction_on with
      | C c =>
        have hc : ι (π (MvPolynomial.C c)) = algebraMap E F (algebraMap K E c) := by
          rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes,
            ← IsScalarTower.algebraMap_apply K E F c]
        rw [hc]
        exact (IntermediateField.adjoin E (Set.range zf)).algebraMap_mem _
      | add f1 f2 h1 h2 => rw [map_add, map_add]; exact add_mem h1 h2
      | mul_X f1 k h1 =>
        rw [map_mul, map_mul]
        exact mul_mem h1 (IntermediateField.subset_adjoin E (Set.range zf) ⟨k, rfl⟩)
    exact div_mem (hmemA r) (hmemA s)
  haveI hfin_adj : FiniteDimensional E (IntermediateField.adjoin E (Set.range zf)) :=
    IntermediateField.finiteDimensional_adjoin (fun w hw => by
      rcases hw with ⟨j, rfl⟩
      exact (isAlgebraic_iff_isIntegral (K := E)).mp (hall_alg_E j))
  haveI hfinEF : FiniteDimensional E F := by
    let e := ((IntermediateField.equivOfEq hadj_top).trans IntermediateField.topEquiv).toLinearEquiv
    exact Module.Finite.equiv e
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  obtain ⟨α, hα⟩ := Field.exists_primitive_element E F
  -- Make E the fraction field of K[X] via ι_x
  let ι_x : Polynomial K →ₐ[K] E :=
    Polynomial.aeval (⟨zf i0, IntermediateField.mem_adjoin_simple_self K (zf i0)⟩ : E)
  have hval_ιx : ∀ u : Polynomial K, (ι_x u : F) = Polynomial.aeval (zf i0) u := by
    intro u
    refine Polynomial.induction_on' u ?_ ?_
    · intro p1 p2 h1 h2; simp [map_add, h1, h2]
    · intro m c; simp [ι_x]
  have hιx_inj : Function.Injective ι_x := by
    intro u v huv
    apply haeval_zf0_inj
    rw [← hval_ιx u, ← hval_ιx v, huv]
  letI : Algebra (Polynomial K) E := ι_x.toRingHom.toAlgebra
  haveI hfrac_E : IsFractionRing (Polynomial K) E := by
    refine
      { map_units := fun v => by
          have hv0 : (v : Polynomial K) ≠ 0 := nonZeroDivisors.ne_zero v.2
          have hne : ι_x v ≠ 0 := fun h0 => hv0 (hιx_inj (by rw [h0, map_zero]))
          exact isUnit_iff_ne_zero.mpr hne
        surj := fun e => by
          have he2 := e.2
          rw [IntermediateField.mem_adjoin_simple_iff] at he2
          obtain ⟨u, v, huv⟩ := he2
          by_cases hv : v = 0
          · refine ⟨(0, 1), ?_⟩
            have he0 : (e : F) = 0 := by rw [huv, hv, map_zero, div_zero]
            have he0' : e = 0 := Subtype.ext he0
            simp [he0']
          · refine ⟨(u, ⟨v, mem_nonZeroDivisors_of_ne_zero hv⟩), ?_⟩
            apply Subtype.ext
            change (e : F) * (ι_x v : F) = (ι_x u : F)
            rw [hval_ιx, hval_ιx, huv]
            have hne : Polynomial.aeval (zf i0) v ≠ 0 :=
              fun h0 => hv (haeval_zf0_inj (by rw [h0, map_zero]))
            exact div_mul_cancel₀ _ hne
        exists_of_eq := fun {u v} huv => ⟨1, by simp [hιx_inj huv]⟩ }
  -- Clear denominator of α = ι r / ι s to get y ∈ A with E⟮ι y⟯ = ⊤
  obtain ⟨rA, sA, hsA_nzd, hα_eq⟩ := IsFractionRing.div_surjective (A := A) α
  have hsA_ne : sA ≠ 0 := nonZeroDivisors.ne_zero hsA_nzd
  have hιs_ne : ι sA ≠ 0 := fun h0 => hsA_ne (hι_inj (by rw [h0, map_zero]))
  have hs_int : IsIntegral E (ι sA) := Algebra.IsIntegral.isIntegral (ι sA)
  let ms : Polynomial E := minpoly E (ι sA)
  have hms_irr : Irreducible ms := minpoly.irreducible hs_int
  have hms_c0 : ms.coeff 0 ≠ 0 := by
    intro h0
    have hX_dvd : Polynomial.X ∣ ms := Polynomial.X_dvd_iff.mpr h0
    rcases hX_dvd with ⟨w, hw⟩
    have hev0 : Polynomial.aeval (ι sA) ms = 0 := minpoly.aeval E (ι sA)
    rw [hw, map_mul, Polynomial.aeval_X] at hev0
    have hw0 : Polynomial.aeval (ι sA) w = 0 := (mul_eq_zero.mp hev0).resolve_left hιs_ne
    have hw_ne : w ≠ 0 := fun h => hms_irr.ne_zero (by rw [hw, h, mul_zero])
    have hdeg_lt : w.natDegree < ms.natDegree := by
      rw [hw, Polynomial.natDegree_X_mul hw_ne]
      omega
    have hle : ms.natDegree ≤ w.natDegree :=
      Polynomial.natDegree_le_of_dvd (minpoly.dvd E (ι sA) hw0) hw_ne
    omega
  obtain ⟨cs, hcs_ne, ms', hms'_eq⟩ := exists_denom_clear_poly (R := Polynomial K) (E := E) ms
  have hms'_c0 : ms'.coeff 0 ≠ 0 := by
    intro h0
    have h1 := congrArg (fun q : Polynomial E => q.coeff 0) hms'_eq
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, h0, map_zero] at h1
    have hcs_e : algebraMap (Polynomial K) E cs ≠ 0 :=
      fun h => hcs_ne (hιx_inj (by rw [map_zero]; exact h))
    exact hms_c0 ((mul_eq_zero.mp h1.symm).resolve_left hcs_e)
  have hms'_eval : Polynomial.eval₂ (Polynomial.aeval (z i0)).toRingHom sA ms' = 0 := by
    apply hι_inj
    rw [map_zero]
    change ι.toRingHom (Polynomial.eval₂ (Polynomial.aeval (z i0)).toRingHom sA ms') = 0
    rw [Polynomial.hom_eval₂]
    have hcomp : ι.toRingHom.comp (Polynomial.aeval (z i0)).toRingHom =
        (algebraMap E F).comp (algebraMap (Polynomial K) E) := by
      apply Polynomial.ringHom_ext
      · intro u
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_C]
        change ι (algebraMap K A u) = (ι_x (Polynomial.C u) : F)
        rw [hval_ιx]; simp [ι]
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_X]
        change ι (z i0) = (ι_x Polynomial.X : F)
        rw [hval_ιx]; simp [zf]
    rw [hcomp, ← Polynomial.eval₂_map, hms'_eq, Polynomial.eval₂_mul, Polynomial.eval₂_C]
    have hms0 : Polynomial.eval₂ (algebraMap E F) (ι sA) ms = 0 := minpoly.aeval E (ι sA)
    change _ * Polynomial.eval₂ (algebraMap E F) (ι sA) ms = 0
    rw [hms0, mul_zero]
  let c0 : Polynomial K := ms'.coeff 0
  let tA : A := Polynomial.eval₂ (Polynomial.aeval (z i0)).toRingHom sA ms'.divX
  have hst : sA * (-tA) = Polynomial.aeval (z i0) c0 := by
    have hsplit : ms' = Polynomial.C c0 + Polynomial.X * ms'.divX := by
      rw [add_comm, mul_comm, Polynomial.divX_mul_X_add]
    have h1 := hms'_eval
    conv_lhs at h1 => rw [hsplit]
    rw [Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_mul, Polynomial.eval₂_X] at h1
    change Polynomial.aeval (z i0) c0 + sA * tA = 0 at h1
    linear_combination -h1
  let yA : A := rA * (-tA)
  let yf : F := ι yA
  have hyf_eq : yf = α * (ι_x c0 : F) := by
    have h1 : ι sA * yf = ι rA * (ι_x c0 : F) := by
      change ι sA * ι (rA * (-tA)) = ι rA * (ι_x c0 : F)
      rw [hval_ιx, show Polynomial.aeval (zf i0) c0 = ι (Polynomial.aeval (z i0) c0) from
        Polynomial.aeval_algHom_apply ι (z i0) c0, ← hst]
      simp only [map_mul]
      ring
    have h2 : α * ι sA = ι rA := by
      change ι rA / ι sA = α at hα_eq
      rw [← hα_eq, div_mul_cancel₀ _ hιs_ne]
    apply mul_left_cancel₀ hιs_ne
    rw [h1, ← h2]
    ring
  have hyf_prim : IntermediateField.adjoin E ({yf} : Set F) = ⊤ := by
    rw [eq_top_iff, ← hα]
    rw [IntermediateField.adjoin_le_iff]
    intro w hw
    rw [Set.mem_singleton_iff] at hw
    rw [hw]
    have hc0_ne : ι_x c0 ≠ 0 := fun h => hms'_c0 (hιx_inj (by rw [h, map_zero]))
    have hα_div : α = yf / algebraMap E F (ι_x c0) := by
      rw [hyf_eq]
      exact (mul_div_cancel_right₀ α (fun h => hc0_ne (Subtype.ext h))).symm
    rw [hα_div]
    exact div_mem (IntermediateField.mem_adjoin_simple_self E yf)
      ((IntermediateField.adjoin E ({yf} : Set F)).algebraMap_mem (ι_x c0))
  obtain ⟨h1, hh1⟩ := Ideal.Quotient.mk_surjective yA
  let h0 : R := MvPolynomial.X i0
  -- Step 4: Construct primitive irreducible p, denominator q, and gs
  let mp : Polynomial E := minpoly E yf
  have hyf_int : IsIntegral E yf := Algebra.IsIntegral.isIntegral yf
  have hmp_irr : Irreducible mp := minpoly.irreducible hyf_int
  have hmp_deg : 0 < mp.natDegree := minpoly.natDegree_pos hyf_int
  obtain ⟨cp, hcp_ne, mp0, hmp0_eq⟩ := exists_denom_clear_poly (R := Polynomial K) (E := E) mp
  have hmp0_ne : mp0 ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at hmp0_eq
    have hcpe : algebraMap (Polynomial K) E cp ≠ 0 :=
      fun h => hcp_ne (hιx_inj (by rw [map_zero]; exact h))
    exact hmp_irr.ne_zero ((mul_eq_zero.mp hmp0_eq.symm).resolve_left (Polynomial.C_ne_zero.mpr hcpe))
  let mp_prim : Polynomial (Polynomial K) := mp0.primPart
  have hcont_ne : mp0.content ≠ 0 := Polynomial.content_eq_zero_iff.not.mpr hmp0_ne
  let u_mp : E := algebraMap (Polynomial K) E cp / algebraMap (Polynomial K) E mp0.content
  have hu_mp_ne : u_mp ≠ 0 := by
    apply div_ne_zero
    · exact fun h => hcp_ne (hιx_inj (by rw [map_zero]; exact h))
    · exact fun h => hcont_ne (hιx_inj (by rw [map_zero]; exact h))
  have hmp_prim_map : mp_prim.map (algebraMap (Polynomial K) E) = Polynomial.C u_mp * mp := by
    have hfac := Polynomial.eq_C_content_mul_primPart mp0
    have h1 := congrArg (Polynomial.map (algebraMap (Polynomial K) E)) hfac
    rw [hmp0_eq, Polynomial.map_mul, Polynomial.map_C] at h1
    have hce : algebraMap (Polynomial K) E mp0.content ≠ 0 :=
      fun h => hcont_ne (hιx_inj (by rw [map_zero]; exact h))
    apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hce)
    rw [← h1, ← mul_assoc, ← Polynomial.C_mul, mul_div_cancel₀ _ hce]
  have hmp_prim_irrE : Irreducible (mp_prim.map (algebraMap (Polynomial K) E)) := by
    rw [hmp_prim_map]
    exact (Associated.irreducible_iff
      ⟨Units.map Polynomial.C.toMonoidHom (Units.mk0 u_mp hu_mp_ne), mul_comm _ _⟩).mp hmp_irr
  have hmp_prim_irr : Irreducible mp_prim :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map
      (Polynomial.isPrimitive_primPart mp0)).mpr hmp_prim_irrE
  have hmp_prim_deg : 0 < mp_prim.natDegree := by
    have hle : (mp_prim.map (algebraMap (Polynomial K) E)).natDegree ≤ mp_prim.natDegree :=
      Polynomial.natDegree_map_le
    rw [hmp_prim_map, Polynomial.natDegree_C_mul hu_mp_ne] at hle
    omega
  let sw := MvPolynomial.renameEquiv K (Equiv.swap (0 : Fin 2) 1)
  let toMv2 : Polynomial (Polynomial K) ≃ₐ[K] MvPolynomial (Fin 2) K :=
    (equivPolyPolyK K).symm.trans sw
  have haeval_toMv2 : ∀ Q : Polynomial (Polynomial K),
      MvPolynomial.aeval ![zf i0, yf] (toMv2 Q) =
        Polynomial.aeval yf (Q.map (algebraMap (Polynomial K) E)) := by
    intro Q
    refine Polynomial.induction_on' Q ?_ ?_
    · intro q1 q2 h1 h2
      simp only [map_add, Polynomial.map_add, h1, h2]
    · intro m c
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [map_mul, map_pow, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.aeval_C, Polynomial.aeval_X]
      congr 1
      · have hC : toMv2 (Polynomial.C c) = Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) c := by
          change sw.toAlgHom (bwdPolyPolyK K (Polynomial.C c)) = _
          rw [bwdPolyPolyK_C, ← Polynomial.aeval_algHom_apply sw.toAlgHom]
          have hX1 : sw.toAlgHom (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) = MvPolynomial.X 0 := by
            simp [sw]
          rw [hX1]
        rw [hC, ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X, Matrix.cons_val_zero]
        change Polynomial.aeval (zf i0) c = (ι_x c : F)
        exact (hval_ιx c).symm
      · congr 1
        have hX : toMv2 Polynomial.X = MvPolynomial.X (1 : Fin 2) := by
          change sw (bwdPolyPolyK K Polynomial.X) = _
          rw [bwdPolyPolyK_X]
          simp [sw]
        rw [hX]
        simp
  have haeval_h_to_F : ∀ G : MvPolynomial (Fin 2) K,
      ι (π (MvPolynomial.aeval ![h0, h1] G)) = MvPolynomial.aeval ![zf i0, yf] G := by
    intro G
    induction G using MvPolynomial.induction_on with
    | C r =>
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes,
        AlgHom.commutes]
    | add G1 G2 hG1 hG2 => simp [map_add, hG1, hG2]
    | mul_X G1 k hG1 =>
      rw [map_mul, map_mul, map_mul, map_mul, hG1]
      congr 1
      fin_cases k
      · simp [h0, z, zf]
      · simp [yf]
        exact congrArg ι hh1
  let p : MvPolynomial (Fin 2) K := toMv2 mp_prim
  have hp_irr : Irreducible p :=
    (MulEquiv.irreducible_iff toMv2.toMulEquiv).mpr hmp_prim_irr
  have hp_mem : MvPolynomial.aeval ![h0, h1] p ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    apply hι_inj
    rw [map_zero]
    change ι (π (MvPolynomial.aeval ![h0, h1] p)) = 0
    rw [haeval_h_to_F, haeval_toMv2, hmp_prim_map, map_mul, Polynomial.aeval_C, minpoly.aeval, mul_zero]
  have hp_dvd_ker : ∀ G : MvPolynomial (Fin 2) K, MvPolynomial.aeval ![h0, h1] G ∈ P → p ∣ G := by
    intro G hG
    let Q := toMv2.symm G
    have hGQ : toMv2 Q = G := toMv2.apply_symm_apply G
    have hQ_eval : Polynomial.aeval yf (Q.map (algebraMap (Polynomial K) E)) = 0 := by
      rw [← haeval_toMv2 Q, hGQ, ← haeval_h_to_F G]
      have h0 : π (MvPolynomial.aeval ![h0, h1] G) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hG
      rw [h0, map_zero]
    have hmp_dvd : mp ∣ Q.map (algebraMap (Polynomial K) E) := minpoly.dvd E yf hQ_eval
    rcases hmp_dvd with ⟨w, hw⟩
    have hprim_dvdE : mp_prim.map (algebraMap (Polynomial K) E) ∣ Q.map (algebraMap (Polynomial K) E) := by
      refine ⟨Polynomial.C u_mp⁻¹ * w, ?_⟩
      rw [hmp_prim_map, hw]
      have : Polynomial.C u_mp * mp * (Polynomial.C u_mp⁻¹ * w) =
          Polynomial.C (u_mp * u_mp⁻¹) * (mp * w) := by
        rw [Polynomial.C_mul]; ring
      rw [this, mul_inv_cancel₀ hu_mp_ne, map_one, one_mul]
    rcases hprim_dvdE with ⟨wE, hwE⟩
    obtain ⟨cw, hcw_ne, w', hw'_eq⟩ := exists_denom_clear_poly (R := Polynomial K) (E := E) wE
    have hmap_eq : (Polynomial.C cw * Q).map (algebraMap (Polynomial K) E) =
        (mp_prim * w').map (algebraMap (Polynomial K) E) := by
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_mul, hw'_eq, hwE]
      ring
    have hQ_eq : Polynomial.C cw * Q = mp_prim * w' :=
      Polynomial.map_injective (algebraMap (Polynomial K) E) (IsFractionRing.injective (Polynomial K) E) hmap_eq
    have hprime : Prime mp_prim := UniqueFactorizationMonoid.irreducible_iff_prime.mp hmp_prim_irr
    have hmp_dvd_Q : mp_prim ∣ Q := by
      rcases hprime.dvd_or_dvd ⟨w', hQ_eq⟩ with hcw_dvd | hQ_dvd
      · exfalso
        have hle := Polynomial.natDegree_le_of_dvd hcw_dvd (Polynomial.C_ne_zero.mpr hcw_ne)
        rw [Polynomial.natDegree_C] at hle
        omega
      · exact hQ_dvd
    rcases hmp_dvd_Q with ⟨W, hW⟩
    refine ⟨toMv2 W, ?_⟩
    rw [← hGQ, hW, map_mul]
  -- Represent every zf k as polynomial in yf over E, then clear denominators in K[X]
  have hex_rk : ∀ k : Fin n, ∃ rE : Polynomial E, Polynomial.aeval yf rE = zf k := by
    intro k
    have hmem : zf k ∈ IntermediateField.adjoin E ({yf} : Set F) := by rw [hyf_prim]; trivial
    rw [IntermediateField.mem_adjoin_simple_iff] at hmem
    obtain ⟨r1, s1, hrs⟩ := hmem
    by_cases hs1 : Polynomial.aeval yf s1 = 0
    · refine ⟨0, ?_⟩
      rw [hrs, hs1, div_zero, map_zero]
    · have hndvd : ¬ (mp ∣ s1) := fun hd => hs1 (by
        rcases hd with ⟨w, rfl⟩
        rw [map_mul, minpoly.aeval, zero_mul])
      obtain ⟨a1, b1, hab1⟩ := (hmp_irr.isCoprime_or_dvd s1).resolve_right hndvd
      refine ⟨r1 * b1, ?_⟩
      have hb1 : Polynomial.aeval yf b1 * Polynomial.aeval yf s1 = 1 := by
        have h1 := congrArg (Polynomial.aeval yf) hab1
        rw [map_add, map_mul, map_mul, minpoly.aeval, mul_zero, zero_add, map_one] at h1
        exact h1
      rw [map_mul, hrs, div_eq_mul_inv]
      congr 1
      exact (eq_inv_of_mul_eq_one_left hb1)
  choose rE hrE using hex_rk
  have hex_clr : ∀ k : Fin n, ∃ (dk : Polynomial K) (rk' : Polynomial (Polynomial K)),
      dk ≠ 0 ∧ rk'.map (algebraMap (Polynomial K) E) = Polynomial.C (algebraMap (Polynomial K) E dk) * rE k := by
    intro k
    obtain ⟨dk, hdk, rk', hrk'⟩ := exists_denom_clear_poly (R := Polynomial K) (E := E) (rE k)
    exact ⟨dk, rk', hdk, hrk'⟩
  choose dk rk' hdk_ne hrk'_eq using hex_clr
  let d_all : Polynomial K := ∏ k : Fin n, dk k
  have hd_all_ne : d_all ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hdk_ne k
  let q : MvPolynomial (Fin 2) K := toMv2 (Polynomial.C d_all)
  let gs : Fin n → MvPolynomial (Fin 2) K := fun k =>
    toMv2 (Polynomial.C (∏ j ∈ Finset.univ.erase k, dk j) * rk' k)
  have hq_not_mem : MvPolynomial.aeval ![h0, h1] q ∉ P := by
    intro hqP
    have h0 : ι (π (MvPolynomial.aeval ![h0, h1] q)) = 0 := by
      change ι (Ideal.Quotient.mk P (MvPolynomial.aeval ![h0, h1] q)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hqP, map_zero]
    rw [haeval_h_to_F, haeval_toMv2, Polynomial.map_C, Polynomial.aeval_C] at h0
    have h1 : Polynomial.aeval (zf i0) d_all = 0 := by
      rw [← hval_ιx d_all]; exact h0
    exact hd_all_ne (haeval_zf0_inj (by rw [h1, map_zero]))
  have hp_ndvd_q : ¬ (p ∣ q) := by
    rintro ⟨w, hw⟩
    apply hq_not_mem
    rw [hw, map_mul]
    exact Ideal.mul_mem_right _ P hp_mem
  refine ⟨p, q, gs, h0, h1, hp_irr, hp_ndvd_q, hp_mem, hq_not_mem, ?_, hp_dvd_ker⟩
  intro k
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  apply hι_inj
  rw [map_zero]
  change ι (π (MvPolynomial.aeval ![h0, h1] (gs k) - MvPolynomial.X k * MvPolynomial.aeval ![h0, h1] q)) = 0
  rw [map_sub, map_sub, map_mul, map_mul, haeval_h_to_F, haeval_h_to_F]
  rw [haeval_toMv2, haeval_toMv2, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C,
    map_mul, Polynomial.aeval_C, Polynomial.aeval_C, hrk'_eq k, map_mul, Polynomial.aeval_C, hrE k]
  have hprod : (∏ j ∈ Finset.univ.erase k, dk j) * dk k = d_all :=
    Finset.prod_erase_mul Finset.univ dk (Finset.mem_univ k)
  change (ι_x (∏ j ∈ Finset.univ.erase k, dk j) : F) * ((ι_x (dk k) : F) * zf k) -
    zf k * (ι_x d_all : F) = 0
  rw [← mul_assoc, ← E.coe_mul, ← map_mul, hprod]
  ring

end FieldCurveAtlasAlg
