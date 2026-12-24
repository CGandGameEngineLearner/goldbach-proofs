import Mathlib
import Conjectures.CenterManuscripts.FieldCurveAtlas.Engine

namespace FieldCurveAtlasSound

open scoped Classical
open FieldCurveAtlasAux

/-! ## Section 1: Problem definitions and polynomial bridges -/

noncomputable def polQ (v : AType) : Polynomial ℚ :=
  (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X ^ t.2 : ℚ × ℕ → Polynomial ℚ)).sum

def validA {K : Type} [Field K] [NumberField K] (a : K) (l : AType) : Prop :=
  minpoly ℚ a = polQ l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤

noncomputable def valA {K : Type} [Field K] [NumberField K] (a : K) (v : AType) : K :=
  Polynomial.aeval a (polQ v)

def ZA {K : Type} [Field K] [NumberField K] (a : K) (p : PType) : Set (K × K) :=
  {u : K × K | (p.map (fun t => valA a t.1 * u.1 ^ t.2.1 * u.2 ^ t.2.2)).sum = 0}

noncomputable def polyA {K : Type} [Field K] [NumberField K] (a : K) (n : ℕ) (f : NType) :
    MvPolynomial (Fin n) K :=
  (f.map (fun t => (MvPolynomial.C (valA a t.1) : MvPolynomial (Fin n) K) *
    (t.2.map (fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) K) else 0)).prod :
    AType × List ℕ → MvPolynomial (Fin n) K)).sum

def okA (n : ℕ) (s : List NType) : Prop :=
  ∀ f ∈ s, ∀ t ∈ f, ∀ i ∈ t.2, i < n

def XA {K : Type} [Field K] [NumberField K] (a : K) (n : ℕ) (s : List NType) : Set (List K) :=
  {w : List K | ∃ u : Fin n → K, w = List.ofFn u ∧ ∀ f ∈ s, MvPolynomial.eval u (polyA a n f) = 0}

noncomputable def evA {K : Type} [Field K] [NumberField K] (a : K) (u : K × K) (p : PType) : K :=
  (p.map (fun t => valA a t.1 * u.1 ^ t.2.1 * u.2 ^ t.2.2)).sum

def UA {K : Type} [Field K] [NumberField K] (a : K) (c : CType) : Set (K × K) :=
  ZA a c.1 \ ZA a c.2.1

noncomputable def phiA {K : Type} [Field K] [NumberField K] (a : K) (c : CType) (u : K × K) : List K :=
  c.2.2.map (fun g => evA a u g / evA a u c.2.1)

def goodA {K : Type} [Field K] [NumberField K] (a : K) (c : CType) : Prop :=
  (ZA a c.1 ∩ ZA a c.2.1).Finite ∧ Set.InjOn (phiA a c) (UA a c)

noncomputable def polF (v : AFType) : Polynomial ℚ :=
  ((List.range v.length).map (fun k => Polynomial.C (fracVal (v.getD k fracZero)) * Polynomial.X ^ k)).sum

noncomputable def upPoly (Q : List ℤ) : Polynomial ℤ :=
  ((List.range Q.length).map (fun k => Polynomial.C (Q.getD k 0) * Polynomial.X ^ k)).sum

lemma list_sum_range {R : Type} [AddCommMonoid R] (n : ℕ) (f : ℕ → R) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, ih]

lemma polF_coeff (v : AFType) (k : ℕ) :
    (polF v).coeff k = if k < v.length then fracVal (v.getD k fracZero) else 0 := by
  unfold polF
  have hgen : ∀ n : ℕ,
      (((List.range n).map (fun i => Polynomial.C (fracVal (v.getD i fracZero)) * Polynomial.X ^ i)).sum).coeff k =
        if k < n then fracVal (v.getD k fracZero) else 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        Polynomial.coeff_add, ih, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hkn : k < n
      · have hne : k ≠ n := by omega
        have hlt : k < n + 1 := by omega
        simp [hkn, hne, hlt]
      · by_cases hke : k = n
        · subst hke; simp
        · have hlt : ¬ k < n + 1 := by omega
          simp [hkn, hke, hlt]
  exact hgen v.length

lemma polQ_eq_range (v : AType) :
    polQ v = ((List.range v.length).map (fun k => Polynomial.C (v.getD k 0) * Polynomial.X ^ k)).sum := by
  unfold polQ
  have hzip : ∀ (l : List ℚ) (s : ℕ),
      ((l.zipIdx s).map (fun t => Polynomial.C t.1 * Polynomial.X ^ t.2)).sum =
      ((List.range l.length).map (fun k => Polynomial.C (l.getD k 0) * Polynomial.X ^ (s + k))).sum := by
    intro l
    induction l with
    | nil => intro s; simp
    | cons hd tl ih =>
      intro s
      simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, List.length_cons,
        List.range_succ_eq_map, List.map_map, Function.comp_def, add_zero, List.getD_cons_zero]
      rw [ih (s + 1)]
      congr 1
      congr 1
      apply List.map_congr_left
      intro k _
      simp only [List.getD_cons_succ]
      congr 2
      omega
  simpa using hzip v 0

lemma polF_convA (v : AType) : polF (convA v) = polQ v := by
  rw [polQ_eq_range]
  unfold polF convA
  simp only [List.length_map]
  congr 1
  apply List.map_congr_left
  intro k hk
  rw [List.mem_range] at hk
  have hgd : (v.map ofRat).getD k fracZero = ofRat (v.getD k 0) := by
    simp [List.getD_eq_getElem?_getD, hk]
  rw [hgd, fracVal_ofRat]

lemma polQ_backA {v : AFType} (hv : allRedAF v = true) : polQ (backA v) = polF v := by
  rw [polQ_eq_range]
  unfold polF backA
  simp only [List.length_map]
  congr 1
  apply List.map_congr_left
  intro k hk
  rw [List.mem_range] at hk
  have hgd : (v.map backFrac).getD k 0 = backFrac (v.getD k fracZero) := by
    simp [List.getD_eq_getElem?_getD, hk]
  have hmem : v.getD k fracZero ∈ v := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    exact List.getElem_mem hk
  unfold allRedAF at hv
  rw [List.all_eq_true] at hv
  rw [hgd, backFrac_eq_fracVal (hv _ hmem)]

lemma exists_af_of_poly (q : Polynomial ℚ) : ∃ v : AFType, polF v = q ∧ allRedAF v = true := by
  refine ⟨(List.range (q.natDegree + 1)).map (fun k => ofRat (q.coeff k)), ?_, ?_⟩
  · ext k
    rw [polF_coeff]
    simp only [List.length_map, List.length_range]
    by_cases hk : k < q.natDegree + 1
    · simp only [hk, ↓reduceIte]
      have hgd : ((List.range (q.natDegree + 1)).map (fun j => ofRat (q.coeff j))).getD k fracZero =
          ofRat (q.coeff k) := by
        simp [List.getD_eq_getElem?_getD, hk]
      rw [hgd, fracVal_ofRat]
    · simp only [hk, ↓reduceIte]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  · unfold allRedAF
    simp only [List.all_eq_true, List.mem_map]
    rintro _ ⟨k, _, rfl⟩
    exact fracIsRed_ofRat _

lemma checkDeg_spec {l : AFType} {e : ℕ} (h : checkDeg l e = true) :
    1 ≤ e ∧ (polF l).natDegree = e ∧ (polF l).Monic := by
  unfold checkDeg at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, fracIsZero_iff, fracVal_add, fracVal_neg,
    fracVal_one, List.all_eq_true, List.mem_range] at h
  rcases h with ⟨⟨he1, hlead⟩, hhi⟩
  have hle : (polF l).natDegree ≤ e := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    rw [polF_coeff]
    split_ifs with hkl
    · have := hhi k hkl
      simp only [hk, ↓reduceIte, fracIsZero_iff] at this
      exact this
    · rfl
  have hce : (polF l).coeff e = 1 := by
    rw [polF_coeff]
    by_cases hel : e < l.length
    · simp only [hel, ↓reduceIte]; linarith
    · exfalso
      have h0 : l.getD e fracZero = fracZero := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hel)]
      rw [h0, fracVal_zero] at hlead
      norm_num at hlead
  have hdeg : (polF l).natDegree = e :=
    le_antisymm hle (Polynomial.le_natDegree_of_ne_zero (by rw [hce]; exact one_ne_zero))
  refine ⟨he1, hdeg, ?_⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hce]

/-! ## Section 2: Evaluation of Space 1, 2, 3 SPolys -/

lemma toMvPoly_spOfAF (v : AFType) :
    toMvPoly (spOfAF v) = Polynomial.aeval (MvPolynomial.X 0) (polF v) := by
  unfold spOfAF toMvPoly polF
  rw [map_list_sum, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  simp only [Function.comp_def, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
  have hmon : monToFinsupp [k] = Finsupp.single 0 k := by
    ext j
    rw [monToFinsupp_apply, Finsupp.single_apply]
    cases j <;> simp
  rw [hmon, MvPolynomial.X_pow_eq_monomial, MvPolynomial.algebraMap_eq,
    MvPolynomial.C_mul_monomial, mul_one]

lemma aeval_toMvPoly_spOfAF {Ω : Type} [CommRing Ω] [Algebra ℚ Ω]
    (v : AFType) (val : ℕ → Ω) :
    MvPolynomial.aeval val (toMvPoly (spOfAF v)) = Polynomial.aeval (val 0) (polF v) := by
  rw [toMvPoly_spOfAF, ← Polynomial.aeval_algHom_apply (MvPolynomial.aeval val) (MvPolynomial.X 0),
    MvPolynomial.aeval_X]

noncomputable def evPF {Ω : Type} [CommRing Ω] [Algebra ℚ Ω] (α : Ω) (u : Ω × Ω) (p : PFType) : Ω :=
  (p.map (fun t => Polynomial.aeval α (polF t.1) * u.1 ^ t.2.1 * u.2 ^ t.2.2)).sum

lemma evPF_eq_evA {K : Type} [Field K] [NumberField K] (a : K) (u : K × K)
    {p : PFType} (hp : allRedPF p = true) :
    evPF a u p = evA a u (backP p) := by
  unfold evPF evA backP
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro t ht
  unfold allRedPF at hp
  rw [List.all_eq_true] at hp
  simp only [Function.comp_def, valA, polQ_backA (hp t ht)]

lemma aeval_mon012 {Ω : Type} [CommRing Ω] [Algebra ℚ Ω] (val : ℕ → Ω) (i j : ℕ) :
    MvPolynomial.aeval val (toMvPoly [(fracOne, [0, i, j])]) = val 1 ^ i * val 2 ^ j := by
  have hmon : monToFinsupp [0, i, j] = Finsupp.single 1 i + Finsupp.single 2 j := by
    ext k
    rw [monToFinsupp_apply, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
    match k with
    | 0 => simp
    | 1 => simp
    | 2 => simp
    | k + 3 => simp
  unfold toMvPoly
  simp only [List.map_singleton, List.sum_singleton, hmon, fracVal_one, MvPolynomial.aeval_monomial,
    map_one, one_mul]
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  simp [Finsupp.prod_single_index]

lemma aeval_toMvPoly_spOfPF {Ω : Type} [CommRing Ω] [Algebra ℚ Ω]
    (p : PFType) (val : ℕ → Ω) :
    MvPolynomial.aeval val (toMvPoly (spOfPF p)) = evPF (val 0) (val 1, val 2) p := by
  unfold spOfPF evPF
  rw [toMvPoly_flatten, map_list_sum, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_def, toMvPoly_mul, map_mul, aeval_toMvPoly_spOfAF, aeval_mon012]
  ring

noncomputable def univPolyAt {Ω : Type} [CommRing Ω] [Algebra ℚ Ω]
    (α : Ω) (R : List AFType) : Polynomial Ω :=
  ((List.range R.length).map (fun k => Polynomial.C (Polynomial.aeval α (polF (R.getD k []))) * Polynomial.X ^ k)).sum

lemma univPolyAt_coeff {Ω : Type} [CommRing Ω] [Algebra ℚ Ω]
    (α : Ω) (R : List AFType) (k : ℕ) :
    (univPolyAt α R).coeff k =
      if k < R.length then Polynomial.aeval α (polF (R.getD k [])) else 0 := by
  unfold univPolyAt
  have gen : ∀ n : ℕ,
      (((List.range n).map (fun i => Polynomial.C (Polynomial.aeval α (polF (R.getD i []))) * Polynomial.X ^ i)).sum).coeff k =
        if k < n then Polynomial.aeval α (polF (R.getD k [])) else 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        Polynomial.coeff_add, ih, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hkn : k < n
      · have hne : k ≠ n := by omega
        have hlt : k < n + 1 := by omega
        simp [hkn, hne, hlt]
      · by_cases hke : k = n
        · subst hke; simp
        · have hlt : ¬ k < n + 1 := by omega
          simp [hkn, hke, hlt]
  exact gen R.length

lemma aeval_toMvPoly_spOfUnivX {Ω : Type} [CommRing Ω] [Algebra ℚ Ω]
    (R : List AFType) (val : ℕ → Ω) :
    MvPolynomial.aeval val (toMvPoly (spOfUnivX R)) =
      Polynomial.eval (val 1) (univPolyAt (val 0) R) := by
  unfold spOfUnivX univPolyAt
  rw [toMvPoly_flatten, map_list_sum, show Polynomial.eval (val 1) _ =
      Polynomial.evalRingHom (val 1) _ from rfl, map_list_sum, List.map_map, List.map_map,
    List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  simp only [Function.comp_def, toMvPoly_mul, map_mul, aeval_toMvPoly_spOfAF, aeval_mon012,
    pow_zero, mul_one, Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]

lemma aeval_toMvPoly_spOfUnivY {Ω : Type} [CommRing Ω] [Algebra ℚ Ω]
    (R : List AFType) (val : ℕ → Ω) :
    MvPolynomial.aeval val (toMvPoly (spOfUnivY R)) =
      Polynomial.eval (val 2) (univPolyAt (val 0) R) := by
  unfold spOfUnivY univPolyAt
  rw [toMvPoly_flatten, map_list_sum, show Polynomial.eval (val 2) _ =
      Polynomial.evalRingHom (val 2) _ from rfl, map_list_sum, List.map_map, List.map_map,
    List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  simp only [Function.comp_def, toMvPoly_mul, map_mul, aeval_toMvPoly_spOfAF, aeval_mon012,
    pow_zero, one_mul, Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]

lemma aeval_toMvPoly_spProdVarsShift {Ω : Type} [CommRing Ω] [Algebra ℚ Ω]
    (idxs : List ℕ) (val : ℕ → Ω) :
    MvPolynomial.aeval val (toMvPoly (spProdVarsShift idxs)) =
      (idxs.map (fun i => val (i + 1))).prod := by
  unfold spProdVarsShift
  have gen : ∀ (l : List ℕ) (acc : SPoly),
      MvPolynomial.aeval val (toMvPoly (l.foldl (fun a i => spMul a (spVar (i + 1))) acc)) =
        MvPolynomial.aeval val (toMvPoly acc) * (l.map (fun i => val (i + 1))).prod := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons hd tl ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.prod_cons]
      rw [ih, toMvPoly_mul, toMvPoly_var, map_mul, MvPolynomial.aeval_X, mul_assoc]
  simpa [toMvPoly_one] using gen idxs spOne

lemma aeval_toMvPoly_spOfNF {Ω : Type} [CommRing Ω] [Algebra ℚ Ω]
    (f : NFType) (val : ℕ → Ω) :
    MvPolynomial.aeval val (toMvPoly (spOfNF f)) =
      (f.map (fun t => Polynomial.aeval (val 0) (polF t.1) * (t.2.map (fun i => val (i + 1))).prod)).sum := by
  unfold spOfNF
  rw [toMvPoly_flatten, map_list_sum, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_def, toMvPoly_mul, map_mul, aeval_toMvPoly_spOfAF,
    aeval_toMvPoly_spProdVarsShift]

lemma eval_polyA_eq_spOfNF {K : Type} [Field K] [NumberField K] (a : K) (n : ℕ)
    (f : NType) (hf : ∀ t ∈ f, ∀ i ∈ t.2, i < n) (u : Fin n → K) :
    MvPolynomial.eval u (polyA a n f) =
      MvPolynomial.aeval (fun k => if k = 0 then a else if h : k - 1 < n then u ⟨k - 1, h⟩ else 0)
        (toMvPoly (spOfNF (convN f))) := by
  rw [aeval_toMvPoly_spOfNF]
  unfold polyA convN
  rw [map_list_sum, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t ht
  simp only [Function.comp_def, map_mul, MvPolynomial.eval_C, map_list_prod, List.map_map,
    valA, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, polF_convA]
  congr 1
  congr 1
  apply List.map_congr_left
  intro i hi
  have hlt : i < n := hf t ht i hi
  simp only [Function.comp_def, hlt, ↓reduceDIte, MvPolynomial.eval_X]

lemma le_maxTermLen_of_mem {f : NFType} {t : AFType × List ℕ} (ht : t ∈ f) :
    t.2.length ≤ maxTermLen f := by
  unfold maxTermLen
  have gen : ∀ (l : NFType) (m : ℕ), m ≤ l.foldl (fun a s => max a s.2.length) m ∧
      ∀ s ∈ l, s.2.length ≤ l.foldl (fun a s => max a s.2.length) m := by
    intro l
    induction l with
    | nil => intro m; exact ⟨le_rfl, fun _ h => by cases h⟩
    | cons hd tl ih =>
      intro m
      obtain ⟨h1, h2⟩ := ih (max m hd.2.length)
      refine ⟨le_trans (le_max_left _ _) h1, fun s hs => ?_⟩
      rcases List.mem_cons.mp hs with rfl | hs'
      · exact le_trans (le_max_right _ _) h1
      · exact h2 s hs'
  exact (gen f 0).2 t ht

lemma aeval_toMvPoly_spProdGS {Ω : Type} [CommRing Ω] [Algebra ℚ Ω]
    (gs : List PFType) (idxs : List ℕ) (val : ℕ → Ω) :
    MvPolynomial.aeval val (toMvPoly (spProdGS gs idxs)) =
      (idxs.map (fun i => evPF (val 0) (val 1, val 2) (gs.getD i []))).prod := by
  unfold spProdGS
  have gen : ∀ (l : List ℕ) (acc : SPoly),
      MvPolynomial.aeval val (toMvPoly (l.foldl (fun a i => spMul a (spOfPF (gs.getD i []))) acc)) =
        MvPolynomial.aeval val (toMvPoly acc) *
          (l.map (fun i => evPF (val 0) (val 1, val 2) (gs.getD i []))).prod := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons hd tl ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.prod_cons]
      rw [ih, toMvPoly_mul, map_mul, aeval_toMvPoly_spOfPF, mul_assoc]
  simpa [toMvPoly_one] using gen idxs spOne

lemma list_prod_div_pow {K : Type} [Field K] (q : K) (hq : q ≠ 0) (l : List K) :
    q ^ l.length * (l.map (fun x => x / q)).prod = l.prod := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.length_cons, List.map_cons, List.prod_cons, pow_succ']
    calc
      q * q ^ tl.length * (hd / q * (tl.map (fun x => x / q)).prod)
        = (q * (hd / q)) * (q ^ tl.length * (tl.map (fun x => x / q)).prod) := by ring
      _ = hd * tl.prod := by rw [mul_div_cancel₀ _ hq, ih]

lemma aeval_toMvPoly_spSubstNF {K : Type} [Field K] [Algebra ℚ K]
    (f : NFType) (gs : List PFType) (q : PFType) (val : ℕ → K)
    (hq : evPF (val 0) (val 1, val 2) q ≠ 0) :
    MvPolynomial.aeval val (toMvPoly (spSubstNF f gs q)) =
      (evPF (val 0) (val 1, val 2) q) ^ (maxTermLen f) *
        (f.map (fun t => Polynomial.aeval (val 0) (polF t.1) *
          (t.2.map (fun i => evPF (val 0) (val 1, val 2) (gs.getD i []) /
            evPF (val 0) (val 1, val 2) q)).prod)).sum := by
  set qv := evPF (val 0) (val 1, val 2) q
  set df := maxTermLen f
  have hmul_sum : ∀ l : List K, qv ^ df * l.sum = (l.map (qv ^ df * ·)).sum := by
    intro l; induction l with | nil => simp | cons hd tl ih => simp [mul_add, ih]
  unfold spSubstNF
  rw [toMvPoly_flatten, map_list_sum, List.map_map, List.map_map, hmul_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t ht
  simp only [Function.comp_def, toMvPoly_mul, toMvPoly_pow, map_mul, map_pow,
    aeval_toMvPoly_spOfAF, aeval_toMvPoly_spProdGS, aeval_toMvPoly_spOfPF]
  have hle : t.2.length ≤ df := le_maxTermLen_of_mem ht
  have hpow : qv ^ df = qv ^ (df - t.2.length) * qv ^ t.2.length := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  have hprod := list_prod_div_pow qv hq (t.2.map (fun i => evPF (val 0) (val 1, val 2) (gs.getD i [])))
  rw [List.length_map, List.map_map] at hprod
  simp only [Function.comp_def] at hprod
  rw [hpow]
  calc
    Polynomial.aeval (val 0) (polF t.1) *
        ((t.2.map (fun i => evPF (val 0) (val 1, val 2) (gs.getD i []))).prod * qv ^ (df - t.2.length))
      = Polynomial.aeval (val 0) (polF t.1) *
        ((qv ^ t.2.length * (t.2.map (fun i => evPF (val 0) (val 1, val 2) (gs.getD i []) / qv)).prod) *
          qv ^ (df - t.2.length)) := by rw [hprod]
    _ = qv ^ (df - t.2.length) * qv ^ t.2.length *
        (Polynomial.aeval (val 0) (polF t.1) *
          (t.2.map (fun i => evPF (val 0) (val 1, val 2) (gs.getD i []) / qv)).prod) := by ring

lemma aeval_toMvPoly_spComposePF {Ω : Type} [CommRing Ω] [Algebra ℚ Ω]
    (p : PFType) (h0 h1 : NFType) (val : ℕ → Ω) :
    MvPolynomial.aeval val (toMvPoly (spComposePF p h0 h1)) =
      evPF (val 0)
        (MvPolynomial.aeval val (toMvPoly (spOfNF h0)),
         MvPolynomial.aeval val (toMvPoly (spOfNF h1))) p := by
  unfold spComposePF evPF
  rw [toMvPoly_flatten, map_list_sum, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_def, toMvPoly_mul, toMvPoly_pow, map_mul, map_pow,
    aeval_toMvPoly_spOfAF]
  ring

def weilVal {Ω : Type} (α : Ω) (y : ℕ → Ω) : ℕ → Ω :=
  fun k => if k = 0 then α else y (k - 1)

def liftWeil {Ω : Type} [CommRing Ω] (e : ℕ) (α : Ω) (y : ℕ → Ω) : ℕ → Ω :=
  fun k => if k = 0 then α else ∑ t ∈ Finset.range e, y ((k - 1) * e + t) * α ^ t

lemma aeval_toMvPoly_spWeilZ {Ω : Type} [CommRing Ω] [Algebra ℚ Ω]
    (e i : ℕ) (α : Ω) (y : ℕ → Ω) :
    MvPolynomial.aeval (weilVal α y) (toMvPoly (spWeilZ e i)) =
      ∑ t ∈ Finset.range e, y (i * e + t) * α ^ t := by
  unfold spWeilZ
  rw [toMvPoly_flatten, map_list_sum, List.map_map, List.map_map, list_sum_range]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Function.comp_def, toMvPoly_mul, toMvPoly_var, toMvPoly_pow, map_mul, map_pow,
    MvPolynomial.aeval_X, weilVal, Nat.add_eq_zero_iff, one_ne_zero, false_and, ↓reduceIte,
    show 1 + i * e + t - 1 = i * e + t by omega]

lemma aeval_toMvPoly_spSubstWeilMon {Ω : Type} [CommRing Ω] [Algebra ℚ Ω]
    (e : ℕ) (m : Monom) (α : Ω) (y : ℕ → Ω) :
    MvPolynomial.aeval (weilVal α y) (toMvPoly (spSubstWeilMon e m)) =
      (monToFinsupp m).prod (fun k d => (liftWeil e α y k) ^ d) := by
  unfold spSubstWeilMon
  have hgen : ∀ n : ℕ,
      MvPolynomial.aeval (weilVal α y)
        (toMvPoly ((List.range n).foldl (fun acc k =>
          spMul acc (spPow (if k = 0 then spVar 0 else spWeilZ e (k - 1)) (m.getD k 0))) spOne)) =
        ∏ k ∈ Finset.range n, (liftWeil e α y k) ^ (m.getD k 0) := by
    intro n
    induction n with
    | zero => simp [toMvPoly_one]
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        toMvPoly_mul, map_mul, ih, Finset.prod_range_succ, toMvPoly_pow, map_pow]
      congr 2
      by_cases hn : n = 0
      · subst hn
        simp [toMvPoly_var, weilVal, liftWeil]
      · simp only [hn, ↓reduceIte, aeval_toMvPoly_spWeilZ, liftWeil]
  rw [hgen m.length]
  symm
  have hsub : (monToFinsupp m).support ⊆ Finset.range m.length := by
    intro k hk
    rw [Finset.mem_range]
    rw [Finsupp.mem_support_iff, monToFinsupp_apply] at hk
    by_contra hge
    have h0 : m.getD k 0 = 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hge)]
    exact hk h0
  rw [Finsupp.prod_of_support_subset _ hsub _ (fun _ _ => pow_zero _)]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [monToFinsupp_apply]

lemma aeval_toMvPoly_spSubstWeil {Ω : Type} [CommRing Ω] [Algebra ℚ Ω]
    (e : ℕ) (F : SPoly) (α : Ω) (y : ℕ → Ω) :
    MvPolynomial.aeval (weilVal α y) (toMvPoly (spSubstWeil e F)) =
      MvPolynomial.aeval (liftWeil e α y) (toMvPoly F) := by
  unfold spSubstWeil
  rw [toMvPoly_flatten, map_list_sum, List.map_map, List.map_map]
  conv_rhs => unfold toMvPoly; rw [map_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_def, toMvPoly_scale, map_mul, MvPolynomial.aeval_C,
    aeval_toMvPoly_spSubstWeilMon, MvPolynomial.aeval_monomial]

lemma aeval_toMvPoly_spNoVar0 {K : Type} [Field K] [Algebra ℚ K]
    (G : SPoly) (hG : spNoVar0 G = true) (α : K) (y : ℕ → ℚ) :
    MvPolynomial.aeval (weilVal α (fun j => algebraMap ℚ K (y j))) (toMvPoly G) =
      algebraMap ℚ K (MvPolynomial.aeval (weilVal 0 y) (toMvPoly G)) := by
  unfold spNoVar0 at hG
  rw [List.all_eq_true] at hG
  unfold toMvPoly
  rw [map_list_sum, map_list_sum, map_list_sum, List.map_map, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t ht
  have ht0 : t.2.getD 0 0 = 0 := decide_eq_true_eq.mp (hG t ht)
  simp only [Function.comp_def, MvPolynomial.aeval_monomial, map_mul, map_finsuppProd]
  congr 1
  refine Finsupp.prod_congr fun k hk => ?_
  have hk0 : k ≠ 0 := by
    intro h0
    subst h0
    rw [Finsupp.mem_support_iff, monToFinsupp_apply] at hk
    exact hk ht0
  simp only [weilVal, hk0, ↓reduceIte, map_pow]

lemma aeval_toMvPoly_spSumT {Ω : Type} [CommRing Ω] [Algebra ℚ Ω]
    (Gs : List SPoly) (val : ℕ → Ω) :
    MvPolynomial.aeval val (toMvPoly (spSumT Gs)) =
      ∑ r ∈ Finset.range Gs.length, MvPolynomial.aeval val (toMvPoly (Gs.getD r [])) * (val 0) ^ r := by
  unfold spSumT
  rw [toMvPoly_flatten, map_list_sum, List.map_map, List.map_map, list_sum_range]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Function.comp_def, toMvPoly_mul, toMvPoly_pow, toMvPoly_var, map_mul, map_pow,
    MvPolynomial.aeval_X]

lemma aeval_toMvPoly_spOfIntShift {Ω : Type} [CommRing Ω] [Algebra ℚ Ω]
    (v k : ℕ) (Q : List ℤ) (val : ℕ → Ω) :
    MvPolynomial.aeval val (toMvPoly (spOfIntShift v k Q)) =
      (val v) ^ k * Polynomial.aeval (val v) (upPoly Q) := by
  have hmul_sum : ∀ l : List Ω, (val v) ^ k * l.sum = (l.map ((val v) ^ k * ·)).sum := by
    intro l; induction l with | nil => simp | cons hd tl ih => simp [mul_add, ih]
  unfold spOfIntShift upPoly
  rw [toMvPoly_flatten, map_list_sum, map_list_sum, List.map_map, List.map_map,
    hmul_sum, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_def, toMvPoly_scale, toMvPoly_pow, toMvPoly_var, map_mul, map_pow,
    MvPolynomial.aeval_C, MvPolynomial.aeval_X, Polynomial.aeval_C, Polynomial.aeval_X,
    fracVal, Nat.zero_add, Nat.cast_one, div_one, map_intCast, pow_add, eq_intCast]
  ring

/-! ## Section 3: Univariate polynomial mod l and point evaluation soundness -/

lemma polF_afAdd (p q : AFType) : polF (afAdd p q) = polF p + polF q := by
  ext k
  rw [Polynomial.coeff_add, polF_coeff, polF_coeff, polF_coeff]
  unfold afAdd
  simp only [List.length_map, List.length_range]
  by_cases hkm : k < max p.length q.length
  · simp only [hkm, ↓reduceIte]
    have hgd : ((List.range (max p.length q.length)).map
        (fun i => fracAdd (p.getD i fracZero) (q.getD i fracZero))).getD k fracZero =
        fracAdd (p.getD k fracZero) (q.getD k fracZero) := by
      simp [List.getD_eq_getElem?_getD, hkm]
    rw [hgd, fracVal_add]
    congr 1
    · by_cases hp : k < p.length
      · simp [hp]
      · simp [hp, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hp), fracVal_zero]
    · by_cases hq : k < q.length
      · simp [hq]
      · simp [hq, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hq), fracVal_zero]
  · have hp : ¬ k < p.length := fun h => hkm (lt_of_lt_of_le h (le_max_left _ _))
    have hq : ¬ k < q.length := fun h => hkm (lt_of_lt_of_le h (le_max_right _ _))
    simp [hkm, hp, hq]

lemma polF_afMul (p q : AFType) : polF (afMul p q) = polF p * polF q := by
  ext k
  rw [polF_coeff, Polynomial.coeff_mul]
  unfold afMul
  simp only [List.length_map, List.length_range]
  have hfold : ∀ (n : ℕ) (acc : Frac),
      fracVal ((List.range n).foldl
        (fun a i => fracAdd a (fracMul (p.getD i fracZero) (q.getD (k - i) fracZero))) acc) =
        fracVal acc + ∑ i ∈ Finset.range n,
          fracVal (p.getD i fracZero) * fracVal (q.getD (k - i) fracZero) := by
    intro n
    induction n with
    | zero => intro acc; simp
    | succ n ih =>
      intro acc
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        fracVal_add, fracVal_mul, ih, Finset.sum_range_succ]
      ring
  have hgetP : ∀ i, fracVal (p.getD i fracZero) = (polF p).coeff i := by
    intro i
    rw [polF_coeff]
    split_ifs with hi
    · rfl
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi), fracVal_zero]
  have hgetQ : ∀ j, fracVal (q.getD j fracZero) = (polF q).coeff j := by
    intro j
    rw [polF_coeff]
    split_ifs with hj
    · rfl
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj), fracVal_zero]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (polF p).coeff i * (polF q).coeff j)]
  by_cases hk : k < p.length + q.length
  · simp only [hk, ↓reduceIte]
    have hgd : ((List.range (p.length + q.length)).map (fun j =>
        (List.range (j + 1)).foldl (fun acc i =>
          fracAdd acc (fracMul (p.getD i fracZero) (q.getD (j - i) fracZero))) fracZero)).getD k fracZero =
        (List.range (k + 1)).foldl (fun acc i =>
          fracAdd acc (fracMul (p.getD i fracZero) (q.getD (k - i) fracZero))) fracZero := by
      simp [List.getD_eq_getElem?_getD, hk]
    rw [hgd, hfold (k + 1) fracZero, fracVal_zero, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hgetP i, hgetQ (k - i)]
  · simp only [hk, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    by_cases hp : i < p.length
    · have hq : ¬ (k - i < q.length) := by omega
      rw [polF_coeff q (k - i), if_neg hq, mul_zero]
    · rw [polF_coeff p i, if_neg hp, zero_mul]

lemma polyModStep_spec {l : AFType} {e : ℕ} (hl : checkDeg l e = true) (r : AFType) :
    (polyModStep l e r).length ≤ max e (r.length - 1) ∧
    (r.length ≤ e → (polyModStep l e r).length ≤ e) ∧
    (e < r.length → (polyModStep l e r).length = r.length - 1) ∧
    polF l ∣ (polF r - polF (polyModStep l e r)) := by
  obtain ⟨_, hdeg, hmon⟩ := checkDeg_spec hl
  unfold polyModStep
  split_ifs with hle
  · refine ⟨le_trans hle (le_max_left _ _), fun _ => hle, fun h => by omega, ?_⟩
    rw [sub_self]
    exact dvd_zero _
  · dsimp only
    refine ⟨by simp, fun h => absurd h hle, fun _ => by simp, ?_⟩
    set m := r.length - 1
    set c := fracVal (r.getD m fracZero)
    refine ⟨Polynomial.C c * Polynomial.X ^ (m - e), ?_⟩
    ext k
    rw [Polynomial.coeff_sub, ← mul_assoc, Polynomial.coeff_mul_X_pow',
      polF_coeff, polF_coeff]
    simp only [List.length_map, List.length_range]
    have hcoeff_l : ∀ j, (polF l).coeff j = fracVal (l.getD j fracZero) := by
      intro j
      rw [polF_coeff]
      split_ifs with hj
      · rfl
      · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj), fracVal_zero]
    by_cases hkm : k < m
    · have hkr : k < r.length := by omega
      simp only [hkr, hkm, ↓reduceIte]
      have hgd : ((List.range m).map (fun j =>
          if m - e ≤ j then fracAdd (r.getD j fracZero) (fracNeg (fracMul (r.getD m fracZero) (l.getD (j - (m - e)) fracZero)))
          else r.getD j fracZero)).getD k fracZero =
          if m - e ≤ k then fracAdd (r.getD k fracZero) (fracNeg (fracMul (r.getD m fracZero) (l.getD (k - (m - e)) fracZero)))
          else r.getD k fracZero := by
        simp [List.getD_eq_getElem?_getD, hkm]
      rw [hgd]
      split_ifs with hme
      · rw [Polynomial.coeff_mul_C, fracVal_add, fracVal_neg, fracVal_mul, hcoeff_l (k - (m - e))]
        change fracVal (r.getD k fracZero) - (fracVal (r.getD k fracZero) + -(c * fracVal (l.getD (k - (m - e)) fracZero))) =
          fracVal (l.getD (k - (m - e)) fracZero) * c
        ring
      · ring
    · by_cases hke : k = m
      · subst hke
        have hkr : m < r.length := by omega
        have hme : m - e ≤ m := by omega
        have hsub : m - (m - e) = e := by omega
        simp only [hkr, lt_irrefl, ↓reduceIte, hme, hsub, sub_zero, Polynomial.coeff_mul_C]
        have hlead : (polF l).coeff e = 1 := by
          rw [← hdeg]; exact hmon.leadingCoeff
        rw [hlead, one_mul]
      · have hkr : ¬ k < r.length := by omega
        simp only [hkr, hkm, ↓reduceIte, sub_zero]
        split_ifs with hme
        · rw [Polynomial.coeff_mul_C]
          have hgt : e < k - (m - e) := by omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
        · rfl

lemma polyMod_spec {l : AFType} {e : ℕ} (hl : checkDeg l e = true) (r : AFType) :
    (polyMod l e r).length ≤ e ∧ polF l ∣ (polF r - polF (polyMod l e r)) := by
  unfold polyMod
  have hcomm : ∀ (n : ℕ) (a : AFType),
      (n + 1).rec (motive := fun _ => AFType) a (fun _ b => polyModStep l e b) =
      n.rec (motive := fun _ => AFType) (polyModStep l e a) (fun _ b => polyModStep l e b) := by
    intro n
    induction n with
    | zero => intro a; rfl
    | succ n ih =>
      intro a
      change polyModStep l e ((n + 1).rec (motive := fun _ => AFType) a (fun _ b => polyModStep l e b)) =
        polyModStep l e (n.rec (motive := fun _ => AFType) (polyModStep l e a) (fun _ b => polyModStep l e b))
      rw [ih a]
  have gen : ∀ (n : ℕ) (acc : AFType),
      acc.length ≤ e + n →
      (n.rec (motive := fun _ => AFType) acc (fun _ a => polyModStep l e a)).length ≤ e ∧
      polF l ∣ (polF acc - polF (n.rec (motive := fun _ => AFType) acc (fun _ a => polyModStep l e a))) := by
    intro n
    induction n with
    | zero =>
      intro acc hlen
      exact ⟨by simpa using hlen, by simp⟩
    | succ n ih =>
      intro acc hlen
      rw [hcomm n acc]
      obtain ⟨_, hle, hgt, hdvd1⟩ := polyModStep_spec hl acc
      have hlen' : (polyModStep l e acc).length ≤ e + n := by
        by_cases h : acc.length ≤ e
        · have := hle h; omega
        · have := hgt (by omega); omega
      obtain ⟨hres_len, hdvd2⟩ := ih (polyModStep l e acc) hlen'
      refine ⟨hres_len, ?_⟩
      have hsub : polF acc - polF (n.rec (motive := fun _ => AFType) (polyModStep l e acc) (fun _ a => polyModStep l e a)) =
          (polF acc - polF (polyModStep l e acc)) +
          (polF (polyModStep l e acc) - polF (n.rec (motive := fun _ => AFType) (polyModStep l e acc) (fun _ a => polyModStep l e a))) := by
        ring
      rw [hsub]
      exact dvd_add hdvd1 hdvd2
  exact gen r.length r (by omega)

lemma polyMod_all_zero_iff {K : Type} [Field K] [NumberField K] (a : K) (l : AType)
    (hv : validA a l) {e : ℕ} (hl : checkDeg (convA l) e = true) (r : AFType) :
    (polyMod (convA l) e r).all fracIsZero = true ↔ Polynomial.aeval a (polF r) = 0 := by
  obtain ⟨hmin, _⟩ := hv
  obtain ⟨_, hdeg, _⟩ := checkDeg_spec hl
  obtain ⟨hrem_len, hdvd⟩ := polyMod_spec hl r
  have hpol_l : polF (convA l) = minpoly ℚ a := by rw [polF_convA, hmin]
  rw [hpol_l] at hdvd hdeg
  have hrem_zero_iff : (polyMod (convA l) e r).all fracIsZero = true ↔ polF (polyMod (convA l) e r) = 0 := by
    constructor
    · intro hall
      rw [List.all_eq_true] at hall
      ext k
      rw [polF_coeff, Polynomial.coeff_zero]
      split_ifs with hk
      · have hmem : (polyMod (convA l) e r).getD k fracZero ∈ polyMod (convA l) e r := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
          exact List.getElem_mem hk
        exact (fracIsZero_iff _).mp (hall _ hmem)
      · rfl
    · intro h0
      rw [List.all_eq_true]
      intro x hx
      rw [fracIsZero_iff]
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      have hck := congrArg (fun p : Polynomial ℚ => p.coeff k) h0
      rw [polF_coeff, Polynomial.coeff_zero] at hck
      simp only [hk, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
        Option.getD_some] at hck
      exact hck
  rw [hrem_zero_iff]
  constructor
  · intro hrem0
    rw [hrem0, sub_zero] at hdvd
    rcases hdvd with ⟨q, hq⟩
    rw [hq, map_mul, minpoly.aeval, zero_mul]
  · intro ha0
    have hdvd_r : minpoly ℚ a ∣ polF r := minpoly.dvd ℚ a ha0
    have hdvd_rem : minpoly ℚ a ∣ polF (polyMod (convA l) e r) := by
      have heq : polF (polyMod (convA l) e r) = polF r - (polF r - polF (polyMod (convA l) e r)) := by ring
      rw [heq]
      exact dvd_sub hdvd_r hdvd
    by_contra hne
    have hle : (minpoly ℚ a).natDegree ≤ (polF (polyMod (convA l) e r)).natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd_rem hne
    have hlt : (polF (polyMod (convA l) e r)).natDegree < e := by
      have hpos : 0 < (polyMod (convA l) e r).length := by
        by_contra h0
        have hnil : polyMod (convA l) e r = [] := List.eq_nil_of_length_eq_zero (by omega)
        apply hne
        rw [hnil]
        ext k
        simp [polF_coeff]
      have hdeg_le : (polF (polyMod (convA l) e r)).natDegree ≤ (polyMod (convA l) e r).length - 1 := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
        rw [polF_coeff]
        have hnk : ¬ k < (polyMod (convA l) e r).length := by omega
        simp [hnk]
      omega
    omega

lemma polF_evalTermAF (w : List AFType) (idxs : List ℕ) :
    polF (evalTermAF w idxs) = (idxs.map (fun i => polF (w.getD i []))).prod := by
  unfold evalTermAF
  have gen : ∀ (l : List ℕ) (acc : AFType),
      polF (l.foldl (fun p i => afMul p (w.getD i [])) acc) =
        polF acc * (l.map (fun i => polF (w.getD i []))).prod := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons hd tl ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.prod_cons]
      rw [ih, polF_afMul, mul_assoc]
  have hone : polF [fracOne] = 1 := by
    ext k
    rw [polF_coeff, Polynomial.coeff_one]
    cases k with
    | zero => simp [fracVal_one]
    | succ k => simp
  simpa [hone] using gen idxs [fracOne]

lemma polF_evalNFAtAF (f : NFType) (w : List AFType) :
    polF (evalNFAtAF f w) =
      (f.map (fun t => polF t.1 * (t.2.map (fun i => polF (w.getD i []))).prod)).sum := by
  unfold evalNFAtAF
  have gen : ∀ (l : NFType) (acc : AFType),
      polF (l.foldl (fun a t => afAdd a (afMul t.1 (evalTermAF w t.2))) acc) =
        polF acc + (l.map (fun t => polF t.1 * (t.2.map (fun i => polF (w.getD i []))).prod)).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons hd tl ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih, polF_afAdd, polF_afMul, polF_evalTermAF, add_assoc]
  have hnil : polF [] = 0 := by ext k; simp [polF_coeff]
  simpa [hnil] using gen f []

lemma pointSatisfiesS_iff {K : Type} [Field K] [NumberField K] (a : K) (l : AType)
    (hv : validA a l) {e : ℕ} (hl : checkDeg (convA l) e = true)
    (n : ℕ) (s : List NType) (hok : okA n s) (w : List AFType) :
    pointSatisfiesS (convA l) e (convS s) w = true ↔
      ∀ f ∈ s, MvPolynomial.eval (fun i : Fin n => Polynomial.aeval a (polF (w.getD i.1 [])))
        (polyA a n f) = 0 := by
  unfold pointSatisfiesS convS
  simp only [List.all_eq_true, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun f hf => ?_
  rw [← List.all_eq_true, polyMod_all_zero_iff a l hv hl, polF_evalNFAtAF]
  have heq : Polynomial.aeval a
      (((convN f).map (fun t => polF t.1 * (t.2.map (fun i => polF (w.getD i []))).prod)).sum) =
      MvPolynomial.eval (fun i : Fin n => Polynomial.aeval a (polF (w.getD i.1 []))) (polyA a n f) := by
    unfold convN polyA
    rw [map_list_sum, map_list_sum, List.map_map, List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro t ht
    simp only [Function.comp_def, map_mul, map_list_prod, List.map_map, polF_convA,
      MvPolynomial.eval_C, valA]
    congr 1
    congr 1
    apply List.map_congr_left
    intro i hi
    have hlt : i < n := hok f hf t ht i hi
    simp only [Function.comp_def, hlt, ↓reduceDIte, MvPolynomial.eval_X]
  rw [heq]

/-! ## Section 4: Rational root bounds and candidate membership -/

lemma rational_root_bounds (Q : List ℤ) (k : ℕ)
    (hlen : 1 ≤ Q.length) (h0 : Q.getD 0 0 ≠ 0) (hd : Q.getD (Q.length - 1) 0 ≠ 0)
    (r : ℚ) (hroot : r ^ k * Polynomial.aeval r (upPoly Q) = 0) :
    r.num.natAbs ≤ (Q.getD 0 0).natAbs ∧ r.den ≤ (Q.getD (Q.length - 1) 0).natAbs := by
  have hd_pos : 0 < (Q.getD (Q.length - 1) 0).natAbs := Int.natAbs_pos.mpr hd
  have h0_pos : 0 < (Q.getD 0 0).natAbs := Int.natAbs_pos.mpr h0
  by_cases hr0 : r = 0
  · subst hr0
    simp only [Rat.num_zero, Int.natAbs_zero, Nat.zero_le, Rat.den_zero, true_and]
    omega
  · have haeval : Polynomial.aeval r (upPoly Q) = 0 :=
      (mul_eq_zero.mp hroot).resolve_left (pow_ne_zero k hr0)
    set m := Q.length - 1
    have hQm : Q.length = m + 1 := by omega
    set a := r.num
    set b := r.den
    have hb_pos : 0 < b := r.pos
    have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hb_pos)
    have hr_eq : r = (a : ℚ) / (b : ℚ) := (Rat.num_div_den r).symm
    have hsumQ : (∑ i ∈ Finset.range (m + 1),
        (Q.getD i 0 : ℚ) * (a : ℚ) ^ i * (b : ℚ) ^ (m - i)) = 0 := by
      have hmul : (b : ℚ) ^ m * Polynomial.aeval r (upPoly Q) = 0 := by rw [haeval, mul_zero]
      rw [← hmul]
      unfold upPoly
      rw [hQm, map_list_sum, List.map_map, list_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      have hle : i ≤ m := by omega
      simp only [Function.comp_def, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, hr_eq]
      simp only [eq_intCast]
      have hbm : (b : ℚ) ^ m = (b : ℚ) ^ i * (b : ℚ) ^ (m - i) := by
        rw [← pow_add, Nat.add_sub_of_le hle]
      have hcancel : (b : ℚ) ^ i * ((a : ℚ) / (b : ℚ)) ^ i = (a : ℚ) ^ i := by
        rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hb0)]
      rw [hbm]
      calc
        (Q.getD i 0 : ℚ) * (a : ℚ) ^ i * (b : ℚ) ^ (m - i)
          = (Q.getD i 0 : ℚ) * ((b : ℚ) ^ i * ((a : ℚ) / (b : ℚ)) ^ i) * (b : ℚ) ^ (m - i) := by
              rw [hcancel]
        _ = (b : ℚ) ^ i * (b : ℚ) ^ (m - i) * ((Q.getD i 0 : ℚ) * ((a : ℚ) / (b : ℚ)) ^ i) := by
              ring
    have hsumZ : (∑ i ∈ Finset.range (m + 1),
        Q.getD i 0 * a ^ i * (b : ℤ) ^ (m - i)) = 0 := by
      apply Int.cast_injective (α := ℚ)
      push_cast
      exact hsumQ
    have hcop : a.natAbs.Coprime b := r.reduced
    have ha_le : a.natAbs ≤ (Q.getD 0 0).natAbs := by
      rw [Finset.sum_range_succ'] at hsumZ
      have hdvd_rest : a ∣ ∑ j ∈ Finset.range m,
          Q.getD (j + 1) 0 * a ^ (j + 1) * (b : ℤ) ^ (m - (j + 1)) := by
        refine Finset.dvd_sum fun j _ => ?_
        rw [pow_succ']
        exact ⟨Q.getD (j + 1) 0 * a ^ j * (b : ℤ) ^ (m - (j + 1)), by ring⟩
      have hdvd_first : a ∣ Q.getD 0 0 * (b : ℤ) ^ m := by
        have heq : Q.getD 0 0 * (b : ℤ) ^ m =
            -(∑ j ∈ Finset.range m, Q.getD (j + 1) 0 * a ^ (j + 1) * (b : ℤ) ^ (m - (j + 1))) := by
          simp only [pow_zero, mul_one, Nat.sub_zero] at hsumZ
          linarith
        rw [heq]
        exact dvd_neg.mpr hdvd_rest
      have hnat : a.natAbs ∣ (Q.getD 0 0).natAbs * b ^ m := by
        have h1 := Int.natAbs_dvd_natAbs.mpr hdvd_first
        simpa [Int.natAbs_mul, Int.natAbs_pow] using h1
      exact Nat.le_of_dvd h0_pos ((hcop.pow_right m).dvd_of_dvd_mul_right hnat)
    have hb_le : b ≤ (Q.getD m 0).natAbs := by
      rw [Finset.sum_range_succ] at hsumZ
      have hdvd_rest : (b : ℤ) ∣ ∑ i ∈ Finset.range m,
          Q.getD i 0 * a ^ i * (b : ℤ) ^ (m - i) := by
        refine Finset.dvd_sum fun i hi => ?_
        rw [Finset.mem_range] at hi
        exact dvd_mul_of_dvd_right (dvd_pow_self (b : ℤ) (by omega)) _
      have hdvd_last : (b : ℤ) ∣ Q.getD m 0 * a ^ m := by
        have heq : Q.getD m 0 * a ^ m =
            -(∑ i ∈ Finset.range m, Q.getD i 0 * a ^ i * (b : ℤ) ^ (m - i)) := by
          simp only [Nat.sub_self, pow_zero, mul_one] at hsumZ
          linarith
        rw [heq]
        exact dvd_neg.mpr hdvd_rest
      have hnat : b ∣ (Q.getD m 0).natAbs * a.natAbs ^ m := by
        have h1 := Int.natAbs_dvd_natAbs.mpr hdvd_last
        simpa [Int.natAbs_mul, Int.natAbs_pow] using h1
      exact Nat.le_of_dvd hd_pos ((hcop.symm.pow_right m).dvd_of_dvd_mul_right hnat)
    exact ⟨ha_le, hb_le⟩

lemma mem_nums_iff (N : ℕ) (z : ℤ) : z ∈ nums N ↔ z.natAbs ≤ N := by
  unfold nums
  simp only [List.mem_append, List.mem_map, List.mem_range]
  constructor
  · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
    · simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast]; omega
    · simp only [Int.ofNat_eq_natCast, Int.natAbs_neg, Int.natAbs_natCast]; omega
  · intro hz
    cases z with
    | ofNat k =>
      left; refine ⟨k, ?_, rfl⟩
      simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast] at hz; omega
    | negSucc k =>
      right; refine ⟨k, ?_, rfl⟩
      simp only [Int.natAbs_negSucc] at hz; omega

lemma mem_dens_iff (D b : ℕ) : b ∈ dens D ↔ 1 ≤ b ∧ b ≤ D := by
  unfold dens
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨b - 1, by omega, by omega⟩

lemma mem_redFracs_iff (N D : ℕ) (x : Frac) :
    x ∈ redFracs N D ↔ x.1.natAbs ≤ N ∧ x.2 + 1 ≤ D ∧ x.1.natAbs.Coprime (x.2 + 1) := by
  unfold redFracs
  simp only [List.mem_flatten, List.mem_map, exists_exists_and_eq_and, mem_nums_iff, mem_dens_iff]
  constructor
  · rintro ⟨z, hz, b, ⟨hb1, hb2⟩, hx⟩
    split_ifs at hx with h
    · simp only [List.mem_singleton] at hx
      subst hx
      have hsub : b - 1 + 1 = b := by omega
      exact ⟨hz, by omega, by rw [hsub]; exact h.2⟩
    · simp at hx
  · rintro ⟨hz, hb2, hcop⟩
    refine ⟨x.1, hz, x.2 + 1, ⟨by omega, hb2⟩, ?_⟩
    have hcond : 0 < x.2 + 1 ∧ x.1.natAbs.Coprime (x.2 + 1) := ⟨Nat.succ_pos _, hcop⟩
    split_ifs
    exact List.mem_singleton.mpr (by ext <;> simp)

lemma mem_prodLists_iff (ls : List (List Frac)) (y : List Frac) :
    y ∈ prodLists ls ↔ y.length = ls.length ∧ ∀ i (hi : i < ls.length), y.getD i fracZero ∈ ls.getD i [] := by
  unfold prodLists
  have gen : ∀ (ls : List (List Frac)) (acc : List (List Frac)) (k : ℕ),
      (∀ r ∈ acc, r.length = k) →
      (∀ y, y ∈ ls.foldl (fun a cs => (a.map (fun row => cs.map (fun c => row ++ [c]))).flatten) acc ↔
        ∃ r ∈ acc, ∃ t : List Frac, t.length = ls.length ∧
          (∀ i < ls.length, t.getD i fracZero ∈ ls.getD i []) ∧ y = r ++ t) := by
    intro ls
    induction ls with
    | nil =>
      intro acc k _ y
      simp only [List.foldl_nil, List.length_nil]
      constructor
      · intro hy; exact ⟨y, hy, [], rfl, fun i hi => by omega, by simp⟩
      · rintro ⟨r, hr, t, ht0, _, rfl⟩
        rw [List.eq_nil_of_length_eq_zero ht0, List.append_nil]
        exact hr
    | cons cs tl ih =>
      intro acc k hacc y
      rw [List.foldl_cons]
      let acc' := (acc.map (fun row => cs.map (fun c => row ++ [c]))).flatten
      have hacc' : ∀ r' ∈ acc', r'.length = k + 1 := by
        intro r' hr'
        simp only [acc', List.mem_flatten, List.mem_map, exists_exists_and_eq_and] at hr'
        rcases hr' with ⟨r, hr, c, _, rfl⟩
        simp [hacc r hr]
      rw [ih acc' (k + 1) hacc' y]
      constructor
      · rintro ⟨r', hr', t', ht'len, ht'mem, rfl⟩
        simp only [acc', List.mem_flatten, List.mem_map, exists_exists_and_eq_and] at hr'
        rcases hr' with ⟨r, hr, c, hc, rfl⟩
        refine ⟨r, hr, c :: t', by simp [ht'len], fun i hi => ?_, by simp [List.append_assoc]⟩
        cases i with
        | zero => simpa using hc
        | succ i =>
          simp only [List.getD_cons_succ]
          exact ht'mem i (by simp only [List.length_cons] at hi; omega)
      · rintro ⟨r, hr, t, htlen, htmem, rfl⟩
        cases t with
        | nil => simp at htlen
        | cons c t' =>
          have hc : c ∈ cs := by simpa using htmem 0 (by simp)
          have hr' : r ++ [c] ∈ acc' := by
            simp only [acc', List.mem_flatten, List.mem_map, exists_exists_and_eq_and]
            exact ⟨r, hr, c, hc, rfl⟩
          refine ⟨r ++ [c], hr', t', by simp only [List.length_cons] at htlen; omega, fun i hi => ?_,
            by simp [List.append_assoc]⟩
          simpa using htmem (i + 1) (by simp; omega)
  have h0 := gen ls [[]] 0 (fun r hr => by simp only [List.mem_singleton] at hr; rw [hr]; rfl) y
  rw [h0]
  constructor
  · rintro ⟨r, hr, t, htlen, htmem, rfl⟩
    simp only [List.mem_singleton] at hr
    subst hr
    exact ⟨by simpa using htlen, fun i hi => by simpa using htmem i hi⟩
  · rintro ⟨hylen, hymem⟩
    exact ⟨[], List.mem_singleton.mpr rfl, y, hylen, hymem, rfl⟩

lemma mem_enumPtsF_iff (inp : InpFType) (cert : Cert) (w : List AFType) :
    w ∈ enumPtsF inp cert ↔
      ∃ y ∈ prodLists (cert.2.2.map boundFracs),
        w = chunkPoint inp.2.1 cert.1.1 y ∧ pointSatisfiesS inp.1 cert.1.1 inp.2.2 w = true := by
  unfold enumPtsF
  have gen : ∀ (cands : List (List Frac)) (acc : List (List AFType)),
      w ∈ cands.foldl (fun a y => consPointIf (pointSatisfiesS inp.1 cert.1.1 inp.2.2 (chunkPoint inp.2.1 cert.1.1 y))
          (chunkPoint inp.2.1 cert.1.1 y) a) acc ↔
        w ∈ acc ∨ ∃ y ∈ cands, w = chunkPoint inp.2.1 cert.1.1 y ∧
          pointSatisfiesS inp.1 cert.1.1 inp.2.2 w = true := by
    intro cands
    induction cands with
    | nil => intro acc; simp
    | cons hd tl ih =>
      intro acc
      rw [List.foldl_cons, ih]
      unfold consPointIf
      by_cases h : pointSatisfiesS inp.1 cert.1.1 inp.2.2 (chunkPoint inp.2.1 cert.1.1 hd) = true
      · simp only [h, ↓reduceIte, List.mem_cons]
        constructor
        · rintro ((rfl | hacc) | ⟨y, hy, rfl, hsat⟩)
          · exact Or.inr ⟨hd, Or.inl rfl, rfl, h⟩
          · exact Or.inl hacc
          · exact Or.inr ⟨y, Or.inr hy, rfl, hsat⟩
        · rintro (hacc | ⟨y, rfl | hy, rfl, hsat⟩)
          · exact Or.inl (Or.inr hacc)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr ⟨y, hy, rfl, hsat⟩
      · have hf : pointSatisfiesS inp.1 cert.1.1 inp.2.2 (chunkPoint inp.2.1 cert.1.1 hd) = false := by
          cases hb : pointSatisfiesS inp.1 cert.1.1 inp.2.2 (chunkPoint inp.2.1 cert.1.1 hd)
          · rfl
          · exact absurd hb h
        simp only [hf, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
        constructor
        · rintro (hacc | ⟨y, hy, rfl, hsat⟩)
          · exact Or.inl hacc
          · exact Or.inr ⟨y, Or.inr hy, rfl, hsat⟩
        · rintro (hacc | ⟨y, rfl | hy, rfl, hsat⟩)
          · exact Or.inl hacc
          · exact absurd hsat h
          · exact Or.inr ⟨y, hy, rfl, hsat⟩
  simpa using gen (prodLists (cert.2.2.map boundFracs)) []

/-! ## Section 5: Main certificate soundness theorem -/

lemma chart_sound {K : Type} [Field K] [NumberField K] (a : K) (l : AType)
    (hv : validA a l) (n : ℕ) (s : List NType) (hok : okA n s)
    (cc : ChartCert) (hcc : checkChart (convInp (l, n, s)) cc = true) :
    let c := backC cc.1.1
    goodA a c ∧
    (phiA a c) '' (UA a c) ⊆ XA a n s ∧
    ∀ u : Fin n → K, (∀ f ∈ s, MvPolynomial.eval u (polyA a n f) = 0) →
      MvPolynomial.aeval (fun k => if k = 0 then a else if h : k - 1 < n then u ⟨k - 1, h⟩ else 0)
        (toMvPoly (chartU cc.2.2.2.1 cc.1.1.2.1 cc.2.1.1.1 cc.2.1.1.2)) ≠ 0 →
      List.ofFn u ∈ (phiA a c) '' (UA a c) := by
  have hmin_a : Polynomial.aeval a (polF (convA l)) = 0 := by
    rw [polF_convA, ← hv.1, minpoly.aeval]
  unfold checkChart checkChart1 checkChart2 at hcc
  dsimp only [convInp] at hcc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcc
  rcases hcc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hred, hgs_len⟩, hok0⟩, hok1⟩, hokv⟩, hfx⟩, hfy⟩, hh0eq⟩, hh1eq⟩,
    ⟨⟨⟨hfcs_len, hfcs_all⟩, hbcs_len⟩, hbcs_all⟩⟩
  set cF := cc.1.1
  set pF := cF.1
  set qF := cF.2.1
  set gsF := cF.2.2
  set h0 := cc.2.1.1.1
  set h1 := cc.2.1.1.2
  have hredP : allRedPF pF = true := by
    unfold allRedCF at hred; simp only [Bool.and_eq_true] at hred; exact hred.1.1
  have hredQ : allRedPF qF = true := by
    unfold allRedCF at hred; simp only [Bool.and_eq_true] at hred; exact hred.1.2
  have hredG : ∀ g ∈ gsF, allRedPF g = true := by
    unfold allRedCF at hred; simp only [Bool.and_eq_true, List.all_eq_true] at hred; exact hred.2
  have hfin : (ZA a (backC cF).1 ∩ ZA a (backC cF).2.1).Finite := by
    unfold checkFinX at hfx
    unfold checkFinY at hfy
    simp only [Bool.and_eq_true, spEq_iff, toMvPoly_add, toMvPoly_mul, toMvPoly_one] at hfx hfy
    set RX := cc.1.2.1.1.1.1
    set i0 := cc.1.2.1.1.1.2
    set RY := cc.1.2.2.1.1.1
    set j0 := cc.1.2.2.1.1.2
    have hRX_ne : univPolyAt a RX ≠ 0 := by
      intro h0
      have hev := congrArg (MvPolynomial.aeval (fun _ : ℕ => a)) hfx.2
      simp only [map_add, map_mul, map_one, aeval_toMvPoly_spOfAF, hmin_a, mul_zero, add_zero] at hev
      have hci : Polynomial.aeval a (polF (RX.getD i0 [])) = 0 := by
        by_cases hi : i0 < RX.length
        · have hc := congrArg (fun p : Polynomial K => p.coeff i0) h0
          rw [univPolyAt_coeff, Polynomial.coeff_zero] at hc
          simpa [hi] using hc
        · have hgd : RX.getD i0 [] = [] := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi)]
          rw [hgd]
          have : polF [] = 0 := by ext k; simp [polF_coeff]
          rw [this, map_zero]
      rw [hci, mul_zero] at hev
      exact zero_ne_one hev
    have hRY_ne : univPolyAt a RY ≠ 0 := by
      intro h0
      have hev := congrArg (MvPolynomial.aeval (fun _ : ℕ => a)) hfy.2
      simp only [map_add, map_mul, map_one, aeval_toMvPoly_spOfAF, hmin_a, mul_zero, add_zero] at hev
      have hcj : Polynomial.aeval a (polF (RY.getD j0 [])) = 0 := by
        by_cases hj : j0 < RY.length
        · have hc := congrArg (fun p : Polynomial K => p.coeff j0) h0
          rw [univPolyAt_coeff, Polynomial.coeff_zero] at hc
          simpa [hj] using hc
        · have hgd : RY.getD j0 [] = [] := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj)]
          rw [hgd]
          have : polF [] = 0 := by ext k; simp [polF_coeff]
          rw [this, map_zero]
      rw [hcj, mul_zero] at hev
      exact zero_ne_one hev
    have hsub : ZA a (backC cF).1 ∩ ZA a (backC cF).2.1 ⊆
        ((univPolyAt a RX).roots.toFinset : Set K) ×ˢ ((univPolyAt a RY).roots.toFinset : Set K) := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      have hp0 : evPF a (x, y) pF = 0 := by rw [evPF_eq_evA a (x, y) hredP]; exact hx
      have hq0 : evPF a (x, y) qF = 0 := by rw [evPF_eq_evA a (x, y) hredQ]; exact hy
      let val : ℕ → K := fun k => match k with | 0 => a | 1 => x | 2 => y | _ => 0
      have hxroot : Polynomial.eval x (univPolyAt a RX) = 0 := by
        have hev := congrArg (MvPolynomial.aeval val) hfx.1
        simp only [map_add, map_mul, aeval_toMvPoly_spOfPF, aeval_toMvPoly_spOfAF,
          aeval_toMvPoly_spOfUnivX, val] at hev
        rw [hp0, hq0, hmin_a] at hev
        simpa using hev.symm
      have hyroot : Polynomial.eval y (univPolyAt a RY) = 0 := by
        have hev := congrArg (MvPolynomial.aeval val) hfy.1
        simp only [map_add, map_mul, aeval_toMvPoly_spOfPF, aeval_toMvPoly_spOfAF,
          aeval_toMvPoly_spOfUnivY, val] at hev
        rw [hp0, hq0, hmin_a] at hev
        simpa using hev.symm
      exact ⟨Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hRX_ne).mpr hxroot)),
             Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hRY_ne).mpr hyroot))⟩
    exact (Set.Finite.prod (Finset.finite_toSet _) (Finset.finite_toSet _)).subset hsub
  have hphi_elem : ∀ (u : K × K) (i : ℕ) (hi : i < n),
      (phiA a (backC cF) u).getD i 0 = evPF a u (gsF.getD i []) / evPF a u qF := by
    intro u i hi
    unfold phiA backC
    have hlt : i < gsF.length := by omega
    have hget : gsF.getD i [] = gsF[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    rw [hget]
    have hmem : gsF[i] ∈ gsF := List.getElem_mem hlt
    simp only [List.map_map, Function.comp_def, List.getD_eq_getElem?_getD, List.getElem?_map,
      gsF, qF, List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]
    rw [← evPF_eq_evA a u (hredG _ hmem), ← evPF_eq_evA a u hredQ]
  have hleft_inv : ∀ u ∈ UA a (backC cF),
      MvPolynomial.aeval (fun k => if k = 0 then a else (phiA a (backC cF) u).getD (k - 1) 0)
        (toMvPoly (spOfNF h0)) = u.1 ∧
      MvPolynomial.aeval (fun k => if k = 0 then a else (phiA a (backC cF) u).getD (k - 1) 0)
        (toMvPoly (spOfNF h1)) = u.2 := by
    intro u hu
    rcases hu with ⟨hup, huq⟩
    have hp0 : evPF a u pF = 0 := by rw [evPF_eq_evA a u hredP]; exact hup
    have hqne : evPF a u qF ≠ 0 := by rw [evPF_eq_evA a u hredQ]; exact huq
    let val : ℕ → K := fun k => match k with | 0 => a | 1 => u.1 | 2 => u.2 | _ => 0
    have haux : ∀ (h : NFType) (H Hl : SPoly) (vidx : ℕ),
        okNF n h = true →
        spEq (spAdd (spSubstNF h gsF qF) (spNeg (spMul (spVar vidx) (spPow (spOfPF qF) (maxTermLen h)))))
          (spAdd (spMul H (spOfPF pF)) (spMul Hl (spOfAF (convA l)))) = true →
        MvPolynomial.aeval (fun k => if k = 0 then a else (phiA a (backC cF) u).getD (k - 1) 0)
          (toMvPoly (spOfNF h)) = val vidx := by
      intro h H Hl vidx hokh heq
      rw [spEq_iff, toMvPoly_add, toMvPoly_add, toMvPoly_neg, toMvPoly_mul, toMvPoly_mul,
        toMvPoly_mul, toMvPoly_var, toMvPoly_pow] at heq
      have hev := congrArg (MvPolynomial.aeval val) heq
      simp only [map_add, map_neg, map_mul, map_pow, MvPolynomial.aeval_X,
        aeval_toMvPoly_spOfPF, aeval_toMvPoly_spOfAF, val] at hev
      rw [aeval_toMvPoly_spSubstNF h gsF qF val hqne, hp0, hmin_a, mul_zero, mul_zero, add_zero] at hev
      have hfactor : (evPF a u qF) ^ maxTermLen h *
          ((h.map (fun t => Polynomial.aeval a (polF t.1) *
            (t.2.map (fun i => evPF a u (gsF.getD i []) / evPF a u qF)).prod)).sum - val vidx) = 0 := by
        rw [mul_sub, sub_eq_add_neg]
        convert hev using 2
        ring
      have hzero : (h.map (fun t => Polynomial.aeval a (polF t.1) *
          (t.2.map (fun i => evPF a u (gsF.getD i []) / evPF a u qF)).prod)).sum = val vidx :=
        sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_left (pow_ne_zero _ hqne))
      rw [aeval_toMvPoly_spOfNF, ← hzero]
      congr 1
      apply List.map_congr_left
      intro t ht
      simp only [↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel]
      congr 1
      congr 1
      apply List.map_congr_left
      intro i hi
      unfold okNF at hokh
      rw [List.all_eq_true] at hokh
      have hit := (List.all_eq_true.mp (hokh t ht)) i hi
      exact hphi_elem u i (decide_eq_true_eq.mp hit)
    exact ⟨haux h0 cc.2.1.2.1.1 cc.2.1.2.1.2 1 hok0 hh0eq,
           haux h1 cc.2.1.2.2.1 cc.2.1.2.2.2 2 hok1 hh1eq⟩
  have hinj : Set.InjOn (phiA a (backC cF)) (UA a (backC cF)) := by
    intro u1 hu1 u2 hu2 hphi_eq
    have h1 := hleft_inv u1 hu1
    have h2 := hleft_inv u2 hu2
    rw [hphi_eq] at h1
    exact Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2)
  have himg : (phiA a (backC cF)) '' (UA a (backC cF)) ⊆ XA a n s := by
    rintro _ ⟨u, hu, rfl⟩
    rcases hu with ⟨hup, huq⟩
    have hp0 : evPF a u pF = 0 := by rw [evPF_eq_evA a u hredP]; exact hup
    have hqne : evPF a u qF ≠ 0 := by rw [evPF_eq_evA a u hredQ]; exact huq
    let v : Fin n → K := fun i => evPF a u (gsF.getD i.1 []) / evPF a u qF
    refine ⟨v, ?_, ?_⟩
    · apply List.ext_getElem
      · simp [phiA, backC, gsF, hgs_len]
      · intro i hi1 hi2
        have hlt : i < n := by simpa [phiA, backC, gsF, hgs_len] using hi1
        have hgd := hphi_elem u i hlt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, Option.getD_some] at hgd
        simpa [v] using hgd
    · intro f hf
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hf
      rw [List.all_eq_true] at hfcs_all
      have hfc := hfcs_all idx (List.mem_range.mpr (by simpa [convS] using hidx))
      unfold checkFCert at hfc
      rw [spEq_iff, toMvPoly_add, toMvPoly_mul, toMvPoly_mul] at hfc
      let val : ℕ → K := fun k => match k with | 0 => a | 1 => u.1 | 2 => u.2 | _ => 0
      have hgetS : (convS s).getD idx [] = convN s[idx] := by
        simp [convS, List.getD_eq_getElem?_getD, hidx]
      rw [hgetS] at hfc
      have hev := congrArg (MvPolynomial.aeval val) hfc
      simp only [map_add, map_mul, aeval_toMvPoly_spOfPF, aeval_toMvPoly_spOfAF, val] at hev
      rw [aeval_toMvPoly_spSubstNF (convN s[idx]) gsF qF val hqne, hp0, hmin_a,
        mul_zero, mul_zero, add_zero] at hev
      have hsum0 := (mul_eq_zero.mp hev).resolve_left (pow_ne_zero _ hqne)
      have heval_eq : MvPolynomial.eval v (polyA a n s[idx]) =
          ((convN s[idx]).map (fun t => Polynomial.aeval a (polF t.1) *
            (t.2.map (fun i => evPF a u (gsF.getD i []) / evPF a u qF)).prod)).sum := by
        unfold polyA convN
        rw [map_list_sum, List.map_map, List.map_map]
        congr 1
        apply List.map_congr_left
        intro t ht
        simp only [Function.comp_def, map_mul, map_list_prod, List.map_map, MvPolynomial.eval_C,
          valA, polF_convA]
        congr 1
        congr 1
        apply List.map_congr_left
        intro i hi
        have hlt : i < n := hok s[idx] (List.getElem_mem hidx) t ht i hi
        simp only [Function.comp_def, hlt, ↓reduceDIte, MvPolynomial.eval_X, v]
      rw [heval_eq]
      exact hsum0
  refine ⟨⟨hfin, hinj⟩, himg, ?_⟩
  intro u hus huU
  let valZ : ℕ → K := fun k => if k = 0 then a else if h : k - 1 < n then u ⟨k - 1, h⟩ else 0
  let x0 : K := MvPolynomial.aeval valZ (toMvPoly (spOfNF h0))
  let y0 : K := MvPolynomial.aeval valZ (toMvPoly (spOfNF h1))
  have hq0_ne : evPF a (x0, y0) qF ≠ 0 := by
    unfold chartU at huU
    rw [toMvPoly_mul, map_mul, aeval_toMvPoly_spComposePF] at huU
    exact right_ne_zero_of_mul huU
  have hb_zero : ∀ idx < (chartB n cF h0 h1).length,
      MvPolynomial.aeval valZ (toMvPoly ((chartB n cF h0 h1).getD idx [])) = 0 := by
    intro idx hidx
    rw [List.all_eq_true] at hbcs_all
    have hbc := hbcs_all idx (List.mem_range.mpr hidx)
    unfold checkBCert at hbc
    simp only [Bool.and_eq_true, decide_eq_true_eq, spEq_iff, toMvPoly_pow, toMvPoly_mul,
      toMvPoly_add, toMvPoly_dot] at hbc
    rcases hbc with ⟨⟨hN1, hcs_len⟩, hbeq⟩
    have hev := congrArg (MvPolynomial.aeval valZ) hbeq
    rw [map_pow, map_mul, map_add, map_mul, aeval_toMvPoly_spOfAF, show valZ 0 = a from rfl,
      hmin_a, mul_zero, add_zero, map_list_sum, List.map_map] at hev
    have hdot0 : ((List.range (cc.2.2.2.2.getD idx (0, ([], []))).2.1.length).map
        (fun k => MvPolynomial.aeval valZ (toMvPoly ((cc.2.2.2.2.getD idx (0, ([], []))).2.1.getD k [])) *
          MvPolynomial.aeval valZ (toMvPoly (((convS s).map spOfNF).getD k [])))).sum = 0 := by
      apply List.sum_eq_zero
      intro x hx
      rw [List.mem_map] at hx
      rcases hx with ⟨k, hk, rfl⟩
      rw [List.mem_range] at hk
      have hks : k < s.length := by
        rw [hcs_len] at hk
        simpa [convS] using hk
      have hget : ((convS s).map spOfNF).getD k [] = spOfNF (convN s[k]) := by
        simp [convS, List.getD_eq_getElem?_getD, hks]
      rw [hget, ← eval_polyA_eq_spOfNF a n s[k] (hok s[k] (List.getElem_mem hks)) u,
        hus s[k] (List.getElem_mem hks), mul_zero]
    rw [show ((List.range (cc.2.2.2.2.getD idx (0, ([], []))).2.1.length).map
        (MvPolynomial.aeval valZ ∘ fun k =>
          toMvPoly ((cc.2.2.2.2.getD idx (0, ([], []))).2.1.getD k []) *
          toMvPoly (((convS s).map spOfNF).getD k []))).sum = 0 from by
      simpa only [Function.comp_def, map_mul] using hdot0] at hev
    have hmul0 := eq_zero_of_pow_eq_zero hev
    exact (mul_eq_zero.mp hmul0).resolve_left huU
  have hp0 : evPF a (x0, y0) pF = 0 := by
    have h0 := hb_zero 0 (by simp [chartB])
    simpa [chartB, aeval_toMvPoly_spComposePF, x0, y0, valZ] using h0
  have hu_mem : (x0, y0) ∈ UA a (backC cF) := by
    refine ⟨?_, ?_⟩
    · change evA a (x0, y0) (backP pF) = 0
      rw [← evPF_eq_evA a (x0, y0) hredP]; exact hp0
    · change evA a (x0, y0) (backP qF) ≠ 0
      rw [← evPF_eq_evA a (x0, y0) hredQ]; exact hq0_ne
  refine ⟨(x0, y0), hu_mem, ?_⟩
  apply List.ext_getElem
  · simp [phiA, backC, gsF, hgs_len]
  · intro i hi1 hi2
    have hlt : i < n := by simpa [phiA, backC, gsF, hgs_len] using hi1
    have hgd := hphi_elem (x0, y0) i hlt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, Option.getD_some] at hgd
    rw [hgd, List.getElem_ofFn]
    have hbi := hb_zero (i + 1) (by simp [chartB]; omega)
    have hgetB : (chartB n cF h0 h1).getD (i + 1) [] =
        spAdd (spComposePF (gsF.getD i []) h0 h1) (spNeg (spMul (spVar (i + 1)) (spComposePF qF h0 h1))) := by
      unfold chartB
      simp [List.getD_eq_getElem?_getD, hlt, gsF, qF]
    rw [hgetB, toMvPoly_add, toMvPoly_neg, toMvPoly_mul, toMvPoly_var, map_add, map_neg, map_mul,
      MvPolynomial.aeval_X, aeval_toMvPoly_spComposePF, aeval_toMvPoly_spComposePF] at hbi
    have hval_i : valZ (i + 1) = u ⟨i, hlt⟩ := by simp [valZ, hlt]
    rw [hval_i] at hbi
    have heq : evPF a (x0, y0) (gsF.getD i []) = u ⟨i, hlt⟩ * evPF a (x0, y0) qF := by
      change evPF a (x0, y0) (gsF.getD i []) + -(u ⟨i, hlt⟩ * evPF a (x0, y0) qF) = 0 at hbi
      linear_combination hbi
    rw [heq, mul_div_cancel_right₀ _ hq0_ne]

lemma powerBasis_rep {K : Type} [Field K] [NumberField K] (a : K) (l : AType)
    (hv : validA a l) {e : ℕ} (hl : checkDeg (convA l) e = true) (x : K) :
    ∃ c : Fin e → ℚ, x = ∑ t : Fin e, algebraMap ℚ K (c t) * a ^ t.1 := by
  have hint : IsIntegral ℚ a := Algebra.IsIntegral.isIntegral a
  let pb : PowerBasis ℚ (IntermediateField.adjoin ℚ ({a} : Set K)) :=
    IntermediateField.adjoin.powerBasis hint
  have hdim : pb.dim = e := by
    have h1 : pb.dim = (minpoly ℚ a).natDegree := IntermediateField.adjoin.powerBasis_dim hint
    obtain ⟨_, hdeg, _⟩ := checkDeg_spec hl
    rw [polF_convA, ← hv.1] at hdeg
    exact h1.trans hdeg
  have hmem : x ∈ IntermediateField.adjoin ℚ ({a} : Set K) := by
    have h1 : x ∈ Algebra.adjoin ℚ ({a} : Set K) := by rw [hv.2]; trivial
    exact Algebra.adjoin_le_iff.mpr (fun y hy => IntermediateField.subset_adjoin ℚ ({a} : Set K) hy) h1
  let y : IntermediateField.adjoin ℚ ({a} : Set K) := ⟨x, hmem⟩
  have hrep := pb.basis.sum_repr y
  refine ⟨fun t => pb.basis.repr y ⟨t.1, by omega⟩, ?_⟩
  have hval := congrArg (IntermediateField.val _) hrep
  rw [map_sum] at hval
  have hx_eq : x = ∑ i : Fin pb.dim, algebraMap ℚ K (pb.basis.repr y i) * a ^ i.1 := by
    rw [show x = (IntermediateField.val _) y from rfl, ← hval]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, PowerBasis.basis_eq_pow, map_pow]
    have hgen : (IntermediateField.val _) pb.gen = a := by
      change ((IntermediateField.adjoin.powerBasis hint).gen : K) = a
      rw [IntermediateField.adjoin.powerBasis_gen]
      rfl
    rw [hgen]
  rw [hx_eq]
  symm
  refine Finset.sum_bij (fun (t : Fin e) _ => (⟨t.1, by omega⟩ : Fin pb.dim))
    (fun _ _ => Finset.mem_univ _)
    (fun t1 _ t2 _ h => by cases t1; cases t2; simpa using h)
    (fun s _ => ⟨⟨s.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)

lemma powerBasis_linearIndependent {K : Type} [Field K] [NumberField K] (a : K) (l : AType)
    (hv : validA a l) {e : ℕ} (hl : checkDeg (convA l) e = true)
    (c : ℕ → ℚ) (hsum : ∑ r ∈ Finset.range e, algebraMap ℚ K (c r) * a ^ r = 0) :
    ∀ r < e, c r = 0 := by
  have hint : IsIntegral ℚ a := Algebra.IsIntegral.isIntegral a
  let pb : PowerBasis ℚ (IntermediateField.adjoin ℚ ({a} : Set K)) :=
    IntermediateField.adjoin.powerBasis hint
  have hdim : pb.dim = e := by
    have h1 : pb.dim = (minpoly ℚ a).natDegree := IntermediateField.adjoin.powerBasis_dim hint
    obtain ⟨_, hdeg, _⟩ := checkDeg_spec hl
    rw [polF_convA, ← hv.1] at hdeg
    exact h1.trans hdeg
  have hli := pb.basis.linearIndependent
  rw [Fintype.linearIndependent_iff] at hli
  have hsum_pb : ∑ i : Fin pb.dim, c i.1 • pb.basis i = 0 := by
    apply Subtype.ext
    change (IntermediateField.val _) (∑ i : Fin pb.dim, c i.1 • pb.basis i) = 0
    rw [map_sum, ← hsum]
    refine Finset.sum_bij (fun (i : Fin pb.dim) _ => i.1)
      (fun i _ => Finset.mem_range.mpr (by omega))
      (fun i1 _ i2 _ h => Fin.ext h)
      (fun r hr => ⟨⟨r, by have := Finset.mem_range.mp hr; omega⟩, Finset.mem_univ _, rfl⟩)
      (fun i _ => ?_)
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, PowerBasis.basis_eq_pow, map_pow]
    have hgen : (IntermediateField.val _) pb.gen = a := by
      change ((IntermediateField.adjoin.powerBasis hint).gen : K) = a
      rw [IntermediateField.adjoin.powerBasis_gen]
      rfl
    rw [hgen]
  intro r hr
  exact hli (fun i => c i.1) hsum_pb ⟨r, by omega⟩

theorem soundness_of_checkCert {K : Type} [Field K] [NumberField K]
    [DecidableEq (List K)] [DecidableEq CType] (a : K) (l : AType)
    (hv : validA a l) (n : ℕ) (s : List NType) (hok : okA n s)
    (cert : Cert) (hcert : checkCert (convInp (l, n, s)) cert = true) :
    let z := buildOutput (convInp (l, n, s)) cert
    (∀ c ∈ z.2, goodA a c) ∧
    XA a n s = (↑(z.1.map (List.map (valA a))).toFinset : Set (List K)) ∪
      ⋃ c ∈ z.2.toFinset, (phiA a c) '' (UA a c) := by
  have hmin_a : Polynomial.aeval a (polF (convA l)) = 0 := by
    rw [polF_convA, ← hv.1, minpoly.aeval]
  have hcert' := hcert
  unfold checkCert at hcert
  dsimp only [convInp] at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨hdeg, hcharts⟩, hwlen⟩, hwall⟩, hblen⟩, hball⟩
  set e := cert.1.1
  set ccs := cert.1.2
  set wcs := cert.2.1
  set bcs := cert.2.2
  set sAll := allSysSP (convS s) ccs
  set gAll := (wcs.map Prod.fst).flatten
  have hgood_all : ∀ c ∈ (buildOutput (convInp (l, n, s)) cert).2, goodA a c := by
    intro c hc
    unfold buildOutput at hc
    rw [List.mem_map] at hc
    rcases hc with ⟨cc, hcc_mem, rfl⟩
    exact (chart_sound a l hv n s hok cc (hcharts cc hcc_mem)).1
  refine ⟨hgood_all, Set.Subset.antisymm ?_ ?_⟩
  · -- XA a n s ⊆ pts ∪ ⋃ charts
    rintro w ⟨u, rfl, hus⟩
    by_cases hcov : ∃ cc ∈ ccs,
        MvPolynomial.aeval (fun k => if k = 0 then a else if h : k - 1 < n then u ⟨k - 1, h⟩ else 0)
          (toMvPoly (chartU cc.2.2.2.1 cc.1.1.2.1 cc.2.1.1.1 cc.2.1.1.2)) ≠ 0
    · rcases hcov with ⟨cc, hcc_mem, hune⟩
      right
      simp only [Set.mem_iUnion, Finset.mem_coe, List.mem_toFinset]
      refine ⟨backC cc.1.1, ?_, (chart_sound a l hv n s hok cc (hcharts cc hcc_mem)).2.2 u hus hune⟩
      unfold buildOutput
      exact List.mem_map.mpr ⟨cc, hcc_mem, rfl⟩
    · left
      have hu_all0 : ∀ cc ∈ ccs,
          MvPolynomial.aeval (fun k => if k = 0 then a else if h : k - 1 < n then u ⟨k - 1, h⟩ else 0)
            (toMvPoly (chartU cc.2.2.2.1 cc.1.1.2.1 cc.2.1.1.1 cc.2.1.1.2)) = 0 := by
        intro cc hcc_mem
        by_contra hne
        exact hcov ⟨cc, hcc_mem, hne⟩
      have hrep : ∀ i : Fin n, ∃ c : Fin e → ℚ, u i = ∑ t : Fin e, algebraMap ℚ K (c t) * a ^ t.1 :=
        fun i => powerBasis_rep a l hv hdeg (u i)
      choose cy hcy using hrep
      let y : ℕ → ℚ := fun idx =>
        if h : idx / e < n ∧ idx % e < e then cy ⟨idx / e, h.1⟩ ⟨idx % e, h.2⟩ else 0
      obtain ⟨he1, _, _⟩ := checkDeg_spec hdeg
      have hy_val : ∀ (i : Fin n) (t : Fin e), y (i.1 * e + t.1) = cy i t := by
        intro i t
        have he_pos : 0 < e := by omega
        have hdiv : (i.1 * e + t.1) / e = i.1 := by
          rw [Nat.mul_comm, Nat.mul_add_div he_pos, Nat.div_eq_of_lt t.2, Nat.add_zero]
        have hmod : (i.1 * e + t.1) % e = t.1 := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt t.2]
        have hcond : (i.1 * e + t.1) / e < n ∧ (i.1 * e + t.1) % e < e := ⟨hdiv.symm ▸ i.2, hmod.symm ▸ t.2⟩
        dsimp only [y]
        split_ifs
        congr 1
        · exact Fin.ext hdiv
        · exact Fin.ext hmod
      have hlift : ∀ k : ℕ,
          liftWeil e a (fun j => algebraMap ℚ K (y j)) k =
            if k = 0 then a else if h : k - 1 < n then u ⟨k - 1, h⟩ else
              ∑ t ∈ Finset.range e, algebraMap ℚ K (y ((k - 1) * e + t)) * a ^ t := by
        intro k
        unfold liftWeil
        split_ifs with hk0 hk1
        · rfl
        · rw [hcy ⟨k - 1, hk1⟩]
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun t _ => ?_
          dsimp only
          rw [hy_val ⟨k - 1, hk1⟩ t]
        · rfl
      have hG_zero : ∀ G ∈ gAll, MvPolynomial.aeval (weilVal 0 y) (toMvPoly G) = 0 := by
        intro G hG
        simp only [gAll, List.mem_flatten, List.mem_map, exists_exists_and_eq_and] at hG
        rcases hG with ⟨wc, hwc_mem, hG_mem⟩
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hwc_mem
        have hidx' : idx < sAll.length := by omega
        have hwr := hwall idx (List.mem_range.mpr hidx')
        unfold checkWeilRem at hwr
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, spEq_iff,
          toMvPoly_add, toMvPoly_mul] at hwr
        rcases hwr with ⟨⟨hGs_len, hGs_no0⟩, hweq⟩
        have hgetW : wcs.getD idx ([], []) = wcs[idx] := by
          simp [List.getD_eq_getElem?_getD, hidx]
        rw [hgetW] at hGs_len hGs_no0 hweq
        have hF0 : MvPolynomial.aeval (liftWeil e a (fun j => algebraMap ℚ K (y j)))
            (toMvPoly (sAll.getD idx [])) = 0 := by
          have hmem_sAll : sAll.getD idx [] ∈ (convS s).map spOfNF ++
              ccs.map (fun cc => chartU cc.2.2.2.1 cc.1.1.2.1 cc.2.1.1.1 cc.2.1.1.2) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx', Option.getD_some]
            exact List.getElem_mem hidx'
          rw [List.mem_append, List.mem_map, List.mem_map] at hmem_sAll
          rcases hmem_sAll with ⟨fF, hfF, hFeq⟩ | ⟨cc, hcc_mem, hFeq⟩
          · rw [← hFeq]
            unfold convS at hfF
            rw [List.mem_map] at hfF
            rcases hfF with ⟨f, hf, rfl⟩
            have hokf := hok f hf
            have heval_eq : MvPolynomial.aeval (liftWeil e a (fun j => algebraMap ℚ K (y j)))
                (toMvPoly (spOfNF (convN f))) =
                MvPolynomial.aeval (fun k => if k = 0 then a else if h : k - 1 < n then u ⟨k - 1, h⟩ else 0)
                  (toMvPoly (spOfNF (convN f))) := by
              rw [aeval_toMvPoly_spOfNF, aeval_toMvPoly_spOfNF]
              congr 1
              apply List.map_congr_left
              intro t ht
              unfold convN at ht
              rw [List.mem_map] at ht
              rcases ht with ⟨t0, ht0, rfl⟩
              simp only [liftWeil, ↓reduceIte]
              congr 1
              congr 1
              apply List.map_congr_left
              intro i hi
              have hlt : i < n := hokf t0 ht0 i hi
              have h1 := hlift (i + 1)
              simpa only [liftWeil, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hlt, ↓reduceDIte] using h1
            rw [heval_eq, ← eval_polyA_eq_spOfNF a n f hokf u]
            exact hus f hf
          · rw [← hFeq]
            have hcc_chk := hcharts cc hcc_mem
            unfold checkChart checkChart1 at hcc_chk
            simp only [Bool.and_eq_true] at hcc_chk
            have hok0 := hcc_chk.1.1.1.1.1.1.1.2
            have hok1 := hcc_chk.1.1.1.1.1.1.2
            have hokv := hcc_chk.1.1.1.1.1.2
            have hnf_eq : ∀ g : NFType, okNF n g = true →
                MvPolynomial.aeval (liftWeil e a (fun j => algebraMap ℚ K (y j))) (toMvPoly (spOfNF g)) =
                MvPolynomial.aeval (fun k => if k = 0 then a else if h : k - 1 < n then u ⟨k - 1, h⟩ else 0)
                  (toMvPoly (spOfNF g)) := by
              intro g hokg
              rw [aeval_toMvPoly_spOfNF, aeval_toMvPoly_spOfNF]
              congr 1
              apply List.map_congr_left
              intro t ht
              simp only [liftWeil, ↓reduceIte]
              congr 1
              congr 1
              apply List.map_congr_left
              intro i hi
              unfold okNF at hokg
              have hlt : i < n := decide_eq_true_eq.mp ((List.all_eq_true.mp ((List.all_eq_true.mp hokg) t ht)) i hi)
              have h1 := hlift (i + 1)
              simpa only [liftWeil, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hlt, ↓reduceDIte] using h1
            unfold chartU
            rw [toMvPoly_mul, map_mul, aeval_toMvPoly_spComposePF, hnf_eq _ hokv, hnf_eq _ hok0, hnf_eq _ hok1]
            have h0 := hu_all0 cc hcc_mem
            unfold chartU at h0
            rw [toMvPoly_mul, map_mul, aeval_toMvPoly_spComposePF] at h0
            exact h0
        have hev := congrArg (MvPolynomial.aeval (weilVal a (fun j => algebraMap ℚ K (y j)))) hweq
        rw [aeval_toMvPoly_spSubstWeil, hF0, map_add, map_mul, aeval_toMvPoly_spSumT,
          aeval_toMvPoly_spOfAF, show weilVal a (fun j => algebraMap ℚ K (y j)) 0 = a from rfl,
          hmin_a, mul_zero, add_zero, hGs_len] at hev
        have hsum_K : ∑ r ∈ Finset.range e,
            algebraMap ℚ K (MvPolynomial.aeval (weilVal 0 y) (toMvPoly (wcs[idx].1.getD r []))) * a ^ r = 0 := by
          rw [← hev.symm]
          refine Finset.sum_congr rfl fun r hr => ?_
          have hr_lt : r < wcs[idx].1.length := by rw [hGs_len]; exact Finset.mem_range.mp hr
          have hmem_r : wcs[idx].1.getD r [] ∈ wcs[idx].1 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr_lt, Option.getD_some]
            exact List.getElem_mem hr_lt
          rw [aeval_toMvPoly_spNoVar0 _ (hGs_no0 _ hmem_r)]
        have hall0 := powerBasis_linearIndependent a l hv hdeg
          (fun r => MvPolynomial.aeval (weilVal 0 y) (toMvPoly (wcs[idx].1.getD r []))) hsum_K
        obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hG_mem
        have hr' : r < e := by omega
        have := hall0 r hr'
        simpa [List.getD_eq_getElem?_getD, hr] using this
      -- Now each y idx lies in boundFracs (bcs[idx])!
      let yList : List Frac := (List.range (n * e)).map (fun idx => ofRat (y idx))
      have hyList_mem : yList ∈ prodLists (bcs.map boundFracs) := by
        rw [mem_prodLists_iff]
        refine ⟨by simp [yList, hblen], fun idx hidx => ?_⟩
        have hidx_ne : idx < n * e := by simpa [hblen] using hidx
        have hbc := hball idx (List.mem_range.mpr hidx_ne)
        unfold checkBound at hbc
        simp only [Bool.and_eq_true, decide_eq_true_eq, spEq_iff, toMvPoly_dot] at hbc
        rcases hbc with ⟨⟨⟨⟨hlenQ, h0Q⟩, hdQ⟩, hAslen⟩, hbeq⟩
        have hroot : (y idx) ^ (bcs.getD idx ((0, []), [])).1.1 *
            Polynomial.aeval (y idx) (upPoly (bcs.getD idx ((0, []), [])).1.2) = 0 := by
          have hev := congrArg (MvPolynomial.aeval (weilVal 0 y)) hbeq
          rw [aeval_toMvPoly_spOfIntShift, show weilVal 0 y (1 + idx) = y idx by simp [weilVal]] at hev
          rw [← hev, map_list_sum, List.map_map]
          apply List.sum_eq_zero
          intro x hx
          rw [List.mem_map] at hx
          rcases hx with ⟨j, hj, rfl⟩
          rw [List.mem_range] at hj
          have hj_g : j < gAll.length := by omega
          have hmem_g : gAll.getD j [] ∈ gAll := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_g, Option.getD_some]
            exact List.getElem_mem hj_g
          simp only [Function.comp_def, map_mul, hG_zero _ hmem_g, mul_zero]
        have hbd := rational_root_bounds _ _ hlenQ h0Q hdQ (y idx) hroot
        have hgetY : yList.getD idx fracZero = ofRat (y idx) := by
          simp [yList, List.getD_eq_getElem?_getD, hidx_ne]
        have hgetB : (bcs.map boundFracs).getD idx [] = boundFracs (bcs.getD idx ((0, []), [])) := by
          have hidx_b : idx < bcs.length := by omega
          simp [List.getD_eq_getElem?_getD, hidx_b]
        rw [hgetY, hgetB]
        unfold boundFracs
        rw [mem_redFracs_iff]
        unfold ofRat
        have hsub : (y idx).den - 1 + 1 = (y idx).den := Nat.sub_add_cancel (y idx).pos
        exact ⟨hbd.1, by omega, by rw [hsub]; exact (y idx).reduced⟩
      let wF : List AFType := chunkPoint n e yList
      have hwF_eval : ∀ i : Fin n, Polynomial.aeval a (polF (wF.getD i.1 [])) = u i := by
        intro i
        have hgetW : wF.getD i.1 [] = (List.range e).map (fun t => yList.getD (i.1 * e + t) fracZero) := by
          simp [wF, chunkPoint, List.getD_eq_getElem?_getD, i.2]
        rw [hgetW, hcy i]
        unfold polF
        rw [map_list_sum, List.map_map, List.length_map, List.length_range, list_sum_range,
          ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun t _ => ?_
        have hlt_ne : i.1 * e + t.1 < n * e := by
          have h1 : i.1 * e + t.1 < i.1 * e + e := by omega
          have h2 : (i.1 + 1) * e ≤ n * e := Nat.mul_le_mul_right e i.2
          linarith
        have hget1 : ((List.range e).map (fun k => yList.getD (i.1 * e + k) fracZero)).getD t.1 fracZero =
            yList.getD (i.1 * e + t.1) fracZero := by
          simp [List.getD_eq_getElem?_getD, t.2]
        have hget2 : yList.getD (i.1 * e + t.1) fracZero = ofRat (y (i.1 * e + t.1)) := by
          simp [yList, List.getD_eq_getElem?_getD, hlt_ne]
        simp only [Function.comp_def, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
          hget1, hget2, fracVal_ofRat, hy_val i t]
      have hsat : pointSatisfiesS (convA l) e (convS s) wF = true := by
        rw [pointSatisfiesS_iff a l hv hdeg n s hok wF]
        intro f hf
        have heq : (fun i : Fin n => Polynomial.aeval a (polF (wF.getD i.1 []))) = u :=
          funext hwF_eval
        rw [heq]
        exact hus f hf
      have hwF_mem : wF ∈ enumPtsF (convInp (l, n, s)) cert :=
        (mem_enumPtsF_iff _ _ _).mpr ⟨yList, hyList_mem, rfl, hsat⟩
      have hwF_red : ∀ v ∈ wF, allRedAF v = true := by
        intro v hv_mem
        simp only [wF, chunkPoint, List.mem_map, List.mem_range] at hv_mem
        rcases hv_mem with ⟨i, hi, rfl⟩
        unfold allRedAF
        simp only [List.all_eq_true, List.mem_map, List.mem_range]
        rintro _ ⟨t, ht, rfl⟩
        have hlt_ne : i * e + t < n * e := by
          have h1 : (i + 1) * e ≤ n * e := Nat.mul_le_mul_right e hi
          linarith
        have hget2 : yList.getD (i * e + t) fracZero = ofRat (y (i * e + t)) := by
          simp [yList, List.getD_eq_getElem?_getD, hlt_ne]
        rw [hget2]
        exact fracIsRed_ofRat _
      simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map, buildOutput]
      refine ⟨wF.map backA, ⟨wF, hwF_mem, rfl⟩, ?_⟩
      apply List.ext_getElem
      · simp [wF, chunkPoint]
      · intro i hi1 hi2
        have hlt : i < n := by simpa using hi2
        have hmem_v : wF.getD i [] ∈ wF := by
          have hlen_wF : wF.length = n := by simp [wF, chunkPoint]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
          exact List.getElem_mem (by omega)
        have hget_v : wF[i]'(by simp [wF, chunkPoint]; exact hlt) = wF.getD i [] := by
          simp [List.getD_eq_getElem?_getD, show i < wF.length by simp [wF, chunkPoint]; exact hlt]
        simp only [List.getElem_map, List.getElem_ofFn, valA, hget_v, polQ_backA (hwF_red _ hmem_v)]
        exact hwF_eval ⟨i, hlt⟩
  · -- pts ∪ ⋃ charts ⊆ XA a n s
    rintro w (hw_pt | hw_ch)
    · simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map, buildOutput] at hw_pt
      dsimp only [convInp] at hw_pt
      rcases hw_pt with ⟨wQ, ⟨wF, hwF_mem, rfl⟩, rfl⟩
      rw [mem_enumPtsF_iff] at hwF_mem
      dsimp only [convInp] at hwF_mem
      rcases hwF_mem with ⟨y, hy_mem, rfl, hsat⟩
      change y ∈ prodLists (bcs.map boundFracs) at hy_mem
      change pointSatisfiesS (convA l) e (convS s) (chunkPoint n e y) = true at hsat
      change ((chunkPoint n e y).map backA).map (valA a) ∈ XA a n s
      have hylen : y.length = n * e := by
        have := (mem_prodLists_iff _ _).mp hy_mem
        simpa [hblen] using this.1
      have hy_red : ∀ idx < n * e, fracIsRed (y.getD idx fracZero) = true := by
        intro idx hidx
        have hmem_i := ((mem_prodLists_iff _ _).mp hy_mem).2 idx (by simpa [hblen] using hidx)
        have hidx_b : idx < bcs.length := by omega
        have hgetB : (bcs.map boundFracs).getD idx [] = boundFracs (bcs.getD idx ((0, []), [])) := by
          simp [List.getD_eq_getElem?_getD, hidx_b]
        rw [hgetB] at hmem_i
        unfold boundFracs at hmem_i
        rw [mem_redFracs_iff] at hmem_i
        unfold fracIsRed
        rw [decide_eq_true_eq]
        exact ⟨Nat.succ_pos _, hmem_i.2.2⟩
      have hwF_red : ∀ v ∈ chunkPoint n e y, allRedAF v = true := by
        intro v hv_mem
        simp only [chunkPoint, List.mem_map, List.mem_range] at hv_mem
        rcases hv_mem with ⟨i, hi, rfl⟩
        unfold allRedAF
        simp only [List.all_eq_true, List.mem_map, List.mem_range]
        rintro _ ⟨t, ht, rfl⟩
        have hlt_ne : i * e + t < n * e := by
          have h1 : (i + 1) * e ≤ n * e := Nat.mul_le_mul_right e hi
          linarith
        exact hy_red (i * e + t) hlt_ne
      let u : Fin n → K := fun i => Polynomial.aeval a (polF ((chunkPoint n e y).getD i.1 []))
      refine ⟨u, ?_, (pointSatisfiesS_iff a l hv hdeg n s hok (chunkPoint n e y)).mp hsat⟩
      apply List.ext_getElem
      · simp [chunkPoint]
      · intro i hi1 hi2
        have hlt : i < n := by simpa using hi2
        have hlen_c : (chunkPoint n e y).length = n := by simp [chunkPoint]
        have hmem_v : (chunkPoint n e y).getD i [] ∈ chunkPoint n e y := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
          exact List.getElem_mem (by omega)
        have hget_v : (chunkPoint n e y)[i]'(by omega) = (chunkPoint n e y).getD i [] := by
          simp [List.getD_eq_getElem?_getD, show i < (chunkPoint n e y).length by omega]
        simp only [List.getElem_map, List.getElem_ofFn, valA, hget_v, polQ_backA (hwF_red _ hmem_v), u]
    · simp only [Set.mem_iUnion, Finset.mem_coe, List.mem_toFinset, buildOutput, List.mem_map] at hw_ch
      rcases hw_ch with ⟨c, ⟨cc, hcc_mem, rfl⟩, hw_img⟩
      exact (chart_sound a l hv n s hok cc (hcharts cc hcc_mem)).2.1 hw_img

set_option synthInstance.maxSize 2048 in
lemma solveMain_spec {K : Type} [Field K] [NumberField K]
    [DecidableEq (List K)] [DecidableEq CType] (a : K) (l : AType)
    (hv : validA a l) (n : ℕ) (s : List NType) (hok : okA n s)
    (hex : ∃ cert : Cert, checkCert (convInp (l, n, s)) cert = true) :
    ∃ z ∈ solveMain (l, n, s),
      (∀ c ∈ z.2, goodA a c) ∧
      XA a n s = (↑(z.1.map (List.map (valA a))).toFinset : Set (List K)) ∪
        ⋃ c ∈ z.2.toFinset, (phiA a c) '' (UA a c) := by
  rcases hex with ⟨cert, hcert⟩
  let m := Encodable.encode cert
  have hm : checkAt (convInp (l, n, s)) m = true := by
    unfold checkAt
    have hdec : decCert m = cert := by
      show (Encodable.decode (α := Cert) (Encodable.encode cert)).getD defaultCert = cert
      rw [Encodable.encodek]
      rfl
    rw [hdec]
    exact hcert
  obtain ⟨k, hk, _⟩ := Nat.rfind_min' (p := fun k => checkAt (convInp (l, n, s)) k) (m := m) hm
  have hspec : checkCert (convInp (l, n, s)) (decCert k) = true :=
    (Part.mem_some_iff.mp (Nat.rfind_spec hk)).symm
  refine ⟨buildOutput (convInp (l, n, s)) (decCert k), ?_, ?_⟩
  · exact Part.mem_map (fun j => buildOutput (convInp (l, n, s)) (decCert j)) hk
  · simpa only [] using soundness_of_checkCert a l hv n s hok (decCert k) hspec

end FieldCurveAtlasSound

