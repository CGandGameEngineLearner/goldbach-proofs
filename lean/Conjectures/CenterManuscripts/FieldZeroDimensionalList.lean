import Mathlib
import Conjectures.CenterManuscripts.FieldBoundedRootTable

/- Taoyu Zhu, Hilbert's Tenth Problem in Two Variables: Number Fields and
   Finitely Generated Subrings, §2, 53bd725dcc, paper/sections/curves.tex.
   Geometric step for FieldZeroDimensionalList. As in our earlier dimension
   argument, we use Module.finite_iff_krullDimLE_zero (Junyan Xu and Andrew
   Yang, Mathlib.RingTheory.Jacobson.Artinian). For descent, tensor the
   original quotient with the extension field and use includeRight_injective
   (Mathlib.RingTheory.Flat.Basic, Johan Commelin, Jujian Zhang, Yongle Hu).
   This works for nonreduced quotients and gives ideal membership itself. -/

namespace ZeroGeom
open MvPolynomial
open scoped TensorProduct

lemma descend {K L : Type} [Field K] [Field L] [Algebra K L]
    {σ : Type} (S : Set (MvPolynomial σ K)) (p : MvPolynomial σ K)
    (hp : MvPolynomial.map (algebraMap K L) p ∈
      Ideal.span (MvPolynomial.map (algebraMap K L) '' S)) :
    p ∈ Ideal.span S := by
  let I := Ideal.span S
  let A := MvPolynomial σ K ⧸ I
  let π := Ideal.Quotient.mkₐ K I
  let inc : A →ₐ[K] L ⊗[K] A := Algebra.TensorProduct.includeRight
  have inj : Function.Injective inc :=
    Algebra.TensorProduct.includeRight_injective (algebraMap K L).injective
  let v := (inc.comp π) ∘ X
  let φ : MvPolynomial σ L →ₐ[L] L ⊗[K] A := aeval v
  have comp (q : MvPolynomial σ K) :
      φ (MvPolynomial.map (algebraMap K L) q) = inc (π q) := by
    change aeval v (MvPolynomial.map (algebraMap K L) q) = (inc.comp π) q
    rw [aeval_eq_eval₂Hom,eval₂Hom_map_hom,← IsScalarTower.algebraMap_eq K L,
      ← aeval_eq_eval₂Hom]
    have e : (aeval v : MvPolynomial σ K →ₐ[K] L ⊗[K] A) = inc.comp π := by
      ext i
      rw [aeval_X]
      rfl
    exact DFunLike.congr_fun e q
  have sub : Ideal.span (MvPolynomial.map (algebraMap K L) '' S) ≤ RingHom.ker φ := by
    apply Ideal.span_le.mpr
    rintro _ ⟨q,hq,rfl⟩
    apply RingHom.mem_ker.mpr
    rw [comp,show π q = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hq),map_zero]
  have hz := RingHom.mem_ker.mp (sub hp)
  rw [comp] at hz
  exact Ideal.Quotient.eq_zero_iff_mem.mp (inj (hz.trans (map_zero inc).symm))

theorem eliminate {K : Type} [Field K] [NumberField K] (n : ℕ)
    (S : Set (MvPolynomial (Fin n) K))
    (hd : ringKrullDim (MvPolynomial (Fin n) (AlgebraicClosure K) ⧸
      Ideal.span (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) '' S)) ≤ 0) :
    ∃ g : Polynomial ℤ, g ≠ 0 ∧ ∀ i : Fin n,
      Polynomial.aeval (X i : MvPolynomial (Fin n) K) g ∈ Ideal.span S := by
  classical
  let L := AlgebraicClosure K
  let ρ := MvPolynomial.map (σ := Fin n) (algebraMap K L)
  let J := Ideal.span (ρ '' S)
  let π := Ideal.Quotient.mkₐ ℤ J
  have : Module.Finite L (MvPolynomial (Fin n) L ⧸ J) := by
    apply (Module.finite_iff_krullDimLE_zero L _).mpr
    exact Ring.krullDimLE_iff.mpr (by simpa only [Nat.cast_zero] using hd)
  have : Algebra.IsAlgebraic ℚ L := Algebra.IsAlgebraic.trans ℚ K L
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  have each (i : Fin n) : ∃ g : Polynomial ℤ, g ≠ 0 ∧
      Polynomial.aeval (X i : MvPolynomial (Fin n) K) g ∈ Ideal.span S := by
    have ha : IsAlgebraic L (π (X i)) := Algebra.IsAlgebraic.isAlgebraic _
    obtain ⟨g,hg,he⟩ := (ha.restrictScalars ℚ).restrictScalars ℤ
    refine ⟨g,hg,descend (L := L) S _ ?_⟩
    change ρ.toIntAlgHom (Polynomial.aeval (X i : MvPolynomial (Fin n) K) g) ∈ J
    rw [← Polynomial.aeval_algHom_apply, RingHom.toIntAlgHom_apply]
    have hx : ρ (X i) = X i := MvPolynomial.map_X _ _
    rw [hx]
    rw [Polynomial.aeval_algHom_apply] at he
    exact Ideal.Quotient.eq_zero_iff_mem.mp he
  choose g hn hm using each
  refine ⟨∏ i, g i,Finset.prod_ne_zero_iff.mpr (fun i _ => hn i),?_⟩
  intro i
  rw [map_prod]
  exact Ideal.prod_mem _ (Finset.mem_univ i) (hm i)

end ZeroGeom

/- Taoyu Zhu, Hilbert's Tenth Problem in Two Variables: Number Fields
   and Finitely Generated Subrings, §2 (53bd725dcc), FieldZeroDimensionalList.
   We use power-basis arithmetic and computable list folds in FieldSysCommon
   from goldbach.tech's verified FieldSystemVerification (SHA-256
   4e7121ad56a626cf98f3a21dd58638dbed699a824dd52a02739c35695ef2ff2a),
   imported by FieldBoundedRootTable (SHA-256
   f9680ae347752197cd8ac4d7cda873180e6a1adaba831d7121cc49bab32cd87b).
   Matching uses multiplicities of indices, ignoring terms with an invalid
   variable. No order or uniqueness of the words is assumed. -/

namespace ZeroCode
open MvPolynomial
open FieldSysCommon (mulA addA isZeroA mulAC addAC isZeroAC foldC mapC allC)

abbrev A := List ℚ
abbrev T := A × List ℕ
abbrev N := List (A × List ℕ)

noncomputable def pol (v : A) : Polynomial ℚ :=
  (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum

noncomputable def val {K : Type} [Field K] [NumberField K] (a : K) (v : A) : K :=
  Polynomial.aeval a (pol v)

noncomputable def poly {K : Type} [Field K] [NumberField K] (a : K) (n : ℕ) (f : N) :=
  (f.map (fun t => (MvPolynomial.C (val a t.1) : MvPolynomial (Fin n) K) *
    (t.2.map (fun i => if h : i < n then
      (MvPolynomial.X (⟨i,h⟩ : Fin n) : MvPolynomial (Fin n) K) else 0)).prod :
        A × List ℕ → MvPolynomial (Fin n) K)).sum

private noncomputable def mulT (u v : T) : T := (mulA u.1 v.1, u.2 ++ v.2)
noncomputable def times (p q : N) : N :=
  p.foldr (fun u r => q.map (mulT u) ++ r) []

private def occ (j : ℕ) (w : List ℕ) :=
  w.foldr (fun i k => if i = j then k+1 else k) 0

private def valid (n : ℕ) (w : List ℕ) := w.all fun i => decide (i < n)

private def hit (n : ℕ) (w v : List ℕ) :=
  valid n v && (List.range n).all fun i => occ i v == occ i w

private noncomputable def gather (n : ℕ) (w : List ℕ) (p : N) : A :=
  p.foldr (fun t r => bif hit n w t.2 then addA t.1 r else r) []

noncomputable def isZero (z : A × ℕ × N) : Bool :=
  z.2.2.all fun u => isZeroA z.1 (gather z.2.1 u.2 z.2.2)

section
open Primrec
private theorem occP : Primrec₂ occ :=
  (list_foldr snd (const 0) (Primrec.ite (Primrec.eq.comp (fst.comp snd) (fst.comp fst))
    (succ.comp (snd.comp snd)) (snd.comp snd)).to₂).to₂

private theorem hitP : Primrec₂ (fun u : ℕ × List ℕ => hit u.1 u.2) := by
  have v : Primrec (fun u : (ℕ × List ℕ) × List ℕ => valid u.1.1 u.2) :=
    list_all snd (nat_lt.decide.comp snd (fst.comp (fst.comp fst))).to₂
  exact (Primrec.and.comp v (list_all (list_range.comp (fst.comp fst))
    (Primrec.beq.comp (occP.comp snd (snd.comp fst))
      (occP.comp snd (snd.comp (fst.comp fst)))).to₂)).to₂
end

section
open Computable

theorem timesC : Computable₂ times := by
  have prod : Computable₂ mulT :=
    ((mulAC.comp (fst.comp fst) (fst.comp snd)).pair
      (list_append.comp (snd.comp fst) (snd.comp snd))).to₂
  have row : Computable₂ (fun u : N × N => fun v : T × N =>
      u.2.map (mulT v.1) ++ v.2) :=
    (list_append.comp (mapC (snd.comp fst) (prod.comp (fst.comp (snd.comp fst)) snd).to₂)
      (snd.comp snd)).to₂
  exact (foldC fst (const []) row).to₂

private theorem gatherC : Computable₂ (fun u : ℕ × List ℕ => gather u.1 u.2) := by
  have step : Computable₂ (fun u : (ℕ × List ℕ) × N => fun v : T × A =>
      bif hit u.1.1 u.1.2 v.1.2 then addA v.1.1 v.2 else v.2) :=
    (Computable.cond (hitP.to_comp.comp (fst.comp fst) (snd.comp (fst.comp snd)))
      (addAC.comp (fst.comp (fst.comp snd)) (snd.comp snd)) (snd.comp snd)).to₂
  exact (foldC snd (const []) step).to₂

theorem isZeroC : Computable isZero :=
  allC (snd.comp snd) (isZeroAC.comp (fst.comp fst)
    (gatherC.comp ((fst.comp (snd.comp fst)).pair (snd.comp snd))
      (snd.comp (snd.comp fst)))).to₂

end

variable {K : Type} [Field K] [NumberField K] (a : K) (n : ℕ)

private noncomputable def term (t : T) : MvPolynomial (Fin n) K :=
  C (val a t.1) * (t.2.map fun i => if h : i < n then X (⟨i,h⟩ : Fin n) else 0).prod

private theorem cons_poly (u : T) (p : N) : poly a n (u::p) = term a n u + poly a n p := by
  simp [poly,term]

private theorem mul_term (u v : T) :
    term a n (mulT u v) = term a n u * term a n v := by
  have h : val a (mulA u.1 v.1) = val a u.1 * val a v.1 :=
    FieldSysCommon.val_mulA a _ _
  simp only [term,mulT,h,List.map_append,List.prod_append,map_mul]
  ring

theorem poly_times (p q : N) : poly a n (times p q) = poly a n p * poly a n q := by
  have row (u : T) : poly a n (q.map (mulT u)) = term a n u * poly a n q := by
    induction q with
    | nil => simp [poly]
    | cons v q ih => rw [List.map_cons,cons_poly,mul_term,ih,cons_poly,mul_add]
  have app (r s : N) : poly a n (r ++ s) = poly a n r + poly a n s := by simp [poly]
  induction p with
  | nil => simp [times,poly]
  | cons u p ih =>
    change poly a n (q.map (mulT u) ++ times p q) = _
    rw [app,row,ih,cons_poly,add_mul]

private noncomputable def idx (w : List ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => occ i.val w)

private theorem idx_val (w : List ℕ) (i : Fin n) : idx n w i = occ i.val w := by
  simp [idx]

private theorem idx_cons {i : ℕ} (h : i < n) (w : List ℕ) :
    idx n (i::w) = Finsupp.single (⟨i,h⟩ : Fin n) 1 + idx n w := by
  ext j
  simp only [Finsupp.add_apply, Finsupp.single_apply, idx_val, Fin.ext_iff, occ, List.foldr_cons]
  split <;> omega

private theorem hit_iff (w v : List ℕ) :
    hit n w v = true ↔ valid n v = true ∧ idx n v = idx n w := by
  simp only [hit,Bool.and_eq_true,List.all_eq_true,List.mem_range,beq_iff_eq,
    Finsupp.ext_iff,idx_val,Fin.forall_iff]

omit [NumberField K] in
private theorem word (c : K) (w : List ℕ) :
    C c * (w.map fun i => if h : i < n then X (⟨i,h⟩ : Fin n) else 0).prod =
      if valid n w then monomial (idx n w) c else (0 : MvPolynomial (Fin n) K) := by
  induction w with
  | nil =>
    have e : idx n [] = 0 := by ext i; simp [idx_val,occ]
    simp [e,valid,monomial_zero']
  | cons i w ih =>
    rw [List.map_cons,List.prod_cons,mul_left_comm,ih]
    by_cases h : i < n
    · rw [dite_eq_left h,idx_cons n h]
      have hw : valid n (i::w) = valid n w := by simp [valid,h]
      rw [hw, mul_ite, mul_zero, X, monomial_mul_monomial, one_mul]
    · simp [valid,h]

private theorem coeff_cons (u : T) (p : N) (m : Fin n →₀ ℕ) :
    (poly a n (u::p)).coeff m =
      (if valid n u.2 = true ∧ idx n u.2 = m then val a u.1 else 0) + (poly a n p).coeff m := by
  rw [cons_poly,term,word]
  by_cases h : valid n u.2 = true <;> simp [h,coeff_monomial]

private theorem gather_eq (w : List ℕ) (p : N) :
    val a (gather n w p) = (poly a n p).coeff (idx n w) := by
  induction p with
  | nil => simp [gather,poly,val,pol]
  | cons u p ih =>
    change val a (bif hit n w u.2 then addA u.1 (gather n w p) else gather n w p) = _
    simp only [coeff_cons,← hit_iff]
    have plus (x y : A) : val a (addA x y) = val a x + val a y := FieldSysCommon.val_addA a x y
    cases hit n w u.2 <;> simp [plus,ih]

theorem isZero_spec (l : A) (hl : minpoly ℚ a = pol l) (n : ℕ) (p : N) :
    isZero (l,n,p) = true ↔ poly a n p = 0 := by
  have iz (v : A) : isZeroA l v = true ↔ val a v = 0 := FieldSysCommon.isZeroA_iff a hl v
  simp only [isZero,List.all_eq_true,iz,gather_eq]
  constructor
  · intro h
    ext m
    change (poly a n p).coeff m = 0
    by_cases hm : ∃ u ∈ p, idx n u.2 = m
    · obtain ⟨u,hu,rfl⟩ := hm
      exact h u hu
    · clear h
      induction p with
      | nil => simp [poly]
      | cons u p ih =>
        rw [coeff_cons,ite_eq_right (fun e => hm ⟨u,by simp,e.2⟩),zero_add]
        exact ih (fun e => hm (by obtain ⟨v,hv,hd⟩ := e; exact ⟨v,by simp [hv],hd⟩))
  · intro h u _
    simp [h]

end ZeroCode

/- Taoyu Zhu, Hilbert's Tenth Problem in Two Variables: Number Fields and
Finitely Generated Subrings, §2 (53bd725dcc), paper/sections/curves.tex.
For FieldZeroDimensionalList, given a bound on the coordinates, this step
enumerates words in the coordinate table, tests all equations on each word
of the required length, and proves that decoding creates no repetitions.

Verified sources in CGandGameEngineLearner/goldbach-proofs
00163429f099ba31ef6fad5f95f3a76049047d85:
* FieldBoundedRootTable by @h1tz1yang, sub_dc824920f3f654199dd692b78fc8a453,
  for the root table, RootC.words, filtering, and list deduplication.
* FieldSystemVerification by @wuumark, sub_d6827759bd965a1de235ddab346b3a9d,
  for FieldSysCommon's coefficient arithmetic, zero test, and computable folds.
The evaluation below treats monomials with arbitrary index lists. -/

namespace ZeroFinish

open FieldSysCommon Computable
noncomputable section

abbrev N := List (A × List ℕ)
abbrev Inp := A × ℕ × List N

def vars (w : List A) (is : List ℕ) : A :=
  is.foldr (fun i r => mulA (w.getD i []) r) [1]

def value (w : List A) (f : N) : A :=
  f.foldr (fun t r => addA (mulA t.1 (vars w t.2)) r) []

def check (t : Inp) (w : List A) : Bool :=
  bif decide (w.length = t.2.1) then
    t.2.2.all (fun f => isZeroA t.1 (value w f))
  else false

def screen (t : Inp) (v : List A) : List (List A) :=
  ((RootC.words v t.2.1).filter (check t)).dedup

def enum (b : Inp →. ℕ) (r : A × ℕ →. List A) (t : Inp) : Part (List (List A)) :=
  ((b t).bind fun m => r (t.1,m)).map (screen t)

private lemma varsC : Computable₂ vars := by
  have h : Computable₂ (fun (t : List A × List ℕ) (p : ℕ × A) =>
      mulA (t.1.getD p.1 []) p.2) :=
    (mulAC.comp ((Primrec.list_getD []).to_comp.comp (fst.comp fst) (fst.comp snd))
      (snd.comp snd)).to₂
  exact (foldC snd (const [1]) h).to₂

private lemma valueC : Computable₂ value := by
  have h : Computable₂ (fun (t : List A × N) (p : (A × List ℕ) × A) =>
      addA (mulA p.1.1 (vars t.1 p.1.2)) p.2) :=
    (addAC.comp (mulAC.comp (fst.comp (fst.comp snd))
      (varsC.comp (fst.comp fst) (snd.comp (fst.comp snd)))) (snd.comp snd)).to₂
  exact (foldC snd (const []) h).to₂

private lemma checkC : Computable₂ check := by
  have h : Computable₂ (fun (t : Inp × List A) (f : N) =>
      isZeroA t.1.1 (value t.2 f)) :=
    (isZeroAC.comp (fst.comp (fst.comp fst)) (valueC.comp (snd.comp fst) snd)).to₂
  exact (Computable.cond (Primrec.eq.decide.to_comp.comp (list_length.comp snd)
    (fst.comp (snd.comp fst))) (allC (snd.comp (snd.comp fst)) h) (const false)).to₂

private lemma screenC : Computable₂ screen := by
  have h : Computable₂ (fun (t : Inp × List A) (w : List A) => check t.1 w) :=
    (checkC.comp (fst.comp fst) snd).to₂
  exact (RootC.dedupP.to_comp.comp (RootC.filterC
    (RootC.wordsP.to_comp.comp snd (fst.comp (snd.comp fst))) h)).to₂

private lemma enumC {b : Inp →. ℕ} {r : A × ℕ →. List A}
    (cb : Partrec b) (cr : Partrec r) : Partrec (enum b r) := by
  have ht : Partrec (fun t : Inp => (b t).bind fun n => r (t.1,n)) :=
    cb.bind (cr.comp ((fst.comp fst).pair snd)).to₂
  exact ht.map screenC

variable {K : Type} [Field K] [NumberField K] (a : K) {n : ℕ}

def symbol (n i : ℕ) : MvPolynomial (Fin n) K :=
  if h : i < n then MvPolynomial.X (⟨i,h⟩ : Fin n) else 0

def polynomial (n : ℕ) (f : N) : MvPolynomial (Fin n) K :=
  (f.map fun t => MvPolynomial.C (val a t.1) * (t.2.map (symbol n)).prod).sum

private lemma vars_spec (w : List A) (u : Fin n → K)
    (hw : w.map (val a) = List.ofFn u) (is : List ℕ) :
    val a (vars w is) = MvPolynomial.eval u (is.map (symbol n)).prod := by
  induction is with
  | nil => simp [vars,val,pol]
  | cons i is ih =>
    change val a (mulA (w.getD i []) (vars w is)) = _
    rw [val_mulA,ih,List.map_cons,List.prod_cons,map_mul,← List.getD_map (l := w) (d := []) (n := i) (val a),hw]
    congr 1
    by_cases hi : i < n
    · rw [List.getD_eq_getElem _ _ (by simpa using hi)]
      simp [symbol,hi]
    · rw [List.getD_eq_default _ _ (by simpa using le_of_not_gt hi)]
      simp [symbol,hi,val,pol]

private lemma value_spec (w : List A) (u : Fin n → K)
    (hw : w.map (val a) = List.ofFn u) (f : N) :
    val a (value w f) = MvPolynomial.eval u (polynomial a n f) := by
  induction f with
  | nil => simp [value,val,pol,polynomial]
  | cons t f ih =>
    change val a (addA (mulA t.1 (vars w t.2)) (value w f)) = _
    rw [val_addA,val_mulA,ih,vars_spec a w u hw]
    simp [polynomial]

private lemma check_spec {l : A} (hl : minpoly ℚ a = pol l) (s : List N) (w : List A) :
    check (l,n,s) w = true ↔ ∃ u : Fin n → K,
      w.map (val a) = List.ofFn u ∧ ∀ f ∈ s, MvPolynomial.eval u (polynomial a n f) = 0 := by
  have iff₁ : check (l,n,s) w = true ↔ w.length = n ∧
      ∀ f ∈ s, val a (value w f) = 0 := by
    by_cases h : w.length = n <;> simp [check,h,isZeroA_iff a hl]
  rw [iff₁]
  constructor
  · rintro ⟨hn,h⟩
    have hlen : (w.map (val a)).length = n := by simp [hn]
    clear hn
    subst n
    have eq := (List.ofFn_get (w.map (val a))).symm
    refine ⟨_,eq,fun f hf => ?_⟩
    rw [← value_spec a w _ eq]
    exact h f hf
  · rintro ⟨u,hu,h⟩
    refine ⟨by simpa using congrArg List.length hu,fun f hf => ?_⟩
    rw [value_spec a w u hu]
    exact h f hf

private lemma lift_word (v : List A) (w : List K)
    (h : ∀ x ∈ w, x ∈ v.map (val a)) :
    ∃ z : List A, z.map (val a) = w ∧ ∀ x ∈ z, x ∈ v := by
  induction w with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons x w ih =>
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (h x List.mem_cons_self)
    obtain ⟨z,hz,hs⟩ := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    exact ⟨y :: z,by simp [hz],by simpa using And.intro hy hs⟩

private lemma unique (t : Inp) (v : List A) (h : (v.map (val a)).Nodup) :
    ((screen t v).map (List.map (val a))).Nodup := by
  have sub (x : List A) (hx : x ∈ screen t v) : ∀ c ∈ x, c ∈ v :=
    ((RootC.words_iff _ _ _).mp (List.mem_filter.mp (List.mem_dedup.mp hx)).1).2
  apply List.Nodup.map_on _ (List.nodup_dedup _)
  intro x hx y hy he
  apply List.ext_getElem
  · simpa using congrArg List.length he
  · intro i hix hiy
    apply List.inj_on_of_nodup_map h (sub x hx _ (List.getElem_mem hix))
      (sub y hy _ (List.getElem_mem hiy))
    have e := congrArg (fun w : List K => w[i]?) he
    simpa [hix,hiy] using e

theorem finish : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let _Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let N := List (A × List ℕ); let Inp := A × ℕ × List N; let poly := fun {K : Type} [Field K] [NumberField K] (a : K) (n : ℕ) (f : N) => (f.map (fun t => (MvPolynomial.C (val a t.1) : MvPolynomial (Fin n) K) * (t.2.map (fun i => if h : i < n then (MvPolynomial.X (⟨i,h⟩ : Fin n) : MvPolynomial (Fin n) K) else 0)).prod : A × List ℕ → MvPolynomial (Fin n) K)).sum; let ok := fun (n : ℕ) (s : List N) => ∀ f ∈ s, ∀ t ∈ f, ∀ i ∈ t.2, i < n; let dim := fun {K : Type} [Field K] [NumberField K] (a : K) (n : ℕ) (s : List N) => let L := AlgebraicClosure K; let J := Ideal.span ((MvPolynomial.map (algebraMap K L) ∘ poly a n) '' (↑s.toFinset : Set N)); ringKrullDim (MvPolynomial (Fin n) L ⧸ J); let X := fun {K : Type} [Field K] [NumberField K] (a : K) (n : ℕ) (s : List N) => {w : List K | ∃ u : Fin n → K, w = List.ofFn u ∧ ∀ f ∈ s, MvPolynomial.eval u (poly a n f) = 0};
    let roots := fun {K : Type} [Field K] [NumberField K] (x : K) (n : ℕ) =>
      ∃ f : Polynomial ℤ, f ≠ 0 ∧ f.natDegree ≤ n ∧
        (∀ j, (f.coeff j).natAbs ≤ n) ∧ Polynomial.aeval x f = 0;
    (∃ B : Inp →. ℕ, Partrec B ∧ ∀ (K : Type) [Field K] [NumberField K]
      (a : K) (l : A), valid a l → ∀ (n : ℕ) (s : List N), ok n s → dim a n s ≤ 0 →
        ∃ m ∈ B (l,n,s), ∀ w ∈ X a n s, ∀ x ∈ w, roots x m) →
    (∃ f : Inp →. List (List A), Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ (n : ℕ) (s : List N), ok n s → dim a n s ≤ 0 → ∃ z ∈ f (l,n,s), let w := z.map (List.map (val a)); w.Nodup ∧ (↑w.toFinset : Set (List K)) = X a n s)) := by
  classical
  intro A P pol valid val Z N Inp poly ok dim X roots bound
  obtain ⟨b,cb,hb⟩ := bound
  obtain ⟨r,cr,hr⟩ := Conjectures.CenterManuscripts.FieldBoundedRootTable
  refine ⟨enum b r,enumC cb cr,?_⟩
  intro K _ _ a l hl n s hs hd
  obtain ⟨m,hm,box⟩ := hb K a l hl n s hs hd
  obtain ⟨v,hv,nd,table⟩ := hr K a l hl m
  have member : v ∈ (b (l,n,s)).bind (fun k => r (l,k)) := Part.mem_bind hm hv
  refine ⟨screen (l,n,s) v,Part.mem_map _ member,unique a _ v nd,?_⟩
  have test (w : List A) : check (l,n,s) w = true ↔ w.map (val a) ∈ X a n s :=
    check_spec a hl.1 s w
  ext w
  rw [Finset.mem_coe,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact (test z).mp (List.mem_filter.mp (List.mem_dedup.mp hz)).2
  · intro hw
    obtain ⟨z,hz,hsub⟩ := lift_word a v w (fun x hx => (table x).mpr (box w hw x hx))
    have testz := (test z).mpr (hz.symm ▸ hw)
    obtain ⟨u,hu,_⟩ := hw
    have len : z.length = n := by simpa using congrArg List.length (hz.trans hu)
    exact ⟨z,List.mem_dedup.mpr (List.mem_filter.mpr
      ⟨(RootC.words_iff _ _ _).mpr ⟨len.le,hsub⟩,testz⟩),hz⟩

end
end ZeroFinish

/- Taoyu Zhu, Hilbert's Tenth Problem in Two Variables: Number Fields and
   Finitely Generated Subrings §2, 53bd725dcc. FieldZeroDimensionalList.
   Our certificates record a single integer eliminant and one explicit ideal
   identity per coordinate. Integer coding and coefficient estimates are
   from @h1tz1yang's FieldBoundedRootTable, power basis arithmetic is from
   @wuumark's FieldSystemVerification. We adapt the bound and surjectivity
   arguments of our IntegralSplitExceptions (177e9f592186782456a9febfc12171288a01c7a8). -/
namespace ZSearch
open MvPolynomial
open FieldSysCommon (A val pol)
noncomputable section
abbrev N := List (A × List ℕ)
abbrev D := List ℤ
abbrev Inp := A × ℕ × List N
abbrev Comb := List (ℕ × N)
abbrev Cert := D × List Comb

variable {K : Type} [Field K] [NumberField K]
def poly (a : K) (n : ℕ) (f : N) : MvPolynomial (Fin n) K :=
  (f.map (fun t => C (val a t.1) * (t.2.map (fun i =>
    if h : i < n then (X (⟨i,h⟩ : Fin n) : MvPolynomial (Fin n) K) else 0)).prod)).sum

def bound (l : D) : ℕ := l.length + (l.map Int.natAbs).sum
theorem boundC : Computable bound :=
  (Primrec.nat_add.comp Primrec.list_length RootC.sizeP).to_comp

theorem size (l : D) : (RootC.iz l).natDegree ≤ bound l ∧
    ∀ j, ((RootC.iz l).coeff j).natAbs ≤ bound l := by
  refine ⟨RootC.support_iz l (by unfold bound; omega), RootC.small_iz ?_⟩
  intro z hz
  have hs : z.natAbs ≤ (l.map Int.natAbs).sum :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨z,hz,rfl⟩)
  have hb : z.natAbs ≤ bound l := hs.trans (Nat.le_add_left _ _)
  simpa using (Int.ofNat_le.mpr hb)

theorem valCover (a : K) (ha : Algebra.adjoin ℚ ({a} : Set K) = ⊤) :
    Function.Surjective (val a) := by
  rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.range_eq_top] at ha
  intro x
  obtain ⟨p, rfl⟩ := ha x
  let l := List.ofFn fun i : Fin (p.natDegree+1) => p.coeff i
  have eq : pol l = p := by
    ext i
    rw [FieldSysCommon.pol_coeff]
    by_cases hi : i < p.natDegree+1
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [l,hi])]
      simp only [Option.getD_some, l, List.getElem_ofFn]
    · have hz := Polynomial.coeff_eq_zero_of_natDegree_lt (show p.natDegree < i by omega)
      simp [List.getD, l, hi, hz]
  exact ⟨l, by rw [val,eq]⟩

def flatC (x : A) : N := [(x,[])]
def shift (i : ℕ) (p : N) : N := p.map (fun t => (t.1,i::t.2))
def horner (i : ℕ) (l : D) : N :=
  l.foldr (fun (z : ℤ) (acc : N) => ([(z:ℚ)],[]) :: shift i acc) []

open Primrec in
theorem hornerC : Computable₂ horner := by
    have sh : Primrec₂ shift :=
      (list_map snd ((fst.comp snd).pair
        (list_cons.comp (fst.comp fst) (snd.comp snd))).to₂).to₂
    have headP : Primrec (fun z : ℤ => ([(z:ℚ)],([] : List ℕ))) :=
      (list_cons.comp RootC.intRatP (const [])).pair (const [])
    have step : Primrec₂ (fun t : ℕ × D => fun u : ℤ × N =>
        ([(u.1:ℚ)],[]) :: shift t.1 u.2) :=
      (list_cons.comp (headP.comp (fst.comp snd))
        (sh.comp (fst.comp fst) (snd.comp snd))).to₂
    have h : Primrec (fun d : ℕ × D => horner d.1 d.2) := by
      refine (list_foldr (snd : Primrec (@Prod.snd ℕ D)) (const ([] : N)) step).of_eq ?_
      intro d
      simp only [horner]
    exact h.to_comp.to₂

theorem poly_append (a : K) (n : ℕ) (p q : N) :
    poly a n (p ++ q) = poly a n p + poly a n q := by simp [poly]

theorem poly_shift (a : K) (n : ℕ) (i : Fin n) (p : N) :
    poly a n (shift i p) = poly a n p * X i := by
  induction p with
  | nil => simp [shift,poly]
  | cons t p ih =>
    change poly a n ((t.1,i.val::t.2)::shift i p) = _
    simp only [poly,List.map_cons,List.sum_cons,List.prod_cons,dif_pos i.isLt,
      Fin.eta] at ih ⊢
    rw [ih]
    ring

theorem poly_horner (a : K) (n : ℕ) (i : Fin n) (l : D) :
    poly a n (horner i l) = Polynomial.aeval (X i : MvPolynomial (Fin n) K) (RootC.iz l) := by
  induction l with
  | nil => simp [poly,horner,RootC.iz]
  | cons z l ih =>
    change poly a n (flatC [z] ++ shift i (horner i l)) = _
    rw [poly_append,poly_shift,ih]
    simp [flatC,poly,val,pol,List.zipIdx,RootC.iz]

theorem poly_onto (a : K) (n : ℕ) (ha : Algebra.adjoin ℚ ({a} : Set K) = ⊤) :
    Function.Surjective (poly a n) := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C x =>
    obtain ⟨v,rfl⟩ := valCover a ha x
    exact ⟨flatC v,by simp [poly,flatC]⟩
  | add p q hp hq =>
    obtain ⟨u,rfl⟩ := hp
    obtain ⟨v,rfl⟩ := hq
    exact ⟨u ++ v,poly_append a n u v⟩
  | mul_X p i hp =>
    obtain ⟨u,rfl⟩ := hp
    exact ⟨shift i u,poly_shift a n i u⟩
end
end ZSearch


namespace ZSearch
open MvPolynomial
open FieldSysCommon (A val pol foldC allC)
open Computable
noncomputable section

variable (mul : N → N → N)
def combine (s : List N) (l : Comb) :=
  l.foldr (fun t acc => mul t.2 (s.getD t.1 []) ++ acc) ([] : N)

theorem combineC (cm : Computable₂ mul) : Computable₂ (combine mul) := by
  have step : Computable₂ (fun d : List N × Comb => fun t : (ℕ × N) × N =>
      mul t.1.2 (d.1.getD t.1.1 []) ++ t.2) :=
    (list_append.comp (cm.comp (snd.comp (fst.comp snd))
      ((Primrec.list_getD ([] : N)).to_comp.comp (fst.comp fst) (fst.comp (fst.comp snd))))
      (snd.comp snd)).to₂
  exact (foldC snd (const []) step).to₂

def check (z : (A × ℕ × N) → Bool) (d : Inp) (t : Cert) :=
  RootC.nz t.1 && (List.range d.2.1).all fun i =>
    z (d.1,d.2.1,combine mul d.2.2 (t.2.getD i []) ++ mul (flatC [-1]) (horner i t.1))

theorem checkC (cm : Computable₂ mul) {z : (A × ℕ × N) → Bool} (cz : Computable z) :
    Computable₂ (check mul z) := by
  let V := Inp × Cert
  have l : Computable (fun t : V => t.1.1) := fst.comp fst
  have n : Computable (fun t : V => t.1.2.1) := fst.comp (snd.comp fst)
  have s : Computable (fun t : V => t.1.2.2) := snd.comp (snd.comp fst)
  have f : Computable (fun t : V => t.2.1) := fst.comp snd
  have get : Computable (fun t : V × ℕ => t.1.2.2.getD t.2 []) :=
    (Primrec.list_getD ([] : Comb)).to_comp.comp (snd.comp (snd.comp fst)) snd
  have test := cz.comp ((l.comp fst).pair ((n.comp fst).pair
    (list_append.comp ((combineC mul cm).comp (s.comp fst) get)
      (cm.comp (const (flatC [-1])) (hornerC.comp snd (f.comp fst))))))
  have rn : Computable (fun t : V => List.range t.1.2.1) :=
    Primrec.list_range.to_comp.comp n
  exact (Primrec.and.to_comp.comp (RootC.nzP.to_comp.comp f) (allC rn test.to₂)).to₂

variable {K : Type} [Field K] [NumberField K] (a : K) (n : ℕ)
variable (hm : ∀ p q, poly a n (mul p q) = poly a n p * poly a n q)

theorem nilPoly : poly a n [] = 0 := by simp [poly]
include hm in
theorem consPoly (s : List N) (i : ℕ) (f : N) (l : Comb) :
    poly a n (combine mul s ((i,f)::l)) =
    poly a n f * poly a n (s.getD i []) + poly a n (combine mul s l) := by
  change poly a n (mul f (s.getD i []) ++ combine mul s l) = _
  rw [poly_append,hm]

include hm in
theorem solveSpan (s : List N) [DecidableEq K] (ha : Algebra.adjoin ℚ ({a} : Set K) = ⊤)
    (p : MvPolynomial (Fin n) K)
    (hp : p ∈ Ideal.span (poly a n '' (s.toFinset : Set N))) :
    ∃ l, poly a n (combine mul s l) = p := by
  change p ∈ Submodule.span (MvPolynomial (Fin n) K) (poly a n '' (s.toFinset : Set N)) at hp
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f,hf,rfl⟩ := hx
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hf)
    obtain ⟨u,hu⟩ := poly_onto a n ha 1
    refine ⟨[(i,u)],?_⟩
    rw [consPoly mul a n hm, hu, one_mul,show combine mul s [] = [] from rfl,nilPoly,add_zero]
    simp [hi]
  | zero => exact ⟨[],nilPoly a n⟩
  | add x y hxmem hymem hx hy =>
    clear hxmem hymem
    obtain ⟨u,rfl⟩ := hx
    obtain ⟨v,rfl⟩ := hy
    refine ⟨u ++ v,?_⟩
    have eq : combine mul s (u ++ v) = combine mul s u ++ combine mul s v := by
      induction u with
      | nil => rfl
      | cons t u ih =>
        simp only [combine,List.cons_append,List.foldr_cons,List.append_assoc] at ih ⊢
        rw [ih]
    rw [eq,poly_append]
  | smul b x hxmem hx =>
    clear hxmem
    obtain ⟨l,rfl⟩ := hx
    obtain ⟨q,hq⟩ := poly_onto a n ha b
    refine ⟨l.map (fun t => (t.1,mul q t.2)),?_⟩
    rw [smul_eq_mul]
    induction l with
    | nil => simp [combine,nilPoly]
    | cons t l ih =>
      obtain ⟨i,f⟩ := t
      rw [List.map_cons,consPoly mul a n hm,consPoly mul a n hm,hm,hq,ih,mul_add,mul_assoc]

include hm in
theorem vanish (s : List N) (l : Comb) (u : Fin n → K)
    (hu : ∀ f ∈ s, eval u (poly a n f) = 0) :
    eval u (poly a n (combine mul s l)) = 0 := by
  induction l with
  | nil => simp [combine,poly]
  | cons t l ih =>
    obtain ⟨i,f⟩ := t
    have h : eval u (poly a n (s.getD i [])) = 0 := by
      by_cases hi : i < s.length
      · exact hu _ (by simp [hi])
      · simp [hi,nilPoly]
    rw [consPoly mul a n hm,map_add,map_mul,h,ih,mul_zero,zero_add]
end
end ZSearch

namespace ZSearch
open FieldSysCommon (A val pol)
open ZeroCode (times timesC isZero isZeroC)
open MvPolynomial
noncomputable section
variable {K : Type} [Field K] [NumberField K] (a : K)

theorem mul_ok (n : ℕ) (f g : N) : poly a n (times f g) = poly a n f * poly a n g :=
  ZeroCode.poly_times a n f g

theorem test_ok (l : A) (hl : minpoly ℚ a = pol l) (n : ℕ) (s : List N) (t : Cert) :
    check times isZero (l,n,s) t = true ↔ RootC.iz t.1 ≠ 0 ∧
      ∀ i : Fin n, poly a n (combine times s (t.2.getD i [])) =
         Polynomial.aeval (X i : MvPolynomial (Fin n) K) (RootC.iz t.1) := by
  have z (p : N) : isZero (l,n,p) = true ↔ poly a n p = 0 :=
    ZeroCode.isZero_spec a l hl n p
  have minus : poly a n (flatC [-1]) = -1 := by simp [flatC,poly,val,pol]
  simp only [check,Bool.and_eq_true,RootC.nz_iff,List.all_eq_true,List.mem_range,
    z,poly_append,mul_ok,minus,neg_one_mul,← sub_eq_add_neg,sub_eq_zero]
  constructor
  · rintro ⟨h,k⟩
    exact ⟨h,fun i => (k i i.isLt).trans (poly_horner a n i t.1)⟩
  · rintro ⟨h,k⟩
    exact ⟨h,fun i hi => (k ⟨i,hi⟩).trans (poly_horner a n ⟨i,hi⟩ t.1).symm⟩

theorem solution (l : A) (hl : minpoly ℚ a = pol l) (ha : Algebra.adjoin ℚ ({a} : Set K) = ⊤)
    (n : ℕ) (s : List N) (hd : ringKrullDim (MvPolynomial (Fin n) (AlgebraicClosure K) ⧸
      Ideal.span ((MvPolynomial.map (algebraMap K (AlgebraicClosure K)) ∘ poly a n) ''
        (s.toFinset : Set N))) ≤ 0) :
    ∃ t, check times isZero (l,n,s) t = true := by
  classical
  rw [Set.image_comp] at hd
  obtain ⟨g,hg,he⟩ := ZeroGeom.eliminate n _ hd
  obtain ⟨d,rfl,_,_⟩ := RootC.all_iz g
  have existsC (i : Fin n) := solveSpan times a n (mul_ok a n) s ha _ (he i)
  choose b hb using existsC
  refine ⟨(d,List.ofFn b),(test_ok a l hl n s _).mpr ⟨hg,?_⟩⟩
  intro i
  simpa [List.getD_eq_getElem?_getD,i.isLt] using hb i

theorem root_at (l : A) (hl : minpoly ℚ a = pol l) (n : ℕ) (s : List N) (t : Cert)
    (ht : check times isZero (l,n,s) t = true) (u : Fin n → K)
    (hu : ∀ f ∈ s, eval u (poly a n f) = 0) (i : Fin n) :
    Polynomial.aeval (u i) (RootC.iz t.1) = 0 := by
  let ev := (aeval u : MvPolynomial (Fin n) K →ₐ[K] K).restrictScalars ℤ
  have hx : ev (X i) = u i := by simp [ev]
  rw [← hx,Polynomial.aeval_algHom_apply,← ((test_ok a l hl n s t).mp ht).2 i]
  simpa [ev,aeval_eq_eval] using vanish times a n (mul_ok a n) s (t.2.getD i []) u hu
end
end ZSearch

open ZSearch Computable
set_option maxHeartbeats 600000 in
theorem Conjectures.CenterManuscripts.FieldZeroDimensionalList : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let N := List (A × List ℕ); let Inp := A × ℕ × List N; let poly := fun {K : Type} [Field K] [NumberField K] (a : K) (n : ℕ) (f : N) => (f.map (fun t => (MvPolynomial.C (val a t.1) : MvPolynomial (Fin n) K) * (t.2.map (fun i => if h : i < n then (MvPolynomial.X (⟨i,h⟩ : Fin n) : MvPolynomial (Fin n) K) else 0)).prod : A × List ℕ → MvPolynomial (Fin n) K)).sum; let ok := fun (n : ℕ) (s : List N) => ∀ f ∈ s, ∀ t ∈ f, ∀ i ∈ t.2, i < n; let dim := fun {K : Type} [Field K] [NumberField K] (a : K) (n : ℕ) (s : List N) => let L := AlgebraicClosure K; let J := Ideal.span ((MvPolynomial.map (algebraMap K L) ∘ poly a n) '' (↑s.toFinset : Set N)); ringKrullDim (MvPolynomial (Fin n) L ⧸ J); let X := fun {K : Type} [Field K] [NumberField K] (a : K) (n : ℕ) (s : List N) => {w : List K | ∃ u : Fin n → K, w = List.ofFn u ∧ ∀ f ∈ s, MvPolynomial.eval u (poly a n f) = 0}; ∃ f : Inp →. List (List A), Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ (n : ℕ) (s : List N), ok n s → dim a n s ≤ 0 → ∃ z ∈ f (l,n,s), let w := z.map (List.map (val a)); w.Nodup ∧ (↑w.toFinset : Set (List K)) = X a n s) := by
  classical
  apply ZeroFinish.finish
  obtain ⟨seek,cs,hs⟩ := FieldSysCommon.search (checkC ZeroCode.times ZeroCode.timesC ZeroCode.isZeroC)
  refine ⟨fun t => (seek t).map (fun d => bound d.1),
    cs.map (boundC.comp (fst.comp snd)).to₂,?_⟩
  intro K _ _ a l hv n s _ hd
  obtain ⟨t,ht,he⟩ := hs (l,n,s) (solution a l hv.1 hv.2 n s hd)
  refine ⟨bound t.1,Part.mem_map (fun d => bound d.1) ht,?_⟩
  rintro w ⟨u,rfl,hu⟩ x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact ⟨RootC.iz t.1,((test_ok a l hv.1 n s t).mp he).1,(size t.1).1,(size t.1).2,
    root_at a l hv.1 n s t he u hu i⟩
