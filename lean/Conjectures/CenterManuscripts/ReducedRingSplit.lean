import Mathlib
import Conjectures.CenterManuscripts.FieldSystemVerification
import Conjectures.CenterManuscripts.FieldIntegralDecision

/- Effective decomposition of the rational algebra in §7 of Taoyu Zhu's
   number field manuscript (53bd725dcc).  We search simultaneously for a
   product of fields, lifts of coordinate idempotents and primitive elements
   up to positive multiples, and a short spanning list.  The latter is
   certified by closure under multiplication by the given generators.
   Surjectivity on the rationalization and a dimension bound then force
   injectivity. Equality in the presented ring has finite ideal certificates.
   The list evaluation adapts the folding pattern in FieldZeroDimensionalList
   by rrnadesuwa (fc95919bc472f97f910cf2b5b87102fb4c793409) and uses
   the verified arithmetic of FieldSystemVerification by wuumark. -/

namespace ReducedJointSplit
noncomputable section
open scoped Classical

abbrev A := List ℚ

abbrev P := List (A × ℕ × ℕ)

def pol (v : A) :=
  (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum

def valid {K : Type} [Field K] [NumberField K] (a : K) (l : A) :=
  minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤

def val {K : Type} [Field K] [NumberField K] (a : K) (v : A) :=
  Polynomial.aeval a (pol v)

def Z {K : Type} [Field K] [NumberField K] (a : K) (p : P) :=
  {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}

abbrev B := List A

def S {K : Type} [Field K] [NumberField K] (a : K) (s : B) :=
  (↑(s.map (val a)).toFinset : Set K)

def R {K : Type} [Field K] [NumberField K] (a : K) (s : B) :=
  Algebra.adjoin ℤ (S a s)

def O {K : Type} [Field K] [NumberField K] (a : K) (s : B) :=
  Algebra.adjoin ℤ (S a s ∪ {x : K | IsIntegral ℤ x})

abbrev T := List (ℤ × List ℕ)

def legal (n : ℕ) (u : T) :=
  ∀ t ∈ u, ∀ i ∈ t.2, i < n

def word (n : ℕ) (u : T) :=
  (u.map (fun t => (t.1 : MvPolynomial (Fin n) ℤ) * (t.2.map (fun i => if h : i < n then MvPolynomial.X (⟨i,h⟩ : Fin n) else 0)).prod : ℤ × List ℕ → MvPolynomial (Fin n) ℤ)).sum

def rel (n : ℕ) (s : List T) :=
  Ideal.span (word n '' (↑s.toFinset : Set T))

abbrev Q (n : ℕ) (s : List T) :=
  MvPolynomial (Fin n) ℤ ⧸ rel n s

def elem (n : ℕ) (s : List T) (u : T) :=
  Ideal.Quotient.mk (rel n s) (word n u)

def ok (n : ℕ) (s : List T) :=
  (∀ u ∈ s, legal n u) ∧ Nontrivial (Q n s) ∧ IsReduced (Q n s) ∧ IsAddTorsionFree (Q n s) ∧ FiniteDimensional ℚ (TensorProduct ℤ ℚ (Q n s))

abbrev W := List (A × B)

def view (n : ℕ) (s : List T) (d : W) (K : Fin d.length → Type) [∀ i, Field (K i)] [∀ i, NumberField (K i)] (a : ∀ i, K i) (j : Q n s →+* (∀ i, K i)) :=
  d ≠ [] ∧ Function.Injective j ∧ (∀ i, valid (a i) (d.get i).1 ∧ (d.get i).2.length = n ∧ Algebra.adjoin ℚ (S (a i) (d.get i).2) = ⊤ ∧ ∀ u : Fin n, j (Ideal.Quotient.mk (rel n s) (MvPolynomial.X u)) i = val (a i) ((d.get i).2.getD u.val [])) ∧ ∀ z : (∀ i, K i), ∃ b : ℕ, 0 < b ∧ ∃ x : Q n s, j x = b • z

def cond (n : ℕ) (s : List T) (d : W) (K : Fin d.length → Type) [∀ i, Field (K i)] [∀ i, NumberField (K i)] (a : ∀ i, K i) (j : Q n s →+* (∀ i, K i)) (c : ℕ) :=
  0 < c ∧ ∀ z : (∀ i, K i), (∀ i, z i ∈ O (a i) (d.get i).2) → ∃ x : Q n s, j x = c • z

end
end ReducedJointSplit

namespace ReducedJointSplit

private lemma word_mul_var (n : ℕ) (u : T) (i : Fin n) :
    word n (u.map (fun t => (t.1, i.val :: t.2))) = word n u * MvPolynomial.X i := by
  induction u with
  | nil => simp [word]
  | cons a l ih =>
    simp only [word, List.map_cons, List.prod_cons, List.sum_cons, dite_eq_left i.isLt,
      Fin.eta] at ih ⊢
    rw [add_mul, ih]
    ring

/-- Every integer polynomial has a list expression using only its own variables. -/
lemma word_surj (n : ℕ) (f : MvPolynomial (Fin n) ℤ) :
    ∃ u : T, legal n u ∧ word n u = f := by
  induction f using MvPolynomial.induction_on with
  | C z =>
    refine ⟨[(z, [])], by simp [legal], ?_⟩
    simpa only [word, List.map_singleton, List.map_nil, List.prod_nil, List.sum_singleton,
      mul_one, Int.cast_id] using
        (map_intCast (MvPolynomial.C : ℤ →+* MvPolynomial (Fin n) ℤ) z).symm
  | add f g hf hg =>
    obtain ⟨u, hu, rfl⟩ := hf
    obtain ⟨v, hv, rfl⟩ := hg
    refine ⟨u ++ v, ?_, by simp [word]⟩
    intro t ht
    exact (List.mem_append.mp ht).elim (hu t) (hv t)
  | mul_X f i hf =>
    obtain ⟨u, hu, rfl⟩ := hf
    refine ⟨_, ?_, word_mul_var n u i⟩
    intro t ht
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ht
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact i.isLt
    · exact hu b hb j hj

/-- Every element of a projected generator ring lifts to the original quotient. -/
lemma image (n : ℕ) (s : List T) (d : W) (K : Fin d.length → Type)
    [∀ i, Field (K i)] [∀ i, NumberField (K i)] (a : ∀ i, K i)
    (j : Q n s →+* (∀ i, K i)) (h : view n s d K a j) (i : Fin d.length)
    (x : K i) (hx : x ∈ R (a i) (d.get i).2) : ∃ y : Q n s, j y i = x := by
  classical
  obtain ⟨_, hlen, _, hX⟩ := h.2.2.1 i
  unfold R at hx
  induction hx using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hz)
    have hr' : r < (d.get i).2.length := by simpa using hr
    let u : Fin n := ⟨r, hlen ▸ hr'⟩
    refine ⟨Ideal.Quotient.mk (rel n s) (MvPolynomial.X u), ?_⟩
    rw [hX]
    simp only [u, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr',
      Option.getD_some, List.getElem_map]
  | algebraMap z => exact ⟨(z : Q n s), by simp⟩
  | add _ _ _ _ hu hv =>
    obtain ⟨u, rfl⟩ := hu
    obtain ⟨v, rfl⟩ := hv
    exact ⟨u + v, congrFun (j.map_add' u v) i⟩
  | mul _ _ _ _ hu hv =>
    obtain ⟨u, rfl⟩ := hu
    obtain ⟨v, rfl⟩ := hv
    exact ⟨u * v, congrFun (j.map_mul' u v) i⟩

end ReducedJointSplit

namespace ReducedJointSplit
noncomputable section

open FieldSysCommon (addA mulA)

-- Arithmetic and fold combinators come from FieldSystemVerification.
-- The list evaluation adapts ZeroFinish in FieldZeroDimensionalList.
private def evalTProd (g : B) (is : List ℕ) : A :=
  is.foldr (fun i r => mulA (g.getD i []) r) [1]

def evalT (g : B) (u : T) : A :=
  u.foldr (fun t r => addA (mulA [(t.1 : ℚ)] (evalTProd g t.2)) r) []

section
open Computable
open FieldSysCommon (primrec_mkRatSafe mkRatSafe_eq_div foldC addAC mulAC)

private lemma evalTIntC : Computable (fun z : ℤ => (z : ℚ)) := by
  apply (primrec_mkRatSafe.comp (Primrec.id.pair (Primrec.const 1))).to_comp.of_eq
  intro z
  rw [id_eq, mkRatSafe_eq_div (p := (z,1)) (by simp)]
  simp

private lemma evalTProdC : Computable₂ evalTProd := by
  have h : Computable₂ (fun (t : B × List ℕ) (p : ℕ × A) =>
      mulA (t.1.getD p.1 []) p.2) :=
    (mulAC.comp ((Primrec.list_getD []).to_comp.comp (fst.comp fst) (fst.comp snd))
      (snd.comp snd)).to₂
  exact (foldC snd (const [1]) h).to₂

lemma evalTC : Computable₂ evalT := by
  have h : Computable₂ (fun (t : B × T) (p : (ℤ × List ℕ) × A) =>
      addA (mulA [(p.1.1 : ℚ)] (evalTProd t.1 p.1.2)) p.2) :=
    (addAC.comp (mulAC.comp
      (list_cons.comp (evalTIntC.comp (fst.comp (fst.comp snd))) (const []))
      (evalTProdC.comp (fst.comp fst) (snd.comp (fst.comp snd)))) (snd.comp snd)).to₂
  exact (foldC snd (const []) h).to₂
end

section
open FieldSysCommon (val_mulA val_addA val_cons)
variable {L : Type} [Field L] [NumberField L] (a : L) {n : ℕ}
    (g : B) (f : MvPolynomial (Fin n) ℤ →+* L) (hgn : g.length = n)
    (hg : ∀ i : Fin n, FieldSysCommon.val a (g.getD i.val []) = f (MvPolynomial.X i))

include hgn hg in
private lemma evalTProd_spec (is : List ℕ) :
    FieldSysCommon.val a (evalTProd g is) =
      f (is.map (fun i => if h : i < n then MvPolynomial.X (⟨i,h⟩ : Fin n) else 0)).prod := by
  induction is with
  | nil => simp [evalTProd,FieldSysCommon.val,FieldSysCommon.pol]
  | cons i is ih =>
    change FieldSysCommon.val a (mulA (g.getD i []) (evalTProd g is)) = _
    rw [val_mulA,ih,List.map_cons,List.prod_cons,map_mul]
    congr 1
    by_cases hi : i < n
    · simpa [hi] using hg ⟨i,hi⟩
    · rw [List.getD_eq_default _ _ (show g.length ≤ i by omega)]
      simp [hi,FieldSysCommon.val,FieldSysCommon.pol]

include hgn hg in
lemma evalT_hom (u : T) : FieldSysCommon.val a (evalT g u) = f (word n u) := by
  induction u with
  | nil => simp [evalT,FieldSysCommon.val,FieldSysCommon.pol,word]
  | cons t u ih =>
    change FieldSysCommon.val a
      (addA (mulA [(t.1 : ℚ)] (evalTProd g t.2)) (evalT g u)) = _
    rw [val_addA,val_mulA,ih,evalTProd_spec a g f hgn hg]
    have hcast : FieldSysCommon.val a [(t.1 : ℚ)] = (t.1 : L) := by
      rw [val_cons]
      simp [FieldSysCommon.val,FieldSysCommon.pol]
    rw [hcast]
    simp [word]
end

lemma evalT_spec (n : ℕ) (s : List T) (d : W) (K : Fin d.length → Type)
    [∀ i, Field (K i)] [∀ i, NumberField (K i)] (a : ∀ i, K i) (j : Q n s →+* (∀ i, K i))
    (h : view n s d K a j) (i : Fin d.length) (u : T) :
    val (a i) (evalT (d.get i).2 u) = j (elem n s u) i := by
  let f : MvPolynomial (Fin n) ℤ →+* K i :=
    (Pi.evalRingHom K i).comp (j.comp (Ideal.Quotient.mk (rel n s)))
  exact evalT_hom (a i) (d.get i).2 f (h.2.2.1 i).2.1
    (fun z => ((h.2.2.1 i).2.2.2 z).symm) u

end
end ReducedJointSplit

namespace ReducedJointSplit
noncomputable section

abbrev QQ (n : ℕ) (s : List T) := TensorProduct ℤ ℚ (Q n s)

def up (n : ℕ) (s : List T) : Q n s →+* QQ n s :=
  Algebra.TensorProduct.includeRight.toRingHom

def spans (n : ℕ) (s : List T) (l : List T) : Prop :=
  Submodule.span ℚ ((fun t => up n s (elem n s t)) '' (↑l.toFinset : Set T)) = ⊤

end
end ReducedJointSplit

namespace ReducedJointSplit

/-- A finite reduced rational algebra is a finite product of number fields. -/
private lemma finite_split (A : Type) [CommRing A] [Nontrivial A] [IsReduced A]
    [Algebra ℚ A] [FiniteDimensional ℚ A] :
    ∃ (m : ℕ) (_hm : 0 < m) (K : Fin m → Type) (_k : ∀ i, Field (K i))
        (_nf : ∀ i, NumberField (K i)), Nonempty (A ≃+* (∀ i, K i)) := by
  classical
  have : IsArtinianRing A := IsArtinianRing.of_finite ℚ A
  let : Fintype (MaximalSpectrum A) := Fintype.ofFinite _
  let e := Fintype.equivFin (MaximalSpectrum A)
  let L := fun I : MaximalSpectrum A => A ⧸ I.asIdeal
  let : ∀ I, Field (L I) := fun I => Ideal.Quotient.field I.asIdeal
  have nf (I : MaximalSpectrum A) : NumberField (L I) := NumberField.of_module_finite ℚ _
  exact ⟨_, Fintype.card_pos, fun i => L (e.symm i), fun i => inferInstanceAs (Field (L (e.symm i))),
    fun i => nf (e.symm i),
    ⟨(IsArtinianRing.equivPi A).toRingEquiv.trans (RingEquiv.piCongrLeft' L e)⟩⟩

/-- Use positive denominators in the localization to avoid changing signs. -/
private lemma positive_denominator (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
    [IsLocalization (Algebra.algebraMapSubmonoid R (Submonoid.pos ℤ)) A] (z : A) :
    ∃ b : ℕ, 0 < b ∧ ∃ x : R, algebraMap R A x = b • z := by
  obtain ⟨⟨x, _, m, hm, rfl⟩, eq⟩ :=
    IsLocalization.surj (Algebra.algebraMapSubmonoid R (Submonoid.pos ℤ)) z
  change 0 < m at hm
  change z * algebraMap R A (m : R) = algebraMap R A x at eq
  refine ⟨m.toNat, by omega, x, ?_⟩
  rw [← eq, map_intCast, nsmul_eq_mul, mul_comm, ← Int.cast_natCast, Int.toNat_of_nonneg hm.le]

set_option maxHeartbeats 1000000 in
private lemma split_aux (R : Type) [CommRing R] [Nontrivial R] [IsReduced R]
    [IsAddTorsionFree R] [FiniteDimensional ℚ (TensorProduct ℤ ℚ R)] :
    ∃ (m : ℕ) (_hm : 0 < m) (K : Fin m → Type) (_k : ∀ i, Field (K i))
      (_nf : ∀ i, NumberField (K i)) (j : R →+* (∀ i, K i)), Function.Injective j ∧
        ∀ z : (∀ i, K i), ∃ b : ℕ, 0 < b ∧ ∃ x : R, j x = b • z := by
  have : HasUniqueDiv R := IsAddTorsionFree.hasUniqueDiv
  let A := TensorProduct ℤ ℚ R
  let : Algebra R A := Algebra.TensorProduct.rightAlgebra
  have hi : Function.Injective (algebraMap R A) :=
    Algebra.TensorProduct.includeRight_injective (algebraMap ℤ ℚ).injective_int
  have : Nontrivial A := hi.nontrivial
  have : IsReduced A :=
    isReduced_localizationPreserves (Algebra.algebraMapSubmonoid R (Submonoid.pos ℤ)) A inferInstance
  obtain ⟨m, hm, K, k, nf, ⟨e⟩⟩ := finite_split A
  refine ⟨m, hm, K, k, nf, e.toRingHom.comp (algebraMap R A), e.injective.comp hi, ?_⟩
  intro z
  obtain ⟨b, hb, x, hx⟩ := positive_denominator R A (e.symm z)
  refine ⟨b, hb, x, ?_⟩
  change e (algebraMap R A x) = b • z
  rw [hx, map_nsmul, e.apply_symm_apply]

theorem abstract_split (n : ℕ) (s : List T) (h : ok n s) :
    ∃ (m : ℕ) (_hm : 0 < m) (K : Fin m → Type) (_k : ∀ i, Field (K i))
      (_nf : ∀ i, NumberField (K i)) (j : Q n s →+* (∀ i, K i)), Function.Injective j ∧
        ∀ z : (∀ i, K i), ∃ b : ℕ, 0 < b ∧ ∃ x : Q n s, j x = b • z := by
  have : Nontrivial (Q n s) := h.2.1
  have : IsReduced (Q n s) := h.2.2.1
  have : IsAddTorsionFree (Q n s) := h.2.2.2.1
  have : FiniteDimensional ℚ (TensorProduct ℤ ℚ (Q n s)) := h.2.2.2.2
  exact split_aux (Q n s)

end ReducedJointSplit

namespace ReducedJointSplit

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem gen_of_dense {n : ℕ} {s : List T} {L : Type} [Field L] [NumberField L]
    (a : L) (g : B) (j : Q n s →+* L) (hlen : g.length = n)
    (hX : ∀ u : Fin n, j (Ideal.Quotient.mk (rel n s) (MvPolynomial.X u)) =
      val a (g.getD u.val []))
    (hd : ∀ z : L, ∃ b : ℕ, 0 < b ∧ ∃ x : Q n s, j x = b • z) :
    Algebra.adjoin ℚ (S a g) = ⊤ := by
  classical
  let C := Algebra.adjoin ℚ (S a g)
  have mem (x : Q n s) : j x ∈ C := by
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    induction p using MvPolynomial.induction_on with
    | C z =>
      have eq : MvPolynomial.C z = (z : MvPolynomial (Fin n) ℤ) := by
        simpa only [Int.cast_id] using
          map_intCast (MvPolynomial.C : ℤ →+* MvPolynomial (Fin n) ℤ) z
      rw [eq, map_intCast, map_intCast]
      exact intCast_mem C z
    | add p q hp hq =>
      rw [map_add, map_add j]
      exact C.add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, map_mul j, hX]
      apply C.mul_mem hp
      apply Algebra.subset_adjoin
      have hi : i.val < g.length := by rw [hlen]; exact i.isLt
      rw [List.getD_eq_getElem _ _ hi]
      exact List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem hi))
  apply top_unique
  intro z _
  obtain ⟨b,hb,x,hx⟩ := hd z
  have hz := mem x
  rw [hx, ← Nat.cast_smul_eq_nsmul ℚ] at hz
  have hz' := C.smul_mem hz (b : ℚ)⁻¹
  rwa [inv_smul_smul₀ (Nat.cast_ne_zero.mpr hb.ne')] at hz'

private lemma pol_exists (p : Polynomial ℚ) : ∃ t : A, pol t = p := by
  refine ⟨List.ofFn (fun i : Fin (p.natDegree+1) => p.coeff i.val), ?_⟩
  ext i
  rw [show pol = FieldSysCommon.pol from rfl, FieldSysCommon.pol_coeff]
  by_cases hi : i < p.natDegree + 1
  · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_ofFn]
  · rw [List.getD_eq_default _ _ (by simpa using le_of_not_gt hi),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

private lemma record_exists {n : ℕ} {s : List T} {L : Type} [Field L] [NumberField L]
    (j : Q n s →+* L) (hd : ∀ z : L, ∃ b : ℕ, 0 < b ∧ ∃ x : Q n s, j x = b • z) :
    ∃ (a : L) (t : A × B), valid a t.1 ∧ t.2.length = n ∧
      Algebra.adjoin ℚ (S a t.2) = ⊤ ∧ ∀ u : Fin n,
        j (Ideal.Quotient.mk (rel n s) (MvPolynomial.X u)) = val a (t.2.getD u.val []) := by
  obtain ⟨a,ha⟩ := Field.exists_primitive_element ℚ L
  have hgen : Algebra.adjoin ℚ ({a} : Set L) = ⊤ :=
    IntermediateField.adjoin_eq_top_iff.mp ha
  obtain ⟨l,hl⟩ := pol_exists (minpoly ℚ a)
  have onto : Function.Surjective (val a) := by
    rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.range_eq_top] at hgen
    intro x
    obtain ⟨p,hp⟩ := hgen x
    obtain ⟨t,rfl⟩ := pol_exists p
    exact ⟨t,hp⟩
  choose b hb using fun u : Fin n =>
    onto (j (Ideal.Quotient.mk (rel n s) (MvPolynomial.X u)))
  let g := List.ofFn b
  have len : g.length = n := List.length_ofFn
  have hv (u : Fin n) : j (Ideal.Quotient.mk (rel n s) (MvPolynomial.X u)) =
      val a (g.getD u.val []) := by
    simp only [g, List.getD_eq_getElem _ _ (show u.val < (List.ofFn b).length by
      simp), List.getElem_ofFn, Fin.eta, hb]
  exact ⟨a,(l,g),⟨hl.symm,hgen⟩,len,gen_of_dense a g j len hv hd,hv⟩

set_option maxHeartbeats 1800000 in
theorem view_exists (n : ℕ) (s : List T) (h : ok n s) :
    ∃ (d : W) (K : Fin d.length → Type) (_k : ∀ i, Field (K i))
      (_nf : ∀ i, NumberField (K i)) (a : ∀ i, K i)
      (j : Q n s →+* (∀ i, K i)), view n s d K a j := by
  classical
  obtain ⟨m,hm,K,k,nf,j,hj,hd⟩ := abstract_split n s h
  have recs (i : Fin m) : ∃ (a : K i) (t : A × B), valid a t.1 ∧ t.2.length = n ∧
      Algebra.adjoin ℚ (S a t.2) = ⊤ ∧ ∀ u : Fin n,
        j (Ideal.Quotient.mk (rel n s) (MvPolynomial.X u)) i = val a (t.2.getD u.val []) := by
    apply record_exists ((Pi.evalRingHom K i).comp j)
    intro z
    obtain ⟨b,hb,x,hx⟩ := hd (Pi.single i z)
    refine ⟨b,hb,x,?_⟩
    change j x i = b • z
    rw [hx, Pi.smul_apply, Pi.single_eq_same]
  choose a entries H using recs
  obtain ⟨d,eq,hget⟩ : ∃ d : W, ∃ eq : d.length = m, ∀ i : Fin d.length,
      d.get i = entries (Fin.cast eq i) :=
    ⟨List.ofFn entries, List.length_ofFn, List.get_ofFn entries⟩
  subst m
  refine ⟨d,K,k,nf,a,j,List.ne_nil_of_length_pos hm,hj,?_,hd⟩
  intro i
  rw [hget]
  exact H i

end ReducedJointSplit

namespace ReducedJointSplit
noncomputable section

/- The following validity algorithm adapts RankPlane.legal_of, realization
   and legal_algorithm from FieldRankFromPlane by yuukiyuri-code
   (06457c40d6b6e4752959385c97fcd6551e6b47ea).
   The irreducibility test is imported from FieldIntegralDecision by
   bailunuankong (c159ec11d4f426605797391c4916ee65e6fb6ecf).
   The final equivalence follows FieldValidityTest by 1032096128
   (fd1cdcbeed6a2eaca7977f725bb0c1b60c10ee5b). -/
namespace ValidityAux
open Polynomial
open scoped nonZeroDivisors

def Legal (l:A):= (pol l).Monic∧Irreducible (pol l)

lemma legal_of {K:Type} [Field K] [NumberField K] {a:K} {l:A}
  (ha:valid a l):Legal l := by
 rw [Legal,← ha.1]
 exact ⟨minpoly.monic (Algebra.IsIntegral.isIntegral a),
  minpoly.irreducible (Algebra.IsIntegral.isIntegral a)⟩

lemma realization (l:A) (h:Legal l):
  ∃ (K:Type) (_:Field K) (_:NumberField K) (a:K), valid a l := by
 let _:Fact (Irreducible (pol l)):=⟨h.2⟩
 let K:=AdjoinRoot (pol l)
 have:FiniteDimensional ℚ K:=Module.Finite.of_basis (AdjoinRoot.powerBasis h.2.ne_zero).basis
 let _:NumberField K:=NumberField.of_module_finite ℚ K
 exact ⟨K,inferInstance,inferInstance,AdjoinRoot.root (pol l),
  AdjoinRoot.minpoly_powerBasis_gen_of_monic h.1,AdjoinRoot.adjoinRoot_eq_top⟩
section
open SystemOps DensePower IntegralTest Primrec

abbrev Normalize:=ℤ×List ℤ

def scaled (l:DensePower.Raw) (w:Normalize):=
 w.1≠0∧U (SystemOps.mul (IntegralTest.sub DensePower.xx [w.1]) (pack l).1)=
  U (IntegralTest.sub DensePower.xx w.2)

lemma scaledP:PrimrecRel scaled := by
 have q:Primrec fun z:DensePower.Raw×Normalize=>z.2.1:=fst.comp snd
 exact (Primrec.eq.comp q (const 0)).not.and (sameU.comp
  (mulP.comp (subP.comp (const DensePower.xx) (list_cons.comp q (const [])))
   (fst.comp (packP.comp fst))) (subP.comp (const DensePower.xx) (snd.comp snd)))

lemma scaled_iff (l:DensePower.Raw) (w:Normalize):
  scaled l w↔w.1≠0∧C (w.1:ℚ)*ReducedJointSplit.pol (decodeVec l)=qp w.2 := by
 simp only [scaled,umul,sub_ok,ux,comp_X,(pack_ok l).1,qcons,q0,zero_mul,add_zero]
 rfl

lemma scale_exists (l:DensePower.Raw):∃ w, scaled l w := by
 let p:=ReducedJointSplit.pol (decodeVec l)
 obtain ⟨z,hz,h⟩:=IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) p
 obtain ⟨v,hv⟩:=ontoZ (IsLocalization.integerNormalization (nonZeroDivisors ℤ) p)
 refine ⟨(z,v),(scaled_iff _ _).mpr ⟨mem_nonZeroDivisors_iff_ne_zero.mp hz,?_⟩⟩
 rw [qp,hv,h,← Polynomial.smul_eq_C_mul]
 exact (Int.cast_smul_eq_zsmul ℚ z p)

lemma scaled_legal (l:DensePower.Raw) (w:Normalize) (hw:scaled l w):
  Legal (decodeVec l)↔(lc w.2=w.1∧Irreducible (qp w.2)) := by
 obtain ⟨hn,he⟩:= (scaled_iff l w).mp hw
 have hn':(w.1:ℚ)≠0 := by exact_mod_cast hn
 have hu:= (isUnit_iff_ne_zero.mpr hn').map (C:ℚ→+*ℚ[X])
 have hl:=lc_q w.2
 rw [← he, leadingCoeff_mul,leadingCoeff_C] at hl
 rw [Legal,← he, (associated_unit_mul_left _ _ hu).irreducible_iff]
 refine and_congr_left' ?_
 rw [Monic.def,← @Int.cast_inj ℚ,← hl]
 exact ⟨fun h=>by rw [h,mul_one],fun h=>mul_left_cancel₀ hn' (h.trans (mul_one _).symm)⟩

lemma legal_algorithm:∃ f:ReducedJointSplit.A→Bool, Computable f∧∀ l, f l=true↔Legal l := by
 classical
 obtain ⟨raw,cr,hr⟩:=DensePower.encodeVec
 obtain ⟨s,cs,hs⟩:=DensePower.search scaled scaledP scale_exists
 have test:PrimrecPred (fun w:Normalize=>lc w.2=w.1∧Irreducible (qp w.2)):=
  (Primrec.eq.comp (lcP.comp snd) fst).and (irrP.comp snd)
 refine ⟨_,test.decide.to_comp.comp (cs.comp cr),fun l=>?_⟩
 rw [decide_eq_true_eq,← scaled_legal _ _ (hs _),hr]
end


end ValidityAux

theorem valid_test : ∃ test : A → Bool, Computable test ∧ ∀ l : A, test l = true ↔
    ∃ (K : Type) (_k : Field K) (_nf : NumberField K) (a : K), valid a l := by
  obtain ⟨f,cf,hf⟩ := ValidityAux.legal_algorithm
  refine ⟨f,cf,fun l => (hf l).trans ⟨ValidityAux.realization l, ?_⟩⟩
  rintro ⟨K,inst,nf,a,ha⟩
  exact @ValidityAux.legal_of K inst nf a l ha

theorem valid_cert : ∃ test : A → ℕ → Bool, Computable₂ test ∧
    ∀ l : A, (∃ m, test l m = true) ↔
    ∃ (K : Type) (_k : Field K) (_nf : NumberField K) (a : K), valid a l := by
  obtain ⟨f,cf,hf⟩ := valid_test
  refine ⟨fun l _ => f l,(cf.comp Computable.fst).to₂,fun l => ?_⟩
  exact ⟨fun ⟨_,h⟩ => (hf l).mp h, fun h => ⟨0,(hf l).mpr h⟩⟩

end
end ReducedJointSplit

namespace ReducedJointSplit
namespace ElemCertAux

/-! Polynomial operations on lists of terms. Coefficients of a given monomial
are summed over every occurrence, including repetitions in different orders. -/

def tadd (u v : T) : T := u ++ v

def tsub (u v : T) : T := u ++ v.map (fun t => (-t.1, t.2))

def tmul (u v : T) : T :=
  (u.map fun a => v.map fun b => (a.1 * b.1, a.2 ++ b.2)).flatten

lemma taddC : Computable₂ tadd := Primrec.list_append.to_comp

lemma tsubC : Computable₂ tsub := by
  have h : Primrec (fun u : T => u.map (fun t => (-t.1, t.2))) :=
    Primrec.list_map Primrec.id
      (Primrec.pair (FieldSysCommon.primrec_int_neg.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd))
  exact (Primrec.list_append.comp Primrec.fst (h.comp Primrec.snd)).to₂.to_comp

lemma tmulC : Computable₂ tmul := by
  have h : Primrec₂ (fun (uv : T × T) (a : ℤ × List ℕ) =>
      uv.2.map fun b => (a.1 * b.1, a.2 ++ b.2)) :=
    Primrec.list_map (Primrec.snd.comp Primrec.fst)
      (Primrec.pair
        (FieldSysCommon.primrec_int_mul.comp
          (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) (Primrec.fst.comp Primrec.snd))
        (Primrec.list_append.comp
          (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) (Primrec.snd.comp Primrec.snd)))
  exact (Primrec.list_flatten.comp (Primrec.list_map Primrec.fst h)).to₂.to_comp

lemma word_add (n : ℕ) (u v : T) :
    word n (tadd u v) = word n u + word n v := by
  simp [tadd, word]

lemma word_sub (n : ℕ) (u v : T) :
    word n (tsub u v) = word n u - word n v := by
  change word n (tadd u (v.map fun t => (-t.1, t.2))) = _
  rw [word_add, sub_eq_add_neg]
  congr 1
  induction v with
  | nil => simp [word]
  | cons a l ih =>
    simp only [word, List.map_cons, List.sum_cons] at ih ⊢
    rw [Int.cast_neg, neg_mul, ih, neg_add]

lemma word_mul (n : ℕ) (u v : T) :
    word n (tmul u v) = word n u * word n v := by
  induction u with
  | nil => simp [tmul, word]
  | cons a l ih =>
    change word n (tadd (v.map fun b => (a.1 * b.1, a.2 ++ b.2)) (tmul l v)) = _
    rw [word_add, ih]
    simp only [word, List.map_cons, List.sum_cons, add_mul]
    congr 1
    clear ih l
    induction v with
    | nil => simp
    | cons b r ih =>
      simp only [List.map_cons, List.sum_cons, List.map_append, List.prod_append, Int.cast_mul]
      rw [mul_add, ih]
      ring

/-- Multiplicities are computed directly on the list of variable indices. -/
private def occurrences (j : ℕ) (l : List ℕ) : ℕ :=
  l.foldr (fun i r => if i = j then r + 1 else r) 0

private def sameDegree (n : ℕ) (l r : List ℕ) : Bool :=
  (List.range n).all fun i => decide (occurrences i l = occurrences i r)

private def validIndices (n : ℕ) (l : List ℕ) : Bool :=
  l.all (fun i => decide (i < n))

private def termCoeff (n : ℕ) (t : ℤ × List ℕ) : ℤ :=
  if validIndices n t.2 then t.1 else 0

private def collectCoeff (n : ℕ) (u : T) (l : List ℕ) : ℤ :=
  u.foldr (fun t r => if sameDegree n t.2 l then termCoeff n t + r else r) 0

def tzero (n : ℕ) (u : T) : Bool :=
  u.all fun t => decide (collectCoeff n u t.2 = 0)

private lemma occurrencesP : Primrec₂ occurrences := by
  have step : Primrec₂ (fun (p : ℕ × List ℕ) (a : ℕ × ℕ) =>
      if a.1 = p.1 then a.2 + 1 else a.2) :=
    Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp Primrec.fst))
      (Primrec.succ.comp (Primrec.snd.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.snd (Primrec.const 0) step

private lemma sameDegreeP :
    Primrec₂ (fun (p : ℕ × List ℕ) (r : List ℕ) => sameDegree p.1 p.2 r) := by
  have step : Primrec₂ (fun (p : (ℕ × List ℕ) × List ℕ) (i : ℕ) =>
      decide (occurrences i p.1.2 = occurrences i p.2)) :=
    Primrec.eq.decide.comp
      (occurrencesP.comp Primrec.snd (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
      (occurrencesP.comp Primrec.snd (Primrec.snd.comp Primrec.fst))
  exact Primrec.list_all (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst)) step

private lemma termCoeffP : Primrec₂ termCoeff := by
  have step : Primrec₂ (fun (p : ℕ × List ℕ) (i : ℕ) => decide (i < p.1)) :=
    Primrec.nat_lt.decide.comp Primrec.snd (Primrec.fst.comp Primrec.fst)
  have valid : Primrec₂ validIndices := Primrec.list_all Primrec.snd step
  exact Primrec.ite
    (Primrec.eq.comp (valid.comp Primrec.fst (Primrec.snd.comp Primrec.snd)) (Primrec.const true))
    (Primrec.fst.comp Primrec.snd) (Primrec.const 0)

private lemma collectCoeffP :
    Primrec₂ (fun (p : ℕ × T) (l : List ℕ) => collectCoeff p.1 p.2 l) := by
  have step : Primrec₂ (fun (p : (ℕ × T) × List ℕ) (a : (ℤ × List ℕ) × ℤ) =>
      if sameDegree p.1.1 a.1.2 p.2 then termCoeff p.1.1 a.1 + a.2 else a.2) :=
    Primrec.ite
      (Primrec.eq.comp
        (sameDegreeP.comp
          ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
            (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
          (Primrec.snd.comp Primrec.fst)) (Primrec.const true))
      (FieldSysCommon.primrec_int_add.comp
        (termCoeffP.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr (Primrec.snd.comp Primrec.fst) (Primrec.const 0) step

lemma tzeroC : Computable₂ tzero := by
  have step : Primrec₂ (fun (p : ℕ × T) (t : ℤ × List ℕ) =>
      decide (collectCoeff p.1 p.2 t.2 = 0)) :=
    Primrec.eq.decide.comp (collectCoeffP.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
      (Primrec.const 0)
  exact (Primrec.list_all Primrec.snd step).to₂.to_comp

private noncomputable def termDeg (n : ℕ) (l : List ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i : Fin n => occurrences i.val l)

private lemma sameDegree_iff (n : ℕ) (l r : List ℕ) :
    sameDegree n l r = true ↔ termDeg n l = termDeg n r := by
  simp only [sameDegree, List.all_eq_true, List.mem_range, decide_eq_true_eq, Finsupp.ext_iff]
  exact ⟨fun h i => h i.val i.isLt, fun h i hi => h ⟨i, hi⟩⟩

private lemma termDeg_cons (n : ℕ) (l : List ℕ) (i : ℕ) (hi : i < n) :
    termDeg n (i :: l) = Finsupp.single ⟨i, hi⟩ 1 + termDeg n l := by
  ext j
  simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.ext_iff]
  change (if i = j.val then occurrences j.val l + 1 else occurrences j.val l) =
    (if i = j.val then 1 else 0) + occurrences j.val l
  split <;> simp [add_comm]

private lemma word_term (n : ℕ) (z : ℤ) (l : List ℕ) :
    (z : MvPolynomial (Fin n) ℤ) *
      (l.map (fun i => if h : i < n then MvPolynomial.X (⟨i,h⟩ : Fin n) else 0)).prod =
    MvPolynomial.monomial (termDeg n l) (termCoeff n (z,l)) := by
  induction l with
  | nil =>
    have h0 : termDeg n [] = 0 := by ext i; rfl
    rw [h0, ← MvPolynomial.C_apply]
    simpa only [List.map_nil, List.prod_nil, mul_one, termCoeff, validIndices, List.all_nil,
      ite_true, Int.cast_id] using
      (map_intCast (MvPolynomial.C : ℤ →+* MvPolynomial (Fin n) ℤ) z).symm
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, mul_left_comm, ih]
    by_cases hi : i < n
    · rw [dite_eq_left hi, termDeg_cons n l i hi, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial]
      simp [termCoeff, validIndices, hi]
    · simp [termCoeff, validIndices, hi]

private lemma word_cons (n : ℕ) (t : ℤ × List ℕ) (u : T) :
    word n (t :: u) = MvPolynomial.monomial (termDeg n t.2) (termCoeff n t) + word n u := by
  simp only [word, List.map_cons, List.sum_cons, word_term]

private lemma collectCoeff_eq (n : ℕ) (u : T) (l : List ℕ) :
    collectCoeff n u l = (word n u).coeff (termDeg n l) := by
  induction u with
  | nil => simp [collectCoeff, word]
  | cons t u ih =>
    change (if sameDegree n t.2 l then termCoeff n t + collectCoeff n u l
        else collectCoeff n u l) = _
    rw [word_cons, ih]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_monomial,
      sameDegree_iff]
    split <;> simp

lemma zero_iff (n : ℕ) (u : T) : tzero n u = true ↔ word n u = 0 := by
  simp only [tzero, List.all_eq_true, decide_eq_true_eq, collectCoeff_eq]
  constructor
  · intro hu
    ext d
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    by_cases hex : ∃ t ∈ u, termDeg n t.2 = d
    · obtain ⟨t, ht, rfl⟩ := hex
      exact hu t ht
    · have none : ∀ t ∈ u, termDeg n t.2 ≠ d := fun t ht h => hex ⟨t, ht, h⟩
      clear hu hex
      induction u with
      | nil => simp [word]
      | cons t u ih =>
        have ht : termDeg n t.2 ≠ d := none t (by simp)
        have rest := ih (fun r hr => none r (List.mem_cons_of_mem _ hr))
        simp only [word_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          MvPolynomial.coeff_monomial, ht, ite_false, rest, zero_add]
  · intro hu t _
    simp [hu]

/-- A certificate records a finite sum of polynomial multiples of the relations.
An index outside the relation list contributes the zero polynomial. -/
abbrev Witness := List (ℕ × T)
abbrev Args := ℕ × List T × T × T

def combination (s : List T) (c : Witness) : T :=
  c.foldr (fun b r => tadd (tmul b.2 (s.getD b.1 [])) r) []

def decodeW (m : ℕ) : Witness :=
  (Encodable.decode (α := Witness) m).getD []

def test (z : Args) (m : ℕ) : Bool :=
  tzero z.1 (tsub (tsub z.2.2.1 z.2.2.2) (combination z.2.1 (decodeW m)))

section
open Computable

lemma combinationC : Computable₂ combination := by
  have step : Computable₂ (fun (x : List T × Witness) (a : (ℕ × T) × T) =>
      tadd (tmul a.1.2 (x.1.getD a.1.1 [])) a.2) :=
    (taddC.comp
      (tmulC.comp (snd.comp (fst.comp snd))
        ((Primrec.list_getD []).to_comp.comp (fst.comp fst) (fst.comp (fst.comp snd))))
      (snd.comp snd)).to₂
  exact (FieldSysCommon.foldC snd (const []) step).to₂

lemma testC : Computable₂ test := by
  have cd : Computable decodeW := (Primrec.option_getD_default.comp Primrec.decode).to_comp
  have diff : Computable (fun z : Args => tsub z.2.2.1 z.2.2.2) :=
    tsubC.comp (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd))
  exact (tzeroC.comp (fst.comp fst) (tsubC.comp (diff.comp fst)
    (combinationC.comp (fst.comp (snd.comp fst)) (cd.comp snd)))).to₂

end

lemma combination_cons (n : ℕ) (s : List T) (b : ℕ × T) (c : Witness) :
    word n (combination s (b :: c)) =
      word n b.2 * word n (s.getD b.1 []) + word n (combination s c) := by
  change word n (tadd (tmul b.2 (s.getD b.1 [])) (combination s c)) = _
  rw [word_add, word_mul]

lemma combination_add (n : ℕ) (s : List T) (c c' : Witness) :
    word n (combination s (c ++ c')) =
      word n (combination s c) + word n (combination s c') := by
  induction c with
  | nil => simp [combination, word]
  | cons b c ih =>
    rw [List.cons_append, combination_cons, ih, combination_cons, add_assoc]

lemma combination_scale (n : ℕ) (s : List T) (u : T) (c : Witness) :
    word n (combination s (c.map fun b => (b.1, tmul u b.2))) =
      word n u * word n (combination s c) := by
  induction c with
  | nil => simp [combination, word]
  | cons b c ih =>
    rw [List.map_cons, combination_cons, ih, combination_cons, mul_add]
    simp only [word_mul, mul_assoc]

lemma combination_mem (n : ℕ) (s : List T) (c : Witness) :
    word n (combination s c) ∈ rel n s := by
  induction c with
  | nil => exact (rel n s).zero_mem
  | cons b c ih =>
    rw [combination_cons]
    refine (rel n s).add_mem ((rel n s).mul_mem_left _ ?_) ih
    by_cases h : b.1 < s.length
    · have hm : s.getD b.1 [] ∈ s := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
        exact List.getElem_mem h
      exact Ideal.subset_span ⟨_, List.mem_toFinset.mpr hm, rfl⟩
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt h)]
      exact (rel n s).zero_mem

lemma combination_complete (n : ℕ) (s : List T) (f : MvPolynomial (Fin n) ℤ)
    (hf : f ∈ rel n s) : ∃ c : Witness, word n (combination s c) = f := by
  unfold rel at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨u, hu, rfl⟩ := hf
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hu)
    refine ⟨[(i, [(1, [])])], ?_⟩
    rw [combination_cons]
    simp [combination, word, List.getD_eq_getElem?_getD, hi]
  | zero => exact ⟨[], rfl⟩
  | add f g _ _ hf hg =>
    obtain ⟨c, rfl⟩ := hf
    obtain ⟨c', rfl⟩ := hg
    exact ⟨c ++ c', combination_add n s c c'⟩
  | smul f g _ hg =>
    obtain ⟨c, rfl⟩ := hg
    obtain ⟨u, _, rfl⟩ := word_surj n f
    exact ⟨_, combination_scale n s u c⟩

end ElemCertAux

open ElemCertAux in
theorem elem_cert : ∃ test : (ℕ × List T × T × T) → ℕ → Bool, Computable₂ test ∧
    ∀ (n : ℕ) (s : List T) (u v : T),
      (∃ m, test (n,s,u,v) m = true) ↔ elem n s u = elem n s v := by
  refine ⟨test, testC, ?_⟩
  intro n s u v
  simp only [test, zero_iff, word_sub, sub_eq_zero, elem, Ideal.Quotient.mk_eq_mk_iff_sub_mem]
  constructor
  · rintro ⟨m, hm⟩
    rw [hm]
    exact combination_mem n s _
  · intro h
    obtain ⟨c, hc⟩ := combination_complete n s _ h
    exact ⟨Encodable.encode c, by simpa [decodeW] using hc.symm⟩

end ReducedJointSplit

namespace ReducedJointSplit
namespace LinearCertAux
open ElemCertAux (tadd taddC tmul tmulC word_add word_mul)

abbrev Weights := List (ℕ × ℤ)
abbrev Args := ℕ × List T × List T × T
abbrev Witness := ℕ × Weights × ℕ
abbrev Check := (ℕ × List T × T × T) → ℕ → Bool

def scaleWord (z : ℤ) (u : T) : T := tmul [(z, [])] u

def linWord (l : List T) (c : Weights) : T :=
  c.foldr (fun t r => tadd (scaleWord t.2 (l.getD t.1 [])) r) []

def decodeW (m : ℕ) : Witness :=
  (Encodable.decode (α := Witness) m).getD default

def verify (eqT : Check) (z : Args) (c : Witness) : Bool :=
  eqT (z.1, z.2.1, scaleWord (Int.ofNat (c.1 + 1)) z.2.2.2,
    linWord z.2.2.1 c.2.1) c.2.2

def test (eqT : Check) (z : Args) (m : ℕ) : Bool := verify eqT z (decodeW m)

section
open Computable

lemma scaleC : Computable₂ scaleWord := by
  have h : Computable (fun z : ℤ => [(z, [])] : ℤ → T) :=
    list_cons.comp (Computable.id.pair (const [])) (const [])
  exact (tmulC.comp (h.comp fst) snd).to₂

lemma linC : Computable₂ linWord := by
  have step : Computable₂ (fun (p : List T × Weights) (a : (ℕ × ℤ) × T) =>
      tadd (scaleWord a.1.2 (p.1.getD a.1.1 [])) a.2) :=
    (taddC.comp
      (scaleC.comp (snd.comp (fst.comp snd))
        ((Primrec.list_getD []).to_comp.comp (fst.comp fst) (fst.comp (fst.comp snd))))
      (snd.comp snd)).to₂
  exact (FieldSysCommon.foldC snd (const []) step).to₂

lemma testC (eqT : Check) (ce : Computable₂ eqT) : Computable₂ (test eqT) := by
  have cd : Computable decodeW := (Primrec.option_getD_default.comp Primrec.decode).to_comp
  have cz : Computable (fun c : Witness => Int.ofNat (c.1 + 1)) :=
    FieldSysCommon.primrec_int_ofNat.to_comp.comp (Primrec.succ.to_comp.comp fst)
  have u : Computable (fun x : Args × Witness =>
      scaleWord (Int.ofNat (x.2.1 + 1)) x.1.2.2.2) :=
    scaleC.comp (cz.comp snd) (snd.comp (snd.comp (snd.comp fst)))
  have v : Computable (fun x : Args × Witness => linWord x.1.2.2.1 x.2.2.1) :=
    linC.comp (fst.comp (snd.comp (snd.comp fst))) (fst.comp (snd.comp snd))
  have cv : Computable₂ (verify eqT) :=
    (ce.comp ((fst.comp fst).pair ((fst.comp (snd.comp fst)).pair (u.pair v)))
      (snd.comp (snd.comp snd))).to₂
  exact (cv.comp fst (cd.comp snd)).to₂
end

section
variable {M : Type} [AddCommGroup M] [Module ℚ M] (f : T → M) (l : List T)

def linValue (c : Weights) : M :=
  c.foldr (fun t r => (t.2 : ℚ) • f (l.getD t.1 []) + r) 0

lemma lin_cons (t : ℕ × ℤ) (c : Weights) :
    linValue f l (t :: c) = (t.2 : ℚ) • f (l.getD t.1 []) + linValue f l c := rfl

lemma lin_append (c v : Weights) :
    linValue f l (c ++ v) = linValue f l c + linValue f l v := by
  induction c with
  | nil => simp [linValue]
  | cons t c ih => rw [List.cons_append, lin_cons, ih, lin_cons, add_assoc]

def stretch (z : ℤ) (c : Weights) : Weights := c.map fun t => (t.1, z * t.2)

lemma lin_stretch (z : ℤ) (c : Weights) :
    linValue f l (stretch z c) = (z : ℚ) • linValue f l c := by
  induction c with
  | nil => simp [linValue, stretch]
  | cons t c ih =>
    change linValue f l ((t.1, z * t.2) :: stretch z c) = _
    rw [lin_cons, lin_cons, ih, smul_add]
    simp only [Int.cast_mul, mul_smul]

lemma lin_mem (hz : f [] = 0) (c : Weights) :
    linValue f l c ∈ Submodule.span ℚ (f '' (↑l.toFinset : Set T)) := by
  induction c with
  | nil => exact Submodule.zero_mem _
  | cons t c ih =>
    rw [lin_cons]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) ih
    by_cases ht : t.1 < l.length
    · have hm : l.getD t.1 [] ∈ l := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]
        exact List.getElem_mem ht
      exact Submodule.subset_span ⟨_, List.mem_toFinset.mpr hm, rfl⟩
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt ht), hz]
      exact Submodule.zero_mem _

/-- A finite rational linear combination can be cleared by one positive integer. -/
lemma lin_clear (x : M) (hx : x ∈ Submodule.span ℚ (f '' (↑l.toFinset : Set T))) :
    ∃ d : ℕ, 0 < d ∧ ∃ c : Weights, (d : ℚ) • x = linValue f l c := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨t, ht, rfl⟩ := hy
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp ht)
    exact ⟨1, by decide, [(i,1)], by simp [linValue, List.getD_eq_getElem?_getD, hi]⟩
  | zero => exact ⟨1, by decide, [], by simp [linValue]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, c, hc⟩ := hx
    obtain ⟨b, hb, v, hv⟩ := hy
    refine ⟨a*b, Nat.mul_pos ha hb, stretch b c ++ stretch a v, ?_⟩
    rw [lin_append, lin_stretch, lin_stretch, ← hc, ← hv]
    simp only [Int.cast_natCast, Nat.cast_mul, smul_add, smul_smul, mul_comm (b : ℚ) (a : ℚ)]
  | smul q x _ hx =>
    obtain ⟨a, ha, c, hc⟩ := hx
    have hq : (q.den : ℚ) * q = q.num := by
      calc
        _ = (q.den : ℚ) * (q.num / (q.den : ℚ)) :=
          congrArg ((q.den : ℚ) * ·) (Rat.num_div_den q).symm
        _ = _ := mul_div_cancel₀ _ (by exact_mod_cast q.den_nz)
    refine ⟨a * q.den, Nat.mul_pos ha q.pos, stretch q.num c, ?_⟩
    rw [lin_stretch, ← hc, Nat.cast_mul, smul_smul, smul_smul, mul_assoc, hq, mul_comm]

end

lemma span_iff {M : Type} [AddCommGroup M] [Module ℚ M] (f : T → M) (hz : f [] = 0)
    (l : List T) (x : M) :
    (∃ (d : ℕ) (c : Weights), (Int.ofNat (d + 1) : ℚ) • x = linValue f l c) ↔
      x ∈ Submodule.span ℚ (f '' (↑l.toFinset : Set T)) := by
  constructor
  · rintro ⟨d,c,hd⟩
    have hpos : (Int.ofNat (d + 1) : ℚ) ≠ 0 := by
      rw [Int.ofNat_eq_natCast, Int.cast_natCast]
      positivity
    apply (Submodule.smul_mem_iff _ hpos).mp
    rw [hd]
    exact lin_mem f l hz c
  · intro hx
    obtain ⟨d, hd, c, hc⟩ := lin_clear f l x hx
    refine ⟨d-1, c, ?_⟩
    rw [Nat.sub_add_cancel hd, Int.ofNat_eq_natCast, Int.cast_natCast, hc]

section
variable {V : Type} [CommRing V] [Algebra ℚ V] (n : ℕ)
    (π : MvPolynomial (Fin n) ℤ →+* V)

lemma scale_eval (z : ℤ) (u : T) :
    π (word n (scaleWord z u)) = (z : ℚ) • π (word n u) := by
  rw [scaleWord, word_mul, map_mul]
  have hz : word n [(z, [])] = (z : MvPolynomial (Fin n) ℤ) := by simp [word]
  rw [hz, map_intCast, Algebra.smul_def, map_intCast]

lemma lin_eval (l : List T) (c : Weights) :
    π (word n (linWord l c)) = linValue (fun t => π (word n t)) l c := by
  induction c with
  | nil => simp [word, linWord, linValue]
  | cons t c ih =>
    change π (word n (tadd (scaleWord t.2 (l.getD t.1 [])) (linWord l c))) = _
    rw [word_add, map_add, scale_eval, ih, lin_cons]

end

lemma element_iff (n : ℕ) (s l : List T) (u : T) (h : ok n s) :
    (∃ (d : ℕ) (c : Weights),
      elem n s (scaleWord (Int.ofNat (d+1)) u) = elem n s (linWord l c)) ↔
    up n s (elem n s u) ∈
      Submodule.span ℚ ((fun t => up n s (elem n s t)) '' (↑l.toFinset : Set T)) := by
  have : IsAddTorsionFree (Q n s) := h.2.2.2.1
  have : HasUniqueDiv (Q n s) := IsAddTorsionFree.hasUniqueDiv
  have inj : Function.Injective (up n s) :=
    Algebra.TensorProduct.includeRight_injective (algebraMap ℤ ℚ).injective_int
  let π := (up n s).comp (Ideal.Quotient.mk (rel n s))
  let f := fun t => π (word n t)
  have hz : f [] = 0 := by
    change π 0 = 0
    exact π.map_zero'
  refine Iff.trans ?_ (span_iff f hz l (f u))
  apply exists_congr
  intro d
  apply exists_congr
  intro c
  rw [← inj.eq_iff]
  change π (word n (scaleWord (Int.ofNat (d+1)) u)) = π (word n (linWord l c)) ↔ _
  have h1 := scale_eval (V := QQ n s) n π (Int.ofNat (d + 1)) u
  have h2 := lin_eval (V := QQ n s) n π l c
  exact ⟨fun e => h1.symm.trans (e.trans h2), fun e => h1.trans (e.trans h2.symm)⟩

end LinearCertAux

open LinearCertAux in
theorem mem_cert : ∃ test : (ℕ × List T × List T × T) → ℕ → Bool, Computable₂ test ∧
    ∀ (n : ℕ) (s l : List T) (u : T), ok n s →
      ((∃ m, test (n,s,l,u) m = true) ↔ up n s (elem n s u) ∈
        Submodule.span ℚ ((fun t => up n s (elem n s t)) '' (↑l.toFinset : Set T))) := by
  obtain ⟨eqT, ce, he⟩ := elem_cert
  refine ⟨test eqT, testC eqT ce, ?_⟩
  intro n s l u h
  rw [← element_iff n s l u h]
  constructor
  · rintro ⟨m, hm⟩
    let c := decodeW m
    exact ⟨c.1, c.2.1, (he n s _ _).mp ⟨c.2.2, hm⟩⟩
  · rintro ⟨d, c, hc⟩
    obtain ⟨k, hk⟩ := (he n s _ _).mpr hc
    exact ⟨Encodable.encode ((d,c,k) : Witness), by simpa [test, decodeW, verify] using hk⟩

end ReducedJointSplit

namespace ReducedJointSplit
noncomputable section

namespace RankAux

private lemma denominator (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
    [IsLocalization (Algebra.algebraMapSubmonoid R (Submonoid.pos ℤ)) A] (z : A) :
    ∃ b : ℕ, 0 < b ∧ ∃ x : R, algebraMap R A x = b • z := by
  obtain ⟨⟨x, _, m, hm, rfl⟩, eq⟩ :=
    IsLocalization.surj (Algebra.algebraMapSubmonoid R (Submonoid.pos ℤ)) z
  change 0 < m at hm
  change z * algebraMap R A (m : R) = algebraMap R A x at eq
  refine ⟨m.toNat, by omega, x, ?_⟩
  rw [← eq, map_intCast, nsmul_eq_mul, mul_comm, ← Int.cast_natCast, Int.toNat_of_nonneg hm.le]

private lemma clear_generic (R : Type) [CommRing R] (z : TensorProduct ℤ ℚ R) :
    ∃ b : ℕ, 0 < b ∧ ∃ x : R,
      (Algebra.TensorProduct.includeRight : R →ₐ[ℤ] TensorProduct ℤ ℚ R) x = b • z := by
  let A := TensorProduct ℤ ℚ R
  let : Algebra R A := Algebra.TensorProduct.rightAlgebra
  exact denominator R A z

lemma clear_den (n : ℕ) (s : List T) (z : QQ n s) :
    ∃ b : ℕ, 0 < b ∧ ∃ x : Q n s, up n s x = b • z := by
  exact clear_generic (Q n s) z

private lemma right_inj (R : Type) [CommRing R] [IsAddTorsionFree R] :
    Function.Injective (Algebra.TensorProduct.includeRight : R →ₐ[ℤ] TensorProduct ℤ ℚ R) := by
  have : HasUniqueDiv R := IsAddTorsionFree.hasUniqueDiv
  exact Algebra.TensorProduct.includeRight_injective (algebraMap ℤ ℚ).injective_int

lemma up_inj (n : ℕ) (s : List T) (h : ok n s) : Function.Injective (up n s) := by
  have : IsAddTorsionFree (Q n s) := h.2.2.2.1
  exact right_inj (Q n s)

section
variable {n : ℕ} {s : List T} {V : Type} [CommRing V] [Algebra ℚ V]
    (j : Q n s →+* V)

def extend : QQ n s →ₐ[ℚ] V :=
  Algebra.TensorProduct.liftEquivRight ℤ ℚ (Q n s) V j.toIntAlgHom

lemma extend_up (x : Q n s) : extend j (up n s x) = j x := by
  change (Algebra.ofId ℚ V) 1 * j x = j x
  rw [map_one, one_mul]

lemma in_range (z : V) (h : ∃ b : ℕ, 0 < b ∧ ∃ x : Q n s, j x = b • z) :
    z ∈ (extend j).range := by
  obtain ⟨b,hb,x,hx⟩ := h
  refine (AlgHom.mem_range _).mpr ⟨(b : ℚ)⁻¹ • up n s x, ?_⟩
  rw [map_smul, extend_up, hx, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀]
  exact_mod_cast hb.ne'

lemma clear_range (hsur : Function.Surjective (extend j)) (z : V) :
    ∃ b : ℕ, 0 < b ∧ ∃ x : Q n s, j x = b • z := by
  obtain ⟨w,rfl⟩ := hsur z
  obtain ⟨b,hb,x,hx⟩ := clear_den n s w
  refine ⟨b,hb,x,?_⟩
  rw [← extend_up, hx, map_nsmul]

lemma extend_inj (hj : Function.Injective j) : Function.Injective (extend j) := by
  intro x y hxy
  obtain ⟨b,hb,t,ht⟩ := clear_den n s (x-y)
  have ht0 : t = 0 := by
    apply hj
    rw [← extend_up, ht, map_nsmul, map_sub, hxy, sub_self, smul_zero, map_zero]
  rw [ht0, map_zero, ← Nat.cast_smul_eq_nsmul ℚ] at ht
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have ht' := congrArg (fun z : QQ n s => (b : ℚ)⁻¹ • z) ht
  rw [smul_zero, inv_smul_smul₀ hbq] at ht'
  exact sub_eq_zero.mp ht'.symm

end

lemma span_bound (n : ℕ) (s : List T) (l : List T) (hs : spans n s l) :
    Module.finrank ℚ (QQ n s) ≤ l.length := by
  let f := fun t => up n s (elem n s t)
  have hf := l.toFinset.finite_toSet
  have h := finrank_span_le_ncard (R := ℚ) _ (hf.image f)
  change Submodule.span ℚ (f '' (↑l.toFinset : Set T)) = ⊤ at hs
  rw [hs,finrank_top] at h
  exact h.trans ((Set.ncard_image_le hf).trans (by
    rw [Set.ncard_coe_finset]
    exact List.toFinset_card_le l))

section
variable {d : W} (K : Fin d.length → Type) [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    (a : ∀ i, K i) (ha : ∀ i, valid (a i) (d.get i).1)

include ha in
lemma target_rank :
    Module.finrank ℚ (∀ i, K i) = ∑ i : Fin d.length, (pol (d.get i).1).natDegree := by
  rw [Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← (ha i).1]
  apply Eq.symm
  apply (Field.primitive_element_iff_minpoly_natDegree_eq ℚ (a i)).mp
  apply IntermediateField.toSubalgebra_injective
  have hi : IsAlgebraic ℚ (a i) := (Algebra.IsAlgebraic.of_finite ℚ (K i)).isAlgebraic (a i)
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hi]
  exact (ha i).2

include ha in
lemma full (U : Subalgebra ℚ (∀ i, K i))
    (hs : ∀ i : Fin d.length, ∀ x ∈ ({1, a i} : Set (K i)), Pi.single i x ∈ U)
    (z : ∀ i, K i) : z ∈ U := by
  have hsingle (i : Fin d.length) (x : K i) : Pi.single i x ∈ U := by
    have hx : x ∈ Algebra.adjoin ℚ ({a i} : Set (K i)) := by rw [(ha i).2]; trivial
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact hs i x (Set.mem_insert_of_mem _ hx)
    | algebraMap r =>
      rw [show algebraMap ℚ (K i) r = r • (1 : K i) by rw [Algebra.smul_def,mul_one],
        Pi.single_smul]
      exact U.smul_mem (hs i 1 (Set.mem_insert _ _)) r
    | add x y _ _ hx hy => rw [Pi.single_add]; exact U.add_mem hx hy
    | mul x y _ _ hx hy => rw [Pi.single_mul]; exact U.mul_mem hx hy
  rw [← Finset.univ_sum_single z]
  exact U.sum_mem fun i _ => hsingle i (z i)
end

lemma inj_of_surj {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module ℚ M] [Module ℚ N] [FiniteDimensional ℚ M] [FiniteDimensional ℚ N]
    (f : M →ₗ[ℚ] N) (hf : Function.Surjective f)
    (hle : Module.finrank ℚ M ≤ Module.finrank ℚ N) : Function.Injective f :=
  (OrzechProperty.bijective_of_surjective_of_finrank_le f hf hle).1

end RankAux

open RankAux in
theorem rank_cert (n : ℕ) (s : List T) (h : ok n s) (d : W)
    (K : Fin d.length → Type) [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    (a : ∀ i, K i) (j : Q n s →+* (∀ i, K i))
    (ha : ∀ i, valid (a i) (d.get i).1)
    (hd : ∀ i : Fin d.length, ∀ x ∈ ({1, a i} : Set (K i)), ∃ b : ℕ, 0 < b ∧
      ∃ y : Q n s, j y = b • Pi.single i x)
    (l : List T) (hs : spans n s l)
    (hl : l.length ≤ ∑ i : Fin d.length, (pol (d.get i).1).natDegree) :
    Function.Injective j ∧ ∀ z : (∀ i, K i), ∃ b : ℕ, 0 < b ∧ ∃ x : Q n s, j x = b • z := by
  have : FiniteDimensional ℚ (QQ n s) := h.2.2.2.2
  have sur : Function.Surjective (extend j) :=
    full K a ha (extend j).range (fun i x hx => in_range j _ (hd i x hx))
  have le : Module.finrank ℚ (QQ n s) ≤ Module.finrank ℚ (∀ i, K i) := by
    rw [target_rank K a ha]
    exact (span_bound n s l hs).trans hl
  have inj : Function.Injective (extend j) :=
    inj_of_surj (extend j).toLinearMap sur le
  refine ⟨?_,clear_range j sur⟩
  intro x y hxy
  apply up_inj n s h
  apply inj
  rwa [extend_up,extend_up]

open RankAux in
theorem rank_eq (n : ℕ) (s : List T) (h : ok n s) (d : W)
    (K : Fin d.length → Type) [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    (a : ∀ i, K i) (j : Q n s →+* (∀ i, K i)) (hv : view n s d K a j) :
    Module.finrank ℚ (QQ n s) = ∑ i : Fin d.length, (pol (d.get i).1).natDegree := by
  have : FiniteDimensional ℚ (QQ n s) := h.2.2.2.2
  have sur : Function.Surjective (extend j) := fun z => in_range j z (hv.2.2.2 z)
  let e := LinearEquiv.ofBijective (extend j).toLinearMap ⟨extend_inj j hv.2.1,sur⟩
  exact e.finrank_eq.trans (target_rank K a fun i => (hv.2.2.1 i).1)

end
end ReducedJointSplit

namespace ReducedJointSplit
noncomputable section

def targets (n : ℕ) (l : List T) : List T :=
  [(1,[])] :: (l.map fun u => (List.range n).map fun i => ElemCertAux.tmul u [(1,[i])]).flatten

open Computable in
theorem targetsC : Computable₂ targets := by
  have h : Computable₂ (fun z : (ℕ × List T) × T => fun i : ℕ =>
      ElemCertAux.tmul z.2 [(1,[i])]) :=
    (ElemCertAux.tmulC.comp (snd.comp fst) (list_cons.comp
      ((const (1 : ℤ)).pair (list_cons.comp snd (const []))) (const []))).to₂
  exact (list_cons.comp (const [(1,[])]) (Primrec.list_flatten.to_comp.comp
    (FieldSysCommon.mapC snd (FieldSysCommon.mapC
      (Primrec.list_range.to_comp.comp (fst.comp fst)) h).to₂))).to₂

abbrev spanList (n : ℕ) (s l : List T) :=
  Submodule.span ℚ ((fun t => up n s (elem n s t)) '' (↑l.toFinset : Set T))

private theorem stable_span {R : Type} [CommRing R] [Algebra ℚ R] {P : Set R}
    (u : R) (h : ∀ x ∈ P, x * u ∈ Submodule.span ℚ P) :
    ∀ x ∈ Submodule.span ℚ P, x * u ∈ Submodule.span ℚ P := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x y _ _ hi hj => rw [add_mul]; exact Submodule.add_mem _ hi hj
  | smul a x _ hi => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a hi

private theorem of_const {R : Type} [CommRing R] (V : Set R)
    (hm : ∀ z : ℤ, z • (1 : R) ∈ V) (z : ℤ) : (z : R) ∈ V := by
  simpa only [zsmul_eq_mul,mul_one] using hm z

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 220000 in
theorem spans_iff (n : ℕ) (s l : List T) : spans n s l ↔
    ∀ u ∈ targets n l, up n s (elem n s u) ∈ spanList n s l := by
  change spanList n s l = ⊤ ↔ _
  refine ⟨fun h u _ => by rw [h]; exact Submodule.mem_top, fun H => ?_⟩
  let V := spanList n s l
  let π := Ideal.Quotient.mk (rel n s)
  have h1 : (1 : QQ n s) ∈ V := by
    have h := H [(1,[])] (by simp [targets])
    simpa [elem,word] using h
  have mul (i : Fin n) (x : QQ n s) (hx : x ∈ V) :
      x * up n s (π (MvPolynomial.X i)) ∈ V := by
    refine stable_span _ ?_ x hx
    intro y hy
    obtain ⟨u,hu,rfl⟩ := hy
    have ht : ElemCertAux.tmul u [(1,[i.val])] ∈ targets n l := by
      simp only [targets,List.mem_cons, List.mem_flatten, List.mem_map]
      exact Or.inr ⟨_,⟨u,List.mem_toFinset.mp hu,rfl⟩,List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩⟩
    have hu' := H _ ht
    have hx' : word n [(1,[i.val])] = MvPolynomial.X i := by simp [word,i.isLt]
    simp only [elem, ElemCertAux.word_mul, hx', map_mul] at hu'
    exact hu'
  have all (x : Q n s) : up n s x ∈ V := by
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    induction p using MvPolynomial.induction_on with
    | C z =>
      have hz : MvPolynomial.C z = (z : MvPolynomial (Fin n) ℤ) := by
        simpa only [Int.cast_id] using map_intCast (MvPolynomial.C : ℤ →+* MvPolynomial (Fin n) ℤ) z
      rw [hz,map_intCast,map_intCast]
      refine of_const (R := QQ n s) (V : Set (QQ n s)) ?_ z
      intro w
      exact (Int.cast_smul_eq_zsmul ℚ w (1 : QQ n s)) ▸ V.smul_mem (w : ℚ) h1
    | add f g a b => rw [map_add,map_add]; exact V.add_mem a b
    | mul_X f i a => rw [map_mul,map_mul]; exact mul i _ a
  apply top_unique
  intro z hz
  clear hz
  induction z using TensorProduct.inductionOn with
  | tmul r x =>
    have h : r • up n s x ∈ V := V.smul_mem r (all x)
    change r • (TensorProduct.tmul ℤ (1 : ℚ) x) ∈ V at h
    rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one] at h
    exact h
  | add x y a b => exact V.add_mem a b

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 220000 in
theorem span_exists (n : ℕ) (s : List T) (h : ok n s) :
    ∃ l : List T, spans n s l ∧ l.length = Module.finrank ℚ (QQ n s) := by
  classical
  have : FiniteDimensional ℚ (QQ n s) := h.2.2.2.2
  let D := Module.finrank ℚ (QQ n s)
  let e := Module.finBasis ℚ (QQ n s)
  have exists_lift (i : Fin D) : ∃ (b : ℕ), 0 < b ∧ ∃ t : T, up n s (elem n s t) = b • e i := by
    obtain ⟨b,hb,x,eq⟩ := RankAux.clear_den n s (e i)
    obtain ⟨p,hp⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨t,_,ht⟩ := word_surj n p
    exact ⟨b,hb,t,by rw [elem,ht,hp,eq]⟩
  choose b hb v hv using exists_lift
  refine ⟨List.ofFn v,?_,List.length_ofFn⟩
  apply top_unique
  rw [← e.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  let U := spanList n s (List.ofFn v)
  have hu : up n s (elem n s (v i)) ∈ U :=
    Submodule.subset_span ⟨v i, List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨i,rfl⟩),rfl⟩
  rw [hv, ← Nat.cast_smul_eq_nsmul ℚ] at hu
  have hu' := U.smul_mem (b i : ℚ)⁻¹ hu
  rw [inv_smul_smul₀ (Nat.cast_ne_zero.mpr (hb i).ne')] at hu'
  exact hu'

end
end ReducedJointSplit

namespace ReducedJointSplit
namespace SpanCertAux

abbrev Args := ℕ × List T × List T
abbrev Check := (ℕ × List T × List T × T) → ℕ → Bool

def test (f : ℕ → List T → List T) (p : Check) (z : Args) (m : ℕ) : Bool :=
  (f z.1 z.2.2).all fun u => (List.range m).any (p (z.1, z.2.1, z.2.2, u))

open Computable in
lemma testC (f : ℕ → List T → List T) (p : Check) (cf : Computable₂ f)
    (cp : Computable₂ p) : Computable₂ (test f p) := by
  let D := (Args × ℕ) × T
  have args : Computable (fun x : D => (x.1.1.1, x.1.1.2.1, x.1.1.2.2, x.2)) := by
    have z : Computable (fun x : D => x.1.1) := fst.comp fst
    exact (fst.comp z).pair ((fst.comp (snd.comp z)).pair ((snd.comp (snd.comp z)).pair snd))
  have check : Computable₂ (fun x : D => p (x.1.1.1, x.1.1.2.1, x.1.1.2.2, x.2)) :=
    (cp.comp (args.comp fst) snd).to₂
  have step : Computable₂ (fun (x : Args × ℕ) (u : T) =>
      (List.range x.2).any (p (x.1.1, x.1.2.1, x.1.2.2, u))) :=
    (FieldSysCommon.anyC (Primrec.list_range.to_comp.comp (snd.comp fst)) check).to₂
  exact (FieldSysCommon.allC
    (cf.comp (fst.comp fst) (snd.comp (snd.comp fst))) step).to₂

/-- A common bound suffices for a finite list of independent witnesses. -/
lemma uniform_bound {U : Type} (v : List U) (p : U → ℕ → Bool) :
    (∃ m : ℕ, (v.all fun u => (List.range m).any (p u)) = true) ↔
      ∀ u ∈ v, ∃ k, p u k = true := by
  simp only [List.all_eq_true, List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨m, hm⟩ u hu
    obtain ⟨k, _, hk⟩ := hm u hu
    exact ⟨k, hk⟩
  · intro h
    induction v with
    | nil => exact ⟨0, by simp⟩
    | cons u v ih =>
      obtain ⟨m, hm⟩ := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
      obtain ⟨k, hk⟩ := h u (by simp)
      refine ⟨m + k + 1, ?_⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact ⟨k, by omega, hk⟩
      · obtain ⟨j, hj, he⟩ := hm t ht
        exact ⟨j, by omega, he⟩

end SpanCertAux

open SpanCertAux in
theorem span_cert :
    ∃ test : (ℕ × List T × List T) → ℕ → Bool, Computable₂ test ∧
      ∀ (n : ℕ) (s l : List T), ok n s →
        ((∃ m, test (n,s,l) m = true) ↔ spans n s l) := by
  obtain ⟨p, cp, hp⟩ := mem_cert
  refine ⟨test targets p, testC targets p targetsC cp, ?_⟩
  intro n s l h
  rw [spans_iff]
  refine Iff.trans (uniform_bound (targets n l) (fun u => p (n,s,l,u))) ?_
  exact forall_congr' fun u => forall_congr' fun _ => hp n s l u h

end ReducedJointSplit

namespace ReducedJointSplit
noncomputable section
open Computable

abbrev DC := (ℕ × List T) × (ℕ × List T)

namespace SplitDiag

abbrev Cert := ℕ × List T

def checkEntry (f : ℚ → A) (d : W) (c : Cert) (i k : ℕ) : Bool :=
  let l := d.getD k ([],[])
  FieldSysCommon.eqA l.1 (evalT l.2 (c.2.getD i []))
    (if i = k then f ((c.1 : ℚ) + 1) else [])

def verify (f : ℚ → A) (d : W) (c : Cert) :=
  (List.range d.length).all (fun i => (List.range d.length).all (checkEntry f d c i))

lemma castComp : Computable (fun n : ℕ => (n : ℚ)) := by
  have b : Computable₂ (fun (_ : ℕ) (z : ℕ × ℚ) => z.2 + 1) :=
    (FieldSysCommon.qadd.comp (snd.comp snd) (const 1)).to₂
  apply (Computable.nat_rec Computable.id (const (0 : ℚ)) b).of_eq
  intro n
  change Nat.rec (motive := fun _ => ℚ) 0 (fun _ q => q + 1) n = (n : ℚ)
  induction n <;> simp [*]

lemma checkC {f : ℚ → A} (cf : Computable f) : Computable₂ (verify f) := by
  let I := W × Cert
  have rng : Computable (fun x : I => List.range x.1.length) :=
    Primrec.list_range.to_comp.comp (list_length.comp fst)
  have ent : Computable₂ (fun x : I × ℕ => checkEntry f x.1.1 x.1.2 x.2) := by
    let D := (I × ℕ) × ℕ
    have l : Computable (fun x : D => x.1.1.1.getD x.2 ([], [])) :=
      (Primrec.list_getD ([], [])).to_comp.comp (fst.comp (fst.comp fst)) snd
    have u : Computable (fun x : D => x.1.1.2.2.getD x.1.2 []) :=
      (Primrec.list_getD []).to_comp.comp (snd.comp (snd.comp (fst.comp fst))) (snd.comp fst)
    have a : Computable (fun x : D => (x.1.1.2.1 : ℚ) + 1) :=
      FieldSysCommon.qadd.comp (castComp.comp (fst.comp (snd.comp (fst.comp fst)))) (const 1)
    have b : Computable (fun x : D => if x.1.2 = x.2 then f ((x.1.1.2.1 : ℚ) + 1) else []) := by
      apply (Computable.cond (Primrec.eq.decide.to_comp.comp (snd.comp fst) snd)
        (cf.comp a) (const [])).of_eq
      intro x
      by_cases h : x.1.2 = x.2 <;> simp [h]
    exact (FieldSysCommon.eqAC.comp ((fst.comp l).pair
      ((evalTC.comp (snd.comp l) u).pair b))).to₂
  exact (FieldSysCommon.allC rng (FieldSysCommon.allC (rng.comp fst) ent).to₂).to₂

variable {n : ℕ} {s : List T} {d : W} {K : Fin d.length → Type}
    [∀ i, Field (K i)] [∀ i, NumberField (K i)] {a : ∀ i, K i}
    {j : Q n s →+* (∀ i, K i)}

def Diagonal (j : Q n s →+* (∀ i, K i)) (x : ∀ i, K i) (b : ℕ) (w : List T) : Prop :=
  ∀ i : Fin d.length, j (elem n s (w.getD i.val [])) = b • Pi.single i (x i)

lemma verify_iff
    (ha : ∀ i, valid (a i) (d.get i).1)
    (hf : ∀ (i : Fin d.length) (u : T), val (a i) (evalT (d.get i).2 u) = j (elem n s u) i)
    (f : ℚ → A) (x : ∀ i, K i)
    (hx : ∀ (k : Fin d.length) (m : ℕ),
      FieldSysCommon.val (a k) (f ((m : ℚ) + 1)) = ((m + 1 : ℕ) : K k) * x k)
    (c : Cert) : verify f d c = true ↔ Diagonal j x (c.1 + 1) c.2 := by
  have key (i k : Fin d.length) :
      checkEntry f d c i.val k.val = true ↔
      j (elem n s (c.2.getD i.val [])) k = ((c.1 + 1) • Pi.single i (x i)) k := by
    have hk : d.getD k.val ([],[]) = d.get k := by
      simp [List.getD_eq_getElem?_getD,k.isLt]
    simp only [checkEntry, hk, FieldSysCommon.eqA_iff (a k) (ha k).1]
    rw [← hf]
    change _ ↔ FieldSysCommon.val (a k) _ = _
    rw [Pi.smul_apply, nsmul_eq_mul]
    by_cases he : i = k
    · subst i
      rw [ite_eq_left rfl, hx, Pi.single_eq_same]
    · have ne : i.val ≠ k.val := fun e => he (Fin.ext e)
      rw [ite_eq_right ne, Pi.single_eq_of_ne (Ne.symm he)]
      simp [FieldSysCommon.val, FieldSysCommon.pol]
  simp only [verify, List.all_eq_true, List.mem_range]
  constructor
  · intro H i
    funext k
    exact (key i k).mp (H i i.isLt k k.isLt)
  · intro H i hi k hk
    exact (key ⟨i,hi⟩ ⟨k,hk⟩).mpr (congrFun (H _) _)

/-- Clear all coordinate denominators with a single positive multiplier. -/
lemma diag_ex (h : view n s d K a j) (x : ∀ i, K i) :
    ∃ c : ℕ × List T, Diagonal j x (c.1 + 1) c.2 := by
  classical
  let e (i : Fin d.length) : ∀ k, K k := Pi.single i (x i)
  choose b hb y hy using fun i => h.2.2.2 (e i)
  let N := ∏ i, b i
  have hN : 0 < N := Finset.prod_pos fun i _ => hb i
  have lifts (i : Fin d.length) : ∃ u : T, j (elem n s u) = N • e i := by
    have dvd : b i ∣ N := Finset.dvd_prod_of_mem b (Finset.mem_univ i)
    obtain ⟨m, hm⟩ := dvd
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (m • y i)
    obtain ⟨u, _, hu⟩ := word_surj n f
    refine ⟨u, ?_⟩
    have scale (r : ℕ) : j (r • y i) = r • j (y i) := by
      induction r with
      | zero =>
        rw [zero_smul, zero_smul]
        exact j.map_zero'
      | succ r ihr =>
        rw [succ_nsmul, succ_nsmul, ← ihr]
        exact j.map_add' _ _
    rw [elem, hu, hf, scale, hy, smul_smul, Nat.mul_comm, ← hm]
  choose w hw using lifts
  refine ⟨(N - 1, List.ofFn w), ?_⟩
  intro i
  have hi : (List.ofFn w).getD i.val [] = w i := by
    simp [List.getD_eq_getElem?_getD, i.isLt]
  change j (elem n s ((List.ofFn w).getD i.val [])) = (N - 1 + 1) • e i
  rw [hi, hw, Nat.sub_add_cancel hN]

end SplitDiag

def goodD (d : W) (c : DC) : Bool :=
  SplitDiag.verify (fun q => [q]) d c.1 && SplitDiag.verify (fun q => [0,q]) d c.2

theorem goodDC : Computable₂ goodD := by
  have a : Computable (fun q : ℚ => [q]) := list_cons.comp Computable.id (const [])
  have b : Computable (fun q : ℚ => [0,q]) := list_cons.comp (const 0) a
  exact (Primrec.and.to_comp.comp
    ((SplitDiag.checkC a).comp fst (fst.comp snd))
    ((SplitDiag.checkC b).comp fst (snd.comp snd))).to₂

variable {n : ℕ} {s : List T} {d : W} {K : Fin d.length → Type}
    [∀ i, Field (K i)] [∀ i, NumberField (K i)] {a : ∀ i, K i}
    {j : Q n s →+* (∀ i, K i)}

private lemma goodD_iff
    (ha : ∀ i, valid (a i) (d.get i).1)
    (hf : ∀ (i : Fin d.length) (u : T), val (a i) (evalT (d.get i).2 u) = j (elem n s u) i)
    (c : DC) : goodD d c = true ↔
      SplitDiag.Diagonal j (fun _ => 1) (c.1.1 + 1) c.1.2 ∧
      SplitDiag.Diagonal j a (c.2.1 + 1) c.2.2 := by
  rw [goodD, Bool.and_eq_true]
  apply and_congr
  · exact SplitDiag.verify_iff ha hf (fun q => [q]) (fun _ => 1)
      (by intro k m; simp [FieldSysCommon.val,FieldSysCommon.pol]) c.1
  · exact SplitDiag.verify_iff ha hf (fun q => [0,q]) a
      (by intro k m; rw [FieldSysCommon.val_cons]; simp [FieldSysCommon.val,FieldSysCommon.pol]) c.2

theorem goodD_ex (h : view n s d K a j) : ∃ c : DC, goodD d c = true := by
  obtain ⟨c,hc⟩ := SplitDiag.diag_ex h (fun _ => 1)
  obtain ⟨c',hc'⟩ := SplitDiag.diag_ex h a
  exact ⟨(c,c'), (goodD_iff (fun i => (h.2.2.1 i).1)
    (evalT_spec n s d K a j h) (c,c')).mpr ⟨hc,hc'⟩⟩

theorem goodD_spec (ha : ∀ i, valid (a i) (d.get i).1)
    (hf : ∀ (i : Fin d.length) (u : T), val (a i) (evalT (d.get i).2 u) = j (elem n s u) i)
    (c : DC) (hc : goodD d c = true) :
    ∀ i : Fin d.length, ∀ x ∈ ({1,a i} : Set (K i)),
      ∃ b : ℕ, 0 < b ∧ ∃ y : Q n s, j y = b • Pi.single i x := by
  obtain ⟨h₁,h₂⟩ := (goodD_iff ha hf c).mp hc
  intro i x hx
  rcases Set.mem_insert_iff.mp hx with rfl | hx
  · exact ⟨_, Nat.succ_pos _, _, h₁ i⟩
  · rw [Set.mem_singleton_iff.mp hx]
    exact ⟨_, Nat.succ_pos _, _, h₂ i⟩

end
end ReducedJointSplit

namespace ReducedJointSplit
noncomputable section

namespace FieldCheck
open Computable

abbrev Args := ℕ × List T × W

def row (test : A → Bool) (z : Args) (t : A × B) : Bool :=
  test t.1 && decide (t.2.length = z.1) &&
    z.2.1.all (fun u => FieldSysCommon.isZeroA t.1 (evalT t.2 u))

def check (test : A → Bool) (z : Args) : Bool :=
  (!decide (z.2.2.length = 0)) && z.2.2.all (row test z)

set_option maxHeartbeats 1500000 in
lemma checkC {test : A → Bool} (ct : Computable test) : Computable (check test) := by
  have rowC : Computable₂ (row test) := by
    let U := Args × (A × B)
    have c₀ : Computable (fun u : U => test u.2.1) := ct.comp (fst.comp snd)
    have c₁ : Computable (fun u : U => decide (u.2.2.length = u.1.1)) :=
      Primrec.eq.decide.to_comp.comp (list_length.comp (snd.comp snd)) (fst.comp fst)
    have c₂ : Computable₂ (fun u : U => fun t : T =>
        FieldSysCommon.isZeroA u.2.1 (evalT u.2.2 t)) :=
      (FieldSysCommon.eqAC.comp ((fst.comp (snd.comp fst)).pair
        ((evalTC.comp (snd.comp (snd.comp fst)) snd).pair (const [])))).to₂
    exact (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp c₀ c₁)
      (FieldSysCommon.allC (fst.comp (snd.comp fst)) c₂)).to₂
  have cd : Computable (fun z : Args => z.2.2) := snd.comp snd
  exact Primrec.and.to_comp.comp (Primrec.not.to_comp.comp
    (Primrec.eq.decide.to_comp.comp (list_length.comp cd) (const 0)))
    (FieldSysCommon.allC cd rowC)

private lemma projection {n : ℕ} (s : List T) {K : Type} [Field K] [NumberField K]
    (a : K) (g : B) (hg : g.length = n) (hz : ∀ u ∈ s, val a (evalT g u) = 0) :
    ∃ j : Q n s →+* K, (∀ i : Fin n, j (Ideal.Quotient.mk (rel n s) (MvPolynomial.X i)) =
        val a (g.getD i.val [])) ∧ ∀ u : T, val a (evalT g u) = j (elem n s u) := by
  let F := MvPolynomial.eval₂Hom (Int.castRingHom K)
    (fun i : Fin n => val a (g.getD i.val []))
  have hF (i : Fin n) : F (MvPolynomial.X i) = val a (g.getD i.val []) :=
    MvPolynomial.eval₂Hom_X' _ _ _
  have ev (u : T) : val a (evalT g u) = F (word n u) :=
    evalT_hom a g F hg (fun i => (hF i).symm) u
  have kill : rel n s ≤ RingHom.ker F := by
    apply Ideal.span_le.mpr
    rintro _ ⟨u,hu,rfl⟩
    exact RingHom.mem_ker.mpr ((ev u).symm.trans (hz u (List.mem_toFinset.mp hu)))
  exact ⟨Ideal.Quotient.lift (rel n s) F (fun _ hx => RingHom.mem_ker.mp (kill hx)), hF, ev⟩

end FieldCheck

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem field_cert : ∃ test : ℕ × List T × W → Bool, Computable test ∧
    ∀ (n : ℕ) (s : List T) (d : W), test (n,s,d) = true ↔ d ≠ [] ∧
      ∃ (K : Fin d.length → Type) (_k : ∀ i, Field (K i))
        (_nf : ∀ i, NumberField (K i)) (a : ∀ i, K i) (j : Q n s →+* (∀ i, K i)),
      (∀ i, valid (a i) (d.get i).1 ∧ (d.get i).2.length = n ∧
          ∀ u : Fin n, j (Ideal.Quotient.mk (rel n s) (MvPolynomial.X u)) i =
            val (a i) ((d.get i).2.getD u.val [])) ∧
      (∀ (i : Fin d.length) (u : T), val (a i) (evalT (d.get i).2 u) = j (elem n s u) i) := by
  classical
  obtain ⟨test,ct,ht⟩ := valid_test
  refine ⟨FieldCheck.check test, FieldCheck.checkC ct, ?_⟩
  intro n s d
  simp only [FieldCheck.check, FieldCheck.row, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq, show (!decide (d.length = 0)) = true ↔ d ≠ [] by simp]
  refine and_congr_right (fun _ => ?_)
  constructor
  · intro H
    have row (i : Fin d.length) := H (d.get i) (List.get_mem d i)
    choose K k nf a ha using fun i => (ht _).mp (row i).1.1
    have hz (i : Fin d.length) (u : T) (hu : u ∈ s) :
        val (a i) (evalT (d.get i).2 u) = 0 :=
      (FieldSysCommon.isZeroA_iff (a i) (ha i).1 _).mp ((row i).2 u hu)
    choose J hJ he using fun i => FieldCheck.projection s (a i) (d.get i).2 (row i).1.2 (hz i)
    exact ⟨K,k,nf,a,RingHom.pi J,fun i => ⟨ha i,(row i).1.2,hJ i⟩,he⟩
  · rintro ⟨K,k,nf,a,j,hj,he⟩ t ht'
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ht'
    refine ⟨⟨(ht _).mpr ⟨K i,k i,nf i,a i,(hj i).1⟩, (hj i).2.1⟩, ?_⟩
    intro u hu
    apply (FieldSysCommon.isZeroA_iff (a i) (hj i).1.1 _).mpr
    have hu0 : elem n s u = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span ⟨u,List.mem_toFinset.mpr hu,rfl⟩)
    exact (he i u).trans (by rw [hu0, map_zero, Pi.zero_apply])

end
end ReducedJointSplit

namespace ReducedJointSplit
noncomputable section

open Computable in
theorem dim_test : ∃ dim : W → ℕ, Computable dim ∧
    ∀ (d : W) (K : Fin d.length → Type) [∀ i, Field (K i)] [∀ i, NumberField (K i)]
      (a : ∀ i, K i), (∀ i, valid (a i) (d.get i).1) →
      dim d = ∑ i : Fin d.length, (pol (d.get i).1).natDegree := by
  let deg := fun t : A × B => (FieldSysCommon.dropZeros t.1).length - 1
  have cd : Computable deg :=
    Primrec.nat_sub.to_comp.comp
      (list_length.comp (FieldSysCommon.dropZerosC.comp fst)) (const 1)
  have cm : Computable (fun d : W => d.map deg) :=
    FieldSysCommon.mapC Computable.id (cd.comp snd).to₂
  have cs : Computable (fun l : List ℕ => l.sum) := (Primrec.list_sum Primrec.id).to_comp
  refine ⟨fun d => (d.map deg).sum, cs.comp cm, ?_⟩
  intro d K _ _ a ha
  have hm : d.map deg = List.ofFn (fun i => deg (d.get i)) := by
    rw [← Function.comp_def, ← List.map_ofFn, List.ofFn_get]
  change (d.map deg).sum = _
  rw [hm, List.sum_ofFn]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hn : FieldSysCommon.pol (d.get i).1 ≠ 0 := by
    change pol (d.get i).1 ≠ 0
    rw [← (ha i).1]
    exact minpoly.ne_zero (Algebra.IsIntegral.isIntegral (a i))
  unfold deg
  rw [FieldSysCommon.dropZeros_length hn, Nat.add_sub_cancel]
  rfl

end
end ReducedJointSplit

namespace ReducedJointSplit
noncomputable section

abbrev Trial := W × DC × List T × ℕ

def verifySplit (p : ℕ × List T × W → Bool) (q : (ℕ × List T × List T) → ℕ → Bool)
    (dim : W → ℕ) (x : ℕ × List T) (w : Trial) : Bool :=
  (p (x.1,x.2,w.1) && goodD w.1 w.2.1) &&
    (q (x.1,x.2,w.2.2.1) w.2.2.2 && decide (w.2.2.1.length ≤ dim w.1))

open Computable in
theorem verifySplitC {p : ℕ × List T × W → Bool} {q : (ℕ × List T × List T) → ℕ → Bool}
    {dim : W → ℕ} (cp : Computable p) (cq : Computable₂ q) (cd : Computable dim) :
    Computable₂ (verifySplit p q dim) := by
  let I := (ℕ × List T) × Trial
  have d : Computable (fun z : I => z.2.1) := fst.comp snd
  have l : Computable (fun z : I => z.2.2.2.1) := fst.comp (snd.comp (snd.comp snd))
  have fields : Computable (fun z : I => p (z.1.1,z.1.2,z.2.1)) :=
    cp.comp ((fst.comp fst).pair ((snd.comp fst).pair d))
  have cover : Computable (fun z : I => q (z.1.1,z.1.2,z.2.2.2.1) z.2.2.2.2) :=
    cq.comp ((fst.comp fst).pair ((snd.comp fst).pair l)) (snd.comp (snd.comp (snd.comp snd)))
  exact (Primrec.and.to_comp.comp
    (Primrec.and.to_comp.comp fields (goodDC.comp d (fst.comp (snd.comp snd))))
    (Primrec.and.to_comp.comp cover
      (Primrec.nat_le.decide.to_comp.comp (list_length.comp l) (cd.comp d)))).to₂

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem compute_split :
    ∃ f : ℕ × List T →. W, Partrec f ∧ ∀ (n : ℕ) (s : List T), ok n s →
    ∃ d ∈ f (n,s), ∃ (K : Fin d.length → Type) (_k : ∀ i, Field (K i))
      (_nf : ∀ i, NumberField (K i)) (a : ∀ i, K i) (j : Q n s →+* (∀ i, K i)),
      view n s d K a j := by
  classical
  obtain ⟨p,cp,hp⟩ := field_cert
  obtain ⟨q,cq,hq⟩ := span_cert
  obtain ⟨dim,cd,hd⟩ := dim_test
  obtain ⟨g,cg,hg⟩ := FieldSysCommon.search (verifySplitC cp cq cd)
  refine ⟨fun x => (g x).map Prod.fst,
    cg.map (Computable.fst.comp Computable.snd).to₂, ?_⟩
  intro n s h
  have found : ∃ w : Trial, verifySplit p q dim (n,s) w = true := by
    obtain ⟨d,K,k,nf,a,j,hv⟩ := view_exists n s h
    obtain ⟨c,hc⟩ := goodD_ex hv
    obtain ⟨l,hl,hlen⟩ := span_exists n s h
    obtain ⟨m,hm⟩ := (hq n s l h).mpr hl
    refine ⟨(d,c,l,m),?_⟩
    simp only [verifySplit,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨⟨(hp n s d).mpr ⟨hv.1,K,k,nf,a,j,?_,evalT_spec n s d K a j hv⟩,hc⟩,hm,?_⟩
    · exact fun i => ⟨(hv.2.2.1 i).1, (hv.2.2.1 i).2.1, (hv.2.2.1 i).2.2.2⟩
    · rw [hlen, rank_eq n s h d K a j hv, hd d K a (fun i => (hv.2.2.1 i).1)]
  obtain ⟨⟨d,c,l,m⟩,hw,hw'⟩ := hg (n,s) found
  simp only [verifySplit,Bool.and_eq_true,decide_eq_true_eq] at hw'
  obtain ⟨hpos,K,k,nf,a,j,hi,he⟩ := (hp n s d).mp hw'.1.1
  have ha := fun i => (hi i).1
  have le := hw'.2.2
  rw [hd d K a ha] at le
  have hs := (hq n s l h).mp ⟨m,hw'.2.1⟩
  have ⟨hinj,hden⟩ := rank_cert n s h d K a j ha (goodD_spec ha he c hw'.1.2) l hs le
  refine ⟨d,Part.mem_map Prod.fst hw,K,k,nf,a,j,hpos,hinj,?_,hden⟩
  intro i
  refine ⟨ha i,(hi i).2.1,?_,(hi i).2.2⟩
  apply gen_of_dense (a i) (d.get i).2 ((Pi.evalRingHom K i).comp j) (hi i).2.1 (hi i).2.2
  intro z
  obtain ⟨b,hb,x,hx⟩ := hden (Pi.single i z)
  refine ⟨b,hb,x,?_⟩
  change j x i = _
  rw [hx, Pi.smul_apply, Pi.single_eq_same]

end
end ReducedJointSplit

set_option maxHeartbeats 2000000 in
theorem Conjectures.CenterManuscripts.ReducedRingSplit : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let B := List A; let S := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => (↑(s.map (val a)).toFinset : Set K); let R := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s); let O := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s ∪ {x : K | IsIntegral ℤ x}); let T := List (ℤ × List ℕ); let legal := fun (n : ℕ) (u : T) => ∀ t ∈ u, ∀ i ∈ t.2, i < n; let word := fun (n : ℕ) (u : T) => (u.map (fun t => (t.1 : MvPolynomial (Fin n) ℤ) * (t.2.map (fun i => if h : i < n then MvPolynomial.X (⟨i,h⟩ : Fin n) else 0)).prod : ℤ × List ℕ → MvPolynomial (Fin n) ℤ)).sum; let rel := fun n (s : List T) => Ideal.span (word n '' (↑s.toFinset : Set T)); let Q := fun n s => MvPolynomial (Fin n) ℤ ⧸ rel n s; let elem := fun n s u => Ideal.Quotient.mk (rel n s) (word n u); let ok := fun n s => (∀ u ∈ s, legal n u) ∧ Nontrivial (Q n s) ∧ IsReduced (Q n s) ∧ IsAddTorsionFree (Q n s) ∧ FiniteDimensional ℚ (TensorProduct ℤ ℚ (Q n s)); let W := List (A × B); let view := fun (n : ℕ) (s : List T) (d : W) (K : Fin d.length → Type) [∀ i, Field (K i)] [∀ i, NumberField (K i)] (a : ∀ i, K i) (j : Q n s →+* (∀ i, K i)) => d ≠ [] ∧ Function.Injective j ∧ (∀ i, valid (a i) (d.get i).1 ∧ (d.get i).2.length = n ∧ Algebra.adjoin ℚ (S (a i) (d.get i).2) = ⊤ ∧ ∀ u : Fin n, j (Ideal.Quotient.mk (rel n s) (MvPolynomial.X u)) i = val (a i) ((d.get i).2.getD u.val [])) ∧ ∀ z : (∀ i, K i), ∃ b : ℕ, 0 < b ∧ ∃ x : Q n s, j x = b • z; ∃ f : ℕ × List T →. W, Partrec f ∧ ∀ (n : ℕ) (s : List T), ok n s → ∃ d ∈ f (n,s), ∃ (K : Fin d.length → Type) (_k : ∀ i, Field (K i)) (_nf : ∀ i, NumberField (K i)) (a : ∀ i, K i) (j : Q n s →+* (∀ i, K i)), view n s d K a j) :=
  ReducedJointSplit.compute_split
