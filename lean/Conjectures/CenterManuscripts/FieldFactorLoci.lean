import Mathlib
import Conjectures.CenterManuscripts.FieldZeroDimensionalList

/- FieldFactorLoci. We express multiplication of two bounded coefficient tables
   as a system of polynomial equations, imposing normalization on the first
   factor. Finiteness follows from unique factorization. We call our own
   FieldZeroDimensionalList (73a25372b3db2c72c609471f2757c1a8c4ed6f50) to
   recover all solutions over the given number field, then split by degree. -/

/- Taoyu Zhu, Hilbert's Tenth Problem in Two Variables: Number Fields
   and Finitely Generated Subrings, §2 (53bd725dcc), FieldFactorLoci.
   The two exponents label entries of a rectangular table. For general
   sparse lists the coefficient at an exponent pair is the sum over all
   its occurrences. For a table there is just one occurrence. -/

namespace FactorCoeff
open MvPolynomial

abbrev E := ℕ × ℕ

variable {K : Type} [Field K]

noncomputable def pp (w : List (K × E)) : MvPolynomial (Fin 2) K :=
  (w.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 *
    MvPolynomial.X 1 ^ t.2.2)).sum

private noncomputable def index (e : E) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 e.1 + Finsupp.single 1 e.2

private theorem index_pair (m : Fin 2 →₀ ℕ) : index (m 0,m 1) = m := by
  ext i
  fin_cases i <;> simp [index]

private theorem index_inj : Function.Injective index := by
  have h : Function.LeftInverse (fun m : Fin 2 →₀ ℕ => (m 0,m 1)) index := by
    intro e
    simp [index]
  exact h.injective

private theorem pp_cons (t : K × E) (w : List (K × E)) :
    pp (t::w) = monomial (index t.2) t.1 + pp w := by
  simp only [pp,List.map_cons,List.sum_cons,C_mul_X_pow_eq_monomial,
    ← monomial_add_single,index]

private theorem pp_coeff (w : List (K × E)) (e : E) :
    (pp w).coeff (index e) = ((w.filter (fun t => t.2 == e)).map Prod.fst).sum := by
  induction w with
  | nil => simp [pp]
  | cons t w ih =>
    rw [pp_cons]
    by_cases h : t.2 = e <;>
      simp [coeff_monomial,index_inj.eq_iff,h,ih]

theorem zero_iff (w : List (K × E)) :
    pp w = 0 ↔ ∀ e ∈ w.map Prod.snd, ((w.filter (fun t => t.2 == e)).map Prod.fst).sum = 0 := by
  constructor
  · intro h e _
    rw [← pp_coeff,h]
    rfl
  · intro h
    ext m
    change (pp w).coeff m = 0
    rw [← index_pair m, pp_coeff]
    by_cases he : (m 0,m 1) ∈ w.map Prod.snd
    · exact h _ he
    · have hn : w.filter (fun t => t.2 == (m 0,m 1)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro t ht hh
        exact he (List.mem_map.mpr ⟨t,ht,beq_iff_eq.mp hh⟩)
      simp [hn]

def grid (n : ℕ) : List E := (List.range (n+1)).product (List.range (n+1))

noncomputable def row (n : ℕ) (v : Fin (grid n).length → K) :=
  pp (List.ofFn (fun i => (v i,(grid n).get i)))

private theorem grid_nodup (n : ℕ) : (grid n).Nodup :=
  List.nodup_range.product List.nodup_range

private theorem row_coeff (n : ℕ) (v : Fin (grid n).length → K) (m : Fin 2 →₀ ℕ) :
    (row n v).coeff m = ∑ i, if index ((grid n).get i) = m then v i else 0 := by
  rw [row,pp,List.map_ofFn,List.sum_ofFn,coeff_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp only [Function.comp_apply,C_mul_X_pow_eq_monomial,← monomial_add_single,coeff_monomial]
  by_cases h : index ((grid n).get i) = m <;> simp only [index] at h ⊢ <;>
    simp only [h,ite_true,ite_false]

private theorem row_entry (n : ℕ) (v : Fin (grid n).length → K)
    (i : Fin (grid n).length) :
    (row n v).coeff (index ((grid n).get i)) = v i := by
  simp only [row_coeff,index_inj.eq_iff,(grid_nodup n).get_inj_iff]
  simp

private theorem row_missing (n : ℕ) (v : Fin (grid n).length → K)
    (m : Fin 2 →₀ ℕ) (h : ¬ ∃ i, index ((grid n).get i) = m) :
    (row n v).coeff m = 0 := by
  rw [row_coeff]
  exact Finset.sum_eq_zero fun i _ => ite_eq_right (fun e => h ⟨i,e⟩)

theorem row_injective (n : ℕ) : Function.Injective (row (K := K) n) := by
  intro u v he
  funext i
  rw [← row_entry n u i,he,row_entry]

theorem row_onto (n : ℕ) (p : MvPolynomial (Fin 2) K) (hp : p.totalDegree ≤ n) :
    ∃ v, row n v = p := by
  let v := fun i => p.coeff (index ((grid n).get i))
  refine ⟨v,?_⟩
  ext m
  by_cases h : ∃ i, index ((grid n).get i) = m
  · obtain ⟨i,rfl⟩ := h
    exact row_entry n v i
  · rw [row_missing n v m h]
    symm
    by_contra hm
    have hb (i : Fin 2) : m i ≤ n :=
      (le_degreeOf_of_mem_support i (mem_support_iff.mpr hm)).trans
        ((degreeOf_le_totalDegree p i).trans hp)
    have he : (m 0,m 1) ∈ grid n := by
      exact List.mem_product.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le (hb 0)),
        List.mem_range.mpr (Nat.lt_succ_of_le (hb 1))⟩
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp he
    exact h ⟨i,by rw [hi,index_pair]⟩

theorem row_unit (n : ℕ) (v : Fin (grid n).length → K) :
    (∃ m, (row n v).coeff m = 1) ↔ ∃ i, v i = 1 := by
  constructor
  · rintro ⟨m,hm⟩
    by_cases h : ∃ i, index ((grid n).get i) = m
    · obtain ⟨i,rfl⟩ := h
      exact ⟨i,(row_entry n v i).symm.trans hm⟩
    · exact (zero_ne_one ((row_missing n v m h).symm.trans hm)).elim
  · rintro ⟨i,hi⟩
    exact ⟨_,(row_entry n v i).trans hi⟩

end FactorCoeff

/- Taoyu Zhu, Hilbert's Tenth Problem in Two Variables: Number Fields
and Finitely Generated Subrings, §2 (53bd725dcc), paper/sections/curves.tex.
Geometric lemma for FieldFactorLoci. By the Nullstellensatz, every prime
over the defining ideal is the intersection of finitely many point ideals.
Primality then makes it equal to one of them, hence maximal.

Mathlib references: RingTheory.Nullstellensatz (Devon Tuma),
MvPolynomial.IsPrime.vanishingIdeal_zeroLocus and the maximality of point
ideals, RingTheory.Ideal.Operations, Ideal.IsPrime.inf_le', and
RingTheory.KrullDimension.Basic (Fangming Li and Jujian Zhang),
Ring.krullDimLE_zero_iff. -/

namespace FactorDim

open MvPolynomial

theorem zero {K : Type} [Field K] [IsAlgClosed K] (n : ℕ)
    (S : Set (MvPolynomial (Fin n) K))
    (hf : {v : Fin n → K | ∀ p ∈ S, MvPolynomial.eval v p = 0}.Finite) :
    ringKrullDim (MvPolynomial (Fin n) K ⧸ Ideal.span S) ≤ 0 := by
  classical
  suffices dim : Ring.KrullDimLE 0 (MvPolynomial (Fin n) K ⧸ Ideal.span S) by
    simpa using Ring.krullDimLE_iff.mp dim
  apply Ring.krullDimLE_zero_iff.mpr
  intro I hI
  let q := Ideal.Quotient.mk (Ideal.span S)
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  let P := I.comap q
  have hP : P.IsPrime := Ideal.comap_isPrime q I
  have hfin : (zeroLocus K P).Finite := by
    refine hf.subset ?_
    intro v hv p hp
    apply hv p
    change Ideal.Quotient.mk (Ideal.span S) p ∈ I
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hp)]
    exact I.zero_mem
  let M := fun v : Fin n → K => vanishingIdeal K {v}
  have hle : hfin.toFinset.inf M ≤ P := by
    refine le_trans ?_ (MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := K) P).le
    intro p hp v hv
    exact (mem_vanishingIdeal_singleton_iff v p).mp
      ((Finset.inf_le (f := M) (hfin.mem_toFinset.mpr hv)) hp)
  obtain ⟨v,_,hle'⟩ := hP.inf_le'.mp hle
  have hM : (M v).IsMaximal := by unfold M; infer_instance
  have hmax : (I.comap q).IsMaximal := by
    change P.IsMaximal
    rw [← hM.eq_of_le hP.ne_top hle']
    exact hM
  have alt := Ideal.map_eq_top_or_isMaximal_of_surjective q hq hmax
  rw [Ideal.map_comap_of_surjective q hq] at alt
  exact alt.resolve_left hI.ne_top

end FactorDim

/- Taoyu Zhu, Hilbert's Tenth Problem in Two Variables: Number Fields and
   Finitely Generated Subrings, §2, 53bd725dcc, paper/sections/curves.tex.
   Finite search space for FieldFactorLoci. We use the divisor theorem
   UniqueFactorizationMonoid.fintypeSubtypeDvd of Mathlib
   (RingTheory.UniqueFactorizationDomain.Finite, Johannes Hölzl,
   Jens Wagemaker and Aaron Anderson) on the monoid of associates.
   In each class a coefficient equal to one pins down the scalar. -/

namespace FactorFinite
open MvPolynomial

abbrev M (K : Type) [Field K] := MvPolynomial (Fin 2) K

theorem norm {K : Type} [Field K] (p : M K) (hp : p ≠ 0) :
    ∃ q : M K, Associated q p ∧ ∃ m, q.coeff m = 1 := by
  obtain ⟨m,hm⟩ := support_nonempty.mpr hp
  have hn := mem_support_iff.mp hm
  obtain ⟨u,hu⟩ := (isUnit_iff_ne_zero.mpr hn).map (C : K →+* M K)
  refine ⟨C (p.coeff m)⁻¹ * p,⟨u,?_⟩,m,?_⟩
  · rw [hu,mul_comm _ (C _),← mul_assoc,← map_mul,mul_inv_cancel₀ hn,map_one,one_mul]
  · rw [coeff_C_mul,inv_mul_cancel₀ hn]

private theorem inClass {K : Type} [Field K] (a : Associates (M K)) :
    {q : M K | Associates.mk q = a ∧ ∃ m, q.coeff m = 1}.Finite := by
  obtain ⟨p,rfl⟩ := Associates.mk_surjective a
  apply (p.support.finite_toSet.image (fun m => C (p.coeff m)⁻¹ * p)).subset
  rintro q ⟨ha,m,hm⟩
  obtain ⟨u,hq⟩ := Associates.mk_eq_mk_iff_associated.mp ha.symm
  obtain ⟨b,_,hb⟩ := isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  rw [hb,mul_comm] at hq
  rw [← hq,coeff_C_mul] at hm
  refine ⟨m,mem_support_iff.mpr ?_,?_⟩
  · exact right_ne_zero_of_mul (hm.trans_ne one_ne_zero)
  · change C (p.coeff m)⁻¹ * p = q
    rw [inv_eq_of_mul_eq_one_left hm,hq]

theorem pairs {K : Type} [Field K] (p : M K) (hp : p ≠ 0) :
    {qr : M K × M K | qr.1 * qr.2 = p ∧ ∃ m, qr.1.coeff m = 1}.Finite := by
  classical
  let D := {a : Associates (M K) // a ∣ Associates.mk p}
  let : Fintype (Associates (M K))ˣ := Fintype.ofSubsingleton 1
  let : Fintype D := UniqueFactorizationMonoid.fintypeSubtypeDvd
    (Associates.mk p) (Associates.mk_ne_zero.mpr hp)
  have fin := Set.finite_iUnion (fun a : D => inClass a.val)
  apply Set.Finite.of_finite_image (f := Prod.fst)
  · apply fin.subset
    rintro _ ⟨⟨q,r⟩,⟨h,hm⟩,rfl⟩
    have dvd : q ∣ p := ⟨r,h.symm⟩
    exact Set.mem_iUnion.mpr ⟨⟨Associates.mk q,Associates.mk_dvd_mk.mpr dvd⟩,rfl,hm⟩
  · rintro ⟨q,r⟩ ⟨h,_⟩ ⟨s,t⟩ ⟨k,_⟩ e
    change q = s at e
    subst s
    have nq : q ≠ 0 := left_ne_zero_of_mul (show q*r ≠ 0 from h.trans_ne hp)
    exact Prod.ext rfl (mul_left_cancel₀ nq (h.trans k.symm))

end FactorFinite

/- Taoyu Zhu, Hilbert's Tenth Problem in Two Variables: Number Fields and
Finitely Generated Subrings, §2 (53bd725dcc), paper/sections/curves.tex.
For FieldFactorLoci we iterate a single computable splitting step.
If a polynomial occurs among its own children, we retain it alone. This
preserves its zero set, and the hypothesis then certifies irreducibility.
Every other branch decreases total degree. The iteration count is computed
from the exponents of the original code, including terms that may cancel.

The traversal adapts our IntegralPositiveEnumeration list recursion.
Mathlib references: Computability.Partrec (Partrec.nat_rec) and
Algebra.MvPolynomial.Degrees (totalDegree_add, totalDegree_mul,
totalDegree_X_pow). -/

namespace FactorRepeat
noncomputable section

abbrev A := List ℚ
abbrev P := List (A × ℕ × ℕ)
abbrev Step := A × P →. List P

def budget (p : P) := (p.map fun t => t.2.1 + t.2.2).sum

def keep (p : P) (w : List P) : List P :=
  bif w.any (fun q => decide (q = p)) then [p] else w

def sweep (step : Step) (l : A) (v : List P) (n : ℕ) : Part (List P) :=
  Nat.rec (motive := fun _ => Part (List P)) (Part.some [])
    (fun i r => r.bind fun z =>
      (step (l,v.getD i [])).map fun w => z ++ keep (v.getD i []) w) n

def run (step : Step) (l : A) (p : P) (n : ℕ) : Part (List P) :=
  Nat.rec (motive := fun _ => Part (List P)) (Part.some [p])
    (fun _ r => r.bind fun v => sweep step l v v.length) n

def solve (step : Step) (t : A × P) := run step t.1 t.2 (budget t.2 + 1)

open Primrec in
private lemma budgetP : Primrec budget :=
  list_sum (list_map Primrec.id
    (nat_add.comp (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd))).to₂)

open Primrec in
private lemma keepP : Primrec₂ keep :=
  (Primrec.cond (list_any snd (Primrec.eq.decide.comp snd (fst.comp fst)).to₂)
    (list_cons.comp fst (const [])) snd).to₂

open Computable in
private lemma solveP {step : Step} (cs : Partrec step) : Partrec (solve step) := by
  let D := (A × List P) × ℕ × List P
  let p := fun t : D => t.1.2.getD t.2.1 []
  have cp : Computable p := (Primrec.list_getD []).to_comp.comp
    (snd.comp fst) (fst.comp snd)
  have body : Partrec (fun t : D =>
      (step (t.1.1,p t)).map fun w => t.2.2 ++ keep (p t) w) :=
    (cs.comp ((fst.comp fst).pair cp)).map (list_append.comp (snd.comp (snd.comp fst))
      (keepP.to_comp.comp (cp.comp fst) snd)).to₂
  have pass : Partrec (fun t : A × List P => sweep step t.1 t.2 t.2.length) :=
    Partrec.nat_rec (list_length.comp snd) (Partrec.const' (Part.some [])) body.to₂
  exact Partrec.nat_rec (succ.comp (budgetP.to_comp.comp snd))
    (list_cons.comp snd (const [])).partrec
    (pass.comp ((fst.comp fst).pair (snd.comp snd))).to₂

variable {K : Type} [Field K]

open MvPolynomial in
private lemma degree_bound (c : A → K) (p : P) :
    ((p.map fun t : A × ℕ × ℕ => C (c t.1) * (X (0 : Fin 2)) ^ t.2.1 * X 1 ^ t.2.2).sum).totalDegree
      ≤ budget p := by
  induction p with
  | nil => simp [budget]
  | cons t p ih =>
    rw [List.map_cons,List.sum_cons]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      refine le_trans (Nat.add_le_add_right (totalDegree_mul _ _) _) ?_
      simp [totalDegree_X_pow,budget]
    · simpa [budget] using ih.trans (Nat.le_add_left (budget p) (t.2.1 + t.2.2))

variable (step : Step) (l : A) (H : P → MvPolynomial (Fin 2) K) (Z : P → Set (K × K))

def region (Z : P → Set (K × K)) (v : List P) := ⋃ q ∈ v.toFinset, Z q

private lemma region_append (u v : List P) :
    region Z (u ++ v) = region Z u ∪ region Z v := by
  ext x
  simp only [region,Set.mem_iUnion,Set.mem_union,exists_prop,List.mem_toFinset,
    List.mem_append,or_and_right,exists_or]

def good (k : ℕ) (p : P) : Prop :=
  H p ≠ 0 ∧ ((Irreducible (H p) ∧ ∃ w ∈ step (l,p), p ∈ w) ∨ (H p).totalDegree < k)

variable (hs : ∀ p, H p ≠ 0 → ∃ w ∈ step (l,p),
  (∀ q ∈ w, H q ≠ 0 ∧ (q = p ∧ Irreducible (H q) ∨
     (H q).totalDegree < (H p).totalDegree)) ∧ Z p = region Z w)

include hs in
private lemma advance (k : ℕ) (p : P) (hp : good step l H (k+1) p) :
    ∃ w ∈ step (l,p), (∀ q ∈ keep p w, good step l H k q) ∧
      Z p = region Z (keep p w) := by
  obtain ⟨w,hw,hwq,hz⟩ := hs p hp.1
  refine ⟨w,hw,?_⟩
  by_cases hm : p ∈ w
  · have eq : keep p w = [p] := by simp [keep,hm]
    rw [eq]
    have ir := ((hwq p hm).2.resolve_right (lt_irrefl _)).2
    have g : good step l H k p := ⟨hp.1,.inl ⟨ir,w,hw,hm⟩⟩
    simp [g,region]
  · have eq : keep p w = w := by simp [keep,hm]
    rw [eq]
    refine ⟨fun q hq => ?_,hz⟩
    obtain ⟨ne,dec⟩ := hwq q hq
    have lt := dec.resolve_left (fun e => hm (e.1 ▸ hq))
    rcases hp.2 with ⟨_,v,hv,hv'⟩ | le
    · exact (hm (Part.mem_unique hv hw ▸ hv')).elim
    · exact ⟨ne,.inr (by omega)⟩

include hs in
private lemma sweep_ok (k : ℕ) (v : List P) (hv : ∀ p ∈ v, good step l H (k+1) p)
    (i : ℕ) (hi : i ≤ v.length) :
    ∃ w ∈ sweep step l v i, (∀ q ∈ w, good step l H k q) ∧
      region Z (v.take i) = region Z w := by
  induction i with
  | zero => exact ⟨[],Part.mem_some _,by simp⟩
  | succ i ih =>
    have hlt : i < v.length := hi
    obtain ⟨z,hz,hg,he⟩ := ih hlt.le
    obtain ⟨w,hw,hwg,hwe⟩ := advance step l H Z hs k v[i] (hv _ (List.getElem_mem hlt))
    have hget : v.getD i [] = v[i] := List.getD_eq_getElem _ _ hlt
    refine ⟨z ++ keep v[i] w,Part.mem_bind_iff.mpr
      ⟨z,hz,(Part.mem_map_iff _).mpr ⟨w,by rwa [hget],by rw [hget]⟩⟩,?_,?_⟩
    · intro q hq
      exact (List.mem_append.mp hq).elim (hg q) (hwg q)
    · rw [List.take_succ_eq_append_getElem hlt,region_append,region_append,he]
      have eq : region Z [v[i]] = Z v[i] := by simp [region]
      rw [eq,hwe]

include hs in
private lemma run_ok (p : P) (hp : H p ≠ 0) (i k : ℕ) (hd : (H p).totalDegree < k + i) :
    ∃ w ∈ run step l p i, (∀ q ∈ w, good step l H k q) ∧ Z p = region Z w := by
  induction i generalizing k with
  | zero =>
    have g : good step l H k p := ⟨hp,.inr (by simpa using hd)⟩
    exact ⟨[p],Part.mem_some _,by simp [g,region]⟩
  | succ i ih =>
    obtain ⟨v,hv,hg,he⟩ := ih (k+1) (by omega)
    obtain ⟨w,hw,hwg,hwe⟩ := sweep_ok step l H Z hs k v hg v.length le_rfl
    rw [List.take_length] at hwe
    exact ⟨w,Part.mem_bind hv hw,hwg,he.trans hwe⟩

theorem finish : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let H := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let h : MvPolynomial (Fin 2) K := (p.map (fun t => MvPolynomial.C (val a t.1) * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum; h; let _Abs := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (H a p));
    (∃ step : A × P →. List P, Partrec step ∧
      ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l →
      ∀ p : P, H a p ≠ 0 → ∃ w ∈ step (l,p),
        (∀ q ∈ w, H a q ≠ 0 ∧
          (q = p ∧ Irreducible (H a q) ∨ (H a q).totalDegree < (H a p).totalDegree)) ∧
        Z a p = ⋃ q ∈ w.toFinset, Z a q) →
    (∃ F : A × P →. List P, Partrec F ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, H a p ≠ 0 → ∃ w ∈ F (l,p), (∀ q ∈ w, Irreducible (H a q)) ∧ Z a p = ⋃ q ∈ w.toFinset, Z a q)) := by
  classical
  intro A P pol valid val Z H Abs
  rintro ⟨step,cs,hs⟩
  refine ⟨solve step,solveP cs,?_⟩
  intro K _ _ a l hl p hp
  have hd : (H a p).totalDegree < 0 + (budget p + 1) := by
    rw [zero_add]
    exact Nat.lt_succ_of_le (degree_bound (val a) p)
  obtain ⟨w,hw,hg,hz⟩ := run_ok step l (H a) (Z a) (hs K a l hl) p hp _ _ hd
  refine ⟨w,hw,fun q hq => ?_,hz⟩
  exact ((hg q hq).2.resolve_right (Nat.not_lt_zero _)).1

end
end FactorRepeat

namespace FactorSystem
open ZeroCode (A N times)
open FactorCoeff (E grid pp row)
noncomputable section
abbrev P := List (A × E)
abbrev B := List (N × E)
def width (n : ℕ) := (grid n).length
def deg (p : P) := (p.map (fun t => t.2.1+t.2.2)).sum
def vars (n o : ℕ) : B := ((grid n).zipIdx o).map fun t => ([([1],[t.2])],t.1)
def consts (p : P) : B := p.map (fun t => ([(t.1,[])],t.2))
def plus (e f : E) : E := (e.1+f.1,e.2+f.2)
def prod (p q : B) : B :=
  p.foldr (fun t acc => q.map (fun u => (times t.1 u.1,plus t.2 u.2)) ++ acc) []
def diff (n : ℕ) (p : P) : B :=
  prod (vars n 0) (vars n (width n)) ++
    (consts p).map fun t => (times [([-1],[])] t.1,t.2)
def collect (b : B) (e : E) : N :=
  (b.filter (fun t => t.2 == e)).foldr (fun t acc => t.1 ++ acc) []
def normal (n : ℕ) : N :=
  (List.range (width n)).foldr (fun i acc => times [([1],[i]),([-1],[])] acc) [([1],[])]
def raw (n : ℕ) (p : P) : List N :=
  normal n :: ((diff n p).map Prod.snd).map (collect (diff n p))
def clean (m : ℕ) (f : N) := f.filter fun t => t.2.all (fun i => decide (i < m))
def system (n : ℕ) (p : P) := (raw n p).map (clean (width n + width n))
def extract (n o : ℕ) (w : List A) : P :=
  ((grid n).zipIdx o).map fun t => (w.getD t.2 [],t.1)
def output (n : ℕ) (w : List A) : P × P := (extract n 0 w,extract n (width n) w)
end
end FactorSystem

/- Taoyu Zhu, Hilbert's Tenth Problem in Two Variables: Number Fields
   and Finitely Generated Subrings, §2 (53bd725dcc), FieldFactorLoci.
   We use our FieldZeroDimensionalList's ZeroCode.timesC. The list
   combinators are FieldSysCommon.foldC and mapC from @wuumark's
   FieldSystemVerification (sub_d6827759bd965a1de235ddab346b3a9d) and
   RootC.filterC from @h1tz1yang's FieldBoundedRootTable
   (sub_dc824920f3f654199dd692b78fc8a453), verified on goldbach.tech. -/

namespace FactorSystem
open ZeroCode (A N times timesC)
open FactorCoeff (E grid)
open FieldSysCommon (foldC mapC)

section
open Primrec

private theorem gridP : Primrec grid := by
  have square : Primrec (fun l : List ℕ => l ×ˢ l) :=
    list_flatMap Primrec.id (list_map fst ((snd.comp fst).pair snd).to₂).to₂
  exact square.comp (list_range.comp succ)

theorem widthC : Computable width := (list_length.comp gridP).to_comp

theorem degC : Computable deg :=
  (list_sum (list_map Primrec.id
    (nat_add.comp (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd))).to₂)).to_comp

private theorem zipP : Primrec₂ (fun n o => (grid n).zipIdx o) := by
  have f : Primrec (fun t : ℕ × ℕ =>
      (List.range (grid t.1).length).map fun i => ((grid t.1).getD i (0,0),t.2+i)) :=
    list_map (list_range.comp (list_length.comp (gridP.comp fst)))
      (((list_getD (0,0)).comp (gridP.comp (fst.comp fst)) snd).pair
        (nat_add.comp (snd.comp fst) snd)).to₂
  refine f.to₂.of_eq ?_
  intro n o
  refine List.ext_getElem (by simp) ?_
  intro i _ hi
  have h : i < (grid n).length := by simpa using hi
  simp [List.getElem_zipIdx,List.getD_eq_getElem?_getD,h]

private theorem plusP : Primrec₂ plus :=
  ((nat_add.comp (fst.comp fst) (fst.comp snd)).pair
    (nat_add.comp (snd.comp fst) (snd.comp snd))).to₂

private theorem legalP : Primrec₂ (fun m : ℕ => fun t : A × List ℕ =>
    t.2.all (fun i => decide (i < m))) :=
  (list_all (snd.comp snd) (nat_lt.decide.comp snd (fst.comp fst)).to₂).to₂

end

section
open Computable

private theorem oneList {U : Type} [Primcodable U] : Computable (fun x : U => [x]) :=
  list_cons.comp Computable.id (const [])

private theorem varPair : Computable (fun i : ℕ => (([1] : A),[i])) :=
  (const [1]).pair oneList

private theorem varsC : Computable₂ vars :=
  (mapC (zipP.to_comp.comp fst snd)
    (((oneList.comp varPair).comp (snd.comp snd)).pair (fst.comp snd)).to₂).to₂

private theorem constsC : Computable consts :=
  mapC Computable.id ((oneList.comp ((fst.comp snd).pair (const []))).pair (snd.comp snd)).to₂

private theorem prodC : Computable₂ prod := by
  have mul : Computable₂ (fun t u : N × E => (times t.1 u.1,plus t.2 u.2)) :=
    ((timesC.comp (fst.comp fst) (fst.comp snd)).pair
      (plusP.to_comp.comp (snd.comp fst) (snd.comp snd))).to₂
  have step : Computable₂ (fun t : B × B => fun s : (N × E) × B =>
      t.2.map (fun u => (times s.1.1 u.1, plus s.1.2 u.2)) ++ s.2) :=
    (list_append.comp (mapC (snd.comp fst) (mul.comp (fst.comp (snd.comp fst)) snd).to₂)
      (snd.comp snd)).to₂
  exact (foldC fst (const []) step).to₂

private theorem diffC : Computable₂ diff := by
  have negs : Computable (fun p : P =>
      (consts p).map (fun t => (times [([-1],[])] t.1,t.2))) :=
    mapC constsC ((timesC.comp (const [([-1],[])]) (fst.comp snd)).pair (snd.comp snd)).to₂
  exact (list_append.comp (prodC.comp (varsC.comp fst (const 0))
    (varsC.comp fst (widthC.comp fst))) (negs.comp snd)).to₂

private theorem collectC : Computable₂ collect := by
  have keep : Computable (fun t : B × E => t.1.filter (fun u => u.2 == t.2)) :=
    RootC.filterC fst (Primrec.beq.to_comp.comp (snd.comp snd) (snd.comp fst)).to₂
  have step : Computable₂ (fun _ : B × E => fun u : (N × E) × N => u.1.1 ++ u.2) :=
    (list_append.comp (fst.comp (fst.comp snd)) (snd.comp snd)).to₂
  exact (foldC keep (const []) step).to₂

private theorem normalC : Computable normal := by
  have step : Computable₂ (fun _ : ℕ => fun u : ℕ × N =>
      times [([1],[u.1]),([-1],[])] u.2) :=
    (timesC.comp (list_cons.comp (varPair.comp (fst.comp snd))
      (const [([-1],[])])) (snd.comp snd)).to₂
  exact foldC (Primrec.list_range.to_comp.comp widthC) (const [([1],[])]) step

private theorem rawC : Computable₂ raw := by
  have d : Computable (fun t : ℕ × P => diff t.1 t.2) := diffC.comp fst snd
  have es : Computable (fun t : ℕ × P => (diff t.1 t.2).map Prod.snd) :=
    mapC d (snd.comp snd).to₂
  exact (list_cons.comp (normalC.comp fst) (mapC es (collectC.comp (d.comp fst) snd).to₂)).to₂

private theorem cleanC : Computable₂ clean :=
  (RootC.filterC snd (legalP.to_comp.comp (fst.comp fst) snd).to₂).to₂

theorem systemC : Computable₂ system := by
  have count : Computable (fun n => width n + width n) :=
    Primrec.nat_add.to_comp.comp widthC widthC
  exact (mapC (rawC.comp fst snd) (cleanC.comp (count.comp (fst.comp fst)) snd).to₂).to₂

private theorem extractC : Computable₂ (fun t : ℕ × ℕ => extract t.1 t.2) :=
  (mapC (zipP.to_comp.comp (fst.comp fst) (snd.comp fst))
    (((Primrec.list_getD []).to_comp.comp (snd.comp fst) (snd.comp snd)).pair
      (fst.comp snd)).to₂).to₂

theorem outputC : Computable₂ output :=
  ((extractC.comp (fst.pair (const 0)) snd).pair
    (extractC.comp (fst.pair (widthC.comp fst)) snd)).to₂

end
end FactorSystem

/- Taoyu Zhu, Hilbert's Tenth Problem in Two Variables: Number Fields and
   Finitely Generated Subrings, §2, 53bd725dcc, paper/sections/curves.tex.
   One splitting step for FieldFactorLoci. We use ZeroCode.isZero and
   ZeroCode.isZero_spec from our FieldZeroDimensionalList (@rrnadesuwa,
   73a25372b3db2c72c609471f2757c1a8c4ed6f50) on the nonconstant terms.
   Its computability API comes from @wuumark's FieldSystemVerification,
   sub_d6827759bd965a1de235ddab346b3a9d, via @h1tz1yang's
   FieldBoundedRootTable, sub_dc824920f3f654199dd692b78fc8a453. -/

namespace FactorStep
open MvPolynomial
open FieldSysCommon (A P pol val foldC)
noncomputable section

abbrev Term := A × ℕ × ℕ
abbrev Data := A × P
abbrev Table := List (P × P)

def letters (i n : ℕ) := (List.range n).map fun _ => i

def strip (p : P) : ZeroCode.N :=
  p.foldr (fun t r => if t.2 = (0,0) then r
    else (t.1,letters 0 t.2.1 ++ letters 1 t.2.2) :: r) []

def flat (l : A) (p : P) : Bool := ZeroCode.isZero (l,2,strip p)

def prefer (l : A) (t : P × P) (ys : List P) :=
  cond (flat l t.1 || flat l t.2) ys [t.1,t.2]

def chooseStep (i : Data) (w : Table) : List P :=
  cond (flat i.1 i.2) [] (w.foldr (prefer i.1) [i.2])

def step (F : Data →. Table) (i : Data) := (F i).map (chooseStep i)

open Primrec in
lemma stripP : Primrec strip := by
  have rep (i : ℕ) : Primrec (letters i) := list_map list_range (const i).to₂
  have arg : Primrec (fun t : Term =>
      (t.1,letters 0 t.2.1 ++ letters 1 t.2.2)) :=
    fst.pair (list_append.comp ((rep 0).comp (fst.comp snd)) ((rep 1).comp (snd.comp snd)))
  have upd : Primrec (fun z : Term × ZeroCode.N =>
      if z.1.2 = (0,0) then z.2
        else (z.1.1,letters 0 z.1.2.1 ++ letters 1 z.1.2.2) :: z.2) :=
    Primrec.ite (Primrec.eq.comp (snd.comp fst) (const (0,0))) snd
      (list_cons.comp (arg.comp fst) snd)
  exact list_foldr Primrec.id (const []) (upd.comp snd).to₂

open Computable in
lemma stepP {F : Data →. Table} (cf : Partrec F) : Partrec (step F) := by
  have test : Computable₂ flat :=
    (ZeroCode.isZeroC.comp (fst.pair ((const 2).pair (stripP.to_comp.comp snd)))).to₂
  have upd : Computable₂ (fun i : Data × Table => fun t : (P × P) × List P =>
      prefer i.1.1 t.1 t.2) :=
    (Computable.cond (Primrec.or.to_comp.comp
      (test.comp (fst.comp (fst.comp fst)) (fst.comp (fst.comp snd)))
      (test.comp (fst.comp (fst.comp fst)) (snd.comp (fst.comp snd)))) (snd.comp snd)
      (list_cons.comp (fst.comp (fst.comp snd))
        (list_cons.comp (snd.comp (fst.comp snd)) (const [])))).to₂
  have loop := foldC (snd : Computable (fun i : Data × Table => i.2))
    (list_cons.comp (snd.comp fst) (const [])) upd
  exact cf.map (Computable.cond (test.comp (fst.comp fst) (snd.comp fst)) (const []) loop).to₂

lemma alternatives (l : A) (p : P) (w : Table) :
    (w.foldr (prefer l) [p] = [p] ∧ ∀ t ∈ w, flat l t.1 = true ∨ flat l t.2 = true) ∨
    ∃ t ∈ w, flat l t.1 ≠ true ∧ flat l t.2 ≠ true ∧
      w.foldr (prefer l) [p] = [t.1,t.2] := by
  induction w with
  | nil => exact Or.inl ⟨rfl,by simp⟩
  | cons t w ih =>
    rw [List.foldr_cons,prefer]
    by_cases h : (flat l t.1 || flat l t.2) = true
    · rw [h,Bool.cond_true]
      rcases ih with ⟨e,all⟩ | ⟨u,hu,x,y,e⟩
      · refine Or.inl ⟨e,?_⟩
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hw
        · exact Bool.or_eq_true_iff.mp h
        · exact all u hw
      · exact Or.inr ⟨u,List.mem_cons_of_mem _ hu,x,y,e⟩
    · have no := mt Bool.or_eq_true_iff.mpr h
      rw [Bool.eq_false_iff.mpr h,Bool.cond_false]
      exact Or.inr ⟨t,List.mem_cons_self,fun hx => no (.inl hx),fun hy => no (.inr hy),rfl⟩

variable {K : Type} [Field K] [NumberField K] (a : K)

def H (p : P) : MvPolynomial (Fin 2) K :=
  (p.map (fun t => C (val a t.1) * X 0 ^ t.2.1 * X 1 ^ t.2.2)).sum

lemma strip_eq (p : P) :
    ZeroCode.poly a 2 (strip p) = H a p - C (constantCoeff (H a p)) := by
  let T (v : A) (i j : ℕ) : MvPolynomial (Fin 2) K := C (val a v) * X 0 ^ i * X 1 ^ j
  have hc (v : A) (i j : ℕ) (h : (i,j) ≠ (0,0)) :
      constantCoeff (T v i j) = 0 := by
    by_cases hi : i = 0
    · have hj : j ≠ 0 := fun hj => h (by rw [hi,hj])
      simp [T,zero_pow hj]
    · simp [T,zero_pow hi]
  induction p with
  | nil => simp [strip,ZeroCode.poly,H]
  | cons t p ih =>
    rcases t with ⟨v,i,j⟩
    have sum : H a ((v,i,j)::p) = T v i j + H a p := by simp [H,T]
    rw [sum,map_add,map_add]
    by_cases h : (i,j) = (0,0)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      change ZeroCode.poly a 2 (strip p) = _
      rw [ih]
      simp [T]
    · rw [hc v i j h, map_zero]
      have e : ZeroCode.poly a 2 (strip ((v,i,j)::p)) = T v i j + ZeroCode.poly a 2 (strip p) := by
        simp only [strip,List.foldr_cons,ite_eq_right h,ZeroCode.poly,List.map_cons,List.sum_cons,
          List.map_append,List.prod_append,letters,List.map_const',List.length_range,
          List.map_replicate,List.prod_replicate]
        simp [T,ZeroCode.val,ZeroCode.pol,FieldSysCommon.val,FieldSysCommon.pol,mul_assoc]
      rw [e,ih]
      ring

lemma flat_iff {l : A} (hl : minpoly ℚ a = pol l) (p : P) :
    flat l p = true ↔ (H a p).totalDegree = 0 := by
  rw [flat,ZeroCode.isZero_spec a l hl,strip_eq,sub_eq_zero,totalDegree_eq_zero_iff_eq_C]
  rfl

lemma unit_iff {l : A} (hl : minpoly ℚ a = pol l) (p : P) (hp : H a p ≠ 0) :
    flat l p = true ↔ IsUnit (H a p) := by
  rw [flat_iff a hl,isUnit_iff_totalDegree_of_isReduced]
  refine ⟨fun h => ⟨isUnit_iff_ne_zero.mpr ?_,h⟩,And.right⟩
  intro e
  apply hp
  rw [totalDegree_eq_zero_iff_eq_C.mp h,e,map_zero]

lemma noSplit {l : A} (hl : minpoly ℚ a = pol l) (p : P)
    (hp : H a p ≠ 0) (hn : flat l p ≠ true) (w : Table)
    (full : ∀ q r : MvPolynomial (Fin 2) K, ((q,r) ∈ w.map (fun t => (H a t.1,H a t.2)) ↔
      q*r = H a p ∧ ∃ m, q.coeff m = 1))
    (noneGood : ∀ t ∈ w, flat l t.1 = true ∨ flat l t.2 = true) :
    Irreducible (H a p) := by
  refine ⟨fun hu => hn ((unit_iff a hl p hp).mpr hu),?_⟩
  intro q r e
  obtain ⟨q',assoc,hm⟩ := FactorFinite.norm q (left_ne_zero_of_mul (e.symm.trans_ne hp))
  have uq := assoc.isUnit_iff
  obtain ⟨u,hu⟩ := assoc
  have prod : q' * (↑u * r) = H a p := by rw [← mul_assoc,hu,e]
  obtain ⟨t,ht,et⟩ := List.mem_map.mp ((full _ _).mpr ⟨prod,hm⟩)
  obtain ⟨eq₁,eq₂⟩ := Prod.mk.inj et
  have nz : H a t.1 * H a t.2 ≠ 0 := by rw [eq₁,eq₂,prod]; exact hp
  rcases noneGood t ht with h | h
  · have unit := (unit_iff a hl _ (left_ne_zero_of_mul nz)).mp h
    rw [eq₁] at unit
    exact Or.inl (uq.mp unit)
  · have unit := (unit_iff a hl _ (right_ne_zero_of_mul nz)).mp h
    rw [eq₂] at unit
    exact Or.inr (isUnit_of_mul_isUnit_right unit)

lemma choose_spec {l : A} (hl : minpoly ℚ a = pol l) (p : P) (hp : H a p ≠ 0)
    (w : Table) (full : ∀ q r : MvPolynomial (Fin 2) K,
      ((q,r) ∈ w.map (fun t => (H a t.1,H a t.2)) ↔ q*r = H a p ∧ ∃ m, q.coeff m = 1))
    (Z : P → Set (K × K)) (hz : ∀ p u, u ∈ Z p ↔ aeval ![u.1,u.2] (H a p) = 0) :
    (∀ q ∈ chooseStep (l,p) w, H a q ≠ 0 ∧ (q = p ∧ Irreducible (H a q) ∨
      (H a q).totalDegree < (H a p).totalDegree)) ∧
      Z p = ⋃ q ∈ (chooseStep (l,p) w).toFinset, Z q := by
  change (∀ q ∈ cond (flat l p) [] (w.foldr (prefer l) [p]), _) ∧ _
  by_cases hc : flat l p = true
  · have empty : Z p = ∅ := Set.eq_empty_of_forall_notMem fun u hu =>
      (((unit_iff a hl p hp).mp hc).map (aeval ![u.1,u.2])).ne_zero ((hz _ _).mp hu)
    simp [chooseStep,hc,empty]
  · have val : chooseStep (l,p) w = w.foldr (prefer l) [p] := by
      simp [chooseStep,Bool.eq_false_iff.mpr hc]
    rcases alternatives l p w with ⟨e,noneGood⟩ | ⟨t,ht,hx,hy,e⟩
    · have irr := noSplit a hl p hp hc w full noneGood
      simp [chooseStep,Bool.eq_false_iff.mpr hc,e,hp,irr]
    · have prod := ((full (H a t.1) (H a t.2)).mp
        (List.mem_map.mpr ⟨t,ht,rfl⟩)).1
      have nx := left_ne_zero_of_mul (prod.trans_ne hp)
      have ny := right_ne_zero_of_mul (prod.trans_ne hp)
      have dx : (H a t.1).totalDegree ≠ 0 := mt (flat_iff a hl t.1).mpr hx
      have dy : (H a t.2).totalDegree ≠ 0 := mt (flat_iff a hl t.2).mpr hy
      have deg : (H a p).totalDegree = (H a t.1).totalDegree + (H a t.2).totalDegree := by
        rw [← prod,totalDegree_mul_of_isDomain nx ny]
      have eq : Z p = Z t.1 ∪ Z t.2 := by
        ext u
        rw [hz,Set.mem_union,hz,hz,← prod,map_mul,mul_eq_zero]
      constructor
      · intro q hq
        rw [Bool.eq_false_iff.mpr hc,Bool.cond_false,e] at hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨nx,Or.inr (by omega)⟩
        · have h := List.mem_singleton.mp hq
          subst q
          exact ⟨ny,Or.inr (by omega)⟩
      · rw [val,e,eq]
        simp

end

theorem make : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let H := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let h : MvPolynomial (Fin 2) K := (p.map (fun t => MvPolynomial.C (val a t.1) * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum; h; let Abs := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (H a p));
    (∃ F : A × P →. List (P × P), Partrec F ∧ ∀ (K : Type) [Field K] [NumberField K]
      (a : K) (l : A), valid a l → ∀ p : P, H a p ≠ 0 → ∃ w ∈ F (l,p),
        ∀ q r : MvPolynomial (Fin 2) K, ((q,r) ∈ w.map (fun t => (H a t.1,H a t.2)) ↔
          q*r = H a p ∧ ∃ m, q.coeff m = 1)) →
    (∃ step : A × P →. List P, Partrec step ∧ ∀ (K : Type) [Field K] [NumberField K]
      (a : K) (l : A), valid a l → ∀ p : P, H a p ≠ 0 → ∃ w ∈ step (l,p),
        (∀ q ∈ w, H a q ≠ 0 ∧ (q = p ∧ Irreducible (H a q) ∨
          (H a q).totalDegree < (H a p).totalDegree)) ∧ Z a p = ⋃ q ∈ w.toFinset, Z a q)) := by
  classical
  intro A P pol valid val Z H Abs
  rintro ⟨F,cf,hf⟩
  refine ⟨step F,stepP cf,?_⟩
  intro K _ _ a l hl p hp
  obtain ⟨w,hw,full⟩ := hf K a l hl p hp
  refine ⟨chooseStep (l,p) w,Part.mem_map _ hw,?_⟩
  refine choose_spec a hl.1 p hp w full (Z a) ?_
  intro q u
  change (q.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0 ↔
    aeval ![u.1,u.2] (H a q) = 0
  simp [H,map_list_sum,List.map_map,Function.comp_def]
  rfl

end FactorStep

namespace FactorSystem
open ZeroCode (A N times)
open FactorCoeff (E grid pp row)
open MvPolynomial
noncomputable section
variable {L : Type} [Field L]

def conv (φ : N → L) (b : B) := pp (b.map (fun t => (φ t.1,t.2)))

lemma conv_append (φ : N → L) (b d : B) :
    conv φ (b ++ d) = conv φ b + conv φ d := by simp [conv,pp]
lemma conv_cons (φ : N → L) (t : N × E) (b : B) :
    conv φ (t::b) =
      C (φ t.1) * X 0 ^ t.2.1 * X 1 ^ t.2.2 + conv φ b := by simp [conv,pp]

variable (φ : N → L) (fm : ∀ x y, φ (times x y) = φ x * φ y)
    (fa : ∀ x y, φ (x ++ y) = φ x + φ y) (fz : φ [] = 0)

include fm in
lemma conv_prod (p q : B) : conv φ (prod p q) = conv φ p * conv φ q := by
  have single (t : N × E) : conv φ (q.map (fun u => (times t.1 u.1,plus t.2 u.2))) =
      C (φ t.1) * X 0 ^ t.2.1 * X 1 ^ t.2.2 * conv φ q := by
    induction q with
    | nil => simp [conv,pp]
    | cons u q ih =>
      rw [List.map_cons,conv_cons,conv_cons,ih]
      simp only [fm,plus,map_mul,pow_add]
      ring
  induction p with
  | nil => simp [prod,conv,pp]
  | cons t p ih =>
    change conv φ (q.map (fun u => (times t.1 u.1,plus t.2 u.2)) ++ prod p q) = _
    rw [conv_append,conv_cons,single,ih,add_mul]

include fm in
lemma conv_diff (neg : φ [([-1],[])] = -1) (n : ℕ) (p : P) :
    conv φ (diff n p) =
      conv φ (vars n 0) * conv φ (vars n (width n)) - conv φ (consts p) := by
  have aux (b : B) : conv φ (b.map fun t => (times [([-1],[])] t.1,t.2)) = -conv φ b := by
    induction b with
    | nil => simp [conv,pp]
    | cons t b ih =>
      rw [List.map_cons,conv_cons,conv_cons,ih]
      simp [fm,neg]
      ring
  rw [diff,conv_append,conv_prod φ fm,aux,sub_eq_add_neg]

include fa fz in
lemma collect_iff (b : B) : (∀ e ∈ b.map Prod.snd, φ (collect b e) = 0) ↔ conv φ b = 0 := by
  have aux (e : E) :
      φ (collect b e) =
      (((b.map (fun t => (φ t.1,t.2))).filter fun t => t.2 == e).map Prod.fst).sum := by
    induction b with
    | nil => simp [collect,fz]
    | cons t b ih =>
      by_cases h : t.2 = e <;> simp [collect,h,fa] at ih ⊢ <;> exact ih
  simp only [conv,FactorCoeff.zero_iff,List.map_map,Function.comp_def,aux]

include fm in
lemma norm_iff (n : ℕ) (one : φ [([1],[])] = 1) (v : Fin (width n) → L)
    (hv : ∀ i : Fin (width n), φ [([1],[i.val]),([-1],[])] = v i - 1) :
    φ (normal n) = 0 ↔ ∃ i, v i = 1 := by
  have aux (u : List ℕ) :
      φ (u.foldr (fun i acc => times [([1],[i]),([-1],[])] acc) [([1],[])]) = 0 ↔
        ∃ i ∈ u, φ [([1],[i]),([-1],[])] = 0 := by
    induction u with
    | nil => simp [one]
    | cons i u ih => simp [fm,mul_eq_zero,ih]
  unfold normal
  rw [aux]
  simp only [List.mem_range]
  constructor
  · rintro ⟨i,hi,h⟩
    exact ⟨⟨i,hi⟩,sub_eq_zero.mp ((hv ⟨i,hi⟩).symm.trans h)⟩
  · rintro ⟨i,hi⟩
    exact ⟨i.val,i.isLt,(hv i).trans (sub_eq_zero.mpr hi)⟩

theorem cleaned (m : ℕ) (p : N) : ∀ t ∈ clean m p, ∀ i ∈ t.2, i < m := by
  simp [clean]

variable {K : Type} [Field K] [NumberField K] (a : K)
lemma poly_clean (m : ℕ) (p : N) : ZeroCode.poly a m (clean m p) = ZeroCode.poly a m p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    by_cases h : ∀ i ∈ t.2, i < m
    · have e : clean m (t::p) = t::clean m p := by
        simp [clean,List.filter_cons]
        exact h
      rw [e]
      simp only [ZeroCode.poly,List.map_cons,List.sum_cons] at ih ⊢
      rw [ih]
    · have e : clean m (t::p) = clean m p := by simp [clean,List.filter_cons,h]
      rw [e, ih]
      push Not at h
      obtain ⟨i,hi,hn⟩ := h
      let sy := fun j => if t : j < m then (X (⟨j,t⟩ : Fin m) : MvPolynomial (Fin m) K) else 0
      have hz : (t.2.map sy).prod = 0 := by
        apply List.prod_eq_zero
        exact List.mem_map.mpr ⟨i,hi,by simp [sy,hn.not_gt]⟩
      simp only [ZeroCode.poly,List.map_cons,List.sum_cons]
      rw [hz,mul_zero,zero_add]

end
end FactorSystem

namespace FactorSystem
open ZeroCode (A N times poly val)
open FactorCoeff (E grid pp row)
open MvPolynomial
noncomputable section

abbrev idx (n : ℕ) := Fin (width n)
abbrev bothIx (n : ℕ) := Fin (width n + width n)
def fstIx (n : ℕ) (i : idx n) : bothIx n := ⟨i,by omega⟩
def sndIx (n : ℕ) (i : idx n) : bothIx n := ⟨width n + i,by omega⟩
variable {L : Type} [Field L] {K : Type} [Field K] [NumberField K]
def H (a : K) (p : P) := pp (p.map (fun t => (val a t.1,t.2)))
def coords (n : ℕ) (u : bothIx n → L) :=
  (row n (u ∘ fstIx n), row n (u ∘ sndIx n))

theorem coord_inj (n : ℕ) : Function.Injective (coords (L := L) n) := by
  intro x y h
  have h1 := FactorCoeff.row_injective n (congrArg Prod.fst h)
  have h2 := FactorCoeff.row_injective n (congrArg Prod.snd h)
  funext i
  by_cases hi : i.val < width n
  · exact congrFun h1 ⟨i.val,hi⟩
  · let j : idx n := ⟨i.val-width n, by omega⟩
    have eq : i = sndIx n j := Fin.ext (by simp [sndIx,j,Nat.add_sub_of_le (not_lt.mp hi)])
    rw [eq]; exact congrFun h2 j

def phi (a : K) (n : ℕ) (e : MvPolynomial (bothIx n) K →+* L) (q : N) :=
  e (poly a (width n+width n) q)

variable (a : K) (n : ℕ) (e : MvPolynomial (bothIx n) K →+* L)
lemma phi_mul (p q : N) :
    phi a n e (times p q) = phi a n e p * phi a n e q := by
  rw [phi,phi,phi,ZeroCode.poly_times,map_mul]
lemma phi_add (p q : N) :
    phi a n e (p ++ q) = phi a n e p + phi a n e q := by simp [phi,poly]
lemma phi_nil : phi a n e [] = 0 := by simp [phi,poly]
lemma phi_var (i : bothIx n) : phi a n e [([1],[i.val])] = e (X i) := by
  simp [phi,poly,val,ZeroCode.pol,i.isLt]

lemma poly_row (o : ℕ) (f : idx n → bothIx n)
    (hf : ∀ i, (f i).val = o + i.val) :
    conv (phi a n e) (vars n o) = row n (fun i => e (X (f i))) := by
  unfold conv row vars
  congr 1
  apply List.ext_getElem
  · simp
  intro i h1 h2
  have hi : i < width n := by simpa [width] using h2
  have ev := phi_var a n e (f ⟨i,hi⟩)
  rw [hf] at ev
  simp only [List.getElem_map,List.getElem_zipIdx,List.getElem_ofFn,List.get_eq_getElem]
  simp [ev]
  rfl

lemma const_eq (p : P) : conv (phi a n e) (consts p) =
    MvPolynomial.map (e.comp C) (H a p) := by
  simp [conv,consts,H,pp,phi,poly,map_list_sum,List.map_map,Function.comp_def]

def spec (n : ℕ) (p : MvPolynomial (Fin 2) L) (v : bothIx n → L) :=
  (coords n v).1 * (coords n v).2 = p ∧ ∃ m, (coords n v).1.coeff m = 1

theorem system_spec (p : P) :
    (∀ q ∈ system n p, phi a n e q = 0) ↔
    spec n (MvPolynomial.map (e.comp C) (H a p)) (fun i => e (X i)) := by
  have cleanE (q : N) : phi a n e (clean (width n + width n) q) = phi a n e q := by
    rw [phi,poly_clean]; rfl
  have neg : phi a n e [([-1],[])] = -1 := by simp [phi,poly,val,ZeroCode.pol]
  have one : phi a n e [([1],[])] = 1 := by simp [phi,poly,val,ZeroCode.pol]
  have hv (i : idx n) :
      phi a n e [([1],[i.val]),([-1],[])] = e (X (fstIx n i)) - 1 := by
    exact (phi_add a n e [([1],[i.val])] [([-1],[])]).trans (by
      rw [neg,← sub_eq_add_neg]; exact congrArg (· - 1) (phi_var a n e (fstIx n i)))
  have co := collect_iff _ (phi_add a n e) (phi_nil a n e) (diff n p)
  simp only [List.forall_mem_map] at co
  simp only [system,List.forall_mem_map,cleanE,raw,List.forall_mem_cons]
  rw [norm_iff (phi a n e) (phi_mul a n e) n one (fun i => e (X (fstIx n i))) hv,
    co,conv_diff _ (phi_mul a n e) neg,
    const_eq,poly_row a n e 0 (fstIx n) (by simp [fstIx]),
    poly_row a n e (width n) (sndIx n) (fun i => rfl),sub_eq_zero]
  unfold spec coords
  rw [FactorCoeff.row_unit]
  exact and_comm
end
end FactorSystem


namespace FactorSystem
open ZeroCode (A N times poly val)
open FactorCoeff (E grid pp row)
open MvPolynomial
noncomputable section
variable {K : Type} [Field K] [NumberField K] (a : K) (n : ℕ) (p : P)

lemma system_dim (hp : H a p ≠ 0) :
    let L := AlgebraicClosure K
    let J := Ideal.span ((MvPolynomial.map (algebraMap K L) ∘ poly a (width n + width n)) ''
      ((system n p).toFinset : Set N))
    ringKrullDim (MvPolynomial (bothIx n) L ⧸ J) ≤ 0 := by
  let L := AlgebraicClosure K
  let j := algebraMap K L
  have hn : MvPolynomial.map j (H a p) ≠ 0 := fun h =>
    hp (MvPolynomial.map_injective j j.injective (h.trans (map_zero _).symm))
  apply FactorDim.zero
  refine Set.Finite.of_injOn (f := coords n) ?_ (coord_inj n).injOn
    (FactorFinite.pairs _ hn)
  intro u hu
  let e := (eval u).comp (MvPolynomial.map j)
  have he : e.comp C = j := by ext x; simp [e]
  have hx : (fun i => e (X i)) = u := by ext i; simp [e]
  change spec n (MvPolynomial.map j (H a p)) u
  have t : ∀ q ∈ system n p, phi a n e q = 0 :=
    fun q hq => hu _ ⟨q,List.mem_toFinset.mpr hq,rfl⟩
  simpa only [he,hx] using (system_spec a n e p).mp t

lemma system_eval (u : bothIx n → K) :
    (∀ f ∈ system n p, eval u (poly a (width n + width n) f) = 0) ↔
    spec n (H a p) u := by
  have he : (eval u).comp C = RingHom.id K := by ext x; simp
  have hx : (fun i => eval u (X i)) = u := by ext i; simp
  simpa only [he,hx,MvPolynomial.map_id,RingHom.id_apply,phi] using
    (system_spec a n (eval u) p)

theorem degreeBound : (H a p).totalDegree ≤ deg p := by
  induction p with
  | nil => simp [H,pp,deg]
  | cons t p ih =>
    change (C (val a t.1) * X (0 : Fin 2)^t.2.1 * X 1^t.2.2 + H a p).totalDegree ≤
      (t.2.1+t.2.2) + deg p
    apply (totalDegree_add _ _).trans
    apply max_le _ (ih.trans (Nat.le_add_left _ _))
    refine le_trans ?_ (Nat.le_add_right _ _)
    refine (totalDegree_mul _ _).trans (add_le_add ?_ (totalDegree_X_pow _ _).le)
    refine (totalDegree_mul _ _).trans ?_
    simp [totalDegree_X_pow]

lemma realizable (hp : H a p ≠ 0) (q r : MvPolynomial (Fin 2) K)
    (h : q*r = H a p) :
    ∃ u : bothIx (deg p) → K, coords (deg p) u = (q,r) := by
  have nz : q*r ≠ 0 := h.symm ▸ hp
  have bound := degreeBound a p
  rw [← h,totalDegree_mul_of_isDomain (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz)] at bound
  obtain ⟨x,hx⟩ := FactorCoeff.row_onto (deg p) q (by omega)
  obtain ⟨y,hy⟩ := FactorCoeff.row_onto (deg p) r (by omega)
  let u := Fin.append x y
  have e1 : u ∘ fstIx (deg p) = x := by
    funext i
    exact Fin.append_left x y i
  have e2 : u ∘ sndIx (deg p) = y := by
    funext i
    exact Fin.append_right x y i
  exact ⟨u,Prod.ext ((congrArg (row (deg p)) e1).trans hx) ((congrArg (row (deg p)) e2).trans hy)⟩

theorem extract_ok (w : List A) (u : bothIx n → K)
    (hw : w.map (val a) = List.ofFn u) (o : ℕ) (f : idx n → bothIx n)
    (hf : ∀ i, (f i).val = o+i.val) :
    H a (extract n o w) = row n (u ∘ f) := by
  unfold H extract row
  congr 1
  apply List.ext_getElem
  · simp
  intro i _ h
  have hi : i < width n := by simpa [width] using h
  have aux (j : bothIx n) : val a (w.getD j.val []) = u j := by
    rw [← w.getD_map [] (n := j.val) (val a),hw]
    simp [List.getD_eq_getElem?_getD,j.isLt]
  have ev := aux (f ⟨i,hi⟩)
  rw [hf] at ev
  simp only [List.getElem_map,List.getElem_zipIdx,List.getElem_ofFn,List.get_eq_getElem]
  exact Prod.ext ev rfl

end
end FactorSystem

namespace FactorSystem
open ZeroCode (A N times poly val)
open FieldSysCommon (mapC)
open Computable MvPolynomial
noncomputable section

abbrev Solver := A × ℕ × List N →. List (List A)
def ask (u : A × P) :=
  let n := deg u.2
  (u.1,width n + width n,system n u.2)
def make (f : Solver) (u : A × P) :=
  (f (ask u)).map fun w => w.map (output (deg u.2))
theorem makeP {f : Solver} (cf : Partrec f) : Partrec (make f) := by
  have cd : Computable (fun u : A × P => deg u.2) := degC.comp snd
  have cw := widthC.comp cd
  have ca : Computable ask :=
    fst.pair ((Primrec.nat_add.to_comp.comp cw cw).pair (systemC.comp cd snd))
  have post : Computable₂ (fun u : A × P => fun w : List (List A) => w.map (output (deg u.2))) :=
    (mapC snd (outputC.comp (cd.comp (fst.comp fst)) snd).to₂).to₂
  exact (cf.comp ca).map post

variable {K : Type} [Field K] [NumberField K] (a : K) (n : ℕ)
theorem out (t : List A) (u : bothIx n → K) (ht : t.map (val a) = List.ofFn u) :
    (H a (output n t).1,H a (output n t).2) = coords n u :=
  Prod.ext (extract_ok a n t u ht 0 (fstIx n) (by simp [fstIx]))
    (extract_ok a n t u ht (width n) (sndIx n) (fun i => rfl))

theorem H_eq (p : P) :
    H a p = (p.map (fun t => C (val a t.1) * X (0 : Fin 2) ^ t.2.1 * X 1 ^ t.2.2)).sum := by
  simp [H,FactorCoeff.pp,List.map_map,Function.comp_def]

theorem correct (p : P) (hp : H a p ≠ 0) (w : List (List A))
    (hw : ∀ y : List K, y ∈ w.map (List.map (val a)) ↔ ∃ u : bothIx (deg p) → K,
      y = List.ofFn u ∧ ∀ f ∈ system (deg p) p,
       eval u (poly a (width (deg p) + width (deg p)) f) = 0)
    (q r : MvPolynomial (Fin 2) K) :
    (q,r) ∈ (w.map (output (deg p))).map (fun t => (H a t.1,H a t.2)) ↔
      q*r = H a p ∧ ∃ m, q.coeff m = 1 := by
  constructor
  · intro h
    obtain ⟨v,hv,h⟩ := List.mem_map.mp h
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hv
    obtain ⟨u,he,hu⟩ := (hw _).mp (List.mem_map_of_mem (f := List.map (val a)) ht)
    have e := (out a (deg p) t u he).symm.trans h
    have z := (system_eval a (deg p) p u).mp hu
    unfold spec at z
    rw [e] at z
    exact z
  · intro h
    obtain ⟨u,hu⟩ := realizable a p hp q r h.1
    have he : spec (deg p) (H a p) u := by unfold spec; rw [hu];exact h
    have ht := (hw (List.ofFn u)).mpr ⟨u,rfl,(system_eval a (deg p) p u).mpr he⟩
    obtain ⟨t,ht,he'⟩ := List.mem_map.mp ht
    exact List.mem_map.mpr ⟨output (deg p) t,List.mem_map_of_mem ht,(out a _ t u he').trans hu⟩

end
end FactorSystem

open FactorSystem
set_option maxHeartbeats 600000 in
theorem Conjectures.CenterManuscripts.FieldFactorLoci : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let H := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let h : MvPolynomial (Fin 2) K := (p.map (fun t => MvPolynomial.C (val a t.1) * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum; h; let Abs := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (H a p)); ∃ F : A × P →. List P, Partrec F ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, H a p ≠ 0 → ∃ w ∈ F (l,p), (∀ q ∈ w, Irreducible (H a q)) ∧ Z a p = ⋃ q ∈ w.toFinset, Z a q) := by
  classical
  apply FactorRepeat.finish
  apply FactorStep.make
  obtain ⟨f,cf,ok⟩ := Conjectures.CenterManuscripts.FieldZeroDimensionalList
  refine ⟨make f,makeP cf,?_⟩
  intro K _ _ a l hv p hp
  have hn : H a p ≠ 0 := by rw [H_eq];exact hp
  let n := deg p
  have legal : ∀ g ∈ system n p, ∀ t ∈ g, ∀ i ∈ t.2, i < width n + width n := by
    intro g hg
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hg
    exact cleaned _ _
  obtain ⟨w,hw,_,he⟩ := ok K a l hv _ _ legal (system_dim a n p hn)
  have sol (y : List K) : y ∈ w.map (List.map (ZeroCode.val a)) ↔
      ∃ u : bothIx n → K, y = List.ofFn u ∧ ∀ g ∈ system n p,
        MvPolynomial.eval u (ZeroCode.poly a (width n + width n) g) = 0 := by
    have h := Set.ext_iff.mp he y
    rw [Finset.mem_coe,List.mem_toFinset] at h
    exact h
  refine ⟨w.map (output n),Part.mem_map (List.map (output n)) hw,?_⟩
  intro q r
  have z := correct a p hn w sol q r
  simp only [H_eq] at z
  exact z
