import Mathlib
import Conjectures.CenterManuscripts.SubringNormalizationTest

/- ReducedRingResidues. Taoyu Zhu, Hilbert's Tenth Problem in Two Variables,
   Number Fields and Finitely Generated Subrings, §7, manuscript 53bd725dcc.
   The finite search below works with tuples represented by one shared
   integer expression. Its transitions are addition and multiplication by a
   generator. This suffices by polynomial induction.

   Verified sources in CGandGameEngineLearner/goldbach-proofs, tree
   e1666a0fa40075b3ff0e57d7004d02c622e7deff, Conjectures.CenterManuscripts:
   * SubringNormalizationTest, @2414912497, 0782963ab4ce4615bd055de47fa9f12b06fb553f,
     for normalization membership on one component.
   * FieldSystemVerification, @wuumark, 1861f699cf58179e5f494fd16e7a66283ef4f31a,
     for arithmetic in the power basis and computable list folds.
   * QuotientCover, RepTest and ResidueCode below are excerpts from our
     SubringResidueAlgorithm, @rrnadesuwa, e2b5559d6a0ae30a48ddf867a20d8cee1d4a1e43.
     Here they use FieldSystemVerification in place of the overlapping
     FieldSystemWitness of @wuumark, 49647f555cd1fb025c9cbbbe8e46ea02055a751c.
-/
namespace Joint25

/- Taoyu Zhu, Hilbert's Tenth Problem in Two Variables: Number Fields and
   Finitely Generated Subrings, §7, 53bd725dcc, paper/sections/subrings.tex.
   Abstract covering step for SubringResidueAlgorithm.

   The subgroup need not be finitely generated. Lift any proposed finite
   collection of distinct classes to a finitely generated lattice and use
   Michael Stoll's AddSubgroup.index_range_nsmul (Mathlib.GroupTheory.IndexNSmul)
   and Oliver Nash's Submodule.finrank_span_eq_finrank_span
   (Mathlib.LinearAlgebra.Span.TensorProduct) there. -/

namespace QuotientCover

variable {K : Type} [Field K] [NumberField K]

theorem finite_mod (A : Submodule ℤ K) (c : ℕ) (hc : 0 < c) :
    Finite (A ⧸ (nsmulAddMonoidHom (α := A) c).range) := by
  classical
  let H := (nsmulAddMonoidHom (α := A) c).range
  let B := c ^ Module.finrank ℚ K
  by_contra h
  let : Infinite (A ⧸ H) := ⟨h⟩
  let j : Fin (B+1) ↪ (A ⧸ H) := Fin.valEmbedding.trans (Infinite.natEmbedding _)
  choose f hf using fun i => QuotientAddGroup.mk'_surjective H (j i)
  let s := Set.range (fun i => (f i : K))
  let M := Submodule.span ℤ s
  have hM : M ≤ A := by
    apply Submodule.span_le.mpr
    rintro x ⟨i,rfl⟩
    exact (f i).property
  let : Module.Finite ℤ (Submodule.span ℤ s) :=
    Module.Finite.span_of_finite _ (Set.finite_range _)
  have rank : Module.finrank ℤ M ≤ Module.finrank ℚ K := by
    unfold M
    rw [← Submodule.finrank_span_eq_finrank_span ℤ ℚ]
    exact Submodule.finrank_le _
  let J := (nsmulAddMonoidHom (α := M) c).range
  have size : Nat.card (M ⧸ J) = c ^ Module.finrank ℤ M := by
    rw [← AddSubgroup.index_eq_card]
    exact AddSubgroup.index_range_nsmul M c
  let : Finite (M ⧸ J) := Nat.finite_of_card_ne_zero (size.trans_ne (pow_ne_zero _ hc.ne'))
  let v : Fin (B+1) → M := fun i =>
    ⟨(f i : K),Submodule.subset_span (Set.mem_range_self i)⟩
  have inject : Function.Injective (fun i => (v i : M ⧸ J)) := by
    intro i k e
    obtain ⟨z,hz⟩ := QuotientAddGroup.eq_iff_sub_mem.mp e
    change c • z = v i - v k at hz
    apply j.injective
    rw [← hf i, ← hf k]
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    refine ⟨Submodule.inclusion hM z, ?_⟩
    change c • Submodule.inclusion hM z = f i - f k
    rw [← map_nsmul, hz, map_sub]
    rfl
  have bound := Nat.card_le_card_of_injective _ inject
  rw [Nat.card_fin,size] at bound
  exact Nat.not_succ_le_self B (bound.trans (pow_le_pow_right₀ hc rank))

end QuotientCover

namespace QuotientCover

variable {K : Type} [Field K]

abbrev base (s : Set K) := Algebra.adjoin ℤ s

abbrev normRing (s : Set K) := Algebra.adjoin ℤ (s ∪ {x : K | IsIntegral ℤ x})

def equivC (s : Set K) (c : ℕ) (x y : K) : Prop :=
  ∃ z ∈ normRing s, x = y + (c : K) * z

theorem equivC_refl {s : Set K} {c : ℕ} (x : K) : equivC s c x x :=
  ⟨0,zero_mem _,by simp⟩

theorem equivC_symm {s : Set K} {c : ℕ} {x y : K}
    (h : equivC s c x y) : equivC s c y x := by
  obtain ⟨t,ht,rfl⟩ := h
  exact ⟨-t,neg_mem ht,by ring⟩

theorem equivC_trans {s : Set K} {c : ℕ} {x y z : K}
    (hxy : equivC s c x y) (hyz : equivC s c y z) : equivC s c x z := by
  obtain ⟨u,hu,rfl⟩ := hxy
  obtain ⟨v,hv,rfl⟩ := hyz
  exact ⟨u+v,add_mem hu hv,by ring⟩

end QuotientCover

/- Quantification on finite lists and unbounded search. The list traversal
is adapted from our local SubringMembershipFromResidues solution. For full
search we adapt @wuumark's FieldSysCommon.search (FieldSystemWitness) to
predicates guaranteed to terminate on the inputs in question. -/
namespace RepTest
open Computable
noncomputable section

def reflectsP (v : Part Bool) (P : Prop) := ∃ b ∈ v, b = true ↔ P

section Walk
variable {U : Type} [Primcodable U]

def walk (test : U → ℕ →. Bool) (u : U) (n : ℕ) : Part Bool :=
  Nat.rec (motive := fun _ => Part Bool) (Part.some false)
    (fun i r => r.bind fun b => (test u i).map (fun d => b || d)) n

theorem walkP {test : U → ℕ →. Bool} (ht : Partrec₂ test)
    {len : U → ℕ} (hl : Computable len) :
    Partrec (fun u => walk test u (len u)) := by
  have step : Partrec₂ (fun u : U => fun v : ℕ × Bool =>
      (test u v.1).map (fun d => v.2 || d)) :=
    ((ht.comp fst (fst.comp snd)).map
      (Primrec.or.to_comp.comp (snd.comp (snd.comp fst)) snd).to₂).to₂
  exact Partrec.nat_rec hl (Partrec.const' (Part.some false)) step

omit [Primcodable U] in
theorem walk_ok (test : U → ℕ →. Bool) (u : U) (n : ℕ) (Q : ℕ → Prop)
    (h : ∀ i < n, ∃ b ∈ test u i, (b = true ↔ Q i)) :
    ∃ b ∈ walk test u n, (b = true ↔ ∃ i < n, Q i) := by
  induction n with
  | zero => exact ⟨false, Part.mem_some _, by simp⟩
  | succ n ih =>
    obtain ⟨b,hb,he⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨d,hd,hf⟩ := h n (by omega)
    refine ⟨b || d, Part.mem_bind_iff.mpr ⟨b, hb, (Part.mem_map_iff _).mpr ⟨d, hd, rfl⟩⟩, ?_⟩
    rw [Bool.or_eq_true, he, hf]
    constructor
    · rintro (⟨i,hi,hq⟩ | hq)
      · exact ⟨i, by omega, hq⟩
      · exact ⟨n, by omega, hq⟩
    · rintro ⟨i,hi,hq⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
      · exact Or.inl ⟨i,hlt,hq⟩
      · exact Or.inr hq


variable {V : Type} [Primcodable V] [Inhabited V]
def existsL (xs : U → List V) (f : U × V →. Bool) (t : U) : Part Bool :=
  walk (fun u i => f (u,(xs u).getD i default)) t (xs t).length

theorem existsP {xs : U → List V} {f : U × V →. Bool}
    (cx : Computable xs) (cf : Partrec f) : Partrec (existsL xs f) :=
  walkP (cf.comp (fst.pair ((Primrec.list_getD default).to_comp.comp
    (cx.comp fst) snd))).to₂ (list_length.comp cx)

omit [Primcodable U] [Primcodable V] in
theorem exists_ok {xs : U → List V} {f : U × V →. Bool} {u : U} {P : V → Prop}
    (h : ∀ x ∈ xs u, reflectsP (f (u,x)) (P x)) :
    reflectsP (existsL xs f u) (∃ x ∈ xs u, P x) := by
  obtain ⟨b,hb,he⟩ := walk_ok (fun v i => f (v,(xs v).getD i default)) u (xs u).length
    (fun i => P ((xs u).getD i default)) (fun i hi => h _ (by simp [hi]))
  refine ⟨b,hb,he.trans ?_⟩
  constructor
  · rintro ⟨i,hi,he⟩
    exact ⟨_,by simp [hi],he⟩
  · rintro ⟨x,hx,he⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
    exact ⟨i,hi,by simpa [hi]⟩

def neg (f : U →. Bool) (u : U) : Part Bool := (f u).map (!·)
def both (f g : U →. Bool) (u : U) : Part Bool :=
  (f u).bind fun b => (g u).map fun c => b && c
def allL (xs : U → List V) (f : U × V →. Bool) := neg (existsL xs (neg f))

theorem negP {f : U →. Bool} (cf : Partrec f) : Partrec (neg f) :=
  cf.map (Primrec.not.to_comp.comp snd).to₂
theorem bothP {f g : U →. Bool} (cf : Partrec f) (cg : Partrec g) : Partrec (both f g) :=
  cf.bind ((cg.comp fst).map
    (Primrec.and.to_comp.comp (snd.comp fst) snd).to₂).to₂
theorem allP {xs : U → List V} {f : U × V →. Bool}
    (cx : Computable xs) (cf : Partrec f) : Partrec (allL xs f) :=
  negP (existsP cx (negP cf))

omit [Primcodable U] in
theorem neg_ok {f : U →. Bool} {u : U} {P : Prop}
    (h : reflectsP (f u) P) : reflectsP (neg f u) (¬P) := by
  obtain ⟨b,hb,he⟩ := h
  exact ⟨!b,Part.mem_map _ hb,by simp [← he]⟩
omit [Primcodable U] in
theorem both_ok {f g : U →. Bool} {u : U} {P Q : Prop}
    (h : reflectsP (f u) P) (k : reflectsP (g u) Q) : reflectsP (both f g u) (P ∧ Q) := by
  obtain ⟨b,hb,he⟩ := h
  obtain ⟨c,hc,hf⟩ := k
  exact ⟨b && c,Part.mem_bind_iff.mpr ⟨b,hb,Part.mem_map _ hc⟩,by simp [he,hf]⟩
omit [Primcodable U] [Primcodable V] in
theorem all_ok {xs : U → List V} {f : U × V →. Bool} {u : U} {P : V → Prop}
    (h : ∀ x ∈ xs u, reflectsP (f (u,x)) (P x)) :
    reflectsP (allL xs f u) (∀ x ∈ xs u, P x) := by
  classical
  rw [show (∀ x ∈ xs u, P x) ↔ ¬ ∃ x ∈ xs u, ¬ P x by simp]
  exact neg_ok (exists_ok fun x hx => neg_ok (h x hx))

theorem findP {test : U × V →. Bool} (ct : Partrec test) :
    ∃ s : U →. V, Partrec s ∧ ∀ u (P : V → Prop),
      (∀ v, reflectsP (test (u,v)) (P v)) → (∃ v, P v) → ∃ v ∈ s u, P v := by
  let d := fun n => (Encodable.decode (α := V) n).getD default
  have cd : Computable d := (Primrec.option_getD_default.comp Primrec.decode).to_comp
  let p := fun u n => test (u,d n)
  have cp : Partrec₂ p := (ct.comp (fst.pair (cd.comp snd))).to₂
  refine ⟨fun u => (Nat.rfind (p u)).map d,(Partrec.rfind cp).map (cd.comp snd).to₂,?_⟩
  rintro u P h ⟨v,hv⟩
  have hd : (Nat.rfind (p u)).Dom := by
    refine Nat.rfind_dom.mpr ⟨Encodable.encode v,?_,?_⟩
    · obtain ⟨b,hb,he⟩ := h v
      simpa [p,d,he.mpr hv] using hb
    · intro m _
      obtain ⟨b,hb,_⟩ := h (d m)
      exact hb.fst
  obtain ⟨n,hn⟩ := Part.dom_iff_mem.mp hd
  obtain ⟨b,hb,he⟩ := h (d n)
  exact ⟨d n,Part.mem_map d hn,he.mp (Part.mem_unique hb (Nat.rfind_spec hn))⟩
end Walk
end
end RepTest

namespace ResidueCode

open FieldSysCommon Computable
abbrev Term := ℤ × List ℕ
abbrev Expr := List Term
abbrev Gen := List A

def legal (n : ℕ) (w : Expr) := ∀ t ∈ w, ∀ i ∈ t.2, i < n


variable {K : Type} [Field K]

def mon (s : List K) (t : Term) : K :=
  (t.1 : K) * (t.2.map (fun i => s.getD i 0)).prod

def eval (s : List K) (w : Expr) := (w.map (mon s)).sum

noncomputable section

def product (s : Gen) (is : List ℕ) : A :=
  is.foldr (fun i r => mulA (s.getD i []) r) [1]

def encodeMon (s : Gen) (t : Term) : A := mulA [t.1] (product s t.2)

def compile (s : Gen) (w : Expr) : A :=
  w.foldr (fun t r => addA (encodeMon s t) r) []

def within (s : Gen) (w : Expr) : Bool :=
  w.all (fun t => t.2.all (fun i => decide (i < s.length)))

theorem productC : Computable₂ product := by
  have step : Computable₂ (fun (z : Gen × List ℕ) (p : ℕ × A) =>
      mulA (z.1.getD p.1 []) p.2) :=
    (mulAC.comp ((Primrec.list_getD []).to_comp.comp (fst.comp fst) (fst.comp snd))
      (snd.comp snd)).to₂
  exact (foldC snd (const [1]) step).to₂

theorem encodeMonC : Computable₂ encodeMon := by
  have cast : Computable (fun z : ℤ => (z : ℚ)) := by
    refine (primrec_mkRatSafe.to_comp.comp (Computable.id.pair (const 1))).of_eq ?_
    intro z
    change mkRatSafe (z,1) = (z : ℚ)
    rw [mkRatSafe_eq_div (p := (z,1)) (by simp)]
    simp
  exact (mulAC.comp (list_cons.comp (cast.comp (fst.comp snd)) (const []))
    (productC.comp fst (snd.comp snd))).to₂

theorem compileC : Computable₂ compile := by
  have step : Computable₂ (fun (z : Gen × Expr) (p : Term × A) =>
      addA (encodeMon z.1 p.1) p.2) :=
    (addAC.comp (encodeMonC.comp (fst.comp fst) (fst.comp snd)) (snd.comp snd)).to₂
  exact (foldC snd (const []) step).to₂

theorem withinC : Computable₂ within := by
  have scan : Computable₂ (fun (z : Gen × Expr) (t : Term) =>
      t.2.all (fun i => decide (i < z.1.length))) := by
    have point : Computable₂ (fun (z : (Gen × Expr) × Term) (i : ℕ) =>
        decide (i < z.1.1.length)) :=
      (Primrec.nat_lt.decide.to_comp.comp snd
        (list_length.comp (fst.comp (fst.comp fst)))).to₂
    exact (allC (snd.comp snd) point).to₂
  exact (allC snd scan).to₂

variable [NumberField K] (a : K)

theorem product_spec (s : Gen) (is : List ℕ) :
    val a (product s is) = (is.map (fun i => (s.map (val a)).getD i 0)).prod := by
  induction is with
  | nil => simp [product, val, pol]
  | cons i is ih =>
    change val a (mulA (s.getD i []) (product s is)) = _
    have get : (s.map (val a)).getD i 0 = val a (s.getD i []) := by
      simpa only [show val a [] = 0 by simp [val,pol]] using s.getD_map [] (n := i) (val a)
    rw [val_mulA, ih, List.map_cons, List.prod_cons, get]

theorem compile_spec (s : Gen) (w : Expr) : val a (compile s w) = eval (s.map (val a)) w := by
  induction w with
  | nil => simp [compile,val,pol,eval]
  | cons t w ih =>
    change val a (addA (mulA [t.1] (product s t.2)) (compile s w)) =
      mon (s.map (val a)) t + eval (s.map (val a)) w
    rw [val_addA, val_mulA, product_spec, ih]
    have coeff : val a [(t.1 : ℚ)] = (t.1 : K) := by simp [val,pol]
    rw [coeff]
    rfl

end



noncomputable section
def quotient (x y : A) (c : ℕ) : A :=
  mulA [mkRatSafe (1,c)] (addA x (mulA [-1] y))


theorem quotientC : Computable (fun u : A × A × ℕ => quotient u.1 u.2.1 u.2.2) :=
  mulAC.comp (list_cons.comp (primrec_mkRatSafe.to_comp.comp
    ((const 1).pair (snd.comp snd))) (const []))
    (addAC.comp fst (mulAC.comp (const [-1]) (fst.comp snd)))


variable [NumberField K] (a : K)
theorem val_one (z : ℚ) : val a [z] = algebraMap ℚ K z := by
  rw [val_cons]
  simp [val, pol]


theorem val_quotient (x y : A) {c : ℕ} (hc : 0 < c) :
    val a (quotient x y c) = (val a x - val a y) / (c : K) := by
  rw [quotient, val_mulA, val_addA, val_mulA, val_one, val_one,
    mkRatSafe_eq_div (p := (1,c)) (by simp [hc])]
  simp [div_eq_mul_inv, sub_eq_add_neg, mul_comm]


theorem normalize_iff (W : Set K) (x r : K) {c : ℕ} (hc : 0 < c) :
    (x - r) / (c : K) ∈ W ↔ ∃ z ∈ W, x = r + (c : K) * z := by
  have hn : (c : K) ≠ 0 := by exact_mod_cast hc.ne'
  constructor
  · intro h
    exact ⟨_,h,by rw [mul_div_cancel₀ _ hn]; ring⟩
  · rintro ⟨z,hz,rfl⟩
    rwa [add_sub_cancel_left, mul_div_cancel_left₀ _ hn]


theorem uniqueP : Primrec (fun l : List Expr => l.dedup) := by
    have mem : PrimrecPred (fun z : Expr × List Expr => z.1 ∈ z.2) :=
      (Primrec.eq.exists_mem_list.comp Primrec.snd Primrec.fst).of_eq (by simp)
    have insertP : Primrec (fun z : Expr × List Expr =>
        if z.1 ∈ z.2 then z.2 else z.1 :: z.2) :=
      Primrec.ite mem Primrec.snd (Primrec.list_cons.comp Primrec.fst Primrec.snd)
    refine (Primrec.list_foldr Primrec.id (Primrec.const ([] : List Expr))
      (insertP.comp Primrec.snd).to₂).of_eq ?_
    intro l
    change l.foldr (fun x (v : List Expr) => if x ∈ v then v else x :: v) [] = l.dedup
    induction l with
    | nil => rfl
    | cons x l ih =>
      simp only [List.foldr_cons, ih, List.dedup_cons']
      by_cases hm : x ∈ l.dedup <;> simp only [hm, ite_true, ite_false]

omit [NumberField K] in
theorem eval_mem [DecidableEq K] (s : List K) (w : Expr) :
    eval s w ∈ Algebra.adjoin ℤ (s.toFinset : Set K) := by
  let R := Algebra.adjoin ℤ (s.toFinset : Set K)
  have elem (i : ℕ) : s.getD i 0 ∈ R := by
    by_cases h : i < s.length
    · apply Algebra.subset_adjoin
      simp [h]
    · simp [h]
  have prod (is : List ℕ) : (is.map (fun i => s.getD i 0)).prod ∈ R := by
    induction is with
    | nil => exact R.one_mem
    | cons i is ih => exact R.mul_mem (elem i) ih
  induction w with
  | nil => exact R.zero_mem
  | cons t w ih => exact R.add_mem (R.mul_mem (R.intCast_mem t.1) (prod t.2)) ih
end
end ResidueCode

/- Joint search. The verifier never selects representatives independently
   for the components. Each row is evaluated against all of them. -/
open FieldSysCommon ResidueCode RepTest QuotientCover Computable
open scoped Classical
noncomputable section

abbrev W := List (A × Gen)
abbrev Oracle := A × Gen × A →. Bool
abbrev Input := ℕ × W × ℕ
abbrev Job := Input × List Expr
abbrev Query := Input × Expr × Expr

def shift (t : Expr) (i : ℕ) : Expr := t.map fun z => (z.1,z.2 ++ [i])

def probes (n : ℕ) (w : List Expr) : List Expr :=
  [] :: [(1,[])] :: [(-1,[])] ::
    w.flatMap fun t => w.map (t ++ ·) ++ (List.range n).map (shift t)

theorem probes_spec (n : ℕ) (w : List Expr) (P : Expr → Prop) :
    (∀ u ∈ probes n w, P u) ↔
    P [] ∧ P [(1,[])] ∧ P [(-1,[])] ∧
      ∀ t ∈ w, (∀ u ∈ w, P (t ++ u)) ∧ (∀ i < n, P (shift t i)) := by
  simp only [probes, List.forall_mem_cons, List.forall_mem_flatMap, List.forall_mem_append,
    List.forall_mem_map, List.mem_range]

theorem probesC : Computable₂ probes := by
  open Primrec in
    have shiftP : Primrec₂ shift :=
      (Primrec.list_map Primrec.fst
        ((Primrec.fst.comp Primrec.snd).pair (Primrec.list_append.comp
          (Primrec.snd.comp Primrec.snd)
          (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) (Primrec.const [])))).to₂).to₂
    have rows : Primrec₂ (fun d : ℕ × List Expr => fun t : Expr =>
        d.2.map (t ++ ·) ++ (List.range d.1).map (shift t)) :=
      (Primrec.list_append.comp (Primrec.list_map (Primrec.snd.comp Primrec.fst)
        (Primrec.list_append.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂)
        (Primrec.list_map (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst))
          (shiftP.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂)).to₂
    exact (Primrec.list_cons.comp (Primrec.const []) (Primrec.list_cons.comp
      (Primrec.const [(1,[])]) (Primrec.list_cons.comp (Primrec.const [(-1,[])])
        (Primrec.list_flatMap Primrec.snd rows)))).to_comp.to₂

def ask (g : Oracle) (q : Query × (A × Gen)) :=
  g (q.2.1, q.2.2, quotient (compile q.2.2 q.1.2.1) (compile q.2.2 q.1.2.2) q.1.1.2.2)

def same (g : Oracle) := allL (fun q : Query => q.1.2.1) (ask g)
def found (g : Oracle) :=
  existsL (fun j : Job × Expr => j.1.2) (fun p => same g (p.1.1.1,p.1.2,p.2))

def compareRows (g : Oracle) :=
  allL (fun j : Job => j.2) (allL (fun x => x.1.2)
    (RepTest.neg (both (fun p => Part.some (decide (p.1.2 ≠ p.2)))
      (fun p => same g (p.1.1.1,p.1.2,p.2)))))

def approved (g : Oracle) :=
  both (fun j : Job => Part.some (j.2.all
    (within ((List.range j.1.1).map (fun _ => ([] : A))))))
    (both (compareRows g) (allL (fun j : Job => probes j.1.1 j.2) (found g)))

set_option maxHeartbeats 1400000 in
theorem approvedP {g : Oracle} (cg : Partrec g) : Partrec (approved g) := by
  have askP : Partrec (ask g) := by
    have c : Computable (fun q : Query × (A × Gen) =>
        (compile q.2.2 q.1.2.1, compile q.2.2 q.1.2.2, q.1.1.2.2)) :=
      (compileC.comp (snd.comp snd) (fst.comp (snd.comp fst))).pair
        ((compileC.comp (snd.comp snd) (snd.comp (snd.comp fst))).pair
          (snd.comp (snd.comp (fst.comp fst))))
    have qq := quotientC.comp c
    exact cg.comp ((fst.comp snd).pair ((snd.comp snd).pair qq))
  have cs : Partrec (same g) := allP (fst.comp (snd.comp fst)) askP
  have row : Partrec (fun p : (Job × Expr) × Expr => same g (p.1.1.1,p.1.2,p.2)) :=
    cs.comp ((fst.comp (fst.comp fst)).pair ((snd.comp fst).pair snd))
  have cf : Partrec (found g) := existsP (snd.comp fst) row
  have neq : Computable (fun p : (Job × Expr) × Expr => decide (p.1.2 ≠ p.2)) :=
    Primrec.eq.not.decide.to_comp.comp (snd.comp fst) snd
  have cr : Partrec (compareRows g) :=
    allP snd (allP (snd.comp fst) (negP (bothP neq.partrec row)))
  have pad : Computable (fun j : Job => (List.range j.1.1).map (fun _ => ([] : A))) :=
    mapC (Primrec.list_range.to_comp.comp (fst.comp fst)) (const []).to₂
  have cols : Computable (fun j : Job => j.2.all (within
      ((List.range j.1.1).map (fun _ => ([] : A))))) :=
    allC snd (withinC.comp (pad.comp fst) snd).to₂
  exact bothP cols.partrec (bothP cr (allP (probesC.comp (fst.comp fst) snd) cf))


variable (d : W) {K : Fin d.length → Type} [∀ i, Field (K i)]
    [∀ i, NumberField (K i)] (a : ∀ i, K i)

def generators (i : Fin d.length) := (d.get i).2.map (val (a i))
def src (i : Fin d.length) : Set (K i) := ((generators d a i).toFinset : Set (K i))
def ev (t : Expr) (i : Fin d.length) := eval (generators d a i) t

def equivalent (c : ℕ) (x y : ∀ i, K i) := ∀ i, equivC (src d a i) c (x i) (y i)

def contains (c : ℕ) (w : List Expr) (x : ∀ i, K i) :=
  ∃ u ∈ w, equivalent d a c x (ev d a u)

def certificate (n c : ℕ) (w : List Expr) :=
  (∀ t ∈ w, legal n t) ∧
  (∀ r ∈ w, ∀ t ∈ w, ¬ (r ≠ t ∧ equivalent d a c (ev d a r) (ev d a t))) ∧
  (∀ t ∈ probes n w, contains d a c w (ev d a t))

theorem congr_test (n c : ℕ) (hc : 0 < c) (g : Oracle)
    (hg : ∀ i x, reflectsP (g ((d.get i).1,(d.get i).2,x))
      (val (a i) x ∈ normRing (src d a i)))
    (r t : Expr) :
    reflectsP (same g ((n,d,c),r,t)) (equivalent d a c (ev d a r) (ev d a t)) := by
  let q : Query := ((n,d,c),r,t)
  have point (i : Fin d.length) :
      reflectsP (ask g (q,d.get i)) (equivC (src d a i) c (ev d a r i) (ev d a t i)) := by
    let s := (d.get i).2
    obtain ⟨b,hb,he⟩ := hg i (quotient (compile s r) (compile s t) c)
    refine ⟨b,hb,he.trans ?_⟩
    rw [val_quotient (a i) _ _ hc, compile_spec, compile_spec]
    exact normalize_iff _ _ _ hc
  let P := fun z : A × Gen => true ∈ ask g (q,z)
  have spec (i : Fin d.length) : P (d.get i) ↔
      equivC (src d a i) c (ev d a r i) (ev d a t i) := by
    obtain ⟨b,hb,he⟩ := point i
    exact ⟨fun h => he.mp (Part.mem_unique hb h), fun h => by unfold P; rwa [← he.mpr h]⟩
  have aux : reflectsP (same g q) (∀ z ∈ d, P z) := by
    apply all_ok
    intro z hz
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hz
    obtain ⟨b,hb,he⟩ := point i
    exact ⟨b,hb,he.trans (spec i).symm⟩
  obtain ⟨b,hb,he⟩ := aux
  refine ⟨b,hb,he.trans ⟨fun h i => (spec i).mp (h _ (List.get_mem d i)),?_⟩⟩
  intro h z hz
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hz
  exact (spec i).mpr (h i)

set_option maxHeartbeats 800000 in
theorem approved_spec (n c : ℕ) (hc : 0 < c) (g : Oracle)
    (hg : ∀ i x, reflectsP (g ((d.get i).1,(d.get i).2,x))
      (val (a i) x ∈ normRing (src d a i)))
    (w : List Expr) :
    reflectsP (approved g ((n,d,c),w)) (certificate d a n c w) := by
  apply both_ok
  · exact ⟨_,Part.mem_some _,by simp [within, legal]⟩
  apply both_ok
  · apply all_ok
    intro r _
    apply all_ok
    intro t _
    apply neg_ok
    apply both_ok
    · exact ⟨_,Part.mem_some _,decide_eq_true_iff⟩
    exact congr_test d a n c hc g hg r t
  apply all_ok
  intro t _
  apply exists_ok
  intro r _
  exact congr_test d a n c hc g hg t r


theorem ev_mem (t : Expr) (i : Fin d.length) : ev d a t i ∈ normRing (src d a i) :=
  (show base (src d a i) ≤ normRing (src d a i) from
    Algebra.adjoin_mono Set.subset_union_left) (eval_mem _ _)

theorem exists_certificate (n c : ℕ) (hc : 0 < c) : ∃ w, certificate d a n c w := by
  -- The key lies in a product of finite additive quotients. Use only the
  -- image of legal words in this product, so that representatives lift.
  let V := fun i => (normRing (src d a i)).toSubmodule
  let H := fun i => (nsmulAddMonoidHom (α := V i) c).range
  let : ∀ i, Finite (V i ⧸ H i) := fun i => finite_mod (V i) c hc
  let f := fun t i => (⟨ev d a t i, ev_mem d a t i⟩ : V i)
  let key := fun t i => (f t i : V i ⧸ H i)
  have eq (r t : Expr) : key r = key t ↔ equivalent d a c (ev d a r) (ev d a t) := by
    constructor
    · intro he i
      obtain ⟨z,hz⟩ := QuotientAddGroup.eq_iff_sub_mem.mp
        (show (f r i : V i ⧸ H i) = f t i from congrFun he i)
      change c • z = f r i - f t i at hz
      have hz' : (c : K i) * (z : K i) = ev d a r i - ev d a t i := by
        rw [← nsmul_eq_mul]
        exact congrArg (fun v : V i => (v : K i)) hz
      exact ⟨z,z.property,by rw [hz',add_sub_cancel]⟩
    · intro he
      funext i
      obtain ⟨z,hz,h⟩ := he i
      apply QuotientAddGroup.eq_iff_sub_mem.mpr
      refine ⟨⟨z,hz⟩,?_⟩
      apply Subtype.ext
      change c • z = ev d a r i - ev d a t i
      rw [nsmul_eq_mul, h, add_sub_cancel_left]
  let R := key '' {t | legal n t}
  let : Fintype R := Fintype.ofFinite _
  have lifts (x : R) : ∃ t, legal n t ∧ key t = x.val := x.property
  choose rep hr hk using lifts
  let w := (Finset.univ : Finset R).toList.map rep
  have valid (t : Expr) (ht : t ∈ w) : legal n t := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
    exact hr i
  have cover (t : Expr) (ht : legal n t) : contains d a c w (ev d a t) := by
    let x : R := ⟨key t,t,ht,rfl⟩
    exact ⟨rep x,List.mem_map.mpr ⟨x,by simp,rfl⟩,(eq _ _).mp (hk x).symm⟩
  refine ⟨w, valid, ?_, ?_⟩
  · rintro r hr t ht ⟨hne,he⟩
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
    exact hne (congrArg rep (Subtype.ext ((hk i).symm.trans (((eq _ _).mpr he).trans (hk j)))))
  · have hp : ∀ t ∈ probes n w, legal n t := by
      apply (probes_spec n w (legal n)).mpr
      refine ⟨by simp [legal],by simp [legal],by simp [legal],?_⟩
      intro r hr
      constructor
      · intro t ht z hz
        exact (List.mem_append.mp hz).elim (valid r hr z) (valid t ht z)
      · intro i hi z hz
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
        intro l hl
        exact (List.mem_append.mp hl).elim (valid r hr u hu l)
          (fun h => (List.mem_singleton.mp h).symm ▸ hi)
    exact fun t ht => cover t (hp t ht)


theorem shift_eval {L : Type} [Field L] (s : List L) (t : Expr) (k : ℕ) :
    eval s (shift t k) = eval s t * s.getD k 0 := by
  induction t with
  | nil => simp [shift,eval]
  | cons z t ih =>
    change mon s (z.1,z.2 ++ [k]) + eval s (shift t k) =
      (mon s z + eval s t) * s.getD k 0
    rw [ih,add_mul]
    simp [mon, mul_assoc]

abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℤ

def encoded (n : ℕ) (u : Expr) : Poly n :=
  (u.map (fun t => (t.1 : Poly n) * (t.2.map (fun i => if h : i < n then
    MvPolynomial.X (⟨i,h⟩ : Fin n) else 0)).prod : Term → Poly n)).sum

variable {n : ℕ} (J : Poly n →+* (∀ i, K i))
    (hJ : ∀ k : Fin n, ∀ i, J (MvPolynomial.X k) i = (generators d a i).getD k.val 0)

include hJ in
theorem encoded_spec (t : Expr) (ht : legal n t) : J (encoded n t) = ev d a t := by
  funext i
  let φ := (Pi.evalRingHom K i).comp J
  change φ (encoded n t) = eval (generators d a i) t
  rw [encoded,map_list_sum,List.map_map,eval]
  apply congrArg List.sum
  apply List.map_congr_left
  intro z hz
  simp only [Function.comp_apply, map_mul, map_intCast, map_list_prod, List.map_map, mon]
  apply congrArg ((z.1 : K i) * ·)
  apply congrArg List.prod
  apply List.map_congr_left
  intro k hk
  simp only [Function.comp_apply, dite_eq_left (ht z hz k hk)]
  exact hJ ⟨k,ht z hz k hk⟩ i

include hJ in
theorem covered (c : ℕ) (w : List Expr) (hw : certificate d a n c w)
    (p : Poly n) : contains d a c w (J p) := by
  obtain ⟨h0,h1,hm,hs⟩ := (probes_spec _ _ (fun t => contains d a c w (ev d a t))).mp hw.2.2
  have lift (x y : ∀ i, K i) (he : equivalent d a c x y)
      (hy : contains d a c w y) : contains d a c w x := by
    obtain ⟨u,hu,h⟩ := hy
    exact ⟨u,hu,fun i => equivC_trans (he i) (h i)⟩
  have add {x y : ∀ i, K i} (hx : contains d a c w x) (hy : contains d a c w y) :
      contains d a c w (x+y) := by
    obtain ⟨r,hr,he⟩ := hx
    obtain ⟨t,ht,hf⟩ := hy
    refine lift _ _ ?_ ((hs r hr).1 t ht)
    intro i
    obtain ⟨z,hz,hx⟩ := he i
    obtain ⟨v,hv,hy⟩ := hf i
    refine ⟨z+v,add_mem hz hv,?_⟩
    rw [Pi.add_apply,hx,hy]
    simp only [ev,eval,List.map_append,List.sum_append]
    ring
  have constants (z : ℤ) : contains d a c w (z : ∀ i, K i) := by
    rw [show ev d a [] = 0 by funext i; simp [ev,eval]] at h0
    rw [show ev d a [(1,[])] = 1 by funext i; simp [ev,eval,mon]] at h1
    rw [show ev d a [(-1,[])] = -1 by funext i; simp [ev,eval,mon]] at hm
    induction z using Int.induction_on with
    | zero => simpa using h0
    | succ m ih => rw [Int.cast_add, Int.cast_one]; exact add ih h1
    | pred m ih => rw [Int.cast_sub, Int.cast_one, sub_eq_add_neg]; exact add ih hm
  induction p using MvPolynomial.induction_on with
  | C t =>
    rw [show MvPolynomial.C t = (t : Poly n) from map_intCast MvPolynomial.C t, map_intCast]
    exact constants t
  | add p q hp hq => rw [map_add]; exact add hp hq
  | mul_X p k hp =>
    obtain ⟨r,hr,he⟩ := hp
    refine lift _ _ ?_ ((hs r hr).2 k.val k.isLt)
    intro i
    obtain ⟨v,hv,h⟩ := he i
    have hg : (generators d a i).getD k.val 0 ∈ normRing (src d a i) := by
      by_cases hk : k.val < (generators d a i).length
      · apply Algebra.subset_adjoin
        exact Or.inl (List.mem_toFinset.mpr (by simp [hk]))
      · simp [hk]
    refine ⟨v * (generators d a i).getD k.val 0,mul_mem hv hg,?_⟩
    rw [map_mul, Pi.mul_apply,hJ,h]
    simp only [ev, shift_eval]
    ring

include hJ in
theorem solutions (c : ℕ) (w : List Expr) (hw : certificate d a n c w)
    (p : Poly n) :
    ∃! u, u ∈ w.dedup ∧ ∃ z : (∀ i, K i), (∀ i, z i ∈ normRing (src d a i)) ∧
      J p = J (encoded n u) + c • z := by
  obtain ⟨u,hu,he⟩ := covered d a J hJ c w hw p
  refine ⟨u,⟨List.mem_dedup.mpr hu,?_⟩,?_⟩
  · unfold equivalent equivC at he
    choose z hz eq using he
    refine ⟨z,hz,?_⟩
    rw [encoded_spec d a J hJ u (hw.1 u hu)]
    funext i
    rw [Pi.add_apply,Pi.smul_apply,nsmul_eq_mul]
    exact eq i
  · rintro t ⟨ht,z,hz,e⟩
    have h := List.mem_dedup.mp ht
    by_contra hne
    refine hw.2.1 t h u hu ⟨hne,fun i => equivC_trans (equivC_symm ?_) (he i)⟩
    rw [encoded_spec d a J hJ t (hw.1 t h)] at e
    exact ⟨z i,hz i,by rw [e,Pi.add_apply,Pi.smul_apply,nsmul_eq_mul]⟩

end
end Joint25

open Joint25

set_option maxHeartbeats 1300000 in
theorem Conjectures.CenterManuscripts.ReducedRingResidues : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let B := List A; let S := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => (↑(s.map (val a)).toFinset : Set K); let R := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s); let O := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s ∪ {x : K | IsIntegral ℤ x}); let T := List (ℤ × List ℕ); let legal := fun (n : ℕ) (u : T) => ∀ t ∈ u, ∀ i ∈ t.2, i < n; let word := fun (n : ℕ) (u : T) => (u.map (fun t => (t.1 : MvPolynomial (Fin n) ℤ) * (t.2.map (fun i => if h : i < n then MvPolynomial.X (⟨i,h⟩ : Fin n) else 0)).prod : ℤ × List ℕ → MvPolynomial (Fin n) ℤ)).sum; let rel := fun n (s : List T) => Ideal.span (word n '' (↑s.toFinset : Set T)); let Q := fun n s => MvPolynomial (Fin n) ℤ ⧸ rel n s; let elem := fun n s u => Ideal.Quotient.mk (rel n s) (word n u); let ok := fun n s => (∀ u ∈ s, legal n u) ∧ Nontrivial (Q n s) ∧ IsReduced (Q n s) ∧ IsAddTorsionFree (Q n s) ∧ FiniteDimensional ℚ (TensorProduct ℤ ℚ (Q n s)); let W := List (A × B); let view := fun (n : ℕ) (s : List T) (d : W) (K : Fin d.length → Type) [∀ i, Field (K i)] [∀ i, NumberField (K i)] (a : ∀ i, K i) (j : Q n s →+* (∀ i, K i)) => d ≠ [] ∧ Function.Injective j ∧ (∀ i, valid (a i) (d.get i).1 ∧ (d.get i).2.length = n ∧ Algebra.adjoin ℚ (S (a i) (d.get i).2) = ⊤ ∧ ∀ u : Fin n, j (Ideal.Quotient.mk (rel n s) (MvPolynomial.X u)) i = val (a i) ((d.get i).2.getD u.val [])) ∧ ∀ z : (∀ i, K i), ∃ b : ℕ, 0 < b ∧ ∃ x : Q n s, j x = b • z; let cond := fun (n : ℕ) (s : List T) (d : W) (K : Fin d.length → Type) [∀ i, Field (K i)] [∀ i, NumberField (K i)] (a : ∀ i, K i) (j : Q n s →+* (∀ i, K i)) (c : ℕ) => 0 < c ∧ ∀ z : (∀ i, K i), (∀ i, z i ∈ O (a i) (d.get i).2) → ∃ x : Q n s, j x = c • z; let reps := fun (n : ℕ) (s : List T) (d : W) (K : Fin d.length → Type) [∀ i, Field (K i)] [∀ i, NumberField (K i)] (a : ∀ i, K i) (j : Q n s →+* (∀ i, K i)) (c : ℕ) (v : List T) => v.Nodup ∧ (∀ u ∈ v, legal n u) ∧ ∀ x : Q n s, ∃! u : T, u ∈ v ∧ ∃ z : (∀ i, K i), (∀ i, z i ∈ O (a i) (d.get i).2) ∧ j x = j (elem n s u) + c • z; ∃ g : ℕ × List T × W × ℕ →. List T, Partrec g ∧ ∀ (n : ℕ) (s : List T), ok n s → ∀ (d : W) (K : Fin d.length → Type) [∀ i, Field (K i)] [∀ i, NumberField (K i)] (a : ∀ i, K i) (j : Q n s →+* (∀ i, K i)), view n s d K a j → ∀ c : ℕ, cond n s d K a j c → ∃ v ∈ g (n,s,d,c), reps n s d K a j c v) := by
  classical
  intro A P pol valid val Z B S R O T legal word rel Q elem ok W view cond reps
  obtain ⟨oracle,ho,oracle_ok⟩ := Conjectures.CenterManuscripts.SubringNormalizationTest
  obtain ⟨search,hs,spec⟩ := RepTest.findP (approvedP ho)
  let args := fun q : ℕ × List T × W × ℕ => (q.1,q.2.2)
  have argsC : Computable args := Computable.fst.pair (Computable.snd.comp Computable.snd)
  refine ⟨fun q => (search (args q)).map List.dedup,
    (hs.comp argsC).map (ResidueCode.uniqueP.to_comp.comp Computable.snd).to₂,?_⟩
  intro n s _ d K _ _ a j hv c hc
  have data := hv.2.2.1
  have hor (i : Fin d.length) (x : A) :
      RepTest.reflectsP (oracle ((d.get i).1,(d.get i).2,x))
        (val (a i) x ∈ O (a i) (d.get i).2) :=
    oracle_ok (K i) (a i) _ (data i).1 _ (data i).2.2.1 x
  obtain ⟨w,hw,cert⟩ := spec (n,d,c) (certificate d a n c)
    (approved_spec d a n c hc.1 oracle hor) (exists_certificate d a n c hc.1)
  refine ⟨w.dedup,Part.mem_map List.dedup hw,List.nodup_dedup _,
    fun u hu => cert.1 u (List.mem_dedup.mp hu),?_⟩
  let J : Poly n →+* (∀ i, K i) := j.comp (Ideal.Quotient.mk (rel n s))
  have hJ (k : Fin n) (i : Fin d.length) : J (MvPolynomial.X k) i =
      (generators d a i).getD k.val 0 := by
    have h0 : val (a i) [] = 0 := by simp [val,pol]
    have eq := (d.get i).2.getD_map [] (n := k.val) (val (a i))
    rw [h0] at eq
    exact ((data i).2.2.2 k).trans eq.symm
  intro x
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact solutions d a J hJ c w cert p
