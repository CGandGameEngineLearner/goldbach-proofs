import Mathlib
import Conjectures.CenterManuscripts.SubringNormalizationTest
import Conjectures.CenterManuscripts.SubringIntegralMultiplier
import Conjectures.CenterManuscripts.SubringExtendMultiplier
-- Residue table search extracted from rrnadesuwa, SubringResidueAlgorithm
-- e2b5559d6a. Use FieldSystemVerification's common definitions throughout.

/- SubringResidueAlgorithm. We search for a finite table closed under the
   ring operations modulo the given multiplier, then verify it on generators.
   The integer-expression and division routines are adapted from our earlier
   local solutions to SubringExpressionRecovery and SubringMembershipFromResidues. -/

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

theorem cover (s : Set K) (c : ℕ) (hc : 0 < c) :
    ∃ l : List K, ∀ x ∈ Algebra.adjoin ℤ s, ∃ r ∈ l,
      ∃ z ∈ Algebra.adjoin ℤ (s ∪ {x : K | IsIntegral ℤ x}), x = r + (c : K) * z := by
  classical
  let A := (Algebra.adjoin ℤ s).toSubmodule
  let H := (nsmulAddMonoidHom (α := A) c).range
  let : Finite (A ⧸ H) := finite_mod A c hc
  let : Fintype (A ⧸ H) := Fintype.ofFinite _
  choose r hr using QuotientAddGroup.mk'_surjective H
  refine ⟨(Finset.univ : Finset (A ⧸ H)).toList.map (fun t => (r t : K)),?_⟩
  intro x hx
  let y : A := ⟨x,hx⟩
  let t : A ⧸ H := y
  refine ⟨(r t : K),List.mem_map.mpr ⟨t,by simp,rfl⟩,?_⟩
  have e : (y : A ⧸ H) = r t := (hr t).symm
  obtain ⟨z,hz⟩ := QuotientAddGroup.eq_iff_sub_mem.mp e
  have sub : Algebra.adjoin ℤ s ≤ Algebra.adjoin ℤ (s ∪ {x : K | IsIntegral ℤ x}) :=
    Algebra.adjoin_mono Set.subset_union_left
  refine ⟨(z : K),sub z.property,?_⟩
  change c • z = y - r t at hz
  have eq : (c : K) * (z : K) = x - (r t : K) := by
    rw [← nsmul_eq_mul]
    exact congrArg (fun u : A => (u : K)) hz
  rw [eq,add_sub_cancel]

end QuotientCover

/- Taoyu Zhu, Hilbert's Tenth Problem in Two Variables: Number Fields and
   Finitely Generated Subrings, §7, 53bd725dcc, paper/sections/subrings.tex.
   A transversal for the image of the generated subring and a finite
   closure criterion for SubringResidueAlgorithm. -/

namespace QuotientCover

variable {K : Type} [Field K]

abbrev base (s : Set K) := Algebra.adjoin ℤ s

abbrev normRing (s : Set K) := Algebra.adjoin ℤ (s ∪ {x : K | IsIntegral ℤ x})

def equivC (s : Set K) (c : ℕ) (x y : K) : Prop :=
  ∃ z ∈ normRing s, x = y + (c : K) * z

def hits (s : Set K) (c : ℕ) (w : List K) (x : K) : Prop :=
  ∃ r ∈ w, equivC s c x r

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

theorem pick [NumberField K] (s : Set K) (c : ℕ) (hc : 0 < c) :
    ∃ w : List K, (∀ r ∈ w, r ∈ base s) ∧ w.Nodup ∧
      (∀ x ∈ base s, ∃ r ∈ w, equivC s c x r) ∧
      ∀ r ∈ w, ∀ t ∈ w, equivC s c r t → r = t := by
  classical
  let E : Setoid K := ⟨equivC s c,⟨equivC_refl, equivC_symm, equivC_trans⟩⟩
  let q : K → Quotient E := Quotient.mk E
  have eqv (x y : K) : q x = q y ↔ equivC s c x y := ⟨Quotient.exact, @Quotient.sound K E x y⟩
  let T := q '' (base s : Set K)
  have finite : T.Finite := by
    obtain ⟨l,hl⟩ := cover s c hc
    apply (l.toFinset.finite_toSet.image q).subset
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨r,hr,he⟩ := hl x hx
    exact ⟨r,List.mem_toFinset.mpr hr,((eqv x r).mpr he).symm⟩
  let : Fintype T := finite.fintype
  have repr (t : T) : ∃ x ∈ base s, q x = t.val := t.property
  choose f hf he using repr
  have inj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    rw [← he x, ← he y, h]
  let v := (Finset.univ : Finset T).toList
  refine ⟨v.map f,?_,List.Nodup.map inj (Finset.nodup_toList _),?_,?_⟩
  · intro r hr
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hr
    exact hf t
  · intro x hx
    let t : T := ⟨q x,x,hx,rfl⟩
    exact ⟨f t,List.mem_map.mpr ⟨t,by simp [v],rfl⟩,(eqv x (f t)).mp (he t).symm⟩
  · intro r hr t ht h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
    have e : i = j := Subtype.ext ((he i).symm.trans (((eqv _ _).mpr h).trans (he j)))
    exact congrArg f e

theorem closed {s : Set K} {c : ℕ} (hc : 0 < c) (w : List K)
    (h0 : hits s c w 0) (h1 : hits s c w 1) (hm : hits s c w (-1))
    (hs : ∀ x ∈ s, hits s c w x)
    (hops : ∀ x ∈ w, ∀ y ∈ w, hits s c w (x+y) ∧ hits s c w (x*y))
    (hw : ∀ r ∈ w, r ∈ base s) : ∀ x ∈ base s, hits s c w x := by
  have sub : base s ≤ normRing s := Algebra.adjoin_mono Set.subset_union_left
  have lift {x y : K} (h : equivC s c x y) (hy : hits s c w y) : hits s c w x := by
    obtain ⟨t,ht,hyt⟩ := hy
    exact ⟨t,ht,equivC_trans h hyt⟩
  have ops {x y : K} (hx : hits s c w x) (hy : hits s c w y) :
      hits s c w (x+y) ∧ hits s c w (x*y) := by
    obtain ⟨r,hr,u,hu,rfl⟩ := hx
    obtain ⟨t,ht,v,hv,rfl⟩ := hy
    obtain ⟨ha,hmul⟩ := hops r hr t ht
    constructor
    · exact lift ⟨u+v,add_mem hu hv,by ring⟩ ha
    · have hc' : (c : K) ∈ normRing s := natCast_mem _ _
      have h₁ := mul_mem hu (sub (hw t ht))
      have h₂ := mul_mem (sub (hw r hr)) hv
      have h₃ := mul_mem hc' (mul_mem hu hv)
      exact lift ⟨u*t+r*v+(c : K)*(u*v),add_mem (add_mem h₁ h₂) h₃,by ring⟩ hmul
  intro x hx
  unfold base at hx
  rw [Algebra.adjoin_int] at hx
  change x ∈ Subring.closure s at hx
  exact Subring.closure_induction (p := fun x _ => hits s c w x) hs h0 h1
    (fun _ _ _ _ a b => (ops a b).1) (fun _ _ a => by simpa using (ops hm a).2)
    (fun _ _ _ _ a b => (ops a b).2) hx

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

/- Taoyu Zhu, Hilbert's Tenth Problem in Two Variables: Number Fields and
   Finitely Generated Subrings, §7, 53bd725dcc, paper/sections/subrings.tex.
   We use the power-basis operations, equality test, folds and search from
   FieldSysCommon in @wuumark's verified FieldSystemWitness
   (sub_a9bb17a58edb92226609f3f407965e60). The expression representation
   and the compiler below use lists of indices into the original generators. -/

namespace ResidueCode

open FieldSysCommon Computable
abbrev Term := ℤ × List ℕ
abbrev Expr := List Term
abbrev Gen := List A

def legal (n : ℕ) (w : Expr) := ∀ t ∈ w, ∀ i ∈ t.2, i < n
def times (x y : Term) : Term := (x.1*y.1,x.2 ++ y.2)

variable {K : Type} [Field K]

def mon (s : List K) (t : Term) : K :=
  (t.1 : K) * (t.2.map (fun i => s.getD i 0)).prod

def eval (s : List K) (w : Expr) := (w.map (mon s)).sum

theorem mul_eval (s : List K) (p q : Expr) :
    eval s (p.flatMap fun x => q.map (times x)) = eval s p * eval s q := by
  have aux (x : Term) : eval s (q.map (times x)) = mon s x * eval s q := by
    induction q with
    | nil => simp [eval]
    | cons y q ih =>
      change mon s (times x y) + eval s (q.map (times x)) =
        mon s x * (mon s y + eval s q)
      rw [ih, mul_add]
      simp only [times, mon, Int.cast_mul, List.map_append, List.prod_append]
      ring
  induction p with
  | nil => simp [eval]
  | cons x p ih =>
    rw [List.flatMap_cons]
    have app (v w : Expr) : eval s (v ++ w) = eval s v + eval s w := by
      simp [eval]
    rw [app, aux, ih]
    change _ = (mon s x + eval s p) * eval s q
    rw [add_mul]

theorem represent [DecidableEq K] (s : List K) (x : K)
    (hx : x ∈ Algebra.adjoin ℤ (s.toFinset : Set K)) :
    ∃ w, legal s.length w ∧ eval s w = x := by
  induction hx using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hz)
    exact ⟨[(1,[i])], by simp [legal,hi], by simp [eval, mon, hi]⟩
  | algebraMap z => exact ⟨[(z,[])], by simp [legal], by simp [eval,mon]⟩
  | add x y _ _ h₁ h₂ =>
    obtain ⟨p, hp, rfl⟩ := h₁
    obtain ⟨q, hq, rfl⟩ := h₂
    refine ⟨p ++ q, ?_, by simp [eval]⟩
    intro t ht
    exact (List.mem_append.mp ht).elim (hp t) (hq t)
  | mul x y _ _ h₁ h₂ =>
    obtain ⟨p, hp, rfl⟩ := h₁
    obtain ⟨q, hq, rfl⟩ := h₂
    refine ⟨_, ?_, mul_eval s p q⟩
    intro t ht
    obtain ⟨a,ha,hmap⟩ := List.mem_flatMap.mp ht
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hmap
    intro i hi
    exact (List.mem_append.mp hi).elim (hp a ha i) (hq b hb i)

noncomputable section

def product (s : Gen) (is : List ℕ) : A :=
  is.foldr (fun i r => mulA (s.getD i []) r) [1]

def encodeMon (s : Gen) (t : Term) : A := mulA [t.1] (product s t.2)

def compile (s : Gen) (w : Expr) : A :=
  w.foldr (fun t r => addA (encodeMon s t) r) []

def within (s : Gen) (w : Expr) : Bool :=
  w.all (fun t => t.2.all (fun i => decide (i < s.length)))

def test (z : A × Gen × A) (w : Expr) : Bool :=
  within z.2.1 w && eqA z.1 (compile z.2.1 w) z.2.2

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

theorem testC : Computable₂ test :=
  (Primrec.and.to_comp.comp (withinC.comp (fst.comp (snd.comp fst)) snd)
    (eqAC.comp ((fst.comp fst).pair
      ((compileC.comp (fst.comp (snd.comp fst)) snd).pair (snd.comp (snd.comp fst)))))).to₂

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

theorem test_spec {l : A} (hl : minpoly ℚ a = pol l) (s : Gen) (x : A) (w : Expr) :
    test (l,s,x) w = true ↔ legal s.length w ∧ eval (s.map (val a)) w = val a x := by
  simp only [test, Bool.and_eq_true, eqA_iff a hl, compile_spec]
  simp [within,legal]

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
namespace ResidueCode
open FieldSysCommon Computable RepTest
noncomputable section
abbrev Core := A × Gen × ℕ
abbrev Case := Core × List Expr
abbrev CheckO := A × Gen × A →. Bool

def modQ (g : CheckO) (t : Core × A × A) :=
  g (t.1.1,t.1.2.1,quotient t.2.1 t.2.2 t.1.2.2)

def valCode (t : Case × Expr) := compile t.1.1.2.1 t.2

def inTable (g : CheckO) :=
  existsL (fun d : Case × A => d.1.2)
    (fun t => modQ g (t.1.1.1,t.1.2,valCode (t.1.1,t.2)))

def independent (g : CheckO) :=
  allL (fun d : Case => d.2) (allL (fun d => d.1.2)
    (RepTest.neg (both (fun t => Part.some (decide (t.1.2 ≠ t.2)))
      (fun t => modQ g (t.1.1.1,valCode t.1,valCode (t.1.1,t.2))))))

def joinOp (op : A → A → A) (t : (Case × Expr) × Expr) : Case × A :=
  (t.1.1,op (valCode t.1) (valCode (t.1.1,t.2)))

def complete (g : CheckO) :=
  allL (fun d : Case => d.2) (allL (fun d => d.1.2)
    (both (fun t => inTable g (joinOp addA t)) (fun t => inTable g (joinOp mulA t))))

def examine (g : CheckO) :=
  both (fun d : Case => Part.some (d.2.all (within d.1.2.1)))
    (both (independent g) (both (allL (fun d : Case =>
      ([] : A) :: [1] :: [-1] :: d.1.2.1) (inTable g)) (complete g)))

theorem valCodeC : Computable valCode :=
  compileC.comp (fst.comp (snd.comp (fst.comp fst))) snd
theorem modQP {g : CheckO} (cg : Partrec g) : Partrec (modQ g) := by
  have args : Computable (fun t : Core × A × A => (t.2.1,t.2.2,t.1.2.2)) :=
    (fst.comp snd).pair ((snd.comp snd).pair (snd.comp (snd.comp fst)))
  have qq := quotientC.comp args
  exact cg.comp ((fst.comp fst).pair ((fst.comp (snd.comp fst)).pair qq))

theorem inP {g : CheckO} (cg : Partrec g) : Partrec (inTable g) :=
  existsP (snd.comp fst) ((modQP cg).comp ((fst.comp (fst.comp fst)).pair
    ((snd.comp fst).pair (valCodeC.comp ((fst.comp fst).pair snd)))))

theorem joinC {op : A → A → A} (co : Computable₂ op) : Computable (joinOp op) :=
  (fst.comp fst).pair (co.comp (valCodeC.comp fst)
    (valCodeC.comp ((fst.comp fst).pair snd)))

theorem examineP {g : CheckO} (cg : Partrec g) : Partrec (examine g) := by
  have l : Computable (fun d : Case => d.1.2.1) := fst.comp (snd.comp fst)
  have legalC : Computable (fun d : Case => d.2.all (within d.1.2.1)) :=
    allC snd (withinC.comp (l.comp fst) snd).to₂
  have init : Computable (fun d : Case => ([] : A) :: [1] :: [-1] :: d.1.2.1) :=
    list_cons.comp (const []) (list_cons.comp (const [1]) (list_cons.comp (const [-1]) l))
  have ci : Partrec (independent g) := by
    have neq : Computable (fun t : (Case × Expr) × Expr => decide (t.1.2 ≠ t.2)) :=
      (Primrec.eq.not.decide.to_comp.comp (snd.comp fst) snd)
    have h : Partrec (fun t : (Case × Expr) × Expr =>
        modQ g (t.1.1.1,valCode t.1,valCode (t.1.1,t.2))) :=
      (modQP cg).comp ((fst.comp (fst.comp fst)).pair
        ((valCodeC.comp fst).pair (valCodeC.comp ((fst.comp fst).pair snd))))
    exact allP snd (allP (snd.comp fst) (negP (bothP neq.partrec h)))
  have cp : Partrec (complete g) :=
    allP snd (allP (snd.comp fst)
      (bothP ((inP cg).comp (joinC addAC)) ((inP cg).comp (joinC mulAC))))
  exact bothP legalC.partrec (bothP ci (bothP (allP init (inP cg)) cp))

end
end ResidueCode

namespace ResidueCode
open FieldSysCommon Computable RepTest QuotientCover
noncomputable section
variable {K : Type} [Field K] [NumberField K] [DecidableEq K]

def S (a : K) (s : Gen) := ((s.map (val a)).toFinset : Set K)
def Ev (a : K) (s : Gen) := eval (s.map (val a))
def goal (a : K) (s : Gen) (c : ℕ) (w : List Expr) :=
  let e := Ev a s
  let eq := equivC (S a s) c
  let hit := hits (S a s) c (w.map e)
  (∀ t ∈ w, legal s.length t) ∧
  (∀ r ∈ w, ∀ t ∈ w, ¬(r ≠ t ∧ eq (e r) (e t))) ∧
  (∀ x ∈ ([] : A) :: [1] :: [-1] :: s, hit (val a x)) ∧
  ∀ r ∈ w, ∀ t ∈ w, hit (e r + e t) ∧ hit (e r * e t)

theorem examine_ok (a : K) (l : A) (s : Gen) (c : ℕ) (hc : 0 < c)
    (g : CheckO) (hg : ∀ x, reflectsP (g (l,s,x)) (val a x ∈ normRing (S a s)))
    (w : List Expr) : reflectsP (examine g ((l,s,c),w)) (goal a s c w) := by
  let d : Case := ((l,s,c),w)
  let e := Ev a s
  let eq := equivC (S a s) c
  let hit := hits (S a s) c (w.map e)
  have modOK (x y : A) :
      reflectsP (modQ g ((l,s,c),x,y)) (eq (val a x) (val a y)) := by
    obtain ⟨b,hb,he⟩ := hg (quotient x y c)
    refine ⟨b,hb,he.trans ?_⟩
    rw [val_quotient a x y hc]
    exact normalize_iff _ _ _ hc
  have vc (t : Expr) : val a (valCode (d,t)) = e t := compile_spec a s t
  have covered (x : A) :
      reflectsP (inTable g (d,x)) (hit (val a x)) := by
    have test : reflectsP (inTable g (d,x)) (∃ t ∈ w, eq (val a x) (e t)) := by
      apply exists_ok
      intro t _
      rw [← vc t]
      exact modOK _ _
    simpa [hit,hits,List.mem_map,eq] using test
  apply both_ok
  · exact ⟨_,Part.mem_some _,by simp [within,legal]⟩
  apply both_ok
  · apply all_ok
    intro r _
    apply all_ok
    intro t _
    apply neg_ok
    apply both_ok
    · exact ⟨_,Part.mem_some _,decide_eq_true_iff⟩
    rw [show Ev a s r = _ from (vc r).symm, show Ev a s t = _ from (vc t).symm]
    exact modOK _ _
  apply both_ok
  · exact all_ok fun x _ => covered x
  apply all_ok
  intro r _
  apply all_ok
  intro t _
  apply both_ok
  · have h := covered (addA (valCode (d,r)) (valCode (d,t)))
    rw [val_addA,vc,vc] at h
    exact h
  · have h := covered (mulA (valCode (d,r)) (valCode (d,t)))
    rw [val_mulA,vc,vc] at h
    exact h
end
end ResidueCode


namespace ResidueCode
open FieldSysCommon Computable RepTest QuotientCover
noncomputable section
variable {K : Type} [Field K] [NumberField K] [DecidableEq K]

theorem hasTable (a : K) (s : Gen) (c : ℕ) (hc : 0 < c) :
    ∃ w, goal a s c w := by
  classical
  let U := S a s
  let R := base U
  let e := Ev a s
  have code (x : K) : ∃ t, x ∈ R → legal s.length t ∧ e t = x := by
    by_cases h : x ∈ R
    · obtain ⟨t,ht,hx⟩ := represent (s.map (val a)) x h
      exact ⟨t,fun _ => ⟨by simpa using ht,hx⟩⟩
    · exact ⟨[],fun h' => (h h').elim⟩
  choose f hf using code
  obtain ⟨w,hw,_,cov,uniq⟩ := pick U c hc
  have rep (x : K) (hx : x ∈ w) : e (f x) = x := (hf x (hw x hx)).2
  have lift (x : K) (hx : x ∈ R) : hits U c ((w.map f).map e) x := by
    obtain ⟨r,hr,he⟩ := cov x hx
    exact ⟨r,List.mem_map.mpr ⟨f r,List.mem_map_of_mem hr,rep r hr⟩,he⟩
  refine ⟨w.map f, ?_, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
    exact (hf r (hw r hr)).1
  · intro x hx y hy h
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hy
    have he : equivC U c (e (f r)) (e (f t)) := h.2
    rw [rep r hr,rep t ht] at he
    exact h.1 (congrArg f (uniq r hr t ht he))
  · intro x hx
    apply lift
    simp only [List.mem_cons] at hx
    rcases hx with rfl|rfl|rfl|hx
    · simp [val,pol]
    · simp [val_one]
    · simp [val_one]
    · exact Algebra.subset_adjoin (List.mem_toFinset.mpr (List.mem_map_of_mem hx))
  · intro x hx y hy
    have mem (z : Expr) : e z ∈ R := eval_mem _ _
    exact ⟨lift _ (R.add_mem (mem x) (mem y)),lift _ (R.mul_mem (mem x) (mem y))⟩

theorem table_spec (a : K) (s : Gen) (c : ℕ) (hc : 0 < c)
    (hR : ∀ z ∈ normRing (S a s), (c:K)*z ∈ base (S a s))
    (w : List Expr) (ok : goal a s c w) :
    let v := w.dedup.map (Ev a s)
    (∀ t ∈ w.dedup, legal s.length t) ∧ v.Nodup ∧
    (∀ x, x ∈ base (S a s) ↔ hits (S a s) c v x) ∧
    ∀ r ∈ v, ∀ t ∈ v, (∃ z ∈ normRing (S a s), r-t = (c:K)*z) → r = t := by
  let U := S a s
  let e := Ev a s
  let v := w.map e
  obtain ⟨leg,sep,init,ops⟩ := ok
  have eq (x : K) : hits U c (w.dedup.map e) x ↔ hits U c v x := by
    simp [hits,v]
  have mem : ∀ r ∈ v, r ∈ base U := by
    intro r hr
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hr
    exact eval_mem _ _
  have h₀ : hits U c v 0 := by
    have hz : val a [] = 0 := by simp [val,pol]
    rw [← hz]; exact init [] (by simp)
  have h₁ : hits U c v 1 := by
    have hz : val a [1] = 1 := by simp [val_one]
    rw [← hz]; exact init [1] (by simp)
  have hm : hits U c v (-1) := by
    have hz : val a [-1] = -1 := by simp [val_one]
    rw [← hz]; exact init [-1] (by simp)
  have hs : ∀ x ∈ U, hits U c v x := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact init _ (by simp [ht])
  have hop : ∀ x ∈ v, ∀ y ∈ v, hits U c v (x+y) ∧ hits U c v (x*y) := by
    intro x hx y hy
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hy
    exact ops r hr t ht
  have unique (r : Expr) (hr : r ∈ w.dedup) (t : Expr) (ht : t ∈ w.dedup)
      (h : equivC U c (e r) (e t)) : r = t := by
    by_contra he
    exact sep r (List.mem_dedup.mp hr) t (List.mem_dedup.mp ht) ⟨he,h⟩
  refine ⟨fun t ht => leg t (List.mem_dedup.mp ht),?_,?_,?_⟩
  · apply List.Nodup.map_on _ (List.nodup_dedup _)
    intro r hr t ht he
    apply unique r hr t ht
    rw [show e r = e t from he]
    exact equivC_refl _
  · intro x
    rw [eq]
    refine ⟨closed hc v h₀ h₁ hm hs hop mem x,?_⟩
    rintro ⟨r,hr,z,hz,rfl⟩
    exact add_mem (mem r hr) (hR _ hz)
  · intro x hx y hy h
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hy
    obtain ⟨z,hz,h⟩ := h
    exact congrArg e (unique r hr t ht ⟨z,hz,by rw [← h]; change e r = e t + (e r - e t); ring⟩)

end
end ResidueCode
-- The local-to-global argument follows SubringDenominatorDepth (carl-joseph-lee, a5f9150840).
namespace AffineParameter
open NumberField IsDedekindDomain FieldSysCommon Computable QuotientCover RepTest ResidueCode
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [NumberField K]

lemma allInt (S : Finset K) : ∃ d : ℕ, 0 < d ∧ ∀ z ∈ S, IsIntegral ℤ ((d:K)*z) := by
  have : Algebra.IsAlgebraic ℤ K :=
    ⟨fun z => (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (Algebra.IsAlgebraic.isAlgebraic z)⟩
  obtain ⟨d,hd,h⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ S
  refine ⟨d.natAbs, Int.natAbs_pos.mpr hd, ?_⟩
  intro z hz
  have hh := h z hz
  rw [zsmul_eq_mul] at hh
  rw [← Int.cast_natCast,Int.natCast_natAbs]
  rcases le_total 0 d with hn|hn
  · rwa [abs_of_nonneg hn]
  · rw [abs_of_nonpos hn,Int.cast_neg,neg_mul]
    exact hh.neg

lemma localOk (s : Finset K) (x : K)
    (h : ∀ v : HeightOneSpectrum (RingOfIntegers K),
      (∀ z ∈ s, v.valuation K z ≤ 1) → v.valuation K x ≤ 1) :
    x ∈ normRing (↑s : Set K) := by
  obtain ⟨d,hd,hx⟩ := allInt {x}
  let n := d * Module.finrank ℚ K
  have b : d ^ Module.finrank ℚ K ≤ 2^n := by
    unfold n
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _
  apply PurePower.closure (T := PurePower.test s n)
  · rintro z (rfl|⟨t,ht,rfl⟩)
    · exact one_mem _
    · exact (normRing (↑s : Set K)).pow_mem (Algebra.subset_adjoin (Set.mem_union_left _ ht)) _
  apply PurePower.byMultipliers ((s.finite_toSet.image _).insert _) (Set.mem_insert ..)
  intro y hy
  have y0 : IsIntegral ℤ y := by simpa using hy 1 (Set.mem_insert ..)
  suffices H : ∀ v : HeightOneSpectrum (RingOfIntegers K), v.valuation K (y*x) ≤ 1 by
    obtain ⟨w,e⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K _ H
    rw [← e]
    exact w.property
  intro v
  rw [map_mul]
  by_cases all : ∀ t ∈ s, v.valuation K t ≤ 1
  · simpa only [one_mul] using mul_le_mul' (PurePower.integer v y0) (h v all)
  push Not at all
  obtain ⟨t,ht,big⟩ := all
  have small := PurePower.integer v (hy (t^n) (.inr ⟨t,ht,rfl⟩))
  rw [map_mul] at small
  exact (mul_le_mul' le_rfl (PurePower.compare v hd b
    (PurePower.integer v (hx x (by simp))) big)).trans small

set_option maxHeartbeats 400000 in
lemma localBound (v : HeightOneSpectrum (RingOfIntegers K)) (x : K)
    (d : ℕ) (hd : 0 < d) (n : ℕ) (f : ℕ → K)
    (hf : ∀ i < n, IsIntegral ℤ (d*f i) ∧ IsIntegral ℤ (d*(f i)⁻¹))
    (hi : ∃ i < n, 0 < i ∧ f i ≠ 0)
    (hv : v.valuation K (∑ i ∈ Finset.range n, f i*x^i) ≤ 1) :
    v.valuation K ((d:K)^2*x) ≤ 1 := by
  let w := v.valuation K
  by_contra! bad
  change 1 < w _ at bad
  rw [map_mul,map_pow] at bad
  have wd : w (d:K) ≤ 1 := PurePower.integer v (isIntegral_natCast d)
  have pd : 0 < w (d:K) := by exact lt_of_le_of_ne zero_le (Ne.symm (by simp [w,hd.ne']))
  have big : 1 < w x := bad.trans_le (by
    simpa using mul_le_mul' (pow_le_pow_left' wd 2) (le_refl (w x)))
  let s := (Finset.range n).filter fun i => f i ≠ 0
  obtain ⟨i,hin,hi,hn⟩ := hi
  have his : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hin,hn⟩
  let j := s.max' ⟨i,his⟩
  have hj : j ∈ s := Finset.max'_mem _ _
  have jpos : 1 ≤ j := hi.trans_le (Finset.le_max' _ _ his)
  obtain ⟨hj',hj0⟩ := Finset.mem_filter.mp hj
  have lo : w (d:K) ≤ w (f j) := by
    have h := PurePower.integer v (hf j (Finset.mem_range.mp hj')).2
    change w _ ≤ 1 at h
    rw [map_mul,map_inv₀,← div_eq_mul_inv,div_le_iff₀ (by exact lt_of_le_of_ne zero_le (Ne.symm (by simp [w,hj0]))),one_mul] at h
    exact h
  have large : 1 < w (f j*x^j) := by
    rw [map_mul,map_pow]
    apply bad.trans_le
    have c : w (d:K)^2 ≤ w (f j) := by rw [sq]; exact (mul_le_of_le_one_right' wd).trans lo
    exact mul_le_mul' c (by simpa using pow_le_pow_right₀ big.le jpos)
  change w _ ≤ 1 at hv
  apply large.not_ge
  rw [w.map_sum_eq_of_lt hj'] at hv
  · exact hv
  intro k hk
  obtain ⟨hkn,hkj⟩ := Finset.mem_sdiff.mp hk
  by_cases hz : f k = 0
  · rw [hz,zero_mul,map_zero]
    exact zero_lt_one.trans large
  have kle : k+1 ≤ j := lt_of_le_of_ne
    (Finset.le_max' s k (Finset.mem_filter.mpr ⟨hkn,hz⟩)) (by simpa using hkj)
  have u := PurePower.integer v (hf k (Finset.mem_range.mp hkn)).1
  change w _ ≤ 1 at u
  rw [map_mul] at u
  have lt : w (f k) < w (f j)*w x := by
    apply (mul_lt_mul_iff_right₀ pd).mp
    apply (u.trans_lt bad).trans_le
    rw [sq,← mul_assoc]
    exact mul_le_mul' (mul_le_mul' le_rfl lo) le_rfl
  rw [map_mul,map_pow,map_mul,map_pow]
  apply (mul_lt_mul_of_pos_right lt (pow_pos (zero_lt_one.trans big) k)).trans_le
  rw [mul_assoc,← pow_succ']
  exact mul_le_mul' le_rfl (pow_le_pow_right₀ big.le kle)

def size (p : P) := p.foldr (fun t n => max (t.2.1+1) n) 1
def width (F : List P) := F.foldr (fun p n => max (size p) n) 1
def coeff (p : P) (i : ℕ) : A :=
  p.foldr (fun t r => if t.2 = (i,0) then addA t.1 r else r) []
def ev (a x : K) (p : P) : K :=
  (p.map (fun t => val a t.1 * x ^ t.2.1 * (0:K) ^ t.2.2)).sum
lemma size_le {F : List P} {p : P} (h : p ∈ F) : size p ≤ width F := by
  induction F with
  | nil => simp at h
  | cons u F ih =>
    change size p ≤ max (size u) (width F)
    rcases List.mem_cons.mp h with rfl|h
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih h)
lemma evalSum (a x : K) (p : P) (n : ℕ) (hn : size p ≤ n) :
    ev a x p = ∑ i ∈ Finset.range n, val a (coeff p i) * x^i := by
  induction p with
  | nil => simp [ev,coeff,val,pol]
  | cons t p ih =>
    change max (t.2.1+1) (size p) ≤ n at hn
    obtain ⟨hi,hp⟩ := max_le_iff.mp hn
    have step (i) : val a (coeff (t::p) i) =
        (if t.2 = (i,0) then val a t.1 else 0) + val a (coeff p i) := by
      unfold coeff
      rw [List.foldr_cons]
      split <;> simp [*,val_addA]
    simp only [step,add_mul,Finset.sum_add_distrib,← ih hp]
    change _ + ev a x p = _ + ev a x p
    congr 1
    by_cases h : t.2.2 = 0
    · rw [Finset.sum_eq_single_of_mem t.2.1 (Finset.mem_range.mpr hi)]
      · rw [ite_eq_left (show t.2 = (t.2.1,0) from Prod.ext rfl h)]; simp [h]
      · intro i _ hne
        simp [show t.2 ≠ (i,0) from fun e => hne (congrArg Prod.fst e).symm]
    · have bad (i : ℕ) : t.2 ≠ (i,0) := fun e => h (congrArg Prod.snd e)
      simp [bad,zero_pow h]
lemma widthC : Computable width := by
  have cs : Computable size :=
    foldC Computable.id (const 1)
      (b:=fun (_ : P) (t : (A × ℕ × ℕ) × ℕ) => max (t.1.2.1+1) t.2)
      (Primrec.nat_max.to_comp.comp (Primrec.succ.to_comp.comp
        (fst.comp (snd.comp (fst.comp snd)))) (snd.comp snd)).to₂
  exact foldC Computable.id (const 1)
    (b:=fun (_ : List P) (t : P × ℕ) => max (size t.1) t.2)
    (Primrec.nat_max.to_comp.comp (cs.comp (fst.comp snd)) (snd.comp snd)).to₂
lemma coeffC : Computable₂ coeff := by
  let T := A × ℕ × ℕ
  have test : PrimrecRel (fun t : P × ℕ => fun b : T × A => b.1.2 = (t.2,0)) :=
    Primrec.eq.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
      ((Primrec.snd.comp Primrec.fst).pair (Primrec.const 0))
  refine foldC fst (const ([] : A)) (b:=fun (t : P × ℕ) (b : T × A) =>
    if b.1.2 = (t.2,0) then addA b.1.1 b.2 else b.2)
    ?_
  apply (Computable.cond test.decide.to_comp (addAC.comp (fst.comp (fst.comp snd)) (snd.comp snd))
      (snd.comp snd)).of_eq
  rintro ⟨t,b⟩
  by_cases h : b.1.2 = (t.2,0) <;> simp [h]

def Clear (a : K) (F : List P) (d : ℕ) :=
  0 < d ∧ IsIntegral ℤ ((d:K)*a) ∧ ∀ p ∈ F, ∀ i < width F,
   IsIntegral ℤ ((d:K)*val a (coeff p i)) ∧ IsIntegral ℤ ((d:K)*(val a (coeff p i))⁻¹)
def Works (a : K) (s : Gen) (F : List P) (x : K) :=
  ∀ p ∈ F, ev a x p ∈ normRing (S a s)
lemma scaled (a : K) (s : Gen) (F : List P) (d : ℕ) (hd : Clear a F d)
    (x : K) (hx : Works a s F x) :
    Works a s F 0 ∨ (d:K)^2*x ∈ normRing (S a s) := by
  by_cases h : ∃ p ∈ F, ∃ i < width F, 0 < i ∧ val a (coeff p i) ≠ 0
  · right
    obtain ⟨p,hp,hi⟩ := h
    refine localOk (s.map (val a)).toFinset _ ?_
    intro v hvs
    apply localBound v x d hd.1 _ _ (hd.2.2 p hp) hi
    rw [← evalSum a x p _ (size_le hp)]
    exact PurePower.bounded v hvs (hx p hp)
  · left
    intro p hp
    have eq : ev a 0 p = ev a x p := by
      rw [evalSum a 0 p _ (size_le hp),evalSum a x p _ (size_le hp)]
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hi0 : i = 0
      · simp [hi0]
      have hz : val a (coeff p i) = 0 := by
        by_contra ne
        exact h ⟨p,hp,i,Finset.mem_range.mp hi,Nat.pos_of_ne_zero hi0,ne⟩
      simp [hz]
    rw [eq]
    exact hx _ hp

lemma powGap (O : Subalgebra ℤ K) {u v z t : K}
    (hu : u ∈ O) (hv : v ∈ O) (hz : z ∈ O) (h : u-v = t*z) (i : ℕ) :
    ∃ w ∈ O, u^i-v^i=t*w := by
  induction i with
  | zero => exact ⟨0,zero_mem _,by simp⟩
  | succ i ih =>
    obtain ⟨w,hw,e⟩ := ih
    refine ⟨w*u+v^i*z,add_mem (mul_mem hw hu) (mul_mem (pow_mem hv i) hz),?_⟩
    rw [pow_succ,pow_succ]
    linear_combination u*e+v^i*h

def period (d D n : ℕ) := d*D^n
lemma shift (a : K) (s : Gen) (F : List P) (d D : ℕ) (hd : Clear a F d) (hD : 0 < D)
    (x z : K) (hx : Works a s F x) (hxD : (D:K)*x ∈ normRing (S a s))
    (hz : z ∈ normRing (S a s)) : Works a s F (x+(period d D (width F):K)*z) := by
  let O := normRing (S a s)
  let y := x+(period d D (width F):K)*z
  have hyD : (D:K)*y ∈ O := by
    unfold y
    rw [mul_add]
    exact add_mem hxD (mul_mem (natCast_mem O _) (mul_mem (natCast_mem O _) hz))
  intro p hp
  have diff : ev a y p - ev a x p ∈ O := by
    rw [evalSum a y p _ (size_le hp),evalSum a x p _ (size_le hp),← Finset.sum_sub_distrib]
    apply O.sum_mem
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hsub : (D:K)*y-(D:K)*x = ((D:K)^i*(d:K))*((D:K)^((width F+1)-i)*z) := by
      unfold y period
      push_cast
      rw [mul_right_comm ((D:K)^i) _ _,← mul_assoc ((D:K)^i),← pow_add,
        Nat.add_sub_of_le (by omega : i ≤ width F+1),pow_succ]
      ring
    obtain ⟨w,hw,eq⟩ := powGap O hyD hxD
      (mul_mem (pow_mem (natCast_mem O D) _) hz) hsub i
    have e : y^i-x^i = (d:K)*w := by
      apply mul_left_cancel₀ (pow_ne_zero i (show (D:K) ≠ 0 by exact_mod_cast hD.ne'))
      rw [mul_sub,← mul_pow,← mul_pow,← mul_assoc]
      exact eq
    rw [← mul_sub,e,mul_left_comm,← mul_assoc]
    exact mul_mem (Algebra.subset_adjoin (Set.mem_union_right _ (hd.2.2 p hp i hi').1)) hw
  exact sub_add_cancel (ev a y p) (ev a x p) ▸ O.add_mem diff (hx p hp)

def num (m : ℕ) : A := (List.range m).foldr (fun _ r => addA [1] r) []
lemma numC : Computable num :=
  foldC Primrec.list_range.to_comp (const []) (b := fun _ p => addA [1] p.2)
    (addAC.comp (const _) (snd.comp snd)).to₂
lemma vn (a : K) (m : ℕ) : val a (num m) = m := by
  have add (w : List ℕ) (b : A) :
      val a (w.foldr (fun _ r => addA [1] r) b) = (w.length : K) + val a b := by
    induction w with
    | nil => simp
    | cons i w hw =>
      rw [List.foldr_cons,val_addA,hw,show val a [1] = 1 by simp [val,pol]]
      simp; ring
  unfold num
  rw [add]
  simp [val,pol]

def valid (a : K) (l : A) := minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤
def enlarge (s : Gen) (d : ℕ) := mulA (num d) [0,1] :: s
lemma enlargeC : Computable₂ enlarge :=
  (list_cons.comp (mulAC.comp (numC.comp snd) (const [0,1])) fst).to₂
lemma extRing (a : K) (l : A) (hv : valid a l) (s : Gen) (F : List P)
    (d : ℕ) (hd : Clear a F d) :
    Algebra.adjoin ℚ (S a (enlarge s d)) = ⊤ ∧
    normRing (S a (enlarge s d)) = normRing (S a s) := by
  have he : S a (enlarge s d) = insert ((d:K)*a) (S a s) := by
    simp [S,enlarge,val_mulA,vn,show val a [0,1] = a by simp [val,pol]]
  rw [he]
  constructor
  · apply top_unique
    rw [← hv.2]
    apply Algebra.adjoin_le
    apply Set.singleton_subset_iff.mpr
    let R := Algebra.adjoin ℚ (insert ((d:K)*a) (S a s))
    have h : (d:K)*a ∈ R := Algebra.subset_adjoin (Set.mem_insert _ _)
    have hm := R.smul_mem h (d:ℚ)⁻¹
    rw [Algebra.smul_def,map_inv₀,map_natCast,inv_mul_cancel_left₀
      (show (d:K) ≠ 0 by exact_mod_cast hd.1.ne')] at hm
    exact hm
  · unfold normRing
    rw [Set.insert_union,Set.insert_eq_of_mem (Set.mem_union_right _ hd.2.1)]

abbrev Inputs := A × Gen × List P × Gen
set_option maxHeartbeats 400000 in
lemma clearProgram :
    ∃ f : Inputs →. ℕ, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K)
      (l : A), valid a l → ∀ (s : Gen) (F : List P) (D : Gen),
      ∃ d ∈ f (l,s,F,D), Clear a F d := by
  obtain ⟨test,ct,st⟩ := Conjectures.CenterManuscripts.FieldIntegralDecision
  obtain ⟨inv,ci,si⟩ := Conjectures.CenterManuscripts.FieldPowerInverse
  let inv0 (l x : A) := bif isZeroA l x then [] else inv (l,x)
  have ci0 : Computable₂ inv0 := Computable.cond isZeroAC (const []) ci
  let good (z : (A × ℕ) × A) := test (z.1.1,mulA (num z.1.2) z.2)
  have cg : Computable good := ct.comp ((fst.comp fst).pair (mulAC.comp
    (numC.comp (snd.comp fst)) snd))
  let pair (z : (A × ℕ) × A) := good z && good (z.1,inv0 z.1.1 z.2)
  have cp : Computable pair := Primrec.and.to_comp.comp cg
    (cg.comp (fst.pair (ci0.comp (fst.comp fst) snd)))
  let ok (u : Inputs) (k : ℕ) := good ((u.1,k+1),[0,1]) &&
    u.2.2.1.all (fun p => (List.range (width u.2.2.1)).all
      fun j => pair ((u.1,k+1),coeff p j))
  have ck : Computable₂ ok := by
    have cl : Computable (fun z : Inputs × ℕ => (z.1.1,z.2+1)) :=
      (fst.comp fst).pair (Primrec.succ.to_comp.comp snd)
    have cf : Computable (fun z : Inputs × ℕ => z.1.2.2.1) :=
      fst.comp (snd.comp (snd.comp fst))
    have cb : Computable₂ (fun z : Inputs × ℕ => fun p : P =>
        (List.range (width z.1.2.2.1)).all fun j => pair ((z.1.1,z.2+1),coeff p j)) :=
      allC (Primrec.list_range.to_comp.comp (widthC.comp (cf.comp fst)))
        (cp.comp ((cl.comp (fst.comp fst)).pair (coeffC.comp (snd.comp fst) snd))).to₂
    exact (Primrec.and.to_comp.comp (cg.comp (cl.pair (const [0,1]))) (allC cf cb)).to₂
  obtain ⟨find,hf,sf⟩ := FieldSysCommon.search ck
  refine ⟨_,hf.map (Primrec.succ.to_comp.comp snd).to₂,?_⟩
  intro K _ _ a l hv s F D
  let u : Inputs := (l,s,F,D)
  have invok (x : A) : val a (inv0 l x) = (val a x)⁻¹ := by
    unfold inv0
    by_cases h : val a x = 0
    · rw [(isZeroA_iff a hv.1 x).mpr h,h]; simp [val,pol]
    · have hh : isZeroA l x = false := Bool.eq_false_iff.mpr (fun hz => h ((isZeroA_iff a hv.1 x).mp hz))
      rw [hh]
      exact eq_inv_of_mul_eq_one_right (si K a l hv x h).1
  have hand (k : ℕ) (x : A) : good ((l,k),x) = true ↔ IsIntegral ℤ ((k:K)*val a x) := by
    apply (st K a l hv (mulA (num k) x)).trans
    change IsIntegral ℤ (val a (mulA (num k) x)) ↔ _
    rw [val_mulA,vn]
  have iffok (k : ℕ) : ok u k = true ↔ Clear a F (k+1) := by
    simp only [ok,u,pair,Bool.and_eq_true,List.all_eq_true,List.mem_range,hand,invok,
      show val a [0,1] = a by simp [val,pol],Clear,Nat.succ_pos,true_and]
  let vals := (F.toFinset ×ˢ Finset.range (width F)).image (fun t => val a (coeff t.1 t.2))
  obtain ⟨d,hd,h⟩ := allInt (insert a (vals ∪ vals.image (fun x => x⁻¹)))
  have hex : Clear a F d := by
    refine ⟨hd,h a (by simp),?_⟩
    intro p hp i hi
    have ht : val a (coeff p i) ∈ vals :=
      Finset.mem_image.mpr ⟨(p,i),by simp [hp,hi],rfl⟩
    exact ⟨h _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ ht)),
      h _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht)))⟩
  obtain ⟨k,hk,he⟩ := sf u ⟨d-1,(iffok _).mpr (by rwa [Nat.sub_add_cancel hd])⟩
  exact ⟨k+1,Part.mem_map Nat.succ hk,(iffok k).mp he⟩

abbrev Pack := Inputs × ℕ × ℕ
def scale (t : Pack) := t.2.2 * t.2.1^2
def extGen (t : Pack) := enlarge t.1.2.1 t.2.1
def index (t : Pack) : Core :=
  (t.1.1,extGen t,scale t * period t.2.1 (scale t) (width t.1.2.2.1))
def choices (t : Pack) (w : List Expr) : Gen :=
  [] :: w.map (fun r => quotient (ResidueCode.compile (extGen t) r) [] (scale t))
lemma scaleC : Computable scale :=
  Primrec.nat_mul.to_comp.comp (snd.comp snd)
    (RootC.powP.to_comp.comp (fst.comp snd) (const 2))
lemma extGenC : Computable extGen :=
  enlargeC.comp (fst.comp (snd.comp fst)) (fst.comp snd)
lemma indexC : Computable index :=
  (fst.comp fst).pair (extGenC.pair
    (Primrec.nat_mul.to_comp.comp scaleC (Primrec.nat_mul.to_comp.comp (fst.comp snd)
      (RootC.powP.to_comp.comp scaleC (widthC.comp (fst.comp (snd.comp (snd.comp fst))))))))
lemma choicesC : Computable₂ choices :=
  (list_cons.comp (const ([] : A))
    (mapC snd (g:=fun z : Pack × List Expr => fun r =>
      quotient (ResidueCode.compile (extGen z.1) r) [] (scale z.1))
      (quotientC.comp ((compileC.comp (extGenC.comp (fst.comp fst)) snd).pair
        ((const []).pair (scaleC.comp (fst.comp fst))))).to₂)).to₂

def locus (a : K) (s : Gen) (F : List P) (D : Gen) :=
  {x : K | x ∉ D.map (val a) ∧ Works a s F x}
lemma infinite_of_hit (a : K) (s : Gen) (F : List P) (D : Gen) (d : ℕ) (hd : Clear a F d)
    (x : K) (hx : Works a s F x) : (locus a s F D).Infinite := by
  obtain ⟨m,hm,hi⟩ := allInt {x}
  have hm' : (m:K)*x ∈ normRing (S a s) :=
    Algebra.subset_adjoin (Set.mem_union_right _ (hi x (by simp)))
  let g := fun i : ℕ => x+(period d m (width F):K)*(i:K)
  have hinj : Function.Injective g := by
    intro i j h
    have nz : (period d m (width F):K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (mul_pos hd.1 (pow_pos hm _)).ne'
    exact_mod_cast mul_left_cancel₀ nz (add_left_cancel h : (_:K)*i = _*j)
  have all : (Set.range g) ⊆ locus a s F D ∪ (↑(D.map (val a)).toFinset : Set K) := by
    rintro y ⟨i,rfl⟩
    by_cases hz : g i ∈ D.map (val a)
    · exact .inr (List.mem_toFinset.mpr hz)
    · exact .inl ⟨hz,shift a s F d m hd hm x (i:K) hx hm' (natCast_mem _ _)⟩
  exact fun h => (Set.infinite_range_of_injective hinj) ((h.union (Finset.finite_toSet _)).subset all)

set_option maxHeartbeats 400000 in
lemma cover_ok (a : K) (l : A) (hv : valid a l) (s : Gen) (F : List P) (D : Gen)
    (d c : ℕ) (hd : Clear a F d) (hc : 0 < c)
    (hR : ∀ z ∈ normRing (S a (enlarge s d)), (c:K)*z ∈ base (S a (enlarge s d)))
    (w : List Expr) (hw : goal a (enlarge s d) (index ((l,s,F,D),d,c)).2.2 w) :
    (∃ x, Works a s F x) → ∃ t ∈ choices ((l,s,F,D),d,c) w, Works a s F (val a t) := by
  rintro ⟨x,hx⟩
  let t : Pack := ((l,s,F,D),d,c)
  let M := scale t
  let b := period d M (width F)
  have hM : 0 < M := mul_pos hc (pow_pos hd.1 _)
  have hb : 0 < b := mul_pos hd.1 (pow_pos hM _)
  have hO := (extRing a l hv s F d hd).2
  rcases scaled a s F d hd x hx with hz|hz
  · exact ⟨[],List.mem_cons_self,by simpa [show val a [] = 0 by simp [val,pol]] using hz⟩
  have incl : ∀ y ∈ normRing (S a (enlarge s d)), ((M*b:ℕ):K)*y ∈ base (S a (enlarge s d)) := by
    intro y hy
    change (((c*d^2*b:ℕ):K)*y) ∈ _
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,mul_assoc,mul_assoc]
    exact hR _ (mul_mem (pow_mem (natCast_mem _ _) _) (mul_mem (natCast_mem _ _) hy))
  have hMx : (M:K)*x ∈ base (S a (enlarge s d)) := by
    change (((c*d^2:ℕ):K)*x) ∈ _
    rw [Nat.cast_mul,Nat.cast_pow,mul_assoc]
    exact hR _ (by rwa [hO])
  obtain ⟨_,_,hh,_⟩ := table_spec a (enlarge s d) (M*b) (mul_pos hM hb) incl w hw
  obtain ⟨r,hr,z,hz',he⟩ := (hh _).mp hMx
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
  let q := quotient (ResidueCode.compile (enlarge s d) u) [] M
  refine ⟨q,List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨u,List.mem_dedup.mp hu,rfl⟩)),?_⟩
  have hMx' : (M:K)*x ∈ normRing (S a s) := by
    rw [← hO]
    exact (show base (S a (enlarge s d)) ≤ normRing (S a (enlarge s d)) from
      Algebra.adjoin_mono Set.subset_union_left) hMx
  rw [hO] at hz'
  have eq : val a q = x+(b:K)*(-z) := by
    unfold q
    rw [val_quotient _ _ _ hM,compile_spec,
      show val a [] = 0 by simp [val,pol], sub_zero,
      div_eq_iff (show (M:K) ≠ 0 by exact_mod_cast hM.ne')]
    rw [Nat.cast_mul] at he
    unfold Ev at he
    linear_combination -he
  rw [eq]
  exact shift a s F d M hd hM x (-z) hx hMx' (neg_mem hz')

abbrev Cover := Gen × Gen
set_option maxHeartbeats 400000 in
lemma coverProgram :
    ∃ f : Inputs →. Cover, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K)
      (l : A), valid a l → ∀ (s : Gen) (F : List P) (D : Gen),
      ∃ r ∈ f (l,s,F,D), Algebra.adjoin ℚ (S a r.1) = ⊤ ∧
        normRing (S a r.1) = normRing (S a s) ∧
        ((∃ x, Works a s F x) → ∃ t ∈ r.2, Works a s F (val a t)) ∧
        ((∃ x, Works a s F x) → (locus a s F D).Infinite) := by
  obtain ⟨g,cg,sg⟩ := Conjectures.CenterManuscripts.SubringNormalizationTest
  obtain ⟨m,cm,sm⟩ := Conjectures.CenterManuscripts.SubringExtendMultiplier
    Conjectures.CenterManuscripts.SubringIntegralMultiplier
  obtain ⟨f,cf,sf⟩ := clearProgram
  obtain ⟨table,ct,st⟩ := findP (examineP cg)
  let next (t : Inputs) (d : ℕ) := (m (t.1,enlarge t.2.1 d)).map (fun c => (t,d,c))
  have cn : Partrec₂ next := by
    have ci : Computable (fun z : Inputs × ℕ => (z.1.1,enlarge z.1.2.1 z.2)) :=
      (fst.comp fst).pair (enlargeC.comp (fst.comp (snd.comp fst)) snd)
    exact (cm.comp ci).map ((fst.comp fst).pair ((snd.comp fst).pair snd)).to₂
  let finish (t : Pack) := (table (index t)).map (fun w => (extGen t, choices t w))
  have ce : Partrec finish :=
    (ct.comp indexC).map ((extGenC.comp fst).pair (choicesC.comp fst snd)).to₂
  refine ⟨fun t => ((f t).bind (next t)).bind finish,
    (cf.bind cn).bind (ce.comp snd).to₂,?_⟩
  intro K _ _ a l hv s F D
  obtain ⟨d,hd,h⟩ := sf K a l hv s F D
  obtain ⟨top,ho⟩ := extRing a l hv s F d h
  obtain ⟨c,hc,hp,hr⟩ := sm K a l hv (enlarge s d) top
  let t : Pack := ((l,s,F,D),d,c)
  have pos : 0 < (index t).2.2 := by
    have hd' := h.1
    dsimp only [index,t,scale,period]
    positivity
  obtain ⟨w,hw,hok⟩ := st (index t) (goal a (enlarge s d) (index t).2.2)
    (examine_ok a l _ _ pos g (sg K a l hv (enlarge s d) top))
    (hasTable a _ _ pos)
  refine ⟨(extGen t,choices t w),Part.mem_bind (Part.mem_bind hd
    (Part.mem_map (fun c => ((l,s,F,D),d,c)) hc)) (Part.mem_map _ hw),
    top,ho,cover_ok a l hv s F D d c h hp hr w hok,?_⟩
  rintro ⟨x,hx⟩
  exact infinite_of_hit a s F D d h x hx

abbrev Job := Inputs × Cover
abbrev Result := Option Gen × A
def testG (e : A × A → P → A) (g : CheckO) (z : (Job × A) × P) :=
  g (z.1.1.1.1,z.1.1.2.1,e (z.1.2,[]) z.2)
def rows (t : Job × A) := t.1.1.2.2.1
lemma generic {e : A × A → P → A} (ce : Computable₂ e) {g : CheckO} (cg : Partrec g) :
    Partrec (allL rows (testG e g)) := by
  have ca : Computable (fun z : (Job × A) × P => (z.1.2,([] : A))) :=
    (snd.comp fst).pair (const [])
  have cb : Computable (fun z : (Job × A) × P => e (z.1.2,[]) z.2) :=
    ce.comp ca snd
  have cc : Computable (fun z : (Job × A) × P => (z.1.1.1.1,z.1.1.2.1,e (z.1.2,[]) z.2)) :=
    (fst.comp (fst.comp (fst.comp fst))).pair ((fst.comp (snd.comp (fst.comp fst))).pair cb)
  have c : Partrec (testG e g) := cg.comp cc
  have cr : Computable rows := fst.comp (snd.comp (snd.comp (fst.comp fst)))
  exact allP cr c
def check (g : CheckO) := allL rows (testG (fun z p => evalPolyA p z.1 z.2) g)
lemma checkP {g : CheckO} (cg : Partrec g) : Partrec (check g) :=
  generic evalPolyAC cg
def avoid (t : Job × A) :=
  !(t.1.1.2.2.2.any fun q => eqA t.1.1.1 t.2 q)
lemma avoidC : Computable avoid :=
  Primrec.not.to_comp.comp (anyC (snd.comp (snd.comp (snd.comp (fst.comp fst))))
    (g:=fun t : Job × A => fun q => eqA t.1.1.1 t.2 q)
    (eqAC.comp ((fst.comp (fst.comp (fst.comp fst))).pair ((snd.comp fst).pair snd))).to₂)
def answer (a : K) (Y : Set K) (r : Result) : Prop := match r.1 with
  | none => Y.Infinite ∧ val a r.2 ∈ Y
  | some w => let v := w.map (val a); v.Nodup ∧ (∀ x : K, x ∈ v ↔ x ∈ Y)

set_option maxHeartbeats 400000 in
theorem solve :
    ∃ f : Inputs →. Result, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K]
      (a : K) (l : A), valid a l → ∀ s F D,
      ∃ z ∈ f (l,s,F,D), answer a (locus a s F D) z := by
  classical
  obtain ⟨f,cf,sf⟩ := coverProgram
  obtain ⟨g,cg,sg⟩ := Conjectures.CenterManuscripts.SubringNormalizationTest
  obtain ⟨pickX,cp,sp⟩ := findP (bothP avoidC.partrec (checkP cg))
  let has := existsL (fun u : Job => u.2.2) (check g)
  have ch : Partrec has := existsP (snd.comp snd) (checkP cg)
  let empty : Result := (some [],[])
  let action (u : Job) (b : Bool) : Part Result :=
    bif b then (pickX u).map (fun x => (none,x)) else Part.some empty
  have ca : Partrec₂ action := by
    apply Partrec.cond snd
    · exact (cp.comp fst).map ((const (none : Option Gen)).pair snd).to₂
    · exact (const empty).partrec
  let run (u : Job) := (has u).bind (action u)
  have cr : Partrec run := ch.bind ca
  refine ⟨fun t => (f t).bind fun r => run (t,r),cf.bind cr.to₂,?_⟩
  intro K _ _ a l hv s F D
  obtain ⟨r,hr,htop,he,cover,inf⟩ := sf K a l hv s F D
  let u : Job := ((l,s,F,D),r)
  have ck (x : A) : reflectsP (check g (u,x)) (Works a s F (val a x)) := by
    apply all_ok (P:=fun p => ev a (val a x) p ∈ normRing (S a s))
    intro p hp
    obtain ⟨b,hb,he'⟩ := sg K a l hv r.1 htop (evalPolyA p x [])
    refine ⟨b,hb,he'.trans ?_⟩
    change val a (evalPolyA p x []) ∈ normRing (S a r.1) ↔ _
    rw [he,val_evalPolyA,show val a [] = 0 by simp [val,pol]]
    rfl
  have av (x : A) : reflectsP (Part.some (avoid (u,x))) (val a x ∉ D.map (val a)) := by
    refine ⟨_,Part.mem_some _,?_⟩
    change (!(D.any (fun q => eqA l x q))) = true ↔ _
    simp only [Bool.not_eq_true',List.any_eq_false,List.mem_map]
    constructor
    · rintro h ⟨z,hz,he⟩
      exact h z hz ((eqA_iff a hv.1 _ _).mpr he.symm)
    · intro h z hz
      exact fun e => h ⟨z,hz,((eqA_iff a hv.1 _ _).mp e).symm⟩
  have sel (x : A) : reflectsP (both (fun t => Part.some (avoid t)) (check g) (u,x))
      (val a x ∈ locus a s F D) := by
    exact both_ok (f:=fun t => Part.some (avoid t)) (av x) (ck x)
  obtain ⟨b,hb,he'⟩ := (show reflectsP (has u) (∃ x ∈ r.2, Works a s F (val a x)) from
    exists_ok (xs:=fun t : Job => t.2.2) (u:=u) (f:=check g)
      (P:=fun x => Works a s F (val a x)) (fun x _ => ck x))
  cases b with
  | false =>
    have no : ∀ x, x ∉ locus a s F D := by
      intro x hx
      exact Bool.false_ne_true (he'.mpr (cover ⟨x,hx.2⟩))
    refine ⟨empty,Part.mem_bind hr (Part.mem_bind hb (Part.mem_some _)),?_⟩
    simp [empty,answer,no]
  | true =>
    obtain ⟨x,_,hx⟩ := he'.mp rfl
    have hi := inf ⟨_,hx⟩
    obtain ⟨y,hy⟩ := hi.nonempty
    obtain ⟨w,hw⟩ := IntegralSpans.onto hv.2 y
    obtain ⟨z,hz,good⟩ := sp u (fun t => val a t ∈ locus a s F D) sel ⟨w,by rwa [hw]⟩
    exact ⟨(none,z),Part.mem_bind hr (Part.mem_bind hb
      (Part.mem_map (fun t => (none,t)) hz)),hi,good⟩
end
end AffineParameter

theorem Conjectures.CenterManuscripts.IntegralAffineParameters : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let B := List A; let T := List (ℤ × List ℕ); let S := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => (↑(s.map (val a)).toFinset : Set K); let R := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s); let O := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s ∪ {x : K | IsIntegral ℤ x}); let ev := fun {K : Type} [Field K] [NumberField K] (a : K) (u : K × K) (p : P) => (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum; let answer := fun {K : Type} [Field K] [NumberField K] (a : K) (Y : Set K) (r : Option B × A) => match r.1 with | none => Y.Infinite ∧ val a r.2 ∈ Y | some w => let v := w.map (val a); v.Nodup ∧ (∀ x : K, (x ∈ v ↔ x ∈ Y)); ∃ f : A × B × List P × B →. (Option B × A), Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ (s : B) (F : List P) (D : B), ∃ r ∈ f (l,s,F,D), answer a {x | x ∉ D.map (val a) ∧ ∀ p ∈ F, ev a (x,0) p ∈ O a s} r) := by
  intro A P pol valid val Z B T S R O ev answer
  obtain ⟨f,hf,h⟩ := AffineParameter.solve
  refine ⟨f,hf,?_⟩
  intro K _ _ a l hv s F D
  obtain ⟨⟨o,x⟩,hx,ha⟩ := h K a l hv s F D
  refine ⟨(o,x),hx,?_⟩
  cases o <;> exact ha
