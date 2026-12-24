import Mathlib
import Conjectures.CenterManuscripts.FieldSystemVerification
import Conjectures.CenterManuscripts.SubringNormalizationTest
import Conjectures.CenterManuscripts.SubringExtendMultiplier
import Conjectures.CenterManuscripts.SubringIntegralMultiplier

/- Taoyu Zhu, Hilbert's Tenth Problem in Two Variables: Number Fields and
   Finitely Generated Subrings, section 7 (53bd725dcc), ReducedRingFactor.
   For c O contained in R, compute representatives of R modulo c^2 O.
   Divide each representative by c and keep the quotients in O.
   Together with the given generators they generate O, since subtracting
   a lifted representative from x in O leaves an element of c O.

   Adapted from our SubringResidueAlgorithm e2b5559d6a0ae30a48ddf867a20d8cee1d4a1e43,
   using the common arithmetic in FieldSystemVerification instead of the
   copy in FieldSystemWitness. We also use our SubringIntegralMultiplier
   5046dab67aaf6fc9d143eba9bc055939ea838429.
   Verified imports in CGandGameEngineLearner/goldbach-proofs:
   @wuumark FieldSystemVerification 1861f699cf58179e5f494fd16e7a66283ef4f31a
   @2414912497 SubringNormalizationTest 0782963ab4ce4615bd055de47fa9f12b06fb553f
   @fyyyaug SubringExtendMultiplier c096be777b257c28ef8f5e996cf59ddbbeeabd44
   @h1tz1yang FieldBoundedRootTable b3ecb0278062a9feedbf2dc09e75df455dc54c96
   (via SubringIntegralMultiplier).
-/

namespace RedFrac25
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

/- OurProof ReducedRingFactor, Taoyu Zhu, Hilbert's Tenth Problem in Two
Variables: Number Fields and Finitely Generated Subrings, §7, 53bd725dcc.
For the coefficient, bivariate and value definitions we use FieldSysCommon,
@wuumark, FieldSystemVerification, sub_d6827759bd965a1de235ddab346b3a9d,
CGandGameEngineLearner/goldbach-proofs. We expand each exponent into a list
of repeated variable indices, preserving every term in its original order. -/

namespace RedEquations25
open FieldSysCommon

abbrev N := List (A × List ℕ)

noncomputable def poly {K : Type} [Field K] [NumberField K] (a : K) (n : ℕ) (f : N) :=
  (f.map (fun t => (MvPolynomial.C (val a t.1) : MvPolynomial (Fin n) K) *
    (t.2.map (fun i => if h : i < n then
      (MvPolynomial.X (⟨i,h⟩ : Fin n) : MvPolynomial (Fin n) K) else 0)).prod :
        A × List ℕ → MvPolynomial (Fin n) K)).sum

def enc (p : P) : N :=
  p.map fun t => (t.1,List.replicate t.2.1 0 ++ List.replicate t.2.2 1)

open Primrec in
theorem encC : Computable enc := by
  have rep (i : ℕ) : Primrec (fun n : ℕ => List.replicate n i) := by
    have step : Primrec₂ (fun (_ : ℕ) (v : List ℕ) => i :: v) :=
      (list_cons.comp (const i) snd).to₂
    apply (nat_rec₁ [] step).of_eq
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,ih]
  exact (list_map Primrec.id ((fst.comp snd).pair
    (list_append.comp ((rep 0).comp (fst.comp (snd.comp snd)))
      ((rep 1).comp (snd.comp (snd.comp snd))))).to₂).to_comp

theorem legal (p : P) : ∀ t ∈ enc p, ∀ i ∈ t.2, i < 2 := by
  intro t ht i hi
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp ht
  simp only [List.mem_append,List.mem_replicate] at hi
  omega

theorem zero (K : Type) [Field K] [NumberField K] (a : K) (p : P) (u : Fin 2 → K) :
    MvPolynomial.eval u (poly a 2 (enc p)) = 0 ↔
      (p.map (fun t => val a t.1 * (u 0)^t.2.1 * (u 1)^t.2.2)).sum = 0 := by
  simp [poly,enc,List.map_map,Function.comp_def,map_list_sum,mul_assoc]


end RedEquations25

namespace FactorBasis25
open Computable FieldSysCommon QuotientCover ResidueCode RepTest
noncomputable section

abbrev Key := A × Gen
abbrev Pool := Key × Gen

def scan (g : CheckO) (v : Pool) (n : ℕ) : Part Gen :=
  Nat.rec (motive := fun _ => Part Gen) (Part.some v.1.2)
    (fun i z => z.bind fun xs => (g (v.1.1,v.1.2,v.2.getD i [])).map fun ok =>
      cond ok (v.2.getD i [] :: xs) xs) n

def keep (g : CheckO) (v : Pool) : Part Gen := scan g v v.2.length

theorem keepP {g : CheckO} (cg : Partrec g) : Partrec (keep g) := by
  have valC : Computable (fun p : Pool × ℕ × Gen => p.1.2.getD p.2.1 []) :=
    (Primrec.list_getD []).to_comp.comp (snd.comp fst) (fst.comp snd)
  have step : Partrec₂ (fun (v : Pool) (p : ℕ × Gen) =>
      (g (v.1.1,v.1.2,v.2.getD p.1 [])).map fun ok =>
        cond ok (v.2.getD p.1 [] :: p.2) p.2) :=
    ((cg.comp ((fst.comp (fst.comp fst)).pair
      ((snd.comp (fst.comp fst)).pair valC))).map
        (Computable.cond snd (list_cons.comp (valC.comp fst) (snd.comp (snd.comp fst)))
          (snd.comp (snd.comp fst))).to₂).to₂
  exact Partrec.nat_rec (list_length.comp snd) (snd.comp fst) step

theorem keepOK (g : CheckO) (v : Pool) (P : A → Prop)
    (spec : ∀ x, reflectsP (g (v.1.1,v.1.2,x)) (P x)) :
    ∃ s ∈ keep g v, ∀ x, x ∈ s ↔ x ∈ v.1.2 ∨ x ∈ v.2 ∧ P x := by
  have aux (n : ℕ) : ∃ s ∈ scan g v n, ∀ x,
      x ∈ s ↔ x ∈ v.1.2 ∨ (∃ i < n, v.2.getD i [] = x) ∧ P x := by
    induction n with
    | zero => exact ⟨_, Part.mem_some _, by simp⟩
    | succ n ih =>
      obtain ⟨s,hs,he⟩ := ih
      let y := v.2.getD n []
      obtain ⟨ok,hok,hy⟩ := spec y
      refine ⟨cond ok (y::s) s, Part.mem_bind_iff.mpr
        ⟨s,hs,Part.mem_map (fun z => cond z (y::s) s) hok⟩,?_⟩
      intro x
      have e : (∃ i < n+1, v.2.getD i [] = x) ↔ (∃ i < n, v.2.getD i [] = x) ∨ y = x := by
        constructor
        · rintro ⟨i,h,r⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h'|rfl
          · exact .inl ⟨i,h',r⟩
          · exact .inr r
        · rintro (⟨i,h,r⟩|r)
          · exact ⟨i,by omega,r⟩
          · exact ⟨n,by omega,r⟩
      rw [e]
      cases ok <;> simp only [Bool.false_eq_true,Bool.cond_false,Bool.cond_true,List.mem_cons,he] at * <;> grind
  obtain ⟨s,hs,he⟩ := aux v.2.length
  refine ⟨s,hs,?_⟩
  intro x
  rw [he]
  have eq : (∃ i < v.2.length, v.2.getD i [] = x) ↔ x ∈ v.2 := by
    constructor
    · rintro ⟨i,hi,rfl⟩
      simp [hi]
    · intro hx
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
      exact ⟨i,hi,by simp [hi]⟩
  rw [eq]

abbrev PoolSource := Key × ℕ × List Expr

def candidates (v : PoolSource) : Pool :=
  (v.1,v.2.2.map fun t => quotient (compile v.1.2 t) [] v.2.1)

theorem candidatesC : Computable candidates :=
  fst.pair (mapC (snd.comp snd) (quotientC.comp
    ((compileC.comp (snd.comp (fst.comp fst)) snd).pair
      ((const []).pair (fst.comp (snd.comp fst))))).to₂)

open scoped Classical
set_option maxHeartbeats 1000000 in
theorem basis :
    ∃ f : Key →. Gen, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K]
      (a : K) (l : A), minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤ →
      ∀ s : Gen, Algebra.adjoin ℚ (S a s) = ⊤ →
      ∃ d ∈ f (l,s), Algebra.adjoin ℚ (S a d) = ⊤ ∧ base (S a d) = normRing (S a s) := by
  classical
  obtain ⟨mul,cm,sm⟩ := Conjectures.CenterManuscripts.SubringExtendMultiplier
    Conjectures.CenterManuscripts.SubringIntegralMultiplier
  obtain ⟨g,cg,sg⟩ := Conjectures.CenterManuscripts.SubringNormalizationTest
  obtain ⟨search,cs,ss⟩ := findP (examineP cg)
  let run := fun u : Key => (mul u).bind fun c =>
    (search (u.1,u.2,c*c)).bind fun w => keep g (candidates (u,c,w.dedup))
  have rec' : Partrec run := by
    have code : Computable (fun t : Key × ℕ => (t.1.1,t.1.2,t.2*t.2)) :=
      (fst.comp fst).pair ((snd.comp fst).pair (Primrec.nat_mul.to_comp.comp snd snd))
    have k : Computable (fun v : (Key × ℕ) × List Expr => (v.1.1,v.1.2,v.2.dedup)) :=
      (fst.comp fst).pair ((snd.comp fst).pair (uniqueP.to_comp.comp snd))
    exact cm.bind ((cs.comp code).bind ((keepP cg).comp (candidatesC.comp k)).to₂).to₂
  refine ⟨run,rec',?_⟩
  intro K _ _ a l hv s hs
  obtain ⟨c,hc,hpos,hR⟩ := sm K a l hv s hs
  have hc2 := Nat.mul_pos hpos hpos
  obtain ⟨w,hw,hok⟩ := ss (l,s,c*c) (goal a s (c*c))
    (examine_ok a l s (c*c) hc2 g (sg K a l hv s hs)) (hasTable a s (c*c) hc2)
  have hR2 : ∀ z ∈ normRing (S a s), ((c*c : ℕ):K)*z ∈ base (S a s) := by
    intro z hz
    rw [Nat.cast_mul, mul_assoc]
    exact (base (S a s)).mul_mem ((base (S a s)).natCast_mem c) (hR _ hz)
  obtain ⟨_,_,cover,_⟩ := table_spec a s (c*c) hc2 hR2 w hok
  let v := candidates ((l,s),c,w.dedup)
  obtain ⟨d,hd,mem⟩ := keepOK g v (fun x => val a x ∈ normRing (S a s)) (sg K a l hv s hs)
  refine ⟨d, Part.mem_bind_iff.mpr ⟨c,hc,Part.mem_bind_iff.mpr ⟨w,hw,hd⟩⟩, ?_, ?_⟩
  · have inc : S a s ⊆ S a d := by
      intro x hx
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,(mem u).mpr (.inl hu),rfl⟩)
    exact top_unique (hs.symm.le.trans (Algebra.adjoin_mono inc))
  · have inc : S a s ⊆ S a d := by
      intro x hx
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,(mem u).mpr (.inl hu),rfl⟩)
    have basele : base (S a s) ≤ base (S a d) := Algebra.adjoin_mono inc
    apply le_antisymm
    · apply Algebra.adjoin_le
      intro x hx
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
      rcases (mem u).mp hu with hu | hu
      · exact Algebra.subset_adjoin (Or.inl (show val a u ∈ S a s from
          List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,rfl⟩)))
      · exact hu.2
    apply Algebra.adjoin_le
    intro x hx
    have hx' : x ∈ normRing (S a s) := Algebra.subset_adjoin hx
    obtain ⟨y,hy,z,hz,e⟩ := (cover _).mp (hR x hx')
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hy
    let q := quotient (compile s t) [] c
    have hq : val a q = x - (c:K)*z := by
      have cn : (c:K) ≠ 0 := by exact_mod_cast hpos.ne'
      rw [Nat.cast_mul] at e
      rw [val_quotient a _ _ hpos, compile_spec, div_eq_iff cn]
      have nil : val a [] = 0 := by simp [val,pol]
      rw [nil,sub_zero]
      change Ev a s t = _
      linear_combination -e
    have qin : q ∈ v.2 := List.mem_map.mpr ⟨t,ht,rfl⟩
    have qok : val a q ∈ normRing (S a s) := by
      rw [hq]
      exact sub_mem hx' ((normRing (S a s)).mul_mem ((normRing (S a s)).natCast_mem _) hz)
    have qmem : val a q ∈ base (S a d) :=
      Algebra.subset_adjoin (show val a q ∈ S a d from List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨q,(mem q).mpr (.inr ⟨qin,qok⟩),rfl⟩))
    rw [hq] at qmem
    exact (sub_add_cancel x ((c:K)*z)) ▸ add_mem qmem (basele (hR z hz))

end
end FactorBasis25

namespace FactorDecode25
open Computable FieldSysCommon ResidueCode
noncomputable section
abbrev Atlas := (P × P × List P) × A × A × List Expr
abbrev Ans := List (List Expr) × List Atlas
abbrev Output := List (A × A) ⊕ (A × A)
def pack (g : Gen) (es : List Expr) : A × A :=
  (compile g (es.getD 0 []),compile g (es.getD 1 []))

theorem packC : Computable₂ pack :=
  ((compileC.comp fst ((Primrec.list_getD []).to_comp.comp snd (const 0))).pair
    (compileC.comp fst ((Primrec.list_getD []).to_comp.comp snd (const 1)))).to₂

def read (g : Gen) (z : Ans) : Output :=
  Option.casesOn (motive := fun _ => Output) z.2.head?
    (Sum.inl (z.1.map (pack g))) (fun t => Sum.inr (pack g t.2.2.2))

theorem readC : Computable₂ read :=
  (Computable.option_casesOn (Primrec.list_head?.to_comp.comp (snd.comp snd))
    (Computable.sumInl.comp (mapC (fst.comp snd) (packC.comp (fst.comp fst) snd).to₂))
    (Computable.sumInr.comp (packC.comp (fst.comp fst)
      (snd.comp (snd.comp (snd.comp snd))))).to₂).to₂

variable {K : Type} [Field K] [NumberField K]
def pair (u : K × K) := [u.1,u.2]
theorem inj : Function.Injective (pair (K := K)) := by
  rintro ⟨x,y⟩ ⟨a,b⟩ h
  simpa [pair] using h

def decoded (a : K) (u : A × A) := (val a u.1,val a u.2)

theorem fromPair (a : K) (g : Gen) (e : List Expr) (u : K × K)
    (he : e.map (Ev a g) = pair u) : decoded a (pack g e) = u := by
  rcases e with _ | ⟨x,_|⟨y,t⟩⟩
  · simp [pair] at he
  · simp [pair] at he
  · simp [pair] at he
    apply Prod.ext
    · change val a (compile g x) = u.1
      rw [compile_spec]
      exact he.1
    · change val a (compile g y) = u.2
      rw [compile_spec]
      exact he.2.1

open scoped Classical
theorem finite (a : K) (g : Gen) (w : List (List Expr)) (X : Set (K × K))
    (hn : (w.map (List.map (Ev a g))).Nodup)
    (he : pair '' X = ((w.map (List.map (Ev a g))).toFinset : Set (List K))) :
    let y := (w.map (pack g)).map (decoded a)
    y.Nodup ∧ (↑y.toFinset : Set (K × K)) = X := by
  intro y
  have map : y.map pair = w.map (List.map (Ev a g)) := by
    unfold y
    rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro e h
    obtain ⟨u,_,hu⟩ := he.symm ▸ (show e.map (Ev a g) ∈
      ((w.map (List.map (Ev a g))).toFinset : Set (List K)) from
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,h,rfl⟩))
    change pair (decoded a (pack g e)) = _
    rw [fromPair a g e u hu.symm]
    exact hu
  rw [← map] at hn he
  refine ⟨hn.of_map _,?_⟩
  ext u
  have eq := Set.ext_iff.mp he (pair u)
  constructor
  · intro hu
    have hpu : pair u ∈ pair '' X := eq.mpr
      (List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,List.mem_toFinset.mp hu,rfl⟩))
    obtain ⟨v,hv,hvu⟩ := hpu
    exact inj hvu ▸ hv
  · intro hu
    obtain ⟨v,hv,hvu⟩ := List.mem_map.mp (List.mem_toFinset.mp (eq.mp ⟨u,hu,rfl⟩))
    exact List.mem_toFinset.mpr (inj hvu ▸ hv)

end
end FactorDecode25
end RedFrac25

open RedFrac25 in
open Computable in
set_option maxHeartbeats 1800000 in
theorem Conjectures.CenterManuscripts.ReducedRingFactor : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let N := List (A × List ℕ); let Inp := A × ℕ × List N; let poly := fun {K : Type} [Field K] [NumberField K] (a : K) (n : ℕ) (f : N) => (f.map (fun t => (MvPolynomial.C (val a t.1) : MvPolynomial (Fin n) K) * (t.2.map (fun i => if h : i < n then (MvPolynomial.X (⟨i,h⟩ : Fin n) : MvPolynomial (Fin n) K) else 0)).prod : A × List ℕ → MvPolynomial (Fin n) K)).sum; let ok := fun (n : ℕ) (s : List N) => ∀ f ∈ s, ∀ t ∈ f, ∀ i ∈ t.2, i < n; let dim := fun {K : Type} [Field K] [NumberField K] (a : K) (n : ℕ) (s : List N) => let L := AlgebraicClosure K; let J := Ideal.span ((MvPolynomial.map (algebraMap K L) ∘ poly a n) '' (↑s.toFinset : Set N)); ringKrullDim (MvPolynomial (Fin n) L ⧸ J); let X := fun {K : Type} [Field K] [NumberField K] (a : K) (n : ℕ) (s : List N) => {w : List K | ∃ u : Fin n → K, w = List.ofFn u ∧ ∀ f ∈ s, MvPolynomial.eval u (poly a n f) = 0}; let B := List A; let T := List (ℤ × List ℕ); let S := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => (↑(s.map (val a)).toFinset : Set K); let R := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s); let O := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s ∪ {x : K | IsIntegral ℤ x}); let evalT := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) (w : T) => (w.map (fun t => (t.1 : K) * (t.2.map (fun i => (s.map (val a)).getD i 0)).prod)).sum; let legal := fun (s : B) (w : T) => ∀ t ∈ w, ∀ i ∈ t.2, i < s.length; let C := P × P × List P; let ev := fun {K : Type} [Field K] [NumberField K] (a : K) (u : K × K) (p : P) => (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum; let U := fun {K : Type} [Field K] [NumberField K] (a : K) (c : C) => Z a c.1 \ Z a c.2.1; let φ := fun {K : Type} [Field K] [NumberField K] (a : K) (c : C) (u : K × K) => c.2.2.map (fun g => ev a u g / ev a u c.2.1); let good := fun {K : Type} [Field K] [NumberField K] (a : K) (c : C) => (Z a c.1 ∩ Z a c.2.1).Finite ∧ Set.InjOn (φ a c) (U a c); let dom := fun {K : Type} [Field K] [NumberField K] (a : K) (c : C) (L : Subalgebra ℤ K) => {u : K × K | u ∈ U a c ∧ ∀ x ∈ φ a c u, x ∈ L}; let Answer := List (List T) × List (C × A × A × List T); let spec := fun {K : Type} [Field K] [NumberField K] (a : K) (g : B) (Y : Set (List K)) (z : Answer) => let w := z.1.map (List.map (evalT a g)); w.Nodup ∧ (∀ b ∈ z.1, ∀ e ∈ b, legal g e) ∧ (∀ t ∈ z.2, let u := (val a t.2.1,val a t.2.2.1); good a t.1 ∧ (dom a t.1 (R a g)).Infinite ∧ u ∈ dom a t.1 (R a g) ∧ (∀ e ∈ t.2.2.2, legal g e) ∧ t.2.2.2.map (evalT a g) = φ a t.1 u) ∧ (Y = (↑w.toFinset : Set (List K)) ∪ ⋃ t ∈ z.2.toFinset, Set.image (φ a t.1) (dom a t.1 (R a g))) ∧ (z.2 = [] ↔ Y.Finite); let O := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s ∪ {x : K | IsIntegral ℤ x}); (∃ f : A × B × ℕ × List N →. Answer, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ (g : B) (n : ℕ) (s : List N), Algebra.adjoin ℚ (S a g) = ⊤ → ok n s → (n = 2 ∨ dim a n s ≤ 1) → ∃ z ∈ f (l,g,n,s), spec a g {w ∈ X a n s | ∀ x ∈ w, x ∈ R a g} z) → (∃ F : A × B × List P →. (List (A × A) ⊕ (A × A)), Partrec F ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ g : B, Algebra.adjoin ℚ (S a g) = ⊤ → ∀ e : List P, let X := {u : K × K | u.1 ∈ O a g ∧ u.2 ∈ O a g ∧ ∀ p ∈ e, u ∈ Z a p}; ∃ r ∈ F (l,g,e), (match r with | .inl v => let t := v.map (fun u => (val a u.1,val a u.2)); t.Nodup ∧ (↑t.toFinset : Set (K × K)) = X | .inr u => (val a u.1,val a u.2) ∈ X ∧ X.Infinite))) := by
  classical
  intro A P pol valid val Z N Inp poly ok dim X B T S R O' evalT legal C ev U φ good dom Answer spec O hyp
  obtain ⟨oracle,ho,solve⟩ := hyp
  obtain ⟨expand,hx,expand_ok⟩ := FactorBasis25.basis
  let encode := fun v : List P => v.map RedEquations25.enc
  have hc : Computable encode := FieldSysCommon.mapC Computable.id
    (RedEquations25.encC.comp snd).to₂
  let run := fun u : A × B × List P =>
    (expand (u.1,u.2.1)).bind fun d =>
      (oracle (u.1,d,2,encode u.2.2)).map (FactorDecode25.read d)
  have hr : Partrec run := by
    have tc : Computable (fun v : (A × B × List P) × B =>
        (v.1.1,v.2,2,encode v.1.2.2)) :=
      (fst.comp fst).pair (snd.pair ((const 2).pair (hc.comp (snd.comp (snd.comp fst)))))
    exact (hx.comp (fst.pair (fst.comp snd))).bind ((ho.comp tc).map
      (FactorDecode25.readC.comp (snd.comp fst) snd).to₂).to₂
  refine ⟨run,hr,?_⟩
  intro K _ _ a l hl g hg e Y
  obtain ⟨d,hd,gen,ringEq⟩ := expand_ok K a l hl g hg
  change R a d = O a g at ringEq
  have legalE : ok 2 (encode e) := by
    intro q hq
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hq
    exact RedEquations25.legal p
  obtain ⟨⟨w,v⟩,hs,ans⟩ := solve K a l hl d 2 (encode e) gen legalE (.inl rfl)
  refine ⟨FactorDecode25.read d (w,v),Part.mem_bind_iff.mpr
    ⟨d,hd,Part.mem_map (FactorDecode25.read d) hs⟩,?_⟩
  have eq : {u ∈ X a 2 (encode e) | ∀ x ∈ u, x ∈ R a d} = FactorDecode25.pair '' Y := by
    rw [ringEq]
    ext u
    constructor
    · rintro ⟨⟨z,rfl,hz⟩,mem⟩
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero] at mem ⊢
      refine ⟨(z 0,z 1),⟨mem _ (by simp), mem _ (by simp), ?_⟩,rfl⟩
      intro p hp
      exact (RedEquations25.zero K a p z).mp (hz _ (List.mem_map.mpr ⟨p,hp,rfl⟩))
    · rintro ⟨⟨x,y⟩,⟨hx,hy,sol⟩,rfl⟩
      constructor
      · refine ⟨![x,y],by simp [FactorDecode25.pair,List.ofFn_succ],?_⟩
        intro q hq
        obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
        exact (RedEquations25.zero K a p ![x,y]).mpr (sol _ hp)
      · simp [FactorDecode25.pair,hx,hy]
  rw [eq] at ans
  obtain ⟨nd,_,charts,union,fin⟩ := ans
  cases v with
  | nil =>
    have he : FactorDecode25.pair '' Y =
        (↑(w.map (List.map (evalT a d))).toFinset : Set (List K)) := by simpa using union
    exact FactorDecode25.finite a d w Y nd he
  | cons t ts =>
    obtain ⟨_,_,mem,_,repr⟩ := charts t (by simp)
    let u := (val a t.2.1,val a t.2.2.1)
    have inside : φ a t.1 u ∈ FactorDecode25.pair '' Y := by
      rw [union]
      exact Or.inr (Set.mem_iUnion.mpr ⟨t,Set.mem_iUnion.mpr ⟨by simp,u,mem,rfl⟩⟩)
    obtain ⟨p,hp,hφ⟩ := inside
    have eval := FactorDecode25.fromPair a d t.2.2.2 p (repr.trans hφ.symm)
    change FactorDecode25.decoded a (FactorDecode25.pack d t.2.2.2) ∈ Y ∧ Y.Infinite
    rw [eval]
    refine ⟨hp,fun hf => ?_⟩
    have he : t::ts = [] := fin.mpr (hf.image _)
    contradiction
