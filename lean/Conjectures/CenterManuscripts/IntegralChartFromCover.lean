import Mathlib
import Conjectures.CenterManuscripts.IntegralChartMembership
import Conjectures.CenterManuscripts.SubringNormalizationTest

noncomputable section
namespace ICC
open FieldSysCommon Computable
abbrev B := List A
abbrev Pt := A × A
abbrev Chart := P × P × List P
abbrev Input := A × B × Chart
abbrev Cover := P × P × P × List P × List Pt
abbrev Line := A × B × P × List P × B
abbrev Reply := Option B × A
abbrev Out := List Pt ⊕ Pt

def same (l : A) (x y : Pt) := eqA l x.1 y.1 && eqA l x.2 y.2
def keep (l : A) (x : Pt) (xs : List Pt) (b : Bool) :=
  if b && !(xs.any (same l x)) then x::xs else xs
def decode {K : Type} [Field K] [NumberField K] (a : K) (x : Pt) := (val a x.1,val a x.2)

variable {U : Type} [Primcodable U]
lemma equalC {m a b : U → A} (cm : Computable m) (ca : Computable a) (cb : Computable b) :
    Computable fun u => eqA (m u) (a u) (b u) :=
  (eqAC.comp (cm.pair (ca.pair cb))).of_eq fun _ => rfl

lemma ifC {R : Type} [Primcodable R] {c : U → Bool} {f g : U → R}
    (hc : Computable c) (hf : Computable f) (hg : Computable g) :
    Computable fun u => if c u then f u else g u := by
  apply (Computable.cond hc hf hg).of_eq
  intro u
  cases c u <;> rfl

lemma keepC {l : U → A} {x : U → Pt} {xs : U → List Pt} {b : U → Bool}
    (cl : Computable l) (cx : Computable x) (cs : Computable xs) (cb : Computable b) :
    Computable fun u => keep (l u) (x u) (xs u) (b u) := by
  have h : Computable₂ (fun (u : U) (y : Pt) => same (l u) (x u) y) :=
    .mk (Primrec.and.to_comp.comp
     (equalC (cl.comp fst) (fst.comp (cx.comp fst)) (fst.comp snd))
     (equalC (cl.comp fst) (snd.comp (cx.comp fst)) (snd.comp snd)))
  exact ifC (Primrec.and.to_comp.comp cb (Primrec.not.to_comp.comp (anyC cs h)))
    (list_cons.comp cx cs) cs

variable {K : Type} [Field K] [NumberField K] {a : K} {l : A}

lemma keep_ok (hl : minpoly ℚ a = pol l) (x : Pt) (xs : List Pt) (b : Bool)
    (hn : (xs.map (decode a)).Nodup) :
    ((keep l x xs b).map (decode a)).Nodup ∧
    ∀ y, y ∈ (keep l x xs b).map (decode a) ↔
      y ∈ xs.map (decode a) ∨ (b = true ∧ decode a x = y) := by
  have hit : xs.any (same l x) = true ↔ decode a x ∈ xs.map (decode a) := by
    simp only [List.any_eq_true,same,Bool.and_eq_true,eqA_iff a hl,List.mem_map,decode,Prod.mk.injEq]
    exact exists_congr fun z => and_congr_right fun _ => and_congr eq_comm eq_comm
  unfold keep
  split
  · rename_i he
    simp only [Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,hit] at he
    refine ⟨List.nodup_cons.mpr ⟨he.2,hn⟩,fun y => ?_⟩
    simp only [List.map_cons,List.mem_cons,he.1,true_and]
    exact or_comm.trans (or_congr Iff.rfl eq_comm)
  · rename_i he
    refine ⟨hn,fun y => ⟨Or.inl,?_⟩⟩
    rintro (h|⟨hb,rfl⟩)
    · exact h
    · by_contra hx
      exact he (by simp [hb,← Bool.not_eq_true,hit,hx])

/- The iteration pattern follows DomainTest.everyP in IntegralChartMembership
   by carl-joseph-lee. Here the accumulator is a list without repetitions. -/
abbrev Test := Input × Pt →. Bool
abbrev Work := Input × List Pt
def next (f : Test) (p : Work) (i : ℕ × List Pt) :=
  Part.map (keep p.1.1 (p.2.getD i.1 default) i.2) (f (p.1,p.2.getD i.1 default))
def scan (f : Test) (p : Work) (n : ℕ) : Part (List Pt) :=
  Nat.rec (Part.some []) (fun i u => u.bind fun xs => next f p (i,xs)) n
def collect (f : Test) (p : Work) := scan f p p.2.length

abbrev Step := Work × ℕ × List Pt
def takeStep (z : Step) := z.1.2.getD z.2.1 default
def acc (z : Step) (b : Bool) := keep z.1.1.1 (takeStep z) z.2.2 b
lemma takeStepC : Computable takeStep :=
  (Primrec.list_getD default).to_comp.comp (snd.comp fst) (fst.comp snd)
lemma accC : Computable₂ acc := by
  exact .mk (keepC (fst.comp (fst.comp (fst.comp fst))) (takeStepC.comp fst)
      (snd.comp (snd.comp fst)) snd)
lemma nextP {f : Test} (hf : Partrec f) : Partrec₂ (next f) := by
  have cf : Partrec (fun z : Step => f (z.1.1,takeStep z)) :=
    hf.comp ((fst.comp fst).pair takeStepC)
  exact (cf.map accC).to₂
lemma collectP {f : Test} (hf : Partrec f) : Partrec (collect f) := by
  exact Partrec.nat_rec (f := fun p : Work => p.2.length)
    (h := next f) (list_length.comp snd) (g := fun _ => Part.some [])
    (Computable.const []) (nextP hf)

lemma collect_ok (f : Test) (u : Input) (xs : List Pt) (a : K) (Y : Set (K × K))
    (hl : minpoly ℚ a = pol u.1)
    (ht : ∀ x : Pt, ∃ b ∈ f (u,x), b = true ↔ decode a x ∈ Y) :
    ∃ v ∈ collect f (u,xs), (v.map (decode a)).Nodup ∧
      ∀ y, y ∈ v.map (decode a) ↔ y ∈ xs.map (decode a) ∧ y ∈ Y := by
  have step (n : ℕ) (hn : n ≤ xs.length) :
      ∃ v ∈ scan f (u,xs) n, (v.map (decode a)).Nodup ∧
      ∀ y, y ∈ v.map (decode a) ↔ y ∈ (xs.take n).map (decode a) ∧ y ∈ Y := by
    induction n with
    | zero => exact ⟨[],Part.mem_some _,by simp⟩
    | succ n ih =>
      obtain ⟨v,hv,nd,ev⟩ := ih (by omega)
      have hlt : n < xs.length := hn
      obtain ⟨b,hb,eb⟩ := ht (xs.getD n default)
      have k := keep_ok hl (xs.getD n default) v b nd
      refine ⟨_,Part.mem_bind_iff.mpr ⟨v,hv,Part.mem_map _ hb⟩,k.1,fun y => ?_⟩
      rw [k.2,ev,eb,List.take_add_one,List.getElem?_eq_getElem hlt,
        List.getD_eq_getElem _ _ hlt]
      simp only [Option.toList_some,List.map_append,List.mem_append,List.map_cons,
        List.map_nil,List.mem_singleton]
      grind
  simpa only [List.take_length,collect] using step xs.length le_rfl
end ICC
end

noncomputable section
namespace ICC
open FieldSysCommon Computable
abbrev Inv := A × A → A
def liftPt (iv : Inv) (l : A) (r : Cover) (x : A) : Pt :=
  let b := iv (l,evalPolyA r.1 x [])
  (mulA (evalPolyA r.2.1 x []) b, mulA (evalPolyA r.2.2.1 x []) b)
abbrev Data := Input × Cover × Reply
def points (iv : Inv) (t : Data) : List Pt :=
  t.2.1.2.2.2.2 ++ (t.2.2.1.getD []).map (liftPt iv t.1.1 t.2.1)
def finish (iv : Inv) (t : Data) (v : List Pt) : Out :=
  if t.2.2.1.isSome then Sum.inl v else Sum.inr (liftPt iv t.1.1 t.2.1 t.2.2.2)
def run (iv : Inv) (test : Test) (t : Data) : Part Out :=
  (collect test (t.1,points iv t)).map (finish iv t)
def ask (u : Input) (r : Cover) : Line := (u.1,u.2.1,r.1,r.2.2.2.1,[])
def solve (iv : Inv) (test : Test) (cv : A × Chart →. Cover) (line : Line →. Reply)
    (u : Input) : Part Out :=
  (cv (u.1,u.2.2)).bind fun r =>
    (line (ask u r)).bind fun b => run iv test (u,r,b)

variable {iv : Inv} {test : Test} {U : Type} [Primcodable U]
lemma evC {p : U → P} {x : U → A} (cp : Computable p) (cx : Computable x) :
    Computable fun u => evalPolyA (p u) (x u) [] :=
  (evalPolyAC.comp (cx.pair (const [])) cp).of_eq fun _ => rfl

lemma liftC {l : U → A} {r : U → Cover} {x : U → A}
    (ci : Computable iv) (cl : Computable l) (cr : Computable r) (cx : Computable x) :
    Computable fun u => liftPt iv (l u) (r u) (x u) := by
  have cb := ci.comp (cl.pair (evC (fst.comp cr) cx))
  have cv := (mulAC.comp (evC (fst.comp (snd.comp cr)) cx) cb).pair
    (mulAC.comp (evC (fst.comp (snd.comp (snd.comp cr))) cx) cb)
  exact cv.of_eq fun _ => rfl
lemma pointsC (ci : Computable iv) : Computable (points iv) := by
  have h : Computable₂ (fun (t : Data) (x : A) => liftPt iv t.1.1 t.2.1 x) :=
    .mk (liftC ci (fst.comp (fst.comp fst)) (fst.comp (snd.comp fst)) snd)
  exact list_append.comp (snd.comp (snd.comp (snd.comp (snd.comp (fst.comp snd)))))
    (mapC (Primrec.option_getD.to_comp.comp (fst.comp (snd.comp snd)) (const [])) h)
lemma finishC (ci : Computable iv) : Computable₂ (finish iv) := by
  have cw : Computable (fun p : Data × List Pt =>
      liftPt iv p.1.1.1 p.1.2.1 p.1.2.2.2) :=
    liftC ci (fst.comp (fst.comp fst)) (fst.comp (snd.comp fst))
      (snd.comp (snd.comp (snd.comp fst)))
  exact .mk (ifC (Primrec.option_isSome.to_comp.comp (fst.comp (snd.comp (snd.comp fst))))
    (Primrec.sumInl.to_comp.comp snd) (Primrec.sumInr.to_comp.comp cw))
lemma runP (ci : Computable iv) (ht : Partrec test) : Partrec (run iv test) :=
  ((collectP ht).comp (fst.pair (pointsC ci))).map (finishC ci)
lemma askC : Computable₂ ask :=
  .mk ((fst.comp fst).pair ((fst.comp (snd.comp fst)).pair ((fst.comp snd).pair
    ((fst.comp (snd.comp (snd.comp (snd.comp snd)))).pair (const [])))))
lemma solveP {cv : A × Chart →. Cover} {line : Line →. Reply}
    (ci : Computable iv) (ht : Partrec test) (cc : Partrec cv) (cl : Partrec line) :
    Partrec (solve iv test cv line) := by
  have h : Partrec (fun p : Input × Cover => line (ask p.1 p.2)) :=
    cl.comp (askC.comp fst snd)
  have j : Partrec₂ (fun p : Input × Cover => fun b : Reply => run iv test (p.1,p.2,b)) :=
    ((runP ci ht).comp ((fst.comp fst).pair ((snd.comp fst).pair snd))).to₂
  exact (cc.comp (fst.pair (snd.comp snd))).bind (h.bind j).to₂
end ICC
end

theorem Conjectures.CenterManuscripts.IntegralChartFromCover : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let B := List A; let T := List (ℤ × List ℕ); let S := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => (↑(s.map (val a)).toFinset : Set K); let R := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s); let O := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s ∪ {x : K | IsIntegral ℤ x}); let evalT := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) (w : T) => (w.map (fun t => (t.1 : K) * (t.2.map (fun i => (s.map (val a)).getD i 0)).prod)).sum; let legal := fun (s : B) (w : T) => ∀ t ∈ w, ∀ i ∈ t.2, i < s.length; let C := P × P × List P; let ev := fun {K : Type} [Field K] [NumberField K] (a : K) (u : K × K) (p : P) => (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum; let U := fun {K : Type} [Field K] [NumberField K] (a : K) (c : C) => Z a c.1 \ Z a c.2.1; let φ := fun {K : Type} [Field K] [NumberField K] (a : K) (c : C) (u : K × K) => c.2.2.map (fun g => ev a u g / ev a u c.2.1); let good := fun {K : Type} [Field K] [NumberField K] (a : K) (c : C) => (Z a c.1 ∩ Z a c.2.1).Finite ∧ Set.InjOn (φ a c) (U a c); let dom := fun {K : Type} [Field K] [NumberField K] (a : K) (c : C) (L : Subalgebra ℤ K) => {u : K × K | u ∈ U a c ∧ ∀ x ∈ φ a c u, x ∈ L}; let Ans := List (A × A) ⊕ (A × A); let ans := fun {K : Type} [Field K] [NumberField K] (a : K) (Y : Set (K × K)) (z : Ans) => (match z with | .inl v => let w := v.map (fun t : A × A => (val a t.1,val a t.2)); w.Nodup ∧ (↑w.toFinset : Set (K × K)) = Y | .inr t => Y.Infinite ∧ (val a t.1,val a t.2) ∈ Y); let H := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let h : MvPolynomial (Fin 2) K := (p.map (fun t => MvPolynomial.C (val a t.1) * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum; h; let Abs := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (H a p)); let Par := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let L := AlgebraicClosure K; let f := MvPolynomial.map (algebraMap K L) (H a p); ∃ x y : RatFunc L, MvPolynomial.aeval ![x,y] f = 0 ∧ ¬ (IsAlgebraic L x ∧ IsAlgebraic L y); let answer := fun {K : Type} [Field K] [NumberField K] (a : K) (Y : Set K) (r : Option B × A) => match r.1 with | none => Y.Infinite ∧ val a r.2 ∈ Y | some w => let v := w.map (val a); v.Nodup ∧ (∀ x : K, (x ∈ v ↔ x ∈ Y)); (∃ f : A × C →. (P × P × P × List P × List (A × A)), Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ c : C, good a c → Z a c.1 ≠ Set.univ → Abs a c.1 → Par a c.1 → ∃ r ∈ f (l,c), let D := fun x : K => ev a (x,0) r.1; let V := {x : K | D x ≠ 0}; let ψ := fun x : K => (ev a (x,0) r.2.1 / D x,ev a (x,0) r.2.2.1 / D x); Set.InjOn ψ V ∧ (∀ x ∈ V, ψ x ∈ U a c ∧ φ a c (ψ x) = r.2.2.2.1.map (fun p => ev a (x,0) p / D x)) ∧ ∀ u ∈ U a c, u ∈ ψ '' V ∨ u ∈ r.2.2.2.2.map (fun t => (val a t.1,val a t.2))) → (∃ f : A × B × P × List P × B →. (Option B × A), Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ (s : B) (q : P) (F : List P) (D : B), ∃ r ∈ f (l,s,q,F,D), answer a {x | x ∉ D.map (val a) ∧ ev a (x,0) q ≠ 0 ∧ ∀ p ∈ F, ev a (x,0) p / ev a (x,0) q ∈ O a s} r) → (∃ f : A × B × C →. Ans, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ s : B, Algebra.adjoin ℚ (S a s) = ⊤ → ∀ c : C, good a c → Z a c.1 ≠ Set.univ → Abs a c.1 → Par a c.1 → ∃ z ∈ f (l,s,c), ans a (dom a c (O a s)) z)) := by
  classical
  intro A P pol valid val Z B T S R O evalT legal C ev U φ good dom Ans ans H Abs Par answer
  rintro ⟨cv,cc,hcv⟩ ⟨line,cl,hline⟩
  obtain ⟨iv,ci,hiv⟩ := Conjectures.CenterManuscripts.FieldPowerInverse
  obtain ⟨mem,cm,hmem⟩ := Conjectures.CenterManuscripts.IntegralChartMembership
    Conjectures.CenterManuscripts.SubringNormalizationTest
  let test : ICC.Test := fun p => mem (p.1.1,p.1.2.1,p.1.2.2,p.2)
  have ct : Partrec test := cm.comp (Computable.pair (Computable.fst.comp Computable.fst)
    (((Computable.fst.comp (Computable.snd.comp Computable.fst))).pair
      ((Computable.snd.comp (Computable.snd.comp Computable.fst)).pair Computable.snd)))
  refine ⟨ICC.solve iv test cv line, ICC.solveP ci ct cc cl,?_⟩
  intro K _ _ a l hl s hs c hc hn ha hp
  let u : ICC.Input := (l,s,c)
  let Y := dom a c (O a s)
  obtain ⟨r,hr,cover⟩ := hcv K a l hl c hc hn ha hp
  let D := fun x : K => ev a (x,0) r.1
  let V := {x : K | D x ≠ 0}
  let ψ := fun x : K => (ev a (x,0) r.2.1 / D x,ev a (x,0) r.2.2.1 / D x)
  have inj : Set.InjOn ψ V := cover.1
  have ok : ∀ x ∈ V, ψ x ∈ U a c ∧ φ a c (ψ x) =
      r.2.2.2.1.map (fun p => ev a (x,0) p / D x) := cover.2.1
  have all : ∀ y ∈ U a c, y ∈ ψ '' V ∨ y ∈ r.2.2.2.2.map (ICC.decode a) := cover.2.2
  let X := {x : K | x ∉ ([] : B).map (val a) ∧ D x ≠ 0 ∧
    ∀ p ∈ r.2.2.2.1, ev a (x,0) p / D x ∈ O a s}
  have sub : X ⊆ V := fun _ hx => hx.2.1
  have translate (x : K) (hx : x ∈ V) : x ∈ X ↔ ψ x ∈ Y := by
    have ht := ok x hx
    constructor
    · intro h
      refine ⟨ht.1,fun z hz => ?_⟩
      rw [ht.2] at hz
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
      exact h.2.2 p hp
    · intro h
      refine ⟨by simp,hx,fun p hp => h.2 _ ?_⟩
      rw [ht.2]
      exact List.mem_map.mpr ⟨p,hp,rfl⟩
  have maps : Set.MapsTo ψ X Y := fun x hx => (translate x (sub hx)).mp hx
  have lift (x : A) (hx : val a x ∈ V) : ICC.decode a (ICC.liftPt iv l r x) = ψ (val a x) := by
    have e (p : P) : FieldSysCommon.val a (FieldSysCommon.evalPolyA p x []) =
        ev a (val a x,0) p := by
      rw [FieldSysCommon.val_evalPolyA,show FieldSysCommon.val a [] = 0 by
        simp [FieldSysCommon.val,FieldSysCommon.pol]]
      rfl
    let b := FieldSysCommon.evalPolyA r.1 x []
    have eb : val a b = D (val a x) := e _
    have hb : val a b ≠ 0 := fun h => hx (eb.symm.trans h)
    have ei : FieldSysCommon.val a (iv (l,b)) = (D (val a x))⁻¹ :=
      eq_inv_of_mul_eq_one_right (eb ▸ (hiv K a l hl b hb).1)
    simp only [ICC.decode,ICC.liftPt,FieldSysCommon.val_mulA,e,ψ,div_eq_mul_inv]
    rw [show FieldSysCommon.val a (iv (l,FieldSysCommon.evalPolyA r.1 x [])) = _ from ei]
  obtain ⟨b,hb,eb⟩ := hline K a l hl s r.1 r.2.2.2.1 []
  have eb' : answer a X b := eb
  have tst (x : ICC.Pt) : ∃ d ∈ test (u,x), d = true ↔ ICC.decode a x ∈ Y :=
    hmem K a l hl s hs c x.1 x.2
  obtain ⟨v,hv,nd,memv⟩ := ICC.collect_ok test u (ICC.points iv (u,r,b)) a Y hl.1 tst
  refine ⟨ICC.finish iv (u,r,b) v, Part.mem_bind_iff.mpr
    ⟨r,hr,Part.mem_bind_iff.mpr ⟨b,hb,Part.mem_map _ hv⟩⟩,?_⟩
  rcases b with ⟨_|w, x⟩
  · change X.Infinite ∧ val a x ∈ X at eb'
    change Y.Infinite ∧ ICC.decode a (ICC.liftPt iv l r x) ∈ Y
    rw [lift x (sub eb'.2)]
    exact ⟨Set.infinite_of_injOn_mapsTo (inj.mono sub) maps eb'.1,maps eb'.2⟩
  · change (w.map (val a)).Nodup ∧ ∀ x, x ∈ w.map (val a) ↔ x ∈ X at eb'
    change (v.map (ICC.decode a)).Nodup ∧ (↑(v.map (ICC.decode a)).toFinset : Set (K × K)) = Y
    refine ⟨nd,?_⟩
    ext y
    rw [Finset.mem_coe,List.mem_toFinset,memv]
    refine ⟨And.right, fun hy => ⟨?_,hy⟩⟩
    change y ∈ (r.2.2.2.2 ++ w.map (ICC.liftPt iv l r)).map (ICC.decode a)
    rw [List.map_append,List.mem_append]
    rcases all y hy.1 with ⟨z,hz,rfl⟩|he
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ((eb'.2 z).mpr ((translate z hz).mpr hy))
      exact Or.inr (List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨i,hi,rfl⟩,lift i hz⟩)
    · exact Or.inl he
