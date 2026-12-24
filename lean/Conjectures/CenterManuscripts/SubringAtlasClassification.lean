import Mathlib
import Conjectures.CenterManuscripts.FieldSystemWitness
import Conjectures.CenterManuscripts.FieldPowerInverse

/- Taoyu Zhu, Hilbert's Tenth Problem in Two Variables: Number Fields and
   Finitely Generated Subrings, §7, 53bd725dcc, paper/sections/subrings.tex.
   Verified dependencies from CGandGameEngineLearner/goldbach-proofs:
   @wuumark, FieldSystemWitness (sub_a9bb17a58edb92226609f3f407965e60),
   for FieldSysCommon's vector arithmetic, reduction, evaluation and mapC.
   @bailunuankong, FieldPowerInverse (sub_6aef45814117c81e6d7c2b2c2bce5d5e),
   for division at parameters in the open chart.

   We traverse the finite cover once to form two independent lists. Finite
   coordinates are normalized before expression recovery. Infinite charts
   carry a recovered witness and are never discarded, even when they overlap. -/

namespace SAtlas
open FieldSysCommon Computable
noncomputable section

section Traverse

variable {U V W : Type} [Inhabited V]

def walk (p : U × V →. W) (z : U × List V) (n : ℕ) : Part (List W) :=
  Nat.rec (motive := fun _ => Part (List W)) (Part.some [])
    (fun i r => r.bind fun l =>
      (p (z.1,z.2.getD i default)).map (fun w => l ++ [w])) n

def visit (p : U × V →. W) (z : U × List V) : Part (List W) := walk p z z.2.length

lemma visitP [Primcodable U] [Primcodable V] [Primcodable W]
    {p : U × V →. W} (hp : Partrec p) : Partrec (visit p) := by
  let D := (U × List V) × ℕ × List W
  have arg : Computable (fun d : D => (d.1.1,d.1.2.getD d.2.1 default)) :=
    (fst.comp fst).pair ((Primrec.list_getD default).to_comp.comp (snd.comp fst) (fst.comp snd))
  have add : Computable₂ (fun d : D => fun w : W => d.2.2 ++ [w]) :=
    (list_append.comp (snd.comp (snd.comp fst)) (list_cons.comp snd (const []))).to₂
  exact Partrec.nat_rec (list_length.comp snd) (Partrec.const' (Part.some ([] : List W)))
    ((hp.comp arg).map add).to₂

lemma visit_spec [Inhabited W] {p : U × V →. W} {u : U} {xs : List V}
    (R : V → W → Prop) (each : ∀ x ∈ xs, ∃ w ∈ p (u,x), R x w) :
    ∃ F : V → W, xs.map F ∈ visit p (u,xs) ∧ ∀ x ∈ xs, R x (F x) := by
  classical
  let F (x : V) := if h : x ∈ xs then (each x h).choose else default
  have hf (x : V) (hx : x ∈ xs) : F x ∈ p (u,x) ∧ R x (F x) := by
    rw [show F x = (each x hx).choose from dite_eq_left hx]
    exact (each x hx).choose_spec
  refine ⟨F, ?_, fun x hx => (hf x hx).2⟩
  have loop (i : ℕ) (hi : i ≤ xs.length) : (xs.take i).map F ∈ walk p (u,xs) i := by
    induction i with
    | zero => exact Part.mem_some _
    | succ i ih =>
      have lt : i < xs.length := hi
      rw [List.take_succ_eq_append_getElem lt,List.map_append,List.map_singleton]
      change _ ∈ (walk p (u,xs) i).bind
        (fun l => (p (u,xs.getD i default)).map (fun w => l ++ [w]))
      apply Part.mem_bind (ih lt.le)
      rw [List.getD_eq_getElem xs default lt]
      exact Part.mem_map _ (hf xs[i] (List.getElem_mem lt)).1
  simpa only [visit,List.take_length] using loop xs.length le_rfl

end Traverse

abbrev Row := List A
abbrev N := List (A × List ℕ)
abbrev Chart := P × P × List P
abbrev Pt := A × A
abbrev T := List (ℤ × List ℕ)
abbrev Tag := Chart × A × A × List T
abbrev Params := A × Row
abbrev Cover := List Row × List Chart
abbrev Job := Row ⊕ Chart
abbrev Ans := List Pt ⊕ Pt
abbrev Batch := List Row × List Tag
abbrev Result := List (List T) × List Tag
abbrev Input := A × Row × ℕ × List N
abbrev Splitter := A × ℕ × List N →. Cover
abbrev Classify := A × Row × Chart →. Ans
abbrev Invert := A × A → A
abbrev Test := A × Row × A →. Bool
abbrev Recover := A × Row × A →. T

def liftP {X : Type} (p : A × Row × A →. X) (z : Params × A) := p (z.1.1,z.1.2,z.2)

lemma liftP_rec {X : Type} [Primcodable X] {p : A × Row × A →. X} (h : Partrec p) :
    Partrec (liftP p) :=
  h.comp ((fst.comp fst).pair ((snd.comp fst).pair snd))

def norm (l : A) (x : Row) := x.map fun v => canon (l,v)

def unique (l : A) (xs : List Row) := (xs.map (norm l)).dedup

lemma uniqueC : Computable₂ unique := by
  have dd : Primrec (fun l : List Row => l.dedup) := by
    have mem : PrimrecPred (fun z : Row × List Row => z.1 ∈ z.2) :=
      (Primrec.eq.exists_mem_list.comp Primrec.snd Primrec.fst).of_eq (by simp)
    have ins : Primrec (fun z : Row × List Row =>
        if z.1 ∈ z.2 then z.2 else z.1 :: z.2) :=
      Primrec.ite mem Primrec.snd (Primrec.list_cons.comp Primrec.fst Primrec.snd)
    refine (Primrec.list_foldr Primrec.id (Primrec.const ([] : List Row))
      (ins.comp Primrec.snd).to₂).of_eq ?_
    intro l
    change l.foldr (fun x (v : List Row) => if x ∈ v then v else x :: v) [] = l.dedup
    induction l with
    | nil => rfl
    | cons x l ih =>
      simp only [List.foldr_cons, ih, List.dedup_cons']
      by_cases hm : x ∈ l.dedup <;> simp only [hm, ite_true, ite_false]
  have nc : Computable₂ norm :=
    (mapC snd (canonC.comp ((fst.comp fst).pair snd)).to₂).to₂
  have one : Computable₂ (fun z : A × List Row => fun p => norm z.1 p) :=
    (nc.comp (fst.comp fst) snd).to₂
  exact (dd.to_comp.comp (mapC snd one)).to₂

def row (inv : Invert) (i : A × Chart) (x : Pt) : Row :=
  i.2.2.2.map fun g =>
    mulA (evalPolyA g x.1 x.2) (inv (i.1, evalPolyA i.2.2.1 x.1 x.2))

lemma rowC {inv : Invert} (ci : Computable inv) : Computable₂ (row inv) := by
  have cd : Computable (fun t : (A × Chart) × Pt =>
      inv (t.1.1, evalPolyA t.1.2.2.1 t.2.1 t.2.2)) :=
    ci.comp ((fst.comp fst).pair (evalPolyAC.comp snd (fst.comp (snd.comp (snd.comp fst)))))
  have ct : Computable₂ (fun t : (A × Chart) × Pt => fun g : P =>
      mulA (evalPolyA g t.2.1 t.2.2) (inv (t.1.1, evalPolyA t.1.2.2.1 t.2.1 t.2.2))) :=
    (mulAC.comp (evalPolyAC.comp (snd.comp fst) snd) (cd.comp fst)).to₂
  exact mapC (snd.comp (snd.comp (snd.comp fst))) ct

def exception (test : Test) (z : Params × Row) : Part Batch :=
  (visit (liftP test) z).map fun bs => (cond (bs.all id) [z.2] [],[])

lemma exceptionP {test : Test} (ct : Partrec test) : Partrec (exception test) := by
  have allB : Computable (fun bs : List Bool => bs.all id) :=
    (Primrec.list_all Primrec.id Primrec.snd.to₂).to_comp
  exact (visitP (liftP_rec ct)).map
    ((Computable.cond (allB.comp snd) (list_cons.comp (snd.comp fst) (const []))
      (const [])).pair (const [])).to₂

def branch (inv : Invert) (recov : Recover) (z : Params × Chart) (ans : Ans) : Part Batch :=
  Sum.casesOn ans
    (fun xs => Part.some (xs.map (row inv (z.1.1,z.2)),[]))
    (fun t => (visit (liftP recov) (z.1,row inv (z.1.1,z.2) t)).map fun w =>
      ([],[(z.2,t.1,t.2,w)]))

lemma branchP {inv : Invert} {recov : Recover} (ci : Computable inv) (cr : Partrec recov) :
    Partrec₂ (branch inv recov) := by
  let D := (Params × Chart) × Ans
  have arg : Computable (fun z : D => (z.1.1.1,z.1.2)) :=
    (fst.comp (fst.comp fst)).pair (snd.comp fst)
  have finiteC : Computable₂ (fun z : D => fun xs : List Pt =>
      (xs.map (row inv (z.1.1.1,z.1.2)), ([] : List Tag))) :=
    ((mapC snd ((rowC ci).comp (arg.comp (fst.comp fst)) snd).to₂).pair (const [])).to₂
  have rr : Partrec (fun z : D × Pt =>
      visit (liftP recov) (z.1.1.1,row inv (z.1.1.1.1,z.1.1.2) z.2)) :=
    (visitP (liftP_rec cr)).comp ((fst.comp (fst.comp fst)).pair
      ((rowC ci).comp (arg.comp fst) snd))
  have out : Computable₂ (fun z : D × Pt => fun w : List T =>
      (([] : List Row),[(z.1.1.2,z.2.1,z.2.2,w)])) :=
    ((const []).pair (list_cons.comp ((snd.comp (fst.comp (fst.comp fst))).pair
      ((fst.comp (snd.comp fst)).pair ((snd.comp (snd.comp fst)).pair snd))) (const []))).to₂
  exact Partrec.sumCasesOn snd finiteC.partrec₂ (rr.map out).to₂

def solve (inv : Invert) (test : Test) (recov : Recover) (classify : Classify)
    (z : Params × Job) : Part Batch :=
  Sum.casesOn z.2
    (fun x => exception test (z.1,x))
    (fun c => (classify (z.1.1,z.1.2,c)).bind (branch inv recov (z.1,c)))

lemma solveP {inv : Invert} {test : Test} {recov : Recover} {classify : Classify}
    (ci : Computable inv) (ct : Partrec test) (cr : Partrec recov) (ca : Partrec classify) :
    Partrec (solve inv test recov classify) := by
  let D := Params × Job
  have q : Partrec (fun z : D × Chart => classify (z.1.1.1,z.1.1.2,z.2)) :=
    ca.comp ((fst.comp (fst.comp fst)).pair ((snd.comp (fst.comp fst)).pair snd))
  have b : Partrec₂ (fun z : D × Chart => branch inv recov (z.1.1,z.2)) :=
    ((branchP ci cr).comp ((fst.comp (fst.comp fst)).pair (snd.comp fst)) snd).to₂
  exact Partrec.sumCasesOn snd
    ((exceptionP ct).comp ((fst.comp fst).pair snd)).to₂ (q.bind b).to₂

def jobs (w : Cover) : List Job := w.1.map Sum.inl ++ w.2.map Sum.inr

def merge (bs : List Batch) : Batch := (bs.flatMap Prod.fst,bs.flatMap Prod.snd)

def finish (recov : Recover) (z : Params × Batch) : Part Result :=
  (visit (visit (liftP recov)) (z.1,unique z.1.1 z.2.1)).map fun vs => (vs,z.2.2)

def run (split : Splitter) (inv : Invert) (test : Test) (recov : Recover)
    (classify : Classify) (i : Input) : Part Result :=
  (split (i.1,i.2.2)).bind fun w =>
    (visit (solve inv test recov classify) ((i.1,i.2.1),jobs w)).bind fun bs =>
      finish recov ((i.1,i.2.1),merge bs)

lemma runP {split : Splitter} {inv : Invert} {test : Test} {recov : Recover} {classify : Classify}
    (cs : Partrec split) (ci : Computable inv) (ct : Partrec test)
    (cr : Partrec recov) (ca : Partrec classify) : Partrec (run split inv test recov classify) := by
  have cjobs : Computable jobs :=
    list_append.comp (mapC fst (sumInl.comp snd).to₂) (mapC snd (sumInr.comp snd).to₂)
  have cm : Computable merge :=
    ((Primrec.list_flatMap Primrec.id (Primrec.fst.comp Primrec.snd).to₂).pair
      (Primrec.list_flatMap Primrec.id (Primrec.snd.comp Primrec.snd).to₂)).to_comp
  have cf : Partrec (finish recov) :=
    ((visitP (visitP (liftP_rec cr))).comp
      (fst.pair (uniqueC.comp (fst.comp fst) (fst.comp snd)))).map
      (snd.pair (snd.comp (snd.comp fst))).to₂
  have par : Computable (fun d : Input × Cover => (d.1.1,d.1.2.1)) :=
    (fst.comp fst).pair (fst.comp (snd.comp fst))
  have cv := (visitP (solveP ci ct cr ca)).comp (par.pair (cjobs.comp snd))
  exact (cs.comp (fst.pair (snd.comp snd))).bind
    (cv.bind (cf.comp ((par.comp fst).pair (cm.comp snd))).to₂).to₂

end
end SAtlas

namespace SAtlas
open FieldSysCommon
noncomputable section

variable {K : Type} [Field K] [NumberField K] (a : K)

def decode (t : Pt) : K × K := (val a t.1,val a t.2)

def readRow (x : Row) := x.map (val a)

lemma norm_read {l : A} (hl : minpoly ℚ a = pol l) (x : Row) :
    readRow a (norm l x) = readRow a x := by
  unfold readRow norm
  rw [List.map_map]
  exact List.map_congr_left fun v _ => (canon_spec a hl v).1

lemma norm_equal {l : A} (hl : minpoly ℚ a = pol l) (x y : Row)
    (e : readRow a x = readRow a y) : norm l x = norm l y := by
  unfold norm readRow at *
  induction x generalizing y with
  | nil => cases y <;> simp_all
  | cons t x ih =>
    cases y with
    | nil => simp at e
    | cons u y =>
      simp only [List.map_cons,List.cons.injEq] at e ⊢
      exact ⟨(canon_eq_iff a hl t u).mpr e.1,ih y e.2⟩

lemma unique_spec {l : A} (hl : minpoly ℚ a = pol l) (xs : List Row) :
    ((unique l xs).map (readRow a)).Nodup ∧
    ∀ w, w ∈ (unique l xs).map (readRow a) ↔ w ∈ xs.map (readRow a) := by
  constructor
  · refine List.Nodup.map_on ?_ (List.nodup_dedup _)
    intro x hx y hy e
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hx)
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hy)
    rw [norm_read a hl,norm_read a hl] at e
    exact norm_equal a hl p q e
  · intro w
    simp only [List.mem_map,unique,List.mem_dedup]
    constructor
    · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
      exact ⟨p,hp,(norm_read a hl p).symm⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨_,⟨p,hp,rfl⟩,norm_read a hl p⟩

lemma recover_row {u : Params} {recov : Recover}
    (L : K → Prop) (legal : T → Prop) (ev : T → K)
    (recOK : ∀ x : A, L (val a x) → ∃ t ∈ recov (u.1,u.2,x), legal t ∧ ev t = val a x)
    (x : Row) (hx : ∀ w ∈ readRow a x, L w) :
    ∃ ys ∈ visit (liftP recov) (u,x), (∀ t ∈ ys, legal t) ∧ ys.map ev = readRow a x := by
  have each : ∀ v ∈ x, ∃ t ∈ liftP recov (u,v), legal t ∧ ev t = val a v :=
    fun v hv => recOK v (hx _ (List.mem_map.mpr ⟨v,hv,rfl⟩))
  obtain ⟨F,hF,h⟩ := visit_spec (fun v t => legal t ∧ ev t = val a v) each
  refine ⟨_,hF,?_,?_⟩
  · intro t ht
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
    exact (h v hv).1
  · rw [List.map_map]
    exact List.map_congr_left fun v hv => (h v hv).2

def covers (ok : List K → Prop) (tag : Tag → Prop) (images : Tag → Set (List K))
    (Y : Set (List K)) (b : Batch) : Prop :=
  (∀ x ∈ b.1, ok (readRow a x)) ∧ (∀ t ∈ b.2, tag t) ∧
    ∀ w, w ∈ Y ↔ w ∈ b.1.map (readRow a) ∨ ∃ t ∈ b.2, w ∈ images t

lemma merge_spec {ok : List K → Prop} {tag : Tag → Prop} {images : Tag → Set (List K)}
    {js : List Job} {F : Job → Batch} (Y : Job → Set (List K))
    (each : ∀ j ∈ js, covers a ok tag images (Y j) (F j)) :
    covers a ok tag images {w | ∃ j ∈ js, w ∈ Y j} (merge (js.map F)) := by
  have rows (x : Row) : x ∈ (merge (js.map F)).1 ↔ ∃ j ∈ js, x ∈ (F j).1 := by
    simp only [merge,List.flatMap_map,List.mem_flatMap]
  have tags (t : Tag) : t ∈ (merge (js.map F)).2 ↔ ∃ j ∈ js, t ∈ (F j).2 := by
    simp only [merge,List.flatMap_map,List.mem_flatMap]
  refine ⟨?_,?_,?_⟩
  · intro x hx
    obtain ⟨j,hj,h⟩ := (rows x).mp hx
    exact (each j hj).1 x h
  · intro t ht
    obtain ⟨j,hj,h⟩ := (tags t).mp ht
    exact (each j hj).2.1 t h
  · intro w
    constructor
    · rintro ⟨j,hj,hw⟩
      rcases ((each j hj).2.2 w).mp hw with h | ⟨t,ht,h⟩
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
        exact Or.inl (List.mem_map.mpr ⟨x,(rows x).mpr ⟨j,hj,hx⟩,rfl⟩)
      · exact Or.inr ⟨t,(tags t).mpr ⟨j,hj,ht⟩,h⟩
    · rintro (h | ⟨t,ht,h⟩)
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
        obtain ⟨j,hj,h'⟩ := (rows x).mp hx
        exact ⟨j,hj,((each j hj).2.2 _).mpr (Or.inl (List.mem_map.mpr ⟨x,h',rfl⟩))⟩
      · obtain ⟨j,hj,h'⟩ := (tags t).mp ht
        exact ⟨j,hj,((each j hj).2.2 _).mpr (Or.inr ⟨t,h',h⟩)⟩

lemma exception_spec {u : Params} {test : Test} (L : K → Prop)
    (tag : Tag → Prop) (images : Tag → Set (List K))
    (ct : ∀ x, ∃ b ∈ test (u.1,u.2,x), b = true ↔ L (val a x)) (x : Row) :
    ∃ r ∈ exception test (u,x), covers a (fun w => ∀ y ∈ w, L y) tag images
      {w | w = readRow a x ∧ ∀ y ∈ w, L y} r := by
  have each : ∀ v ∈ x, ∃ b ∈ liftP test (u,v), b = true ↔ L (val a v) :=
    fun v _ => ct v
  obtain ⟨F,hF,h⟩ := visit_spec (fun v b => b = true ↔ L (val a v)) each
  have iff' : (x.map F).all id = true ↔ ∀ y ∈ readRow a x, L y := by
    rw [List.all_eq_true]
    constructor
    · intro hf y hy
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
      exact (h v hv).mp (hf _ (List.mem_map.mpr ⟨v,hv,rfl⟩))
    · intro hy b hb
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hb
      exact (h v hv).mpr (hy _ (List.mem_map.mpr ⟨v,hv,rfl⟩))
  refine ⟨(cond ((x.map F).all id) [x] [],[]),Part.mem_map _ hF,?_⟩
  cases e : (x.map F).all id with
  | true =>
    have yes := iff'.mp e
    refine ⟨?_,by simp,?_⟩
    · simpa using yes
    · intro w
      simp
      rintro rfl
      exact yes
  | false =>
    have no : ¬ ∀ y ∈ readRow a x, L y := fun h' => Bool.false_ne_true (e.symm.trans (iff'.mpr h'))
    refine ⟨by simp,by simp,?_⟩
    intro w
    simp
    rintro rfl
    simpa using no

open scoped Classical in
lemma finish_spec [DecidableEq K] {u : Params} {recov : Recover}
    {b : Batch} {Y : Set (List K)}
    {ok : List K → Prop} {tag : Tag → Prop} {images : Tag → Set (List K)}
    (hl : minpoly ℚ a = pol u.1) (legal : T → Prop) (ev : T → K)
    (recOK : ∀ x : Row, ok (readRow a x) → ∃ ys ∈ visit (liftP recov) (u,x),
      (∀ t ∈ ys, legal t) ∧ ys.map ev = readRow a x)
    (inf : ∀ t, tag t → (images t).Infinite) (cov : covers a ok tag images Y b) :
    ∃ z ∈ finish recov (u,b), let w := z.1.map (List.map ev)
      w.Nodup ∧ (∀ r ∈ z.1, ∀ e ∈ r, legal e) ∧ (∀ t ∈ z.2, tag t) ∧
      (Y = (↑w.toFinset : Set (List K)) ∪ ⋃ t ∈ z.2.toFinset, images t) ∧
      (z.2 = [] ↔ Y.Finite) := by
  let xs := unique u.1 b.1
  obtain ⟨nd,mem⟩ := unique_spec a hl b.1
  have each : ∀ x ∈ xs, ∃ ys ∈ visit (liftP recov) (u,x),
      (∀ t ∈ ys, legal t) ∧ ys.map ev = readRow a x := by
    intro x hx
    apply recOK
    obtain ⟨y,hy,he⟩ := List.mem_map.mp ((mem _).mp (List.mem_map.mpr ⟨x,hx,rfl⟩))
    exact he ▸ cov.1 y hy
  obtain ⟨F,hF,h⟩ := visit_spec (fun x (ys : List T) =>
    (∀ t ∈ ys, legal t) ∧ ys.map ev = readRow a x) each
  have eq : (xs.map F).map (List.map ev) = xs.map (readRow a) := by
    rw [List.map_map]
    exact List.map_congr_left fun x hx => (h x hx).2
  have enc : Y = (↑((xs.map F).map (List.map ev)).toFinset : Set (List K)) ∪
      ⋃ t ∈ b.2.toFinset, images t := by
    rw [eq]
    ext w
    simp only [Set.mem_union,Finset.mem_coe,List.mem_toFinset,Set.mem_iUnion,exists_prop]
    rw [cov.2.2 w,← mem w]
  refine ⟨(xs.map F,b.2),Part.mem_map _ hF,?_,?_,cov.2.1,enc,?_⟩
  · exact eq.symm ▸ nd
  · intro r hr
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
    exact (h x hx).1
  · change b.2 = [] ↔ Y.Finite
    constructor
    · intro he
      rw [enc,he]
      simpa using ((xs.map F).map (List.map ev)).toFinset.finite_toSet
    · intro hf
      by_contra hn
      obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil _ hn
      exact inf t (cov.2.1 t ht) (hf.subset fun w hw =>
        (cov.2.2 w).mpr (Or.inr ⟨t,ht,hw⟩))

end
end SAtlas

namespace SAtlas
open FieldSysCommon
noncomputable section

variable {K : Type} [Field K] [NumberField K] (a : K)

lemma finite_cover (ok : List K → Prop) (tag : Tag → Prop)
    (images : Tag → Set (List K)) (D : Set (K × K)) (φ : K × K → List K)
    (w : List Pt) (rowFn : Pt → Row)
    (complete : ∀ u, u ∈ w.map (decode a) ↔ u ∈ D)
    (admissible : ∀ u ∈ D, ok (φ u))
    (agree : ∀ t, decode a t ∈ D → readRow a (rowFn t) = φ (decode a t)) :
    covers a ok tag images (φ '' D) (w.map rowFn,[]) := by
  have mem (t : Pt) (ht : t ∈ w) := (complete _).mp (List.mem_map.mpr ⟨t,ht,rfl⟩)
  refine ⟨?_,by simp,?_⟩
  · intro x hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
    rw [agree t (mem t ht)]
    exact admissible _ (mem t ht)
  · intro x
    constructor
    · rintro ⟨u,hu,rfl⟩
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ((complete u).mpr hu)
      exact Or.inl (List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨t,ht,rfl⟩,agree t hu⟩)
    · rintro (hx | ⟨t,ht,_⟩)
      · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
        obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hy
        exact ⟨_,mem t ht,(agree t (mem t ht)).symm⟩
      · simp at ht

lemma infinite_cover {ok : List K → Prop} {tag : Tag → Prop}
    {images : Tag → Set (List K)} {t : Tag} (h : tag t) :
    covers a ok tag images (images t) ([],[t]) := by
  refine ⟨by simp,?_,?_⟩
  · simpa using h
  · intro w
    simp only [List.map_nil,List.not_mem_nil,false_or,List.mem_singleton,exists_eq_left]

end
end SAtlas

set_option maxHeartbeats 1200000 in

theorem Conjectures.CenterManuscripts.SubringAtlasClassification : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let N := List (A × List ℕ); let Inp := A × ℕ × List N; let poly := fun {K : Type} [Field K] [NumberField K] (a : K) (n : ℕ) (f : N) => (f.map (fun t => (MvPolynomial.C (val a t.1) : MvPolynomial (Fin n) K) * (t.2.map (fun i => if h : i < n then (MvPolynomial.X (⟨i,h⟩ : Fin n) : MvPolynomial (Fin n) K) else 0)).prod : A × List ℕ → MvPolynomial (Fin n) K)).sum; let ok := fun (n : ℕ) (s : List N) => ∀ f ∈ s, ∀ t ∈ f, ∀ i ∈ t.2, i < n; let dim := fun {K : Type} [Field K] [NumberField K] (a : K) (n : ℕ) (s : List N) => let L := AlgebraicClosure K; let J := Ideal.span ((MvPolynomial.map (algebraMap K L) ∘ poly a n) '' (↑s.toFinset : Set N)); ringKrullDim (MvPolynomial (Fin n) L ⧸ J); let X := fun {K : Type} [Field K] [NumberField K] (a : K) (n : ℕ) (s : List N) => {w : List K | ∃ u : Fin n → K, w = List.ofFn u ∧ ∀ f ∈ s, MvPolynomial.eval u (poly a n f) = 0}; let B := List A; let T := List (ℤ × List ℕ); let S := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => (↑(s.map (val a)).toFinset : Set K); let R := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s); let O := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s ∪ {x : K | IsIntegral ℤ x}); let evalT := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) (w : T) => (w.map (fun t => (t.1 : K) * (t.2.map (fun i => (s.map (val a)).getD i 0)).prod)).sum; let legal := fun (s : B) (w : T) => ∀ t ∈ w, ∀ i ∈ t.2, i < s.length; let C := P × P × List P; let ev := fun {K : Type} [Field K] [NumberField K] (a : K) (u : K × K) (p : P) => (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum; let U := fun {K : Type} [Field K] [NumberField K] (a : K) (c : C) => Z a c.1 \ Z a c.2.1; let φ := fun {K : Type} [Field K] [NumberField K] (a : K) (c : C) (u : K × K) => c.2.2.map (fun g => ev a u g / ev a u c.2.1); let good := fun {K : Type} [Field K] [NumberField K] (a : K) (c : C) => (Z a c.1 ∩ Z a c.2.1).Finite ∧ Set.InjOn (φ a c) (U a c); let dom := fun {K : Type} [Field K] [NumberField K] (a : K) (c : C) (L : Subalgebra ℤ K) => {u : K × K | u ∈ U a c ∧ ∀ x ∈ φ a c u, x ∈ L}; let Ans := List (A × A) ⊕ (A × A); let ans := fun {K : Type} [Field K] [NumberField K] (a : K) (Y : Set (K × K)) (z : Ans) => (match z with | .inl v => let w := v.map (fun t : A × A => (val a t.1,val a t.2)); w.Nodup ∧ (↑w.toFinset : Set (K × K)) = Y | .inr t => Y.Infinite ∧ (val a t.1,val a t.2) ∈ Y); let Answer := List (List T) × List (C × A × A × List T); let spec := fun {K : Type} [Field K] [NumberField K] (a : K) (g : B) (Y : Set (List K)) (z : Answer) => let w := z.1.map (List.map (evalT a g)); w.Nodup ∧ (∀ b ∈ z.1, ∀ e ∈ b, legal g e) ∧ (∀ t ∈ z.2, let u := (val a t.2.1,val a t.2.2.1); good a t.1 ∧ (dom a t.1 (R a g)).Infinite ∧ u ∈ dom a t.1 (R a g) ∧ (∀ e ∈ t.2.2.2, legal g e) ∧ t.2.2.2.map (evalT a g) = φ a t.1 u) ∧ (Y = (↑w.toFinset : Set (List K)) ∪ ⋃ t ∈ z.2.toFinset, Set.image (φ a t.1) (dom a t.1 (R a g))) ∧ (z.2 = [] ↔ Y.Finite); (∃ f : Inp →. (List (List A) × List C), Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ (n : ℕ) (s : List N), ok n s → dim a n s ≤ 1 → ∃ z ∈ f (l,n,s), (∀ c ∈ z.2, good a c ∧ Z a c.1 ≠ Set.univ) ∧ X a n s = (↑(z.1.map (List.map (val a))).toFinset : Set (List K)) ∪ ⋃ c ∈ z.2.toFinset, (φ a c) '' (U a c)) → (∃ f : A × B × A →. Bool, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ s : B, Algebra.adjoin ℚ (S a s) = ⊤ → ∀ x : A, ∃ b ∈ f (l,s,x), (b = true ↔ val a x ∈ R a s)) → (∃ f : A × B × A →. T, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ (s : B) (x : A), val a x ∈ R a s → ∃ t ∈ f (l,s,x), legal s t ∧ evalT a s t = val a x) → (∃ f : A × B × C →. Ans, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ s : B, Algebra.adjoin ℚ (S a s) = ⊤ → ∀ c : C, good a c → Z a c.1 ≠ Set.univ → ∃ z ∈ f (l,s,c), ans a (dom a c (R a s)) z) → (∃ f : A × B × ℕ × List N →. Answer, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ (g : B) (n : ℕ) (s : List N), Algebra.adjoin ℚ (S a g) = ⊤ → ok n s → dim a n s ≤ 1 → ∃ z ∈ f (l,g,n,s), spec a g {w ∈ X a n s | ∀ x ∈ w, x ∈ R a g} z)) := by
  classical
  intro A P pol valid val Z N Inp poly ok dim X B T S R O evalT legal C ev U φ good dom Ans ans Answer spec
  rintro ⟨splitter,cs,hs⟩ ⟨test,ct,ht⟩ ⟨recov,cr,hr⟩ ⟨classify,ca,ha⟩
  obtain ⟨inv,ci,hi⟩ := Conjectures.CenterManuscripts.FieldPowerInverse
  refine ⟨_, SAtlas.runP cs ci ct cr ca, ?_⟩
  intro K _ _ a l hl g n s hgen hok hdim
  let u : SAtlas.Params := (l,g)
  let L := fun x : K => x ∈ R a g
  let adm := fun w : List K => ∀ x ∈ w, L x
  let D := fun c : C => dom a c (R a g)
  let images : SAtlas.Tag → Set (List K) := fun t => (φ a t.1) '' (D t.1)
  let tag : SAtlas.Tag → Prop := fun t =>
    let p := (val a t.2.1,val a t.2.2.1)
    good a t.1 ∧ (D t.1).Infinite ∧ p ∈ D t.1 ∧ (∀ e ∈ t.2.2.2, legal g e) ∧
      t.2.2.2.map (evalT a g) = φ a t.1 p
  have inf (t : SAtlas.Tag) (htg : tag t) : (images t).Infinite :=
    (Set.infinite_image_iff (htg.1.2.mono (show D t.1 ⊆ U a t.1 from fun _ h => h.1))).mpr
      htg.2.1
  have recOK (x : SAtlas.Row) (hx : adm (SAtlas.readRow a x)) :
      ∃ ys ∈ SAtlas.visit (SAtlas.liftP recov) (u,x), (∀ e ∈ ys, legal g e) ∧
        ys.map (evalT a g) = SAtlas.readRow a x :=
    SAtlas.recover_row a (u := u) (recov := recov) L (legal g) (evalT a g) (hr K a l hl g) x hx
  have agree (c : C) (t : SAtlas.Pt) (h : SAtlas.decode a t ∈ D c) :
      SAtlas.readRow a (SAtlas.row inv (l,c) t) = φ a c (SAtlas.decode a t) := by
    let d := FieldSysCommon.evalPolyA c.2.1 t.1 t.2
    have den : val a d = ev a (SAtlas.decode a t) c.2.1 :=
      FieldSysCommon.val_evalPolyA a _ _ _
    have hn : val a d ≠ 0 := by rw [den]; exact h.1.2
    have hrec : val a (inv (l,d)) = (val a d)⁻¹ :=
      eq_inv_of_mul_eq_one_right (hi K a l hl d hn).1
    unfold SAtlas.readRow SAtlas.row φ
    rw [List.map_map]
    apply List.map_congr_left
    intro p _
    change FieldSysCommon.val a (FieldSysCommon.mulA
      (FieldSysCommon.evalPolyA p t.1 t.2) (inv (l,d))) = _
    rw [FieldSysCommon.val_mulA, FieldSysCommon.val_evalPolyA, div_eq_mul_inv]
    exact congrArg ((ev a (SAtlas.decode a t) p) * ·) (hrec.trans (congrArg Inv.inv den))
  obtain ⟨z,hz,proper,cover⟩ := hs K a l hl n s hok hdim
  let Y : SAtlas.Job → Set (List K) := fun j =>
    Sum.casesOn j (fun x => {w | w = SAtlas.readRow a x ∧ adm w}) (fun c => (φ a c) '' (D c))
  have each : ∀ j ∈ SAtlas.jobs z,
      ∃ b ∈ SAtlas.solve inv test recov classify (u,j), SAtlas.covers a adm tag images (Y j) b := by
    intro j hj
    cases j with
    | inl x =>
      exact SAtlas.exception_spec a (u := u) (test := test) L tag images (ht K a l hl g hgen) x
    | inr c =>
      have hc : c ∈ z.2 := by simpa [SAtlas.jobs] using hj
      obtain ⟨gc,nc⟩ := proper c hc
      obtain ⟨ans',hm,correct⟩ := ha K a l hl g hgen c gc nc
      change ∃ b ∈ (classify (l,g,c)).bind (SAtlas.branch inv recov (u,c)),
        SAtlas.covers a adm tag images ((φ a c) '' (D c)) b
      cases ans' with
      | inl v =>
        have complete (p : K × K) : p ∈ v.map (SAtlas.decode a) ↔ p ∈ D c := by
          have e : ((v.map (SAtlas.decode a)).toFinset : Set (K × K)) = D c := correct.2
          rw [← e,Finset.mem_coe,List.mem_toFinset]
        refine ⟨(v.map (SAtlas.row inv (l,c)),[]), Part.mem_bind hm (Part.mem_some _), ?_⟩
        exact SAtlas.finite_cover a adm tag images (D c) (φ a c) v _ complete
          (fun _ h => h.2) (agree c)
      | inr t =>
        have member : SAtlas.decode a t ∈ D c := correct.2
        have er := agree c t member
        obtain ⟨w,hw,leg,ew⟩ := recOK (SAtlas.row inv (l,c) t) (by rw [er]; exact member.2)
        let key : SAtlas.Tag := (c,t.1,t.2,w)
        have proved : tag key := ⟨gc,correct.1,member,leg,ew.trans er⟩
        refine ⟨([],[key]), ?_, SAtlas.infinite_cover a (images := images) proved⟩
        apply Part.mem_bind hm
        change _ ∈ (SAtlas.visit (SAtlas.liftP recov) (u,SAtlas.row inv (l,c) t)).map
          (fun r => (([] : List SAtlas.Row),[(c,t.1,t.2,r)]))
        exact Part.mem_map _ hw
  have allY : {w | ∃ j ∈ SAtlas.jobs z, w ∈ Y j} = {w ∈ X a n s | adm w} := by
    ext w
    constructor
    · rintro ⟨j,hj,hw⟩
      cases j with
      | inl x =>
        have hx : x ∈ z.1 := by simpa [SAtlas.jobs] using hj
        change w = SAtlas.readRow a x ∧ adm w at hw
        refine ⟨?_,hw.2⟩
        rw [cover]
        exact Or.inl (List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hx,hw.1.symm⟩))
      | inr c =>
        have hc : c ∈ z.2 := by simpa [SAtlas.jobs] using hj
        change w ∈ (φ a c) '' (D c) at hw
        obtain ⟨p,hp,rfl⟩ := hw
        refine ⟨?_,hp.2⟩
        rw [cover]
        exact Or.inr (Set.mem_iUnion₂.mpr ⟨c,List.mem_toFinset.mpr hc,⟨p,hp.1,rfl⟩⟩)
    · rintro ⟨hw,ad⟩
      rw [cover] at hw
      rcases hw with he | hc
      · obtain ⟨x,hx,h⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
        exact ⟨.inl x,List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨x,hx,rfl⟩)),
          show w = SAtlas.readRow a x ∧ adm w from ⟨h.symm,ad⟩⟩
      · obtain ⟨c,hmc,p,hp,rfl⟩ := Set.mem_iUnion₂.mp hc
        exact ⟨.inr c,List.mem_append.mpr (Or.inr (List.mem_map.mpr
          ⟨c,List.mem_toFinset.mp hmc,rfl⟩)),
          show φ a c p ∈ (φ a c) '' (D c) from ⟨p,⟨hp,ad⟩,rfl⟩⟩
  obtain ⟨F,hF,h⟩ := SAtlas.visit_spec (fun j b => SAtlas.covers a adm tag images (Y j) b) each
  have batch := SAtlas.merge_spec a Y h
  rw [allY] at batch
  obtain ⟨r,hr',result⟩ := SAtlas.finish_spec a (u := u) hl.1 (legal g) (evalT a g) recOK inf batch
  unfold SAtlas.run
  refine ⟨r, Part.mem_bind_iff.mpr ⟨z,hz,Part.mem_bind_iff.mpr ⟨_,hF,hr'⟩⟩, ?_⟩
  exact result
