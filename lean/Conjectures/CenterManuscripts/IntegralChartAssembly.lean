import Mathlib
import Conjectures.CenterManuscripts.FieldSystemVerification

-- The list traversal adapts FieldClassificationMerge. Power basis
-- normalization is the verified FieldSysCommon.canon.
open Computable FieldSysCommon
private abbrev Result (Y : Type) := List Y ⊕ Y
private def sound {Y T : Type} (v : Y → T) (s : Set T) (r : Result Y) : Prop :=
  match r with
  | .inl l => ∀ z, z ∈ l.map v ↔ z ∈ s
  | .inr y => s.Infinite ∧ v y ∈ s

private def merge {Y : Type} (r s : Result Y) : Result Y :=
  Sum.casesOn r (fun l => Sum.casesOn s (fun m => .inl (l ++ m)) Sum.inr) Sum.inr

private theorem mergeC {Y : Type} [Primcodable Y] : Computable₂ (@merge Y) := by
  have left : Computable₂ (fun t : Result Y × Result Y => fun l : List Y =>
      Sum.casesOn (motive := fun _ => Result Y) t.2 (fun m => Sum.inl (l ++ m)) (@Sum.inr (List Y) Y)) :=
    Computable.sumCasesOn (snd.comp fst)
      (sumInl.comp (list_append.comp (snd.comp fst) snd)).to₂ (sumInr.comp snd).to₂
  exact Computable.sumCasesOn fst left (sumInr.comp snd).to₂

private theorem soundMerge {Y T : Type} {v : Y → T} {s t : Set T} {r u : Result Y}
    (a : sound v s r) (b : sound v t u) : sound v (s ∪ t) (merge r u) := by
  cases r with
  | inr p => exact ⟨a.1.mono Set.subset_union_left,Or.inl a.2⟩
  | inl l =>
    cases u with
    | inr q => exact ⟨b.1.mono Set.subset_union_right,Or.inr b.2⟩
    | inl m =>
      change ∀ z, z ∈ l.map v ↔ z ∈ s at a
      change ∀ z, z ∈ m.map v ↔ z ∈ t at b
      change ∀ z, z ∈ (l ++ m).map v ↔ z ∈ s ∪ t
      simp only [List.map_append,List.mem_append,a,b,Set.mem_union,implies_true]

private theorem gather {X I Y : Type} [Primcodable X] [Primcodable I] [Primcodable Y]
    [Inhabited I] (g : X × I →. Result Y) (cg : Partrec g) :
    ∃ f : X × List I →. Result Y, Partrec f ∧ ∀ (x : X) (l : List I)
      (T : Type) (v : Y → T) (s : I → Set T),
      (∀ i ∈ l, ∃ b ∈ g (x,i), sound v (s i) b) →
      ∃ b ∈ f (x,l), sound v (⋃ i ∈ l, s i) b := by
  let step (x : X × List I) (p : ℕ × Result Y) :=
    (g (x.1,x.2.getD p.1 default)).map (merge p.2)
  have cs : Partrec₂ step := by
    have ct : Computable fun t : (X × List I) × ℕ × Result Y =>
        (t.1.1,t.1.2.getD t.2.1 default) :=
      (fst.comp fst).pair ((Primrec.list_getD default).to_comp.comp (snd.comp fst) (fst.comp snd))
    have cm : Computable₂ (fun t : (X × List I) × ℕ × Result Y => fun b : Result Y => merge t.2.2 b) :=
      (mergeC.comp (snd.comp (snd.comp fst)) snd).to₂
    exact (cg.comp ct).map cm
  let run (x : X × List I) := Nat.rec (motive := fun _ => Part (Result Y))
    (Part.some (.inl [])) (fun j v => v.bind fun b => step x (j,b))
  refine ⟨fun t => run t t.2.length, Partrec.nat_rec (list_length.comp snd)
    (Partrec.const' (Part.some (Sum.inl [] : Result Y))) cs, ?_⟩
  intro x l T v s h
  have aux (j) (hj : j ≤ l.length) :
      ∃ b ∈ run (x,l) j, sound v (⋃ i ∈ l.take j, s i) b := by
    induction j with
    | zero => exact ⟨.inl [],Part.mem_some _,by simp [sound]⟩
    | succ j ih =>
      have lt : j < l.length := hj
      obtain ⟨b,hb,eb⟩ := ih lt.le
      obtain ⟨c,hc,ec⟩ := h _ (List.getElem_mem lt)
      refine ⟨merge b c,Part.mem_bind hb ?_,?_⟩
      · change _ ∈ (g (x,l.getD j default)).map (merge b)
        rw [show l.getD j default = l[j] by simp [List.getD_eq_getElem?_getD,lt]]
        exact Part.mem_map _ hc
      · rw [List.take_succ_eq_append_getElem lt]
        have eq : (⋃ i ∈ l.take j ++ [l[j]], s i) = (⋃ i ∈ l.take j, s i) ∪ s l[j] := by
          ext z
          simp only [Set.mem_iUnion,exists_prop,List.mem_append,List.mem_singleton,
            or_and_right,exists_or,exists_eq_left,Set.mem_union]
        rw [eq]
        exact soundMerge eb ec
  simpa only [List.take_length] using aux l.length le_rfl
set_option maxHeartbeats 1100000 in

theorem Conjectures.CenterManuscripts.IntegralChartAssembly : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let B := List A; let T := List (ℤ × List ℕ); let S := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => (↑(s.map (val a)).toFinset : Set K); let R := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s); let O := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s ∪ {x : K | IsIntegral ℤ x}); let evalT := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) (w : T) => (w.map (fun t => (t.1 : K) * (t.2.map (fun i => (s.map (val a)).getD i 0)).prod)).sum; let legal := fun (s : B) (w : T) => ∀ t ∈ w, ∀ i ∈ t.2, i < s.length; let C := P × P × List P; let ev := fun {K : Type} [Field K] [NumberField K] (a : K) (u : K × K) (p : P) => (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum; let U := fun {K : Type} [Field K] [NumberField K] (a : K) (c : C) => Z a c.1 \ Z a c.2.1; let φ := fun {K : Type} [Field K] [NumberField K] (a : K) (c : C) (u : K × K) => c.2.2.map (fun g => ev a u g / ev a u c.2.1); let good := fun {K : Type} [Field K] [NumberField K] (a : K) (c : C) => (Z a c.1 ∩ Z a c.2.1).Finite ∧ Set.InjOn (φ a c) (U a c); let dom := fun {K : Type} [Field K] [NumberField K] (a : K) (c : C) (L : Subalgebra ℤ K) => {u : K × K | u ∈ U a c ∧ ∀ x ∈ φ a c u, x ∈ L}; let Ans := List (A × A) ⊕ (A × A); let ans := fun {K : Type} [Field K] [NumberField K] (a : K) (Y : Set (K × K)) (z : Ans) => (match z with | .inl v => let w := v.map (fun t : A × A => (val a t.1,val a t.2)); w.Nodup ∧ (↑w.toFinset : Set (K × K)) = Y | .inr t => Y.Infinite ∧ (val a t.1,val a t.2) ∈ Y); let H := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let h : MvPolynomial (Fin 2) K := (p.map (fun t => MvPolynomial.C (val a t.1) * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum; h; let Abs := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (H a p)); (∃ f : A × P →. (List (A × A) × List P), Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, Z a p ≠ Set.univ → ∃ w ∈ f (l,p), (∀ q ∈ w.2, Abs a q) ∧ Z a p = (↑(w.1.map (fun t => (val a t.1,val a t.2))).toFinset : Set (K × K)) ∪ ⋃ q ∈ w.2.toFinset, Z a q) → (∃ f : A × B × C × A × A →. Bool, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ s : B, Algebra.adjoin ℚ (S a s) = ⊤ → ∀ (c : C) (x y : A), ∃ b ∈ f (l,s,c,x,y), (b = true ↔ (val a x,val a y) ∈ dom a c (O a s))) → (∃ f : A × B × C →. Ans, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ s : B, Algebra.adjoin ℚ (S a s) = ⊤ → ∀ c : C, good a c → Z a c.1 ≠ Set.univ → Abs a c.1 → ∃ z ∈ f (l,s,c), ans a (dom a c (O a s)) z) → (∃ f : A × B × C →. Ans, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ s : B, Algebra.adjoin ℚ (S a s) = ⊤ → ∀ c : C, good a c → Z a c.1 ≠ Set.univ → ∃ z ∈ f (l,s,c), ans a (dom a c (O a s)) z)) := by
  classical
  intro AA PP po valid value Z B T S R O evalT legal C ev U φ good dom Ans ans H Abs hf hg he
  obtain ⟨f,cf,sf⟩ := hf
  obtain ⟨g,cg,sg⟩ := hg
  obtain ⟨e,ce,se⟩ := he
  let X := A × B × C
  let Y := A × A
  let single (u : Y) (b : Bool) : Result Y := .inl (cond b [u] [])
  have csi : Computable₂ single :=
    sumInl.comp (Computable.cond snd (list_cons.comp fst (const [])) (const []))
  have cg' : Partrec (fun t : X × Y => (g (t.1.1,t.1.2.1,t.1.2.2,t.2)).map (single t.2)) := by
    have h : Computable₂ (fun t : X × Y => single t.2) := (csi.comp (snd.comp fst) snd).to₂
    exact (cg.comp ((fst.comp fst).pair ((fst.comp (snd.comp fst)).pair
      ((snd.comp (snd.comp fst)).pair snd)))).map h
  obtain ⟨left,cl,sl⟩ := gather _ cg'
  have ce' : Partrec (fun t : X × P => e (t.1.1,t.1.2.1,t.2,t.1.2.2.2)) :=
    ce.comp ((fst.comp fst).pair ((fst.comp (snd.comp fst)).pair
      (snd.pair (snd.comp (snd.comp (snd.comp fst))))))
  obtain ⟨right,cr,sr⟩ := gather _ ce'
  let norm (l : A) (p : Y) : Y := (canon (l,p.1),canon (l,p.2))
  have cn : Computable₂ norm :=
    (canonC.comp (fst.pair (fst.comp snd))).pair (canonC.comp (fst.pair (snd.comp snd)))
  have pd : Primrec (@List.dedup Y _) := by
    let ins : Y × List Y → List Y := fun t =>
      cond (t.2.any (fun y => @BEq.beq Y instBEqOfDecidableEq t.1 y)) t.2 (t.1 :: t.2)
    have pi : Primrec ins := by
      have pa : Primrec fun t : Y × List Y => t.2.any (fun y => @BEq.beq Y instBEqOfDecidableEq t.1 y) :=
        Primrec.list_any Primrec.snd
          (Primrec.beq.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
      exact Primrec.cond pa Primrec.snd (Primrec.list_cons.comp Primrec.fst Primrec.snd)
    have pf : Primrec (fun l : List Y => l.foldr (fun x z => ins (x,z)) []) :=
      Primrec.list_foldr (h := fun _ p => ins p) Primrec.id (Primrec.const [])
        (pi.comp Primrec.snd).to₂
    apply pf.of_eq
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.foldr_cons, ih, List.dedup_cons']
      simp [ins, Bool.cond_eq_ite]
  let finish (l : A) (r : Result Y) : Result Y :=
    Sum.casesOn r (fun w => .inl (w.map (norm l)).dedup) Sum.inr
  have cfin : Computable₂ finish := by
    have c : Computable₂ (fun t : A × Result Y => fun w : List Y =>
        (Sum.inl (w.map (norm t.1)).dedup : Result Y)) :=
      (sumInl.comp (pd.to_comp.comp (mapC snd (cn.comp (fst.comp (fst.comp fst)) snd).to₂))).to₂
    exact Computable.sumCasesOn snd c (sumInr.comp snd).to₂
  let W := List Y × List P
  let both (t : X × W) := (left (t.1,t.2.1)).bind fun b =>
    (right (t.1,t.2.2)).map fun d => finish t.1.1 (merge b d)
  have cb : Partrec both := by
    have cm : Computable₂ (fun t : (X × W) × Result Y => fun d : Result Y =>
        finish t.1.1.1 (merge t.2 d)) :=
      (cfin.comp (fst.comp (fst.comp (fst.comp fst))) (mergeC.comp (snd.comp fst) snd)).to₂
    have cm' : Partrec₂ (fun t : X × W => fun b : Result Y =>
        (right (t.1,t.2.2)).map fun d => finish t.1.1 (merge b d)) :=
      (cr.comp ((fst.comp fst).pair (snd.comp (snd.comp fst)))).map cm
    exact (cl.comp (fst.pair (fst.comp snd))).bind cm'
  have ca : Partrec (fun t : X => f (t.1,t.2.2.1)) :=
    cf.comp (fst.pair (fst.comp (snd.comp snd)))
  refine ⟨_,ca.bind (g := fun t w => both (t,w)) cb,?_⟩
  intro K _ _ a l hl s hs c hc hn
  obtain ⟨⟨pts,ps⟩,hw,hp,cov⟩ := sf K a l hl c.1 hn
  let D := dom a c (O a s)
  let v (u : Y) := (value a u.1,value a u.2)
  let small (u : Y) := {z : K × K | z = v u ∧ z ∈ D}
  let big (q : P) := dom a (q,c.2) (O a s)
  have sub (q) (hq : q ∈ ps) : Z a q ⊆ Z a c.1 := by
    intro z hz
    rw [cov]
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨q,List.mem_toFinset.mpr hq,hz⟩)
  have bsub (q) (hq : q ∈ ps) : U a (q,c.2) ⊆ U a c :=
    fun z hz => ⟨sub q hq hz.1,hz.2⟩
  obtain ⟨b,hb,sb⟩ := sl (l,s,c) pts (K × K) v small (by
    intro u _
    obtain ⟨z,hz,ez⟩ := sg K a l hl s hs c u.1 u.2
    refine ⟨single u z,Part.mem_map (single u) hz,?_⟩
    change z = true ↔ v u ∈ D at ez
    cases z with
    | false =>
      have h := mt ez.mpr Bool.false_ne_true
      simp [sound,single,small,h]
    | true =>
      simp [sound,single,small,ez.mp rfl])
  obtain ⟨d,hd,sd⟩ := sr (l,s,c) ps (K × K) v big (by
    intro q hq
    have hgood : good a (q,c.2) :=
      ⟨hc.1.subset (fun _ h => ⟨sub q hq h.1,h.2⟩),hc.2.mono (bsub q hq)⟩
    have ne : Z a q ≠ Set.univ := fun eq => hn (Set.eq_univ_of_univ_subset (eq ▸ sub q hq))
    obtain ⟨z,hz,ez⟩ := se K a l hl s hs (q,c.2) hgood ne (hp q hq)
    refine ⟨z,hz,?_⟩
    cases z with
    | inr p => exact ez
    | inl w =>
      change ∀ z, z ∈ w.map v ↔ z ∈ big q
      have eq : (↑(w.map v).toFinset : Set (K × K)) = big q := ez.2
      intro z
      rw [← eq,Finset.mem_coe,List.mem_toFinset])
  have all : (⋃ i ∈ pts, small i) ∪ (⋃ q ∈ ps, big q) = D := by
    ext z
    constructor
    · rintro (h|h)
      · obtain ⟨i,_,hi⟩ := Set.mem_iUnion₂.mp h
        exact hi.2
      · obtain ⟨q,hq,hz⟩ := Set.mem_iUnion₂.mp h
        exact ⟨bsub q hq hz.1,hz.2⟩
    · intro hz
      have hz' : z ∈ Z a c.1 := hz.1.1
      rw [cov] at hz'
      rcases hz' with hu|hu
      · obtain ⟨u,hu,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
        exact Or.inl (Set.mem_iUnion₂.mpr ⟨u,hu,eq.symm,hz⟩)
      · obtain ⟨q,hq,h⟩ := Set.mem_iUnion₂.mp hu
        exact Or.inr (Set.mem_iUnion₂.mpr ⟨q,List.mem_toFinset.mp hq,⟨h,hz.1.2⟩,hz.2⟩)
  have ok := soundMerge sb sd
  rw [all] at ok
  refine ⟨finish l (merge b d),Part.mem_bind_iff.mpr ⟨(pts,ps),hw,?_⟩,?_⟩
  · exact Part.mem_bind hb (Part.mem_map (fun t => finish l (merge b t)) hd)
  generalize merge b d = out at ok ⊢
  cases out with
  | inr y => exact ok
  | inl w =>
    let u := (w.map (norm l)).dedup
    have evn (x : Y) : v (norm l x) = v x :=
      Prod.ext (canon_spec a hl.1 x.1).1 (canon_spec a hl.1 x.2).1
    change ∀ z, z ∈ w.map v ↔ z ∈ D at ok
    change (u.map v).Nodup ∧ (↑(u.map v).toFinset : Set (K × K)) = D
    constructor
    · apply List.Nodup.map_on _ (List.nodup_dedup _)
      intro y hy t ht eq
      obtain ⟨y',_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hy)
      obtain ⟨t',_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp ht)
      rw [evn,evn] at eq
      exact Prod.ext ((canon_eq_iff a hl.1 _ _).mpr (congrArg Prod.fst eq))
        ((canon_eq_iff a hl.1 _ _).mpr (congrArg Prod.snd eq))
    · ext z
      rw [Finset.mem_coe,List.mem_toFinset,← ok z]
      simp only [u,List.mem_map,List.mem_dedup]
      constructor
      · rintro ⟨_,⟨t,ht,rfl⟩,eq⟩
        exact ⟨t,ht,(evn t).symm.trans eq⟩
      · rintro ⟨t,ht,eq⟩
        exact ⟨_,⟨t,ht,rfl⟩,(evn t).trans eq⟩
