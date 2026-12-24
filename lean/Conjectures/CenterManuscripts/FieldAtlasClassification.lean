import Mathlib
import Conjectures.CenterManuscripts.FieldSystemVerification

-- Adapted from the verified FieldClassificationMerge list recursion and deduplication.
-- FieldSystemVerification supplies the canonical power basis representation.
open FieldSysCommon Computable
set_option maxHeartbeats 2400000 in

theorem Conjectures.CenterManuscripts.FieldAtlasClassification : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let N := List (A × List ℕ); let Inp := A × ℕ × List N; let poly := fun {K : Type} [Field K] [NumberField K] (a : K) (n : ℕ) (f : N) => (f.map (fun t => (MvPolynomial.C (val a t.1) : MvPolynomial (Fin n) K) * (t.2.map (fun i => if h : i < n then (MvPolynomial.X (⟨i,h⟩ : Fin n) : MvPolynomial (Fin n) K) else 0)).prod : A × List ℕ → MvPolynomial (Fin n) K)).sum; let ok := fun (n : ℕ) (s : List N) => ∀ f ∈ s, ∀ t ∈ f, ∀ i ∈ t.2, i < n; let dim := fun {K : Type} [Field K] [NumberField K] (a : K) (n : ℕ) (s : List N) => let L := AlgebraicClosure K; let J := Ideal.span ((MvPolynomial.map (algebraMap K L) ∘ poly a n) '' (↑s.toFinset : Set N)); ringKrullDim (MvPolynomial (Fin n) L ⧸ J); let X := fun {K : Type} [Field K] [NumberField K] (a : K) (n : ℕ) (s : List N) => {w : List K | ∃ u : Fin n → K, w = List.ofFn u ∧ ∀ f ∈ s, MvPolynomial.eval u (poly a n f) = 0}; let C := P × P × List P; let ev := fun {K : Type} [Field K] [NumberField K] (a : K) (u : K × K) (p : P) => (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum; let U := fun {K : Type} [Field K] [NumberField K] (a : K) (c : C) => Z a c.1 \ Z a c.2.1; let φ := fun {K : Type} [Field K] [NumberField K] (a : K) (c : C) (u : K × K) => c.2.2.map (fun g => ev a u g / ev a u c.2.1); let good := fun {K : Type} [Field K] [NumberField K] (a : K) (c : C) => (Z a c.1 ∩ Z a c.2.1).Finite ∧ Set.InjOn (φ a c) (U a c); let Out := List (List A) × List (C × A × A); let spec := fun {K : Type} [Field K] [NumberField K] (a : K) (Y : Set (List K)) (z : Out) => let w := z.1.map (List.map (val a)); w.Nodup ∧ (∀ t ∈ z.2, good a t.1 ∧ (U a t.1).Infinite ∧ (val a t.2.1,val a t.2.2) ∈ U a t.1) ∧ (Y = (↑w.toFinset : Set (List K)) ∪ ⋃ t ∈ z.2.toFinset, (φ a t.1) '' (U a t.1)) ∧ (z.2 = [] ↔ Y.Finite); (∃ f : Inp →. (List (List A) × List C), Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ (n : ℕ) (s : List N), ok n s → dim a n s ≤ 1 → ∃ z ∈ f (l,n,s), (∀ c ∈ z.2, good a c) ∧ X a n s = (↑(z.1.map (List.map (val a))).toFinset : Set (List K)) ∪ ⋃ c ∈ z.2.toFinset, (φ a c) '' (U a c)) → (∃ g : A × C →. (List (List A) ⊕ (A × A)), Partrec g ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ c : C, good a c → ∃ z ∈ g (l,c), (match z with | .inl v => let w := v.map (List.map (val a)); w.Nodup ∧ (↑w.toFinset : Set (List K)) = (φ a c) '' (U a c) | .inr t => (U a c).Infinite ∧ (val a t.1,val a t.2) ∈ U a c)) → (∃ f : Inp →. Out, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ (n : ℕ) (s : List N), ok n s → dim a n s ≤ 1 → ∃ z ∈ f (l,n,s), spec a (X a n s) z)) := by
  classical
  intro AA PP po valid value Z N Inp poly ok dim X C ev U φ good Out spec hf hg
  obtain ⟨f,cf,sf⟩ := hf
  obtain ⟨g,cg,sg⟩ := hg
  let Ans := List (List A) ⊕ (A × A)
  let Src := A × List C
  let join : C × Out → Ans → Out := fun t r => Sum.casesOn r
    (fun w => (w ++ t.2.1,t.2.2)) (fun p => (t.2.1,(t.1,p)::t.2.2))
  have cj : Computable₂ join := by
    have cl : Computable₂ (fun t : (C × Out) × Ans => fun w : List (List A) =>
        (w ++ t.1.2.1,t.1.2.2)) :=
      ((list_append.comp snd (fst.comp (snd.comp (fst.comp fst)))).pair
        (snd.comp (snd.comp (fst.comp fst)))).to₂
    have cr : Computable₂ (fun t : (C × Out) × Ans => fun p : A × A =>
        (t.1.2.1,(t.1.1,p)::t.1.2.2)) :=
      ((fst.comp (snd.comp (fst.comp fst))).pair
        (list_cons.comp ((fst.comp (fst.comp fst)).pair snd)
          (snd.comp (snd.comp (fst.comp fst))))).to₂
    exact Computable.sumCasesOn snd cl cr
  let step (x : Src) (w : ℕ × Out) :=
    let c := x.2.getD w.1 default
    (g (x.1,c)).map (join (c,w.2))
  have cstep : Partrec₂ step := by
    have idx : Computable fun t : Src × ℕ × Out => t.1.2.getD t.2.1 default :=
      (Primrec.list_getD default).to_comp.comp (snd.comp fst) (fst.comp snd)
    have cm : Computable₂ fun t : Src × ℕ × Out => fun r =>
        join (t.1.2.getD t.2.1 default,t.2.2) r :=
      (cj.comp ((idx.comp fst).pair (snd.comp (snd.comp fst))) snd).to₂
    exact (cg.comp ((fst.comp fst).pair idx)).map cm
  let run : Src → ℕ → Part Out := fun x => Nat.rec (motive := fun _ => Part Out)
    (Part.some ([],[])) (fun j old => old.bind fun v => step x (j,v))
  have pr : Partrec (fun x : Src => run x x.2.length) :=
    Partrec.nat_rec (list_length.comp snd) (Partrec.const' (Part.some ([],[]))) cstep
  have pd : Primrec (@List.dedup (List A) _) := by
    let ins : (List A) × List (List A) → List (List A) := fun t =>
      cond (t.2.any (fun y => @BEq.beq (List A) instBEqOfDecidableEq t.1 y)) t.2 (t.1 :: t.2)
    have pi : Primrec ins := by
      have pa : Primrec fun t : (List A) × List (List A) => t.2.any (fun y => @BEq.beq (List A) instBEqOfDecidableEq t.1 y) :=
        Primrec.list_any Primrec.snd
          (Primrec.beq.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
      exact Primrec.cond pa Primrec.snd (Primrec.list_cons.comp Primrec.fst Primrec.snd)
    have pf : Primrec (fun l : List (List A) => l.foldr (fun x z => ins (x,z)) []) :=
      Primrec.list_foldr (h := fun _ p => ins p) Primrec.id (Primrec.const [])
        (pi.comp Primrec.snd).to₂
    apply pf.of_eq
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.foldr_cons, ih, List.dedup_cons']
      simp [ins, Bool.cond_eq_ite]
  let norm (l : A) (v : List A) := v.map (fun r => canon (l,r))
  let clean (l : A) (w : List (List A)) := (w.map (norm l)).dedup
  have cn : Computable₂ norm :=
    mapC snd (canonC.comp ((fst.comp fst).pair snd)).to₂
  have cd : Computable₂ clean :=
    pd.to_comp.comp (mapC snd (cn.comp (fst.comp fst) snd).to₂)
  let act (i : Inp) (z : List (List A) × List C) :=
    (run (i.1,z.2) z.2.length).map fun v => (clean i.1 (z.1 ++ v.1), v.2)
  have ca : Partrec₂ act := by
    have cm : Computable₂ (fun t : Inp × List (List A) × List C => fun v : Out =>
        (clean t.1.1 (t.2.1 ++ v.1),v.2)) :=
      ((cd.comp (fst.comp (fst.comp fst))
        (list_append.comp (fst.comp (snd.comp fst)) (fst.comp snd))).pair (snd.comp snd)).to₂
    exact (pr.comp ((fst.comp fst).pair (snd.comp snd))).map cm
  refine ⟨_,cf.bind ca,?_⟩
  intro K _ _ a l hl n s ho hd
  obtain ⟨⟨b,cs⟩,hf,hg,hx⟩ := sf K a l hl n s ho hd
  let x : Src := (l,cs)
  let V := List.map (val a)
  let image (c : C) := φ a c '' U a c
  let sound (p : C × A × A) := good a p.1 ∧ (U a p.1).Infinite ∧
    (val a p.2.1,val a p.2.2) ∈ U a p.1
  have invariant (j : ℕ) (hj : j ≤ cs.length) :
      ∃ v ∈ run x j, (∀ p ∈ v.2, sound p) ∧
        ∀ z, (∃ c ∈ cs.take j, z ∈ image c) ↔
          z ∈ v.1.map V ∨ ∃ p ∈ v.2, z ∈ image p.1 := by
    induction j with
    | zero =>
      refine ⟨([],[]),Part.mem_some _,?_⟩
      simp
    | succ j ih =>
      have lt : j < cs.length := hj
      obtain ⟨v,hv,hs,rep⟩ := ih (Nat.le_of_lt lt)
      have gc := hg cs[j] (List.getElem_mem lt)
      obtain ⟨r,hr,sr⟩ := sg K a l hl cs[j] gc
      refine ⟨join (cs[j],v) r,?_,?_⟩
      · apply Part.mem_bind hv
        change join (cs[j],v) r ∈ (g (l,cs.getD j default)).map (join (cs.getD j default,v))
        rw [show cs.getD j default = cs[j] by simp [List.getD_eq_getElem?_getD,lt]]
        exact Part.mem_map _ hr
      rw [List.take_succ_eq_append_getElem lt]
      cases r with
      | inl w =>
        have eq : image cs[j] = ↑(w.map V).toFinset := sr.2.symm
        refine ⟨hs,fun z => ?_⟩
        change _ ↔ z ∈ (w ++ v.1).map V ∨ ∃ p ∈ v.2, z ∈ image p.1
        simp only [List.mem_append,List.mem_singleton,or_and_right,exists_or,exists_eq_left,
          rep z,eq,Finset.mem_coe,List.mem_toFinset,List.map_append]
        exact ⟨fun h => h.elim (fun h => h.elim (fun a => .inl (.inr a)) (fun b => .inr b)) (fun c => .inl (.inl c)), fun h => h.elim (fun h => h.elim (fun c => .inr c) (fun a => .inl (.inl a))) (fun b => .inl (.inr b))⟩
      | inr p =>
        constructor
        · change ∀ q ∈ (cs[j],p)::v.2, sound q
          simp only [List.mem_cons]
          rintro q (rfl|hq)
          · exact ⟨gc,sr⟩
          · exact hs _ hq
        · intro z
          change _ ↔ z ∈ v.1.map V ∨ ∃ q ∈ (cs[j],p)::v.2, z ∈ image q.1
          simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
            or_and_right,exists_or,exists_eq_left,rep z]
          exact ⟨fun h => h.elim (fun h => h.elim (fun a => .inl a) (fun b => .inr (.inr b))) (fun c => .inr (.inl c)), fun h => h.elim (fun a => .inl (.inl a)) (fun h => h.elim (fun c => .inr c) (fun b => .inl (.inr b)))⟩
  obtain ⟨v,hv,hs,rep⟩ := invariant cs.length le_rfl
  rw [List.take_length] at rep
  let w := b ++ v.1
  have evnorm (u : List A) : V (norm l u) = V u := by
    unfold norm V
    rw [List.map_map]
    exact List.map_congr_left fun z _ => (canon_spec a hl.1 z).1
  have uniq (u t : List A) (he : V u = V t) : norm l u = norm l t := by
    induction u generalizing t with
    | nil => cases t <;> simp [V,norm] at he ⊢
    | cons r u ih =>
      cases t with
      | nil => simp [V] at he
      | cons q t =>
        change val a r :: V u = val a q :: V t at he
        obtain ⟨h1,h2⟩ := List.cons.inj he
        exact congrArg₂ List.cons ((canon_eq_iff a hl.1 r q).mpr h1) (ih t h2)
  have nd : ((clean l w).map V).Nodup := by
    apply List.Nodup.map_on _ (List.nodup_dedup _)
    intro u hu t ht he
    obtain ⟨u',_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hu)
    obtain ⟨t',_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp ht)
    rw [evnorm,evnorm] at he
    exact uniq _ _ he
  have mem (z : List K) : z ∈ (clean l w).map V ↔ z ∈ w.map V := by
    simp only [clean,List.mem_map,List.mem_dedup]
    constructor
    · rintro ⟨_,⟨u,hu,rfl⟩,h⟩
      exact ⟨u,hu,(evnorm _).symm.trans h⟩
    · rintro ⟨u,hu,h⟩
      exact ⟨_,⟨u,hu,rfl⟩,(evnorm _).trans h⟩
  have eq : X a n s = ↑((clean l w).map V).toFinset ∪ ⋃ p ∈ v.2.toFinset, image p.1 := by
    rw [hx]
    ext z
    simp only [Set.mem_union,Set.mem_iUnion,Finset.mem_coe,List.mem_toFinset,exists_prop,mem]
    change (z ∈ b.map V ∨ ∃ c ∈ cs, z ∈ image c) ↔ _
    rw [rep z]
    simp only [w,List.map_append,List.mem_append,or_assoc]
  refine ⟨(clean l w,v.2),Part.mem_bind_iff.mpr ⟨(b,cs),hf,?_⟩,nd,hs,eq,?_⟩
  · exact Part.mem_map (fun t : Out => (clean l (b ++ t.1),t.2)) hv
  change v.2 = [] ↔ (X a n s).Finite
  constructor
  · intro he
    rw [eq,he]
    simpa using ((clean l w).map V).toFinset.finite_toSet
  · intro fin
    by_contra hn
    obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ hn
    have inf : (image p.1).Infinite := Set.Infinite.image (hs p hp).1.2 (hs p hp).2.1
    apply inf
    apply fin.subset
    intro z hz
    rw [eq]
    exact Or.inr (Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨List.mem_toFinset.mpr hp,hz⟩⟩)
