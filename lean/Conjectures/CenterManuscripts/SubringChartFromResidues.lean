import Mathlib
import Conjectures.CenterManuscripts.FieldSystemWitness

/- Taoyu Zhu, Hilbert's Tenth Problem in Two Variables: Number Fields and
Finitely Generated Subrings, §7, 53bd725dcc, paper/sections/subrings.tex.
Problem SubringChartFromResidues.

References in CGandGameEngineLearner/goldbach-proofs,
00163429f099ba31ef6fad5f95f3a76049047d85:
* FieldSystemWitness by @wuumark, sub_a9bb17a58edb92226609f3f407965e60.
  We use FieldSysCommon for arithmetic, equality, and computable folds.
* FieldClassificationMerge by @thecats-jfm, sub_4bb288db3015913fcf7019b0e4356ba0, for
  induction on the number of processed terms for classifiers defined on valid inputs.
  Here we merge
  decoded points by equality in the field and retain one witness.

All residue choices are made jointly in the original chart. -/

namespace ChartResidues

open FieldSysCommon Computable
noncomputable section

abbrev B := List A
abbrev Term := ℤ × List ℕ
abbrev T := List Term
abbrev D := A × A
abbrev Answer := List D ⊕ D
abbrev Chart := P × P × List P
abbrev Inp := A × B × Chart
abbrev Packet := ℕ × List T
abbrev Stage := Inp × Packet

def monomial (s : B) (t : Term) : A :=
  t.2.foldr (fun j u => mulA (s.getD j []) u) [mkRatSafe (t.1,1)]

def code (s : B) (w : T) : A :=
  w.foldr (fun t r => addA (monomial s t) r) []

lemma monC : Computable₂ monomial := by
  have ci : Computable (fun x : B × Term => [mkRatSafe (x.2.1,1)]) :=
    list_cons.comp (primrec_mkRatSafe.to_comp.comp ((fst.comp snd).pair (const 1))) (const [])
  have cb : Computable₂ (fun (x : B × Term) (p : ℕ × A) =>
      mulA (x.1.getD p.1 []) p.2) :=
    (mulAC.comp ((Primrec.list_getD []).to_comp.comp (fst.comp fst) (fst.comp snd))
      (snd.comp snd)).to₂
  exact foldC (snd.comp snd) ci cb

lemma codeC : Computable₂ code := by
  have cb : Computable₂ (fun (x : B × T) (p : Term × A) =>
      addA (monomial x.1 p.1) p.2) :=
    (addAC.comp (monC.comp (fst.comp fst) (fst.comp snd)) (snd.comp snd)).to₂
  exact foldC snd (const []) cb

variable {K : Type} [Field K] [NumberField K]

lemma mon_spec (a : K) (s : B) (t : Term) :
    val a (monomial s t) =
      (t.1 : K) * (t.2.map (fun i => (s.map (val a)).getD i 0)).prod := by
  have get (i : ℕ) : (s.map (val a)).getD i 0 = val a (s.getD i []) := by
    have h := List.getD_map (l := s) (d := []) (n := i) (val a)
    simpa only [show val a [] = 0 by simp [val, pol]] using h
  rcases t with ⟨z,is⟩
  induction is with
  | nil =>
    have he : mkRatSafe (z,1) = (z : ℚ) := by
      rw [mkRatSafe_eq_div (by simp)]
      simp
    simp [monomial, he, val, pol]
  | cons i is ih =>
    change val a (mulA (s.getD i []) (monomial s (z,is))) = _
    rw [val_mulA, ih]
    simp only [List.map_cons,List.prod_cons,get]
    ring

lemma code_spec (a : K) (s : B) (w : T) :
    val a (code s w) =
      (w.map (fun t => (t.1 : K) * (t.2.map (fun i => (s.map (val a)).getD i 0)).prod)).sum := by
  induction w with
  | nil => simp [code,val,pol]
  | cons t ts ih =>
    change val a (addA (monomial s t) (code s ts)) = _
    rw [val_addA, mon_spec, ih, List.map_cons, List.sum_cons]

def extend (rs : B) (vs : List B) := rs.flatMap fun r => vs.map (r :: ·)

def words (rs : B) : ℕ → List B
  | 0 => [[]]
  | n+1 => extend rs (words rs n)

lemma extendC : Computable₂ extend := by
  have cm : Computable (fun t : (B × List B) × A × List B =>
      t.1.2.map (t.2.1 :: ·)) :=
    mapC (snd.comp fst) (list_cons.comp (fst.comp (snd.comp fst)) snd).to₂
  have cb : Computable₂ (fun t : B × List B => fun z : A × List B =>
      (t.2.map (z.1 :: ·)) ++ z.2) := (list_append.comp cm (snd.comp snd)).to₂
  apply (foldC fst (const []) cb).of_eq
  rintro ⟨rs,vs⟩
  change rs.foldr (fun r acc => (vs.map (r :: ·)) ++ acc) [] = extend rs vs
  unfold extend
  induction rs <;> simp [*]

lemma wordsC : Computable₂ words := by
  have st : Computable₂ (fun t : B × ℕ => fun p : ℕ × List B => extend t.1 p.2) :=
    (extendC.comp (fst.comp fst) (snd.comp snd)).to₂
  apply (Computable.nat_rec snd (const [[]]) st).of_eq
  rintro ⟨rs,n⟩
  change Nat.rec (motive := fun _ => List B) [[]] (fun _ w => extend rs w) n = words rs n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (extend rs) ih

lemma step_words (rs : B) (n : ℕ) (v : B) :
    v ∈ words rs (n+1) ↔ ∃ r ∈ rs, ∃ z ∈ words rs n, r :: z = v := by
  simp only [words,extend,List.mem_flatMap,List.mem_map]

lemma words_length {rs v : B} {n : ℕ} (h : v ∈ words rs n) : v.length = n := by
  induction n generalizing v with
  | zero => simp [words] at h; simp [h]
  | succ n ih =>
    obtain ⟨r,_,z,hz,rfl⟩ := (step_words ..).mp h
    simp [ih hz]

lemma joint (a : K) (rs : B) (m : K) (hm : m ≠ 0) (R O : Subalgebra ℤ K)
    (rep : ∀ x : K, x ∈ R ↔ ∃ r ∈ rs.map (val a), ∃ z ∈ O, x = r + m*z)
    (w : List K) :
    (∀ x ∈ w, x ∈ R) ↔ ∃ v ∈ words rs w.length,
      ∀ y ∈ (w.zip (v.map (val a))).map (fun t => (t.1-t.2)/m), y ∈ O := by
  have one (x : K) : x ∈ R ↔ ∃ r ∈ rs, (x - val a r) / m ∈ O := by
    rw [rep]
    constructor
    · rintro ⟨r,hr,z,hz,hx⟩
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
      exact ⟨t,ht,by rw [hx,add_sub_cancel_left,mul_div_cancel_left₀ _ hm]; exact hz⟩
    · rintro ⟨r,hr,h⟩
      refine ⟨val a r, List.mem_map_of_mem hr, _, h, ?_⟩
      rw [mul_div_cancel₀ _ hm,add_sub_cancel]
  induction w with
  | nil => exact ⟨fun _ => ⟨[],by simp [words],by simp⟩,fun _ => by simp⟩
  | cons x w ih =>
    rw [List.forall_mem_cons, one x, List.length_cons]
    constructor
    · rintro ⟨⟨r,hr,hx⟩,h⟩
      obtain ⟨v,hv,hw⟩ := ih.mp h
      refine ⟨r::v,(step_words ..).mpr ⟨r,hr,v,hv,rfl⟩,?_⟩
      simpa only [List.map_cons,List.zip_cons_cons,List.forall_mem_cons] using And.intro hx hw
    · rintro ⟨t,ht,hs⟩
      obtain ⟨r,hr,v,hv,rfl⟩ := (step_words ..).mp ht
      simp only [List.map_cons,List.zip_cons_cons,List.forall_mem_cons] at hs
      exact ⟨⟨r,hr,hs.1⟩,ih.mpr ⟨v,hv,hs.2⟩⟩

def point (a : K) (t : D) : K × K := (val a t.1,val a t.2)
def same (l : A) (t u : D) := eqA l t.1 u.1 && eqA l t.2 u.2
def insertNew (l : A) (p : D × List D) : List D :=
  cond (p.2.any (same l p.1)) p.2 (p.1 :: p.2)
def clean (l : A) (v : List D) := v.foldr (fun x r => insertNew l (x,r)) []

lemma cleanC : Computable₂ clean := by
  have cs : Computable₂ (fun t : A × D × List D => fun u : D => same t.1 t.2.1 u) := by
    have cl : Computable (fun t : (A × D × List D) × D => t.1.1) := fst.comp fst
    have cd : Computable (fun t : (A × D × List D) × D => t.1.2.1) := fst.comp (snd.comp fst)
    have ca := eqAC.comp (cl.pair ((fst.comp cd).pair (fst.comp snd)))
    have cb := eqAC.comp (cl.pair ((snd.comp cd).pair (snd.comp snd)))
    exact (Primrec.and.to_comp.comp ca cb).to₂
  have ci : Computable₂ insertNew :=
    (Computable.cond (anyC (snd.comp snd) cs) (snd.comp snd)
      (list_cons.comp (fst.comp snd) (snd.comp snd))).to₂
  have cb : Computable₂ (fun x : A × List D => fun p : D × List D => insertNew x.1 p) :=
    (ci.comp (fst.comp fst) snd).to₂
  exact foldC snd (const []) cb

open scoped Classical in
lemma clean_spec (a : K) {l : A} (hl : minpoly ℚ a = pol l) (v : List D) :
    (clean l v).map (point a) = (v.map (point a)).dedup := by
  classical
  have test (t : D) (w : List D) :
      w.any (same l t) = true ↔ point a t ∈ w.map (point a) := by
    simp only [List.any_eq_true, same, Bool.and_eq_true, eqA_iff a hl, List.mem_map]
    simp only [point, Prod.mk.injEq]
    exact exists_congr fun x => and_congr_right fun _ => and_congr eq_comm eq_comm
  induction v with
  | nil => rfl
  | cons t v ih =>
    change (insertNew l (t,clean l v)).map (point a) = _
    rw [List.map_cons,List.dedup_cons',← ih]
    unfold insertNew
    simp only [Bool.cond_eq_ite, test]
    split <;> rfl

def append (l : A) (v : List D) (y : Answer) : Answer :=
  Sum.casesOn y (fun w => Sum.inl (clean l (v ++ w))) Sum.inr

def merge (l : A) (x y : Answer) : Answer :=
  Sum.casesOn x (fun v => append l v y) Sum.inr

lemma appendC : Computable (fun t : A × List D × Answer => append t.1 t.2.1 t.2.2) := by
  have h : Computable₂ (fun t : A × List D × Answer => fun w : List D =>
      (Sum.inl (clean t.1 (t.2.1 ++ w)) : Answer)) :=
    (sumInl.comp (cleanC.comp (fst.comp fst)
      (list_append.comp (fst.comp (snd.comp fst)) snd))).to₂
  exact Computable.sumCasesOn (snd.comp snd) h (sumInr.comp snd).to₂

lemma mergeC : Computable (fun t : A × Answer × Answer => merge t.1 t.2.1 t.2.2) := by
  have h : Computable₂ (fun t : A × Answer × Answer => fun v : List D =>
      append t.1 v t.2.2) :=
    (appendC.comp ((fst.comp fst).pair (snd.pair (snd.comp (snd.comp fst))))).to₂
  exact Computable.sumCasesOn (fst.comp snd) h (sumInr.comp snd).to₂

def spec (a : K) (S : Set (K × K)) (z : Answer) : Prop := by
  classical
  exact match z with
    | .inl v => let w := v.map (point a)
                w.Nodup ∧ (↑w.toFinset : Set (K × K)) = S
    | .inr t => S.Infinite ∧ point a t ∈ S

lemma merge_spec (a : K) {l : A} (hl : minpoly ℚ a = pol l)
    (S T : Set (K × K)) (x y : Answer) (hx : spec a S x) (hy : spec a T y) :
    spec a (S ∪ T) (merge l x y) := by
  classical
  cases x with
  | inr t =>
    exact ⟨Set.Infinite.mono Set.subset_union_left hx.1, Or.inl hx.2⟩
  | inl v =>
    cases y with
    | inr t => exact ⟨Set.Infinite.mono Set.subset_union_right hy.1, Or.inr hy.2⟩
    | inl w =>
      change spec a _ (Sum.inl (clean l (v ++ w)))
      simp only [spec,clean_spec a hl,List.nodup_dedup,true_and,List.map_append]
      rw [← hx.2,← hy.2]
      ext z
      simp

def blocks (i : Stage) : List B :=
  words (i.2.2.map (code i.1.2.1)) i.1.2.2.2.2.length

lemma blocksC : Computable blocks := by
  have cm : Computable (fun i : Stage => i.2.2.map (code i.1.2.1)) :=
    mapC (snd.comp snd) (codeC.comp (fst.comp (snd.comp (fst.comp fst))) snd).to₂
  have cl : Computable (fun i : Stage => i.1.2.2.2.2.length) :=
    list_length.comp (snd.comp (snd.comp (snd.comp (snd.comp fst))))
  exact wordsC.comp cm cl

abbrev Shift := A × Chart × B × ℕ →. Chart
abbrev Classify := Inp →. Answer
abbrev Residues := A × B →. Packet

def branch (f : Shift) (g : Classify) (i : Stage) (v : B) : Part Answer :=
  (f (i.1.1,i.1.2.2,v,i.2.1)).bind fun d => g (i.1.1,i.1.2.1,d)

lemma branchC {f : Shift} {g : Classify} (cf : Partrec f) (cg : Partrec g) :
    Partrec₂ (branch f g) := by
  have cu : Computable (fun t : Stage × B => (t.1.1.1,t.1.1.2.2,t.2,t.1.2.1)) :=
    (fst.comp (fst.comp fst)).pair ((snd.comp (snd.comp (fst.comp fst))).pair
      (snd.pair (fst.comp (snd.comp fst))))
  have cv : Computable (fun t : (Stage × B) × Chart => (t.1.1.1.1,t.1.1.1.2.1,t.2)) :=
    (fst.comp (fst.comp (fst.comp fst))).pair
      ((fst.comp (snd.comp (fst.comp (fst.comp fst)))).pair snd)
  exact Partrec.bind (cf.comp cu) (cg.comp cv).to₂

def step (h : Stage → B →. Answer) (i : Stage) (p : ℕ × Answer) :=
  (h i ((blocks i).getD p.1 [])).map (merge i.1.1 p.2)

def run (h : Stage → B →. Answer) (i : Stage) : ℕ → Part Answer :=
  Nat.rec (motive := fun _ => Part Answer) (Part.some (.inl []))
    (fun j old => old.bind fun y => step h i (j,y))

lemma runC {h : Stage → B →. Answer} (ch : Partrec₂ h) :
    Partrec (fun i => run h i (blocks i).length) := by
  have cidx : Computable (fun t : Stage × ℕ × Answer => (blocks t.1).getD t.2.1 []) :=
    (Primrec.list_getD []).to_comp.comp (blocksC.comp fst) (fst.comp snd)
  have cm : Computable₂ (fun t : Stage × ℕ × Answer => fun y : Answer => merge t.1.1.1 t.2.2 y) :=
    (mergeC.comp ((fst.comp (fst.comp (fst.comp fst))).pair ((snd.comp (snd.comp fst)).pair snd))).to₂
  have cs : Partrec₂ (step h) := (ch.comp fst cidx).map cm
  exact Partrec.nat_rec (list_length.comp blocksC) (Partrec.const' (Part.some (Sum.inl [] : Answer))) cs

def main (r : Residues) (f : Shift) (g : Classify) (i : Inp) : Part Answer :=
  (r (i.1,i.2.1)).bind fun p => run (branch f g) (i,p) (blocks (i,p)).length

lemma mainC {r : Residues} {f : Shift} {g : Classify}
    (cr : Partrec r) (cf : Partrec f) (cg : Partrec g) : Partrec (main r f g) :=
  Partrec.bind (cr.comp (fst.pair (fst.comp snd))) (runC (branchC cf cg)).to₂

lemma run_spec (a : K) (i : Stage) (hl : minpoly ℚ a = pol i.1.1)
    (h : Stage → B →. Answer) (Y : B → Set (K × K))
    (hs : ∀ v ∈ blocks i, ∃ z ∈ h i v, spec a (Y v) z) :
    ∃ z ∈ run h i (blocks i).length, spec a {u | ∃ v ∈ blocks i, u ∈ Y v} z := by
  classical
  let S (t : List B) := {u | ∃ v ∈ t, u ∈ Y v}
  have go (n : ℕ) (hn : n ≤ (blocks i).length) :
      ∃ z ∈ run h i n, spec a (S ((blocks i).take n)) z := by
    induction n with
    | zero =>
      refine ⟨.inl [],Part.mem_some _,?_⟩
      simp [spec,S]
    | succ n ih =>
      have hn' : n < (blocks i).length := hn
      obtain ⟨x,hx,sx⟩ := ih (Nat.le_of_lt hn')
      obtain ⟨y,hy,sy⟩ := hs (blocks i)[n] (List.getElem_mem hn')
      refine ⟨merge i.1.1 x y,?_,?_⟩
      · change _ ∈ (run h i n).bind (fun t => step h i (n,t))
        apply Part.mem_bind hx
        change _ ∈ (h i ((blocks i).getD n [])).map (merge i.1.1 x)
        have e : (blocks i).getD n [] = (blocks i)[n] := by
          simp [List.getD_eq_getElem?_getD,hn']
        rw [e]
        exact Part.mem_map _ hy
      · have eq : S ((blocks i).take (n+1)) = S ((blocks i).take n) ∪ Y (blocks i)[n] := by
          rw [List.take_succ_eq_append_getElem hn']
          ext u
          simp only [S,Set.mem_ofPred_eq,Set.mem_union,List.mem_append,List.mem_singleton,
            or_and_right,exists_or,exists_eq_left]
        rw [eq]
        exact merge_spec a hl _ _ _ _ sx sy
  simpa only [List.take_length] using go (blocks i).length le_rfl


end
end ChartResidues

open ChartResidues in
set_option maxHeartbeats 1000000 in
theorem Conjectures.CenterManuscripts.SubringChartFromResidues : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let B := List A; let T := List (ℤ × List ℕ); let S := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => (↑(s.map (val a)).toFinset : Set K); let R := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s); let O := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s ∪ {x : K | IsIntegral ℤ x}); let evalT := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) (w : T) => (w.map (fun t => (t.1 : K) * (t.2.map (fun i => (s.map (val a)).getD i 0)).prod)).sum; let legal := fun (s : B) (w : T) => ∀ t ∈ w, ∀ i ∈ t.2, i < s.length; let C := P × P × List P; let ev := fun {K : Type} [Field K] [NumberField K] (a : K) (u : K × K) (p : P) => (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum; let U := fun {K : Type} [Field K] [NumberField K] (a : K) (c : C) => Z a c.1 \ Z a c.2.1; let φ := fun {K : Type} [Field K] [NumberField K] (a : K) (c : C) (u : K × K) => c.2.2.map (fun g => ev a u g / ev a u c.2.1); let good := fun {K : Type} [Field K] [NumberField K] (a : K) (c : C) => (Z a c.1 ∩ Z a c.2.1).Finite ∧ Set.InjOn (φ a c) (U a c); let dom := fun {K : Type} [Field K] [NumberField K] (a : K) (c : C) (L : Subalgebra ℤ K) => {u : K × K | u ∈ U a c ∧ ∀ x ∈ φ a c u, x ∈ L}; let Ans := List (A × A) ⊕ (A × A); let ans := fun {K : Type} [Field K] [NumberField K] (a : K) (Y : Set (K × K)) (z : Ans) => (match z with | .inl v => let w := v.map (fun t : A × A => (val a t.1,val a t.2)); w.Nodup ∧ (↑w.toFinset : Set (K × K)) = Y | .inr t => Y.Infinite ∧ (val a t.1,val a t.2) ∈ Y); (∃ f : A × B →. (ℕ × List T), Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ s : B, Algebra.adjoin ℚ (S a s) = ⊤ → ∃ p ∈ f (l,s), let c := (p.1 : K); let w := p.2.map (evalT a s); 0 < p.1 ∧ (∀ t ∈ p.2, legal s t) ∧ w.Nodup ∧ (∀ z ∈ O a s, c*z ∈ R a s) ∧ (∀ x : K, x ∈ R a s ↔ ∃ r ∈ w, ∃ z ∈ O a s, x = r+c*z) ∧ ∀ r ∈ w, ∀ t ∈ w, (∃ z ∈ O a s, r-t = c*z) → r = t) → (∃ f : A × C × List A × ℕ →. C, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ (c : C) (v : List A) (m : ℕ), good a c → v.length = c.2.2.length → 0 < m → ∃ d ∈ f (l,c,v,m), good a d ∧ d.1 = c.1 ∧ U a d = U a c ∧ ∀ u ∈ U a c, φ a d u = ((φ a c u).zip (v.map (val a))).map (fun t => (t.1-t.2)/(m : K))) → (∃ f : A × B × C →. Ans, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ s : B, Algebra.adjoin ℚ (S a s) = ⊤ → ∀ c : C, good a c → Z a c.1 ≠ Set.univ → ∃ z ∈ f (l,s,c), ans a (dom a c (O a s)) z) → (∃ f : A × B × C →. Ans, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ s : B, Algebra.adjoin ℚ (S a s) = ⊤ → ∀ c : C, good a c → Z a c.1 ≠ Set.univ → ∃ z ∈ f (l,s,c), ans a (dom a c (R a s)) z)) := by
  classical
  intro A P pol valid val Z B T S R O evalT legal C ev U φ good dom Ans ans hres htrans hint
  obtain ⟨r,cr,hr⟩ := hres
  obtain ⟨f,cf,hf⟩ := htrans
  obtain ⟨g,cg,hg⟩ := hint
  refine ⟨main r f g,mainC cr cf cg,?_⟩
  intro K _ _ a l hl s hs c hc hZ
  obtain ⟨p,hp,hpacket⟩ := hr K a l hl s hs
  obtain ⟨hm,_,_,_,hrp,_⟩ := hpacket
  let i : Stage := ((l,s,c),p)
  let rs := p.2.map (code s)
  have rep (x : K) : x ∈ R a s ↔ ∃ y ∈ rs.map (FieldSysCommon.val a),
      ∃ z ∈ O a s, x = y + (p.1 : K)*z := by
    have e : rs.map (FieldSysCommon.val a) = p.2.map (evalT a s) := by
      unfold rs
      rw [List.map_map]
      exact List.map_congr_left fun t _ => code_spec a s t
    rw [e]
    exact hrp x
  let Y (v : List A) : Set (K × K) := {u | u ∈ U a c ∧
    ∀ y ∈ ((φ a c u).zip (v.map (val a))).map (fun t => (t.1-t.2)/(p.1 : K)), y ∈ O a s}
  have cover : {u | ∃ v ∈ blocks i, u ∈ Y v} = dom a c (R a s) := by
    have pos : (p.1 : K) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
    ext u
    have e : words rs (φ a c u).length = blocks i := by
      rw [show (φ a c u).length = c.2.2.length by simp [φ]]
      rfl
    have ht := joint a rs (p.1 : K) pos (R a s) (O a s) rep (φ a c u)
    rw [e] at ht
    constructor
    · rintro ⟨v,hv,hu,hy⟩
      exact ⟨hu,ht.mpr ⟨v,hv,hy⟩⟩
    · rintro ⟨hu,h⟩
      obtain ⟨v,hv,hy⟩ := ht.mp h
      exact ⟨v,hv,hu,hy⟩
  have solve (v : List A) (hv : v ∈ blocks i) :
      ∃ z ∈ branch f g i v, spec a (Y v) z := by
    have hvlen : v.length = c.2.2.length := words_length hv
    obtain ⟨d,hd,hgood,hbase,hU,hφ⟩ := hf K a l hl c v p.1 hc hvlen hm
    obtain ⟨z,hz,hans⟩ := hg K a l hl s hs d hgood (by rw [hbase]; exact hZ)
    have e : Y v = dom a d (O a s) := by
      ext u
      unfold Y dom
      simp only [Set.mem_ofPred_eq,hU]
      exact and_congr_right fun hu => by rw [hφ u hu]
    refine ⟨z,Part.mem_bind hd hz,?_⟩
    rw [e]
    cases z <;> exact hans
  obtain ⟨z,hz,hans⟩ := run_spec a i hl.1 (branch f g) Y solve
  rw [cover] at hans
  refine ⟨z,Part.mem_bind hp hz,?_⟩
  cases z <;> exact hans
