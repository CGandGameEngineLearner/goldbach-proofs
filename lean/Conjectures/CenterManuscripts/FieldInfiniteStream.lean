import Conjectures.CenterManuscripts.FieldSystemWitness

open FieldSysCommon Computable

namespace CMStream
noncomputable section
abbrev I := A × List P
abbrev V := A × A
def decV (T : Type) [Primcodable T] [Inhabited T] (n : ℕ) : T := (Encodable.decode (α := T) n).getD default
def encV {T : Type} [Primcodable T] (v : T) := Encodable.encode v
lemma decC (T : Type) [Primcodable T] [Inhabited T] : Computable (decV T) := (Primrec.option_getD_default.comp Primrec.decode).to_comp
lemma encC (T : Type) [Primcodable T] : Computable (fun v : T => encV v) := Computable.encode
lemma de {T : Type} [Primcodable T] [Inhabited T] (v : T) : decV T (encV v) = v := by simp [decV,encV]
abbrev readV := decV V
def indexV (l : A) (v : V) : ℕ := encV (canon (l,v.1), canon (l,v.2))
def ok (i : I) (n : ℕ) : Bool :=
  cond (witTest i (readV n)) (decide (indexV i.1 (readV n) = n)) false
def sat (i : I) (n : ℕ) : Prop := ok i n = true
instance (i : I) : DecidablePred (sat i) := fun n => inferInstanceAs (Decidable (ok i n = true))
lemma readC : Computable readV := decC V
set_option maxHeartbeats 1000000 in
lemma okC : Computable₂ ok := by
  have d : Computable (fun x : I × ℕ => readV x.2) := readC.comp snd
  have e : Computable (fun x : I × ℕ => indexV x.1.1 (readV x.2)) :=
    (encC V).comp ((canonC.comp ((fst.comp fst).pair (fst.comp d))).pair
      (canonC.comp ((fst.comp fst).pair (snd.comp d))))
  exact (Computable.cond (witTestC.comp fst d) (Primrec.eq.decide.to_comp.comp e snd)
    (Computable.const false)).to₂

lemma countC : Computable₂ (fun i n => Nat.count (sat i) n) := by
  let step (x : I × ℕ) (z : ℕ × ℕ) := cond (ok x.1 z.1) (Nat.succ z.2) z.2
  have cs : Computable₂ step :=
    (Computable.cond (okC.comp (fst.comp fst) (fst.comp snd))
      (Computable.succ.comp (snd.comp snd)) (snd.comp snd)).to₂
  apply (Computable.nat_rec snd (Computable.const 0) cs).of_eq
  rintro ⟨i,n⟩
  change Nat.rec (motive := fun _ => ℕ) 0 (fun y z => step (i,n) (y,z)) n = Nat.count (sat i) n
  unfold step
  dsimp only
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.count_succ]
    simp only [ih]
    cases h : ok i n <;> simp [sat,h]

def ask (x : A × List P × ℕ) (k : ℕ) :=
  cond (ok (x.1,x.2.1) k) (decide (Nat.count (sat (x.1,x.2.1)) k = x.2.2)) false
lemma askC : Computable₂ ask := by
  have ci : Computable (fun x : (A × List P × ℕ) × ℕ => (x.1.1,x.1.2.1)) :=
    (fst.comp fst).pair (fst.comp (snd.comp fst))
  exact (Computable.cond (okC.comp ci snd)
    (Primrec.eq.decide.to_comp.comp (countC.comp ci snd) (snd.comp (snd.comp fst)))
    (Computable.const false)).to₂

lemma spec (l : A) (S : List P) (n k : ℕ) :
    ask (l,S,n) k = true ↔ sat (l,S) k ∧ Nat.count (sat (l,S)) k = n := by
  unfold ask
  dsimp only
  cases h : ok (l,S) k <;> simp [sat,h]
end
end CMStream
open CMStream


set_option maxHeartbeats 1500000 in
theorem Conjectures.CenterManuscripts.FieldInfiniteStream : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; ∃ f : A × List P × ℕ →. (A × A), Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ S : List P, let X := {u : K × K | ∀ p ∈ S, u ∈ Z a p}; X.Infinite → ∃ w : ℕ → A × A, (∀ n, w n ∈ f (l,S,n)) ∧ Function.Injective (fun n => (val a (w n).1,val a (w n).2)) ∧ Set.range (fun n => (val a (w n).1,val a (w n).2)) = X) := by
  classical
  intro A P pol valid val Z
  obtain ⟨s,hs,hspec⟩ := FieldSysCommon.search askC
  refine ⟨_, hs.map (readC.comp Computable.snd).to₂, ?_⟩
  intro K _ _ a l hl S X hX
  let F : V → K × K := fun v => (val a v.1,val a v.2)
  let p := sat (l,S)
  have hcode (v w : V) (he : F v = F w) : indexV l v = indexV l w := by
    unfold indexV
    rw [(canon_eq_iff a hl.1 _ _).mpr (congrArg Prod.fst he),
        (canon_eq_iff a hl.1 v.2 w.2).mpr (congrArg Prod.snd he)]
  have correct (n : ℕ) : p n ↔ F (readV n) ∈ X ∧ indexV l (readV n) = n := by
    have h : witTest (l,S) (readV n) = true ↔ F (readV n) ∈ X := by
      simp only [witTest, verifySys, List.all_eq_true]
      exact forall_congr' fun q => forall_congr' fun _ => evalZero_iff a hl.1 q _ _
    change cond (witTest (l,S) (readV n)) _ false = true ↔ _
    rw [← h]
    cases witTest (l,S) (readV n) <;> simp
  have gen (u : K × K) (hu : u ∈ X) : ∃ n, p n ∧ F (readV n) = u := by
    obtain ⟨x,hx⟩ := val_onto a hl.2 u.1
    obtain ⟨y,hy⟩ := val_onto a hl.2 u.2
    let v : V := (x,y)
    have hv : F v = u := Prod.ext hx hy
    have he : F (readV (indexV l v)) = F v := by
      unfold indexV readV
      rw [de]
      exact Prod.ext (canon_spec a hl.1 x).1 (canon_spec a hl.1 y).1
    exact ⟨indexV l v, (correct _).mpr ⟨by rwa [he,hv], hcode _ _ he⟩, he.trans hv⟩
  have inf : (Set.ofPred p).Infinite := by
    intro hf
    apply hX
    apply (hf.image (fun n => F (readV n))).subset
    intro u hu
    exact gen u hu
  let k := Nat.nth p
  have hk (n : ℕ) : p (k n) := Nat.nth_mem_of_infinite inf n
  have hc (n : ℕ) : Nat.count p (k n) = n := Nat.count_nth_of_infinite inf n
  refine ⟨fun n => readV (k n), ?_, ?_, ?_⟩
  · intro n
    obtain ⟨r,hr,ht⟩ := hspec (l,S,n) ⟨k n, (spec l S n _).mpr ⟨hk n,hc n⟩⟩
    obtain ⟨hrp,hrc⟩ := (spec l S n r).mp ht
    have e : r = k n := Nat.count_injective hrp (hk n) (hrc.trans (hc n).symm)
    subst r
    exact Part.mem_map readV hr
  · intro i j h
    exact Nat.nth_injective inf (((correct _).mp (hk i)).2.symm.trans
      ((hcode _ _ h).trans ((correct _).mp (hk j)).2))
  · ext u
    constructor
    · rintro ⟨n,rfl⟩
      exact ((correct _).mp (hk n)).1
    · intro hu
      obtain ⟨n,hn,he⟩ := gen u hu
      refine ⟨Nat.count p n, ?_⟩
      change F (readV (Nat.nth p (Nat.count p n))) = u
      rwa [Nat.nth_count hn]

