import Mathlib
import Conjectures.CenterManuscripts.SubringExpressionRecovery
import Conjectures.CenterManuscripts.IntegralChartMembership

/- Finite classical tests with a promise. The parameter γ specifies an
   interpretation of the input. We require the same machine to work in
   every compatible interpretation. -/
namespace PromiseLogic
open Computable
variable {α β γ : Type} [Primcodable α] [Primcodable β]
def Test (D P : α → γ → Prop) :=
  ∃ f : α →. Bool, Partrec f ∧ ∀ x y, D x y → ∃ b ∈ f x, b = true ↔ P x y

namespace Test
variable {D P Q : α → γ → Prop}

theorem conj (p : Test D P) (q : Test D Q) : Test D (fun x y => P x y ∧ Q x y) := by
  obtain ⟨f,cf,hf⟩ := p
  obtain ⟨g,cg,hg⟩ := q
  let h x := (f x).bind fun b => (g x).map (fun c => b && c)
  have ch : Partrec h := by
    refine cf.bind (g := fun x b => (g x).map (fun c => b && c)) ?_
    exact ((cg.comp fst).map (g := fun z c => z.2 && c)
      (.mk (Primrec.and.to_comp.comp (snd.comp fst) snd))).to₂
  refine ⟨h,ch,?_⟩
  intro x y v
  obtain ⟨b,hb,eb⟩ := hf x y v
  obtain ⟨c,hc,ec⟩ := hg x y v
  refine ⟨b && c,Part.mem_bind_iff.mpr ⟨b,hb,Part.mem_map (fun c => b && c) hc⟩,?_⟩
  rw [Bool.and_eq_true,eb,ec]

theorem neg (p : Test D P) : Test D (fun x y => ¬ P x y) := by
  obtain ⟨f,cf,hf⟩ := p
  refine ⟨fun x => (f x).map (! ·),cf.map (g:=fun _ b => !b)
    (Primrec.not.to_comp.comp snd).to₂,?_⟩
  intro x y v
  obtain ⟨b,hb,eb⟩ := hf x y v
  exact ⟨!b,Part.mem_map (! ·) hb,by simp [← eb]⟩

omit [Primcodable β] in
theorem change (p : Test D P) (eq : ∀ x y, P x y ↔ Q x y) : Test D Q := by
  rwa [show Q = P from (funext fun x => funext fun y => propext (eq x y)).symm]

theorem imp (p : Test D P) (q : Test D Q) : Test D (fun x y => P x y → Q x y) :=
  (p.conj q.neg).neg.change fun x y => by simp

theorem truth {b : α → Bool} (hb : Computable b) :
    Test D (fun x _ => b x = true) := by
  exact ⟨fun x => Part.some (b x),hb,fun x _ _ => ⟨_,Part.mem_some _,Iff.rfl⟩⟩

variable [Inhabited β] {l : α → List β} {R : α → β → γ → Prop}
theorem all (cl : Computable l)
    (p : Test (fun z : α × β => D z.1) (fun z => R z.1 z.2)) :
    Test D (fun x y => ∀ b ∈ l x, R x b y) := by
  obtain ⟨f,cf,hf⟩ := p
  let g := fun x b => f (x,b)
  have cg : Partrec₂ g := cf.to₂
  refine ⟨fun x => DomainTest.every g (x,l x),(DomainTest.everyP cg).comp (Computable.id.pair cl),?_⟩
  exact fun x y v => DomainTest.every_ok x (l x) _ (fun b _ => hf (x,b) y v)

theorem any (cl : Computable l)
    (p : Test (fun z : α × β => D z.1) (fun z => R z.1 z.2)) :
    Test D (fun x y => ∃ b ∈ l x, R x b y) :=
  (all (R:=fun x b y => ¬ R x b y) cl p.neg).neg.change fun _ _ => by simp

end Test
end PromiseLogic


namespace ResidueCheck
open Computable FieldSysCommon FieldWords PromiseLogic
noncomputable section

abbrev Machine := A × B × A →. Bool
abbrev DataIn := A × B × ℕ × B

def valid (f : Machine) (p : DataIn) (Φ : A → Prop) :=
  ∀ x, ∃ b ∈ f (p.1,p.2.1,x), b = true ↔ Φ x

def sub (x y : A) := addA x (mulA [-1] y)
def ratio (c : ℕ) (x y : A) := mulA (sub x y) [mkRatSafe (1,c)]
def hit (p : DataIn) (x : A) (Φ : A → Prop) := ∃ y ∈ p.2.2.2, Φ (ratio p.2.2.1 x y)
def ids (p : DataIn) := List.range p.2.2.2.length
def row (p : DataIn) (i : ℕ) := p.2.2.2.getD i []
def verifies (p : DataIn) (Φ : A → Prop) :=
  (∀ i ∈ ids p, ∀ j ∈ ids p, Φ (ratio p.2.2.1 (row p i) (row p j)) → i = j) ∧
  hit p [] Φ ∧ hit p [1] Φ ∧ (∀ x ∈ p.2.1, hit p x Φ) ∧
  (∀ x ∈ p.2.2.2, hit p (mulA [-1] x) Φ) ∧
  ∀ x ∈ p.2.2.2, ∀ y ∈ p.2.2.2, hit p (addA x y) Φ ∧ hit p (mulA x y) Φ

variable {α : Type} [Primcodable α] {f : Machine} {p : α → DataIn} {x y : α → A}

lemma lastC (cp : Computable p) : Computable (fun a => (p a).2.2.2) :=
  snd.comp (snd.comp (snd.comp cp))

lemma ratioC (cp : Computable p) (cx : Computable x) (cy : Computable y) :
    Computable (fun a => ratio (p a).2.2.1 (x a) (y a)) := by
  have m : Computable (fun a => mkRatSafe (1,(p a).2.2.1)) :=
    primrec_mkRatSafe.to_comp.comp ((const 1).pair (fst.comp (snd.comp (snd.comp cp))))
  exact mulAC.comp (addAC.comp cx (mulAC.comp (const [-1]) cy))
    (Primrec.list_cons.to_comp.comp m (const []))

lemma ask (cf : Partrec f) (cp : Computable p) (cx : Computable x) :
    Test (fun a => valid f (p a)) (fun a Φ => Φ (x a)) :=
  ⟨_,cf.comp ((fst.comp cp).pair ((fst.comp (snd.comp cp)).pair cx)),
    fun a _ e => e (x a)⟩

lemma probe (cf : Partrec f) (cp : Computable p) (cx : Computable x) :
    Test (fun a => valid f (p a)) (fun a => hit (p a) (x a)) := by
  refine Test.any (R := fun a b (Φ : A → Prop) => Φ (ratio (p a).2.2.1 (x a) b)) (lastC cp) ?_
  exact ask cf (cp.comp fst) (ratioC (cp.comp fst) (cx.comp fst) snd)

lemma idsC : Computable ids :=
  Primrec.list_range.to_comp.comp (Primrec.list_length.to_comp.comp (lastC Computable.id))

lemma rowC {i : α → ℕ} (cp : Computable p) (ci : Computable i) :
    Computable (fun a => row (p a) (i a)) :=
  (Primrec.list_getD []).to_comp.comp (lastC cp) ci

set_option maxHeartbeats 900000 in
lemma separate (cf : Partrec f) : Test (valid f) (fun p Φ =>
    ∀ i ∈ ids p, ∀ j ∈ ids p, Φ (ratio p.2.2.1 (row p i) (row p j)) → i = j) := by
  refine Test.all (R:=fun (p : DataIn) i (Φ : A → Prop) => ∀ j ∈ ids p,
    Φ (ratio p.2.2.1 (row p i) (row p j)) → i = j) idsC ?_
  refine Test.all (R:=fun (z : DataIn × ℕ) j (Φ : A → Prop) =>
    Φ (ratio z.1.2.2.1 (row z.1 z.2) (row z.1 j)) → z.2 = j) (idsC.comp fst) ?_
  refine Test.imp ?_ ?_
  · have cp : Computable (fun z : (DataIn × ℕ) × ℕ => z.1.1) := fst.comp fst
    exact ask cf cp (ratioC cp (rowC cp (snd.comp fst)) (rowC cp snd))
  exact (Test.truth (b:= fun z : (DataIn × ℕ) × ℕ => decide (z.1.2 = z.2))
    (Primrec.eq.decide.to_comp.comp (snd.comp fst) snd)).change (fun _ _ => by simp)


set_option maxHeartbeats 840000 in
theorem circuit (cf : Partrec f) : Test (valid f) verifies := by
  have cp : Computable (fun a : DataIn => a) := Computable.id
  have cx : Computable (fun z : DataIn × A => z.1) := fst
  have cy : Computable (fun z : (DataIn × A) × A => z.1.1) := fst.comp fst
  refine Test.conj (separate cf) (Test.conj (probe cf cp (const []))
    (Test.conj (probe cf cp (const [1])) (Test.conj ?_ (Test.conj ?_ ?_))))
  · exact Test.all (R := hit) (fst.comp snd) (probe cf cx snd)
  · exact Test.all (R := fun p x => hit p (mulA [-1] x)) (lastC cp)
      (probe cf cx (mulAC.comp (const [-1]) snd))
  refine Test.all (R := fun p x Φ => ∀ y ∈ p.2.2.2, hit p (addA x y) Φ ∧
    hit p (mulA x y) Φ) (lastC cp) ?_
  exact Test.all (D := fun z : DataIn × A => valid f z.1) (R := fun z y Φ => hit z.1 (addA z.2 y) Φ ∧ hit z.1 (mulA z.2 y) Φ)
    (lastC cx) ((probe cf cy (addAC.comp (snd.comp fst) snd)).conj
      (probe cf cy (mulAC.comp (snd.comp fst) snd)))

abbrev Request := A × B × ℕ × List T

def prepare (u : Request) : DataIn :=
  (u.1,u.2.1,u.2.2.1,u.2.2.2.map (run u.2.1))
def allowed (u : Request) := u.2.2.2.all (check u.2.1)

lemma prepareC : Computable prepare := by
  have cw : Computable (fun u : Request => u.2.2.2.map (run u.2.1)) :=
    mapC (g := fun (u : Request) => run u.2.1) (snd.comp (snd.comp snd))
      (.mk (runC.comp (fst.comp (snd.comp fst)) snd))
  exact fst.pair ((fst.comp snd).pair ((fst.comp (snd.comp snd)).pair cw))

lemma allowedC : Computable allowed :=
  allC (g := fun (u : Request) => check u.2.1) (snd.comp (snd.comp snd))
    (.mk (checkC.comp (fst.comp (snd.comp fst)) snd))

theorem built (cf : Partrec f) : Test (fun u => valid f (prepare u))
    (fun u Φ => allowed u = true ∧ verifies (prepare u) Φ) := by
  obtain ⟨g,cg,hg⟩ := circuit cf
  exact (Test.truth allowedC).conj ⟨_,cg.comp prepareC,fun u => hg (prepare u)⟩


lemma distinct {K : Type} (r : K → K → Prop) (ref : ∀ x, r x x) (w : List K) :
    (∀ i : Fin w.length, ∀ j : Fin w.length, r (w.get i) (w.get j) → i = j) ↔
    w.Nodup ∧ (∀ a ∈ w, ∀ b ∈ w, r a b → a = b) := by
  constructor
  · intro h
    refine ⟨List.nodup_iff_injective_get.mpr (fun i j eq => h i j (by rw [eq];apply ref)),?_⟩
    intro a ha b hb ab
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hb
    rw [h i j ab]
  rintro ⟨nd,h⟩ i j ij
  exact nd.get_inj_iff.mp (h _ (List.get_mem ..) _ (List.get_mem ..) ij)

variable {K : Type} [Field K] [NumberField K] (a : K)

lemma separate_iff (p : DataIn) (r : K → K → Prop) (ref : ∀ x, r x x) :
    (∀ i ∈ ids p, ∀ j ∈ ids p, r (val a (row p i)) (val a (row p j)) → i = j) ↔
    let w := p.2.2.2.map (val a)
    w.Nodup ∧ (∀ x ∈ w, ∀ y ∈ w, r x y → x = y) := by
  dsimp only
  rw [← distinct r ref]
  simp only [ids,List.mem_range]
  constructor
  · intro h i j e
    have hi : i.val < p.2.2.2.length := by simpa using i.isLt
    have hj : j.val < p.2.2.2.length := by simpa using j.isLt
    apply Fin.ext
    apply h i.val hi j.val hj
    simpa [row,List.getD,hi,hj] using e
  intro h i hi j hj e
  have ie := h ⟨i,by simpa using hi⟩ ⟨j,by simpa using hj⟩ (by simpa [row,List.getD,hi,hj] using e)
  exact congrArg Fin.val ie

lemma ratio_val (c : ℕ) (pos : 0 < c) (x y : A) :
    val a (ratio c x y) = (val a x - val a y)/(c:K) := by
  have k := mkRatSafe_eq_div (p:=(1,c)) ⟨pos,by simp⟩
  simp [ratio,sub,k,val_mulA,val_addA,val_cons,FieldWords.zero,sub_eq_add_neg,div_eq_mul_inv]

lemma iff_test (p : DataIn) (pos : 0 < p.2.2.1) (O : Subalgebra ℤ K) :
    verifies p (fun x => val a x ∈ O) ↔
    let w := p.2.2.2.map (val a)
    let R := fun x y : K => (x-y)/(p.2.2.1:K) ∈ O
    let H := fun x => ∃ y ∈ w, R x y
    w.Nodup ∧ (∀ x ∈ w, ∀ y ∈ w, R x y → x = y) ∧ H 0 ∧ H 1 ∧
    (∀ x ∈ p.2.1.map (val a), H x) ∧ (∀ x ∈ w, H (-x)) ∧
    ∀ x ∈ w, ∀ y ∈ w, H (x+y) ∧ H (x*y) := by
  let R := fun x y : K => (x-y)/(p.2.2.1:K) ∈ O
  have h := separate_iff a p R (fun x => by simp [R])
  unfold verifies hit
  simp only [ratio_val a _ pos]
  dsimp only [R] at h
  rw [h]
  simp [val_cons,FieldWords.zero,val_mulA,val_addA,and_assoc]

end
end ResidueCheck

open ResidueCheck

set_option maxHeartbeats 900000 in

theorem Conjectures.CenterManuscripts.SubringResidueVerifier : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let B := List A; let T := List (ℤ × List ℕ); let S := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => (↑(s.map (val a)).toFinset : Set K); let R := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s); let O := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s ∪ {x : K | IsIntegral ℤ x}); let evalT := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) (w : T) => (w.map (fun t => (t.1 : K) * (t.2.map (fun i => (s.map (val a)).getD i 0)).prod)).sum; let legal := fun (s : B) (w : T) => ∀ t ∈ w, ∀ i ∈ t.2, i < s.length; let eqc := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) (c : ℕ) (x y : K) => (x-y)/(c : K) ∈ O a s; let closed := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) (c : ℕ) (v : List T) => let w := v.map (evalT a s); let hit := fun x => ∃ r ∈ w, eqc a s c x r; (∀ t ∈ v, legal s t) ∧ w.Nodup ∧ (∀ x ∈ w, ∀ y ∈ w, eqc a s c x y → x = y) ∧ hit 0 ∧ hit 1 ∧ (∀ x ∈ s.map (val a), hit x) ∧ (∀ x ∈ w, hit (-x)) ∧ ∀ x ∈ w, ∀ y ∈ w, hit (x+y) ∧ hit (x*y); (∃ f : A × B × A →. Bool, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ s : B, Algebra.adjoin ℚ (S a s) = ⊤ → ∀ x : A, ∃ b ∈ f (l,s,x), (b = true ↔ val a x ∈ O a s)) → (∃ f : A × B × ℕ × List T →. Bool, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ s : B, Algebra.adjoin ℚ (S a s) = ⊤ → ∀ c : ℕ, 0 < c → ∀ v : List T, ∃ b ∈ f (l,s,c,v), (b = true ↔ closed a s c v))) := by
  classical
  intro A P pol valid val Z B T S R O evalT legal eqc closed h
  obtain ⟨f,cf,hf⟩ := h
  obtain ⟨g,cg,hg⟩ := built cf
  refine ⟨g,cg,?_⟩
  intro K _ _ a l hl s hs c pos v
  let p : Request := (l,s,c,v)
  obtain ⟨b,hb,eb⟩ := hg p (fun x => FieldSysCommon.val a x ∈ O a s) (hf K a l hl s hs)
  refine ⟨b,hb,eb.trans ?_⟩
  dsimp only
  rw [iff_test a (prepare p) pos (O a s)]
  have w : (prepare p).2.2.2.map (FieldSysCommon.val a) = v.map (evalT a s) := by
    simp only [p,prepare,List.map_map]
    apply List.map_congr_left
    exact fun t _ => FieldWords.run_ok a s t
  rw [w]
  have al : allowed p = true ↔ ∀ t ∈ v, legal s t := by
    simp [allowed,p,FieldWords.check,legal]
    rfl
  rw [al]
  rfl
