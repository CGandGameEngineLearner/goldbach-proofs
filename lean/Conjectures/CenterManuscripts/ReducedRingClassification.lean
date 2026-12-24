import Mathlib
import Conjectures.CenterManuscripts.FieldSystemVerification
import Conjectures.CenterManuscripts.ReducedRingConductor
import Conjectures.CenterManuscripts.ReducedRingResidues
import Conjectures.CenterManuscripts.ReducedRingSplit

/- Following the reduction of §7 in Taoyu Zhu's number field manuscript
   (53bd725dcc), decompose pairs by their joint residue classes. On each
   class the affine change of variables leaves independent equations over
   the factors. We compute the extended cardinal of the answer by sums of
   products. This avoids selecting elements of the original ring during
   the count, and handles products having both infinite and empty factors.
   Having a certified count then makes exhaustive search for the requested
   output effective.
   The list evaluation adapts the folding pattern in FieldZeroDimensionalList
   by rrnadesuwa (fc95919bc472f97f910cf2b5b87102fb4c793409) and uses the
   verified arithmetic of FieldSystemVerification by wuumark. -/

namespace RC
noncomputable section
open scoped Classical

abbrev A := List ℚ

abbrev P := List (A × ℕ × ℕ)

def pol (v : A) :=
  (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum

def valid {K : Type} [Field K] [NumberField K] (a : K) (l : A) :=
  minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤

def val {K : Type} [Field K] [NumberField K] (a : K) (v : A) :=
  Polynomial.aeval a (pol v)

def Z {K : Type} [Field K] [NumberField K] (a : K) (p : P) :=
  {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}

abbrev B := List A

def S {K : Type} [Field K] [NumberField K] (a : K) (s : B) :=
  (↑(s.map (val a)).toFinset : Set K)

def R {K : Type} [Field K] [NumberField K] (a : K) (s : B) :=
  Algebra.adjoin ℤ (S a s)

def O {K : Type} [Field K] [NumberField K] (a : K) (s : B) :=
  Algebra.adjoin ℤ (S a s ∪ {x : K | IsIntegral ℤ x})

abbrev T := List (ℤ × List ℕ)

def legal (n : ℕ) (u : T) :=
  ∀ t ∈ u, ∀ i ∈ t.2, i < n

def word (n : ℕ) (u : T) :=
  (u.map (fun t => (t.1 : MvPolynomial (Fin n) ℤ) * (t.2.map (fun i => if h : i < n then MvPolynomial.X (⟨i,h⟩ : Fin n) else 0)).prod : ℤ × List ℕ → MvPolynomial (Fin n) ℤ)).sum

def rel (n : ℕ) (s : List T) :=
  Ideal.span (word n '' (↑s.toFinset : Set T))

abbrev Q (n : ℕ) (s : List T) :=
  MvPolynomial (Fin n) ℤ ⧸ rel n s

def elem (n : ℕ) (s : List T) (u : T) :=
  Ideal.Quotient.mk (rel n s) (word n u)

def ok (n : ℕ) (s : List T) :=
  (∀ u ∈ s, legal n u) ∧ Nontrivial (Q n s) ∧ IsReduced (Q n s) ∧ IsAddTorsionFree (Q n s) ∧ FiniteDimensional ℚ (TensorProduct ℤ ℚ (Q n s))

abbrev W := List (A × B)

def view (n : ℕ) (s : List T) (d : W) (K : Fin d.length → Type) [∀ i, Field (K i)] [∀ i, NumberField (K i)] (a : ∀ i, K i) (j : Q n s →+* (∀ i, K i)) :=
  d ≠ [] ∧ Function.Injective j ∧ (∀ i, valid (a i) (d.get i).1 ∧ (d.get i).2.length = n ∧ Algebra.adjoin ℚ (S (a i) (d.get i).2) = ⊤ ∧ ∀ u : Fin n, j (Ideal.Quotient.mk (rel n s) (MvPolynomial.X u)) i = val (a i) ((d.get i).2.getD u.val [])) ∧ ∀ z : (∀ i, K i), ∃ b : ℕ, 0 < b ∧ ∃ x : Q n s, j x = b • z

def cond (n : ℕ) (s : List T) (d : W) (K : Fin d.length → Type) [∀ i, Field (K i)] [∀ i, NumberField (K i)] (a : ∀ i, K i) (j : Q n s →+* (∀ i, K i)) (c : ℕ) :=
  0 < c ∧ ∀ z : (∀ i, K i), (∀ i, z i ∈ O (a i) (d.get i).2) → ∃ x : Q n s, j x = c • z

end
end RC

namespace RC

private lemma word_mul_var (n : ℕ) (u : T) (i : Fin n) :
    word n (u.map (fun t => (t.1, i.val :: t.2))) = word n u * MvPolynomial.X i := by
  induction u with
  | nil => simp [word]
  | cons a l ih =>
    simp only [word, List.map_cons, List.prod_cons, List.sum_cons, dite_eq_left i.isLt,
      Fin.eta] at ih ⊢
    rw [add_mul, ih]
    ring

/-- Every integer polynomial has a list expression using only its own variables. -/
lemma word_surj (n : ℕ) (f : MvPolynomial (Fin n) ℤ) :
    ∃ u : T, legal n u ∧ word n u = f := by
  induction f using MvPolynomial.induction_on with
  | C z =>
    refine ⟨[(z, [])], by simp [legal], ?_⟩
    simpa only [word, List.map_singleton, List.map_nil, List.prod_nil, List.sum_singleton,
      mul_one, Int.cast_id] using
        (map_intCast (MvPolynomial.C : ℤ →+* MvPolynomial (Fin n) ℤ) z).symm
  | add f g hf hg =>
    obtain ⟨u, hu, rfl⟩ := hf
    obtain ⟨v, hv, rfl⟩ := hg
    refine ⟨u ++ v, ?_, by simp [word]⟩
    intro t ht
    exact (List.mem_append.mp ht).elim (hu t) (hv t)
  | mul_X f i hf =>
    obtain ⟨u, hu, rfl⟩ := hf
    refine ⟨_, ?_, word_mul_var n u i⟩
    intro t ht
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ht
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact i.isLt
    · exact hu b hb j hj

/-- Every element of a projected generator ring lifts to the original quotient. -/
lemma image (n : ℕ) (s : List T) (d : W) (K : Fin d.length → Type)
    [∀ i, Field (K i)] [∀ i, NumberField (K i)] (a : ∀ i, K i)
    (j : Q n s →+* (∀ i, K i)) (h : view n s d K a j) (i : Fin d.length)
    (x : K i) (hx : x ∈ R (a i) (d.get i).2) : ∃ y : Q n s, j y i = x := by
  classical
  obtain ⟨_, hlen, _, hX⟩ := h.2.2.1 i
  unfold R at hx
  induction hx using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hz)
    have hr' : r < (d.get i).2.length := by simpa using hr
    let u : Fin n := ⟨r, hlen ▸ hr'⟩
    refine ⟨Ideal.Quotient.mk (rel n s) (MvPolynomial.X u), ?_⟩
    rw [hX]
    simp only [u, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr',
      Option.getD_some, List.getElem_map]
  | algebraMap z => exact ⟨(z : Q n s), by simp⟩
  | add _ _ _ _ hu hv =>
    obtain ⟨u, rfl⟩ := hu
    obtain ⟨v, rfl⟩ := hv
    exact ⟨u + v, congrFun (j.map_add' u v) i⟩
  | mul _ _ _ _ hu hv =>
    obtain ⟨u, rfl⟩ := hu
    obtain ⟨v, rfl⟩ := hv
    exact ⟨u * v, congrFun (j.map_mul' u v) i⟩

end RC

namespace RC
noncomputable section

open FieldSysCommon (addA mulA)

-- Arithmetic and fold combinators come from FieldSystemVerification.
-- The list evaluation adapts ZeroFinish in FieldZeroDimensionalList.
private def evalTProd (g : B) (is : List ℕ) : A :=
  is.foldr (fun i r => mulA (g.getD i []) r) [1]

def evalT (g : B) (u : T) : A :=
  u.foldr (fun t r => addA (mulA [(t.1 : ℚ)] (evalTProd g t.2)) r) []

section
open Computable
open FieldSysCommon (primrec_mkRatSafe mkRatSafe_eq_div foldC addAC mulAC)

private lemma evalTIntC : Computable (fun z : ℤ => (z : ℚ)) := by
  apply (primrec_mkRatSafe.comp (Primrec.id.pair (Primrec.const 1))).to_comp.of_eq
  intro z
  rw [id_eq, mkRatSafe_eq_div (p := (z,1)) (by simp)]
  simp

private lemma evalTProdC : Computable₂ evalTProd := by
  have h : Computable₂ (fun (t : B × List ℕ) (p : ℕ × A) =>
      mulA (t.1.getD p.1 []) p.2) :=
    (mulAC.comp ((Primrec.list_getD []).to_comp.comp (fst.comp fst) (fst.comp snd))
      (snd.comp snd)).to₂
  exact (foldC snd (const [1]) h).to₂

lemma evalTC : Computable₂ evalT := by
  have h : Computable₂ (fun (t : B × T) (p : (ℤ × List ℕ) × A) =>
      addA (mulA [(p.1.1 : ℚ)] (evalTProd t.1 p.1.2)) p.2) :=
    (addAC.comp (mulAC.comp
      (list_cons.comp (evalTIntC.comp (fst.comp (fst.comp snd))) (const []))
      (evalTProdC.comp (fst.comp fst) (snd.comp (fst.comp snd)))) (snd.comp snd)).to₂
  exact (foldC snd (const []) h).to₂
end

section
open FieldSysCommon (val_mulA val_addA val_cons)
variable {L : Type} [Field L] [NumberField L] (a : L) {n : ℕ}
    (g : B) (f : MvPolynomial (Fin n) ℤ →+* L) (hgn : g.length = n)
    (hg : ∀ i : Fin n, FieldSysCommon.val a (g.getD i.val []) = f (MvPolynomial.X i))

include hgn hg in
private lemma evalTProd_spec (is : List ℕ) :
    FieldSysCommon.val a (evalTProd g is) =
      f (is.map (fun i => if h : i < n then MvPolynomial.X (⟨i,h⟩ : Fin n) else 0)).prod := by
  induction is with
  | nil => simp [evalTProd,FieldSysCommon.val,FieldSysCommon.pol]
  | cons i is ih =>
    change FieldSysCommon.val a (mulA (g.getD i []) (evalTProd g is)) = _
    rw [val_mulA,ih,List.map_cons,List.prod_cons,map_mul]
    congr 1
    by_cases hi : i < n
    · simpa [hi] using hg ⟨i,hi⟩
    · rw [List.getD_eq_default _ _ (show g.length ≤ i by omega)]
      simp [hi,FieldSysCommon.val,FieldSysCommon.pol]

include hgn hg in
lemma evalT_hom (u : T) : FieldSysCommon.val a (evalT g u) = f (word n u) := by
  induction u with
  | nil => simp [evalT,FieldSysCommon.val,FieldSysCommon.pol,word]
  | cons t u ih =>
    change FieldSysCommon.val a
      (addA (mulA [(t.1 : ℚ)] (evalTProd g t.2)) (evalT g u)) = _
    rw [val_addA,val_mulA,ih,evalTProd_spec a g f hgn hg]
    have hcast : FieldSysCommon.val a [(t.1 : ℚ)] = (t.1 : L) := by
      rw [val_cons]
      simp [FieldSysCommon.val,FieldSysCommon.pol]
    rw [hcast]
    simp [word]
end

lemma evalT_spec (n : ℕ) (s : List T) (d : W) (K : Fin d.length → Type)
    [∀ i, Field (K i)] [∀ i, NumberField (K i)] (a : ∀ i, K i) (j : Q n s →+* (∀ i, K i))
    (h : view n s d K a j) (i : Fin d.length) (u : T) :
    val (a i) (evalT (d.get i).2 u) = j (elem n s u) i := by
  let f : MvPolynomial (Fin n) ℤ →+* K i :=
    (Pi.evalRingHom K i).comp (j.comp (Ideal.Quotient.mk (rel n s)))
  exact evalT_hom (a i) (d.get i).2 f (h.2.2.1 i).2.1
    (fun z => ((h.2.2.1 i).2.2.2 z).symm) u

end
end RC

namespace RC
noncomputable section
open scoped Classical

abbrev E := List (List (T × ℕ × ℕ))

abbrev input := ℕ × List T × E

def Y (n : ℕ) (s : List T) (e : E) :=
  {u : Q n s × Q n s | ∀ p ∈ e, (p.map (fun t => elem n s t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}

def out (n : ℕ) (s : List T) (v : T × T) :=
  (elem n s v.1, elem n s v.2)

def allowed (n : ℕ) (v : T × T) :=
  legal n v.1 ∧ legal n v.2

def reps (n : ℕ) (s : List T) (d : W) (K : Fin d.length → Type)
    [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    (a : ∀ i, K i) (j : Q n s →+* (∀ i, K i)) (c : ℕ) (v : List T) : Prop :=
  v.Nodup ∧ (∀ u ∈ v, legal n u) ∧
    ∀ x : Q n s, ∃! u : T, u ∈ v ∧ ∃ z : (∀ i, K i),
      (∀ i, z i ∈ O (a i) (d.get i).2) ∧ j x = j (elem n s u) + c • z

abbrev Solver := A × B × List P →. (List (A × A) ⊕ (A × A))
def X {K : Type} [Field K] [NumberField K] (a : K) (g : B) (e : List P) :=
  {u : K × K | u.1 ∈ O a g ∧ u.2 ∈ O a g ∧ ∀ p ∈ e, u ∈ Z a p}

def solves (F : Solver) := ∀ (K : Type) [Field K] [NumberField K] (a : K)
    (l : A), valid a l → ∀ g : B, Algebra.adjoin ℚ (S a g) = ⊤ →
      ∀ e : List P, ∃ r ∈ F (l,g,e), (match r with
      | .inl v => let t := v.map (fun u => (val a u.1,val a u.2))
                  t.Nodup ∧ (↑t.toFinset : Set (K × K)) = X a g e
      | .inr u => (val a u.1,val a u.2) ∈ X a g e ∧ (X a g e).Infinite)

abbrev Shift := B × ℕ × T × T × E → List P
def shifts (f : Shift) := ∀ (n : ℕ) (s : List T) (d : W) (K : Fin d.length → Type)
    [∀ i, Field (K i)] [∀ i, NumberField (K i)] (a : ∀ i, K i)
    (j : Q n s →+* (∀ i, K i)), view n s d K a j →
    ∀ (i : Fin d.length) (c : ℕ) (u v : T) (e : E) (z : K i × K i),
    z ∈ X (a i) (d.get i).2 (f ((d.get i).2,c,u,v,e)) ↔
    z.1 ∈ O (a i) (d.get i).2 ∧ z.2 ∈ O (a i) (d.get i).2 ∧
    ∀ p ∈ e, (p.map (fun t => j (elem n s t.1) i *
      (j (elem n s u) i + (c : K i) * z.1)^t.2.1 *
      (j (elem n s v) i + (c : K i) * z.2)^t.2.2)).sum = 0

abbrev Result := List (T × T) ⊕ (T × T)
def correct (n : ℕ) (s : List T) (e : E) (r : Result) : Prop :=
  match r with
  | .inl v => (∀ t ∈ v, allowed n t) ∧ (v.map (out n s)).Nodup ∧
       (↑(v.map (out n s)).toFinset : Set (Q n s × Q n s)) = Y n s e
  | .inr u => allowed n u ∧ out n s u ∈ Y n s e ∧ (Y n s e).Infinite

def size (m : ℕ) : ENat := if m = 0 then ⊤ else ↑(m - 1)

end
end RC

namespace RC
noncomputable section

namespace ShiftAux

open FieldSysCommon (mulA mulAC foldC mapC)

abbrev Mon := A × ℕ × ℕ
abbrev Term := T × ℕ × ℕ
abbrev Env := B × P × P
abbrev Args := B × ℕ × T × T × E

def monMul (m t : Mon) : Mon :=
  (mulA m.1 t.1, m.2.1 + t.2.1, m.2.2 + t.2.2)

def mul (p q : P) : P :=
  p.foldr (fun m r => q.map (monMul m) ++ r) []

-- Multiply a polynomial by a prescribed power, starting from its coefficient.
def timesPow (pq : P × P) (k : ℕ) : P :=
  Nat.rec (motive := fun _ => P) pq.1 (fun _ p => mul pq.2 p) k

def expand (d : Env) (t : Term) : P :=
  timesPow (timesPow ([(evalT d.1 t.1,0,0)],d.2.1) t.2.1,d.2.2) t.2.2

def polynomial (d : Env) (p : List Term) : P :=
  p.foldr (fun t r => expand d t ++ r) []

def env (x : Args) : Env :=
  (x.1, [(evalT x.1 x.2.2.1,0,0), ([(x.2.1 : ℚ)],1,0)],
    [(evalT x.1 x.2.2.2.1,0,0), ([(x.2.1 : ℚ)],0,1)])

def shift (x : Args) : List P := x.2.2.2.2.map (polynomial (env x))

section
open Computable

lemma monMulC : Computable₂ monMul := by
  have c : Computable (fun x : Mon × Mon => mulA x.1.1 x.2.1) :=
    mulAC.comp (fst.comp fst) (fst.comp snd)
  have e : Computable (fun x : Mon × Mon => x.1.2.1 + x.2.2.1) :=
    Primrec.nat_add.to_comp.comp (fst.comp (snd.comp fst)) (fst.comp (snd.comp snd))
  have f : Computable (fun x : Mon × Mon => x.1.2.2 + x.2.2.2) :=
    Primrec.nat_add.to_comp.comp (snd.comp (snd.comp fst)) (snd.comp (snd.comp snd))
  exact (c.pair (e.pair f)).to₂

lemma mulC : Computable₂ mul := by
  let D := (P × P) × Mon × P
  have c : Computable₂ (fun (x : D) (t : Mon) => monMul x.2.1 t) :=
    (monMulC.comp (fst.comp (snd.comp fst)) snd).to₂
  have b : Computable₂ (fun (x : P × P) (t : Mon × P) =>
      x.2.map (monMul t.1) ++ t.2) :=
    (list_append.comp (mapC (snd.comp fst) c) (snd.comp snd)).to₂
  exact (foldC fst (const []) b).to₂

lemma timesPowC : Computable₂ timesPow := by
  have step : Computable₂ (fun (x : (P × P) × ℕ) (t : ℕ × P) => mul x.1.2 t.2) :=
    (mulC.comp (snd.comp (fst.comp fst)) (snd.comp snd)).to₂
  exact (Computable.nat_rec snd (fst.comp fst) step).to₂

lemma expandC : Computable₂ expand := by
  have c : Computable (fun x : Env × Term => [(evalT x.1.1 x.2.1,0,0)] : Env × Term → P) :=
    list_cons.comp ((evalTC.comp (fst.comp fst) (fst.comp snd)).pair (const (0,0))) (const [])
  have s : Computable (fun x : Env × Term =>
      timesPow ([(evalT x.1.1 x.2.1,0,0)],x.1.2.1) x.2.2.1) :=
    timesPowC.comp (c.pair (fst.comp (snd.comp fst))) (fst.comp (snd.comp snd))
  exact (timesPowC.comp (s.pair (snd.comp (snd.comp fst))) (snd.comp (snd.comp snd))).to₂

lemma polynomialC : Computable₂ polynomial := by
  have b : Computable₂ (fun (x : Env × List Term) (t : Term × P) =>
      expand x.1 t.1 ++ t.2) :=
    (list_append.comp (expandC.comp (fst.comp fst) (fst.comp snd)) (snd.comp snd)).to₂
  exact (foldC snd (const []) b).to₂

lemma castC : Computable (fun n : ℕ => (n : ℚ)) := by
  have step : Computable₂ (fun (_ : ℕ) (z : ℕ × ℚ) => z.2 + 1) :=
    (FieldSysCommon.qadd.comp (snd.comp snd) (const 1)).to₂
  apply (Computable.nat_rec Computable.id (const (0 : ℚ)) step).of_eq
  intro n
  change Nat.rec (motive := fun _ => ℚ) 0 (fun _ q => q + 1) n = (n : ℚ)
  induction n <;> simp [*]

lemma envC : Computable env := by
  have c : Computable (fun x : Args => [(x.2.1 : ℚ)]) :=
    list_cons.comp (castC.comp (fst.comp snd)) (const [])
  have u : Computable (fun x : Args => evalT x.1 x.2.2.1) :=
    evalTC.comp fst (fst.comp (snd.comp snd))
  have v : Computable (fun x : Args => evalT x.1 x.2.2.2.1) :=
    evalTC.comp fst (fst.comp (snd.comp (snd.comp snd)))
  have p : Computable (fun x : Args =>
      [(evalT x.1 x.2.2.1,0,0), ([(x.2.1 : ℚ)],1,0)] : Args → P) :=
    list_cons.comp (u.pair (const (0,0))) (list_cons.comp (c.pair (const (1,0))) (const []))
  have q : Computable (fun x : Args =>
      [(evalT x.1 x.2.2.2.1,0,0), ([(x.2.1 : ℚ)],0,1)] : Args → P) :=
    list_cons.comp (v.pair (const (0,0))) (list_cons.comp (c.pair (const (0,1))) (const []))
  exact fst.pair (p.pair q)

lemma shiftC : Computable shift :=
  mapC (snd.comp (snd.comp (snd.comp snd))) (polynomialC.comp (envC.comp fst) snd).to₂

end

section
variable {L : Type} [Field L] [NumberField L] (a : L) (z : L × L)

def evM (m : Mon) := val a m.1 * z.1^m.2.1 * z.2^m.2.2
def evP (p : P) := (p.map (evM a z)).sum

lemma ev_monMul (m t : Mon) : evM a z (monMul m t) = evM a z m * evM a z t := by
  have h : val a (mulA m.1 t.1) = val a m.1 * val a t.1 := FieldSysCommon.val_mulA a _ _
  simp only [evM,monMul,h,pow_add]
  ring

lemma ev_append (p q : P) : evP a z (p ++ q) = evP a z p + evP a z q := by
  simp [evP]

lemma ev_dist (m : Mon) (q : P) : evP a z (q.map (monMul m)) = evM a z m * evP a z q := by
  induction q with
  | nil => simp [evP]
  | cons t q ih =>
    rw [List.map_cons]
    change evM a z (monMul m t) + evP a z (q.map (monMul m)) =
      evM a z m * (evM a z t + evP a z q)
    rw [ev_monMul,ih,mul_add]

lemma ev_mul (p q : P) : evP a z (mul p q) = evP a z p * evP a z q := by
  induction p with
  | nil => simp [mul,evP]
  | cons t p ih =>
    change evP a z (q.map (monMul t) ++ mul p q) = (evM a z t + evP a z p) * evP a z q
    rw [ev_append,ev_dist,ih,add_mul]

lemma ev_timesPow (p q : P) (k : ℕ) :
    evP a z (timesPow (p,q) k) = evP a z p * (evP a z q)^k := by
  induction k with
  | zero => simp [timesPow]
  | succ k ih =>
    change evP a z (mul q (timesPow (p,q) k)) = _
    rw [ev_mul,ih,pow_succ]
    ring

lemma ev_expand (d : Env) (t : Term) :
    evP a z (expand d t) =
      val a (evalT d.1 t.1) * (evP a z d.2.1)^t.2.1 * (evP a z d.2.2)^t.2.2 := by
  rw [expand,ev_timesPow,ev_timesPow]
  simp [evP,evM]

lemma ev_polynomial (d : Env) (p : List Term) :
    evP a z (polynomial d p) =
      (p.map (fun t => val a (evalT d.1 t.1) *
        (evP a z d.2.1)^t.2.1 * (evP a z d.2.2)^t.2.2)).sum := by
  induction p with
  | nil => simp [polynomial,evP]
  | cons t p ih =>
    change evP a z (expand d t ++ polynomial d p) = _
    rw [ev_append,ev_expand,ih,List.map_cons,List.sum_cons]

lemma ev_linear (g : B) (u v : T) (c : ℕ) (e : E) :
    evP a z (env (g,c,u,v,e)).2.1 = val a (evalT g u) + (c : L)*z.1 ∧
    evP a z (env (g,c,u,v,e)).2.2 = val a (evalT g v) + (c : L)*z.2 := by
  have h : val a [(c : ℚ)] = (c : L) := by simp [val,pol]
  simp [env,evP,evM,h]

end

lemma shift_ok : shifts shift := by
  intro n s d K _ _ a j h i c u v e z
  obtain ⟨hx,hy⟩ := ev_linear (a i) z (d.get i).2 u v c e
  have hterm (p : List Term) :
      z ∈ Z (a i) (polynomial (env ((d.get i).2,c,u,v,e)) p) ↔
        (p.map (fun t => j (elem n s t.1) i *
          (j (elem n s u) i + (c : K i) * z.1)^t.2.1 *
          (j (elem n s v) i + (c : K i) * z.2)^t.2.2)).sum = 0 := by
    change evP (a i) z (polynomial (env ((d.get i).2,c,u,v,e)) p) = 0 ↔ _
    rw [ev_polynomial,hx,hy]
    simp only [env,evalT_spec n s d K a j h i]
  simp only [X,Set.mem_ofPred_eq,shift,List.forall_mem_map,hterm]

end ShiftAux

theorem shift_ex : ∃ f : Shift, Computable f ∧ shifts f :=
  ⟨ShiftAux.shift,ShiftAux.shiftC,ShiftAux.shift_ok⟩

end
end RC

namespace RC
noncomputable section

/-- Counting disjoint images of a finite family of injective maps using
extended cardinalities also covers infinite and empty fibers. -/
private lemma card_parts {U V I : Type} (Y : Set U) (r : Finset I)
    (D : I → Set V) (F : I → V → U)
    (cover : ∀ x, x ∈ Y ↔ ∃ i ∈ r, ∃ z ∈ D i, F i z = x)
    (inj : ∀ i, Set.InjOn (F i) (D i))
    (sep : ∀ i ∈ r, ∀ j ∈ r, ∀ z ∈ D i, ∀ w ∈ D j, F i z = F j w → i = j) :
    Y.encard = ∑ i ∈ r, (D i).encard := by
  let P := fun i => F i '' D i
  have eq : Y = ⋃ i ∈ (↑r : Set I), P i := by
    ext x
    rw [cover]
    simp only [Set.mem_iUnion, Finset.mem_coe, P, Set.mem_image, exists_prop]
  have hd : (↑r : Set I).PairwiseDisjoint P := by
    intro i hi j hj ne
    apply Set.disjoint_left.mpr
    rintro x ⟨z,hz,rfl⟩ ⟨w,hw,eqw⟩
    exact ne (sep i hi j hj z hz w hw eqw.symm)
  rw [eq, r.finite_toSet.encard_biUnion hd, finsum_mem_coe_finset]
  exact Finset.sum_congr rfl (fun i _ => (inj i).encard_image)

variable {n : ℕ} {s : List T} {d : W} {K : Fin d.length → Type}
    [∀ i, Field (K i)] [∀ i, NumberField (K i)] {a : ∀ i, K i}
    {j : Q n s →+* (∀ i, K i)} {c : ℕ} {v : List T} {f : Shift}

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 150000 in
private lemma Y_components (h : view n s d K a j) (e : E) (x : Q n s × Q n s) :
    x ∈ Y n s e ↔ ∀ i : Fin d.length, ∀ p ∈ e,
      (p.map (fun t => j (elem n s t.1) i * (j x.1 i)^t.2.1 * (j x.2 i)^t.2.2)).sum = 0 := by
  have ev (i : Fin d.length) (p : List (T × ℕ × ℕ)) :
      j (p.map (fun t => elem n s t.1 * x.1^t.2.1 * x.2^t.2.2)).sum i =
      (p.map (fun t => j (elem n s t.1) i * (j x.1 i)^t.2.1 * (j x.2 i)^t.2.2)).sum := by
    induction p with
    | nil => simp
    | cons t p ih =>
      simp only [List.map_cons, List.sum_cons, map_add, Pi.add_apply, map_mul,
        Pi.mul_apply, map_pow, Pi.pow_apply, ih]
  constructor
  · intro hx i p hp
    rw [← ev, hx p hp, map_zero, Pi.zero_apply]
  · intro hx p hp
    apply h.2.1
    funext i
    rw [ev, hx i p hp, map_zero, Pi.zero_apply]

set_option maxHeartbeats 3500000 in
set_option synthInstance.maxHeartbeats 180000 in
theorem card_eq (h : view n s d K a j) (hc : RC.cond n s d K a j c)
    (hv : reps n s d K a j c v) (hf : shifts f) (e : E) :
    (Y n s e).encard = ∑ p ∈ (v.product v).toFinset, ∏ i : Fin d.length,
      (X (a i) (d.get i).2 (f ((d.get i).2,c,p.1,p.2,e))).encard := by
  classical
  let good := fun z : ∀ i, K i => ∀ i, z i ∈ O (a i) (d.get i).2
  let L := fun (u : T) (z : ∀ i, K i) => elem n s u + Function.invFun j (c • z)
  have Lmap (u : T) (z : ∀ i, K i) (hz : good z) :
      j (L u z) = j (elem n s u) + c • z := by
    unfold L
    rw [map_add, Function.invFun_eq (hc.2 z hz)]
  have Linj (u : T) (z w : ∀ i, K i) (hz : good z) (hw : good w)
      (he : L u z = L u w) : z = w := by
    have eq := congrArg j he
    rw [Lmap u z hz, Lmap u w hw] at eq
    funext i
    have ce := congrFun (add_left_cancel eq) i
    rw [Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul, nsmul_eq_mul] at ce
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hc.1.ne') ce
  have Lsep (u w : T) (hu : u ∈ v) (hw : w ∈ v)
      (z y : ∀ i, K i) (hz : good z) (hy : good y)
      (he : L u z = L w y) : u = w := by
    exact (hv.2.2 (L u z)).unique ⟨hu,z,hz,Lmap u z hz⟩
      ⟨hw,y,hy,(congrArg j he).trans (Lmap w y hy)⟩
  let D := fun p : T × T => Set.pi Set.univ (fun i : Fin d.length =>
    X (a i) (d.get i).2 (f ((d.get i).2,c,p.1,p.2,e)))
  let F := fun (p : T × T) (z : ∀ i, K i × K i) =>
    (L p.1 (fun i => (z i).1), L p.2 (fun i => (z i).2))
  have okz (p : T × T) (z : ∀ i, K i × K i) (hz : z ∈ D p) :
      good (fun i => (z i).1) ∧ good (fun i => (z i).2) :=
    ⟨fun i => (hz i (Set.mem_univ i)).1, fun i => (hz i (Set.mem_univ i)).2.1⟩
  have scale (z : ∀ i, K i) (i : Fin d.length) :
      (c • z) i = (c : K i) * z i := by rw [Pi.smul_apply, nsmul_eq_mul]
  have cover (x : Q n s × Q n s) : x ∈ Y n s e ↔
      ∃ p ∈ (v.product v).toFinset, ∃ z ∈ D p, F p z = x := by
    constructor
    · intro hx
      obtain ⟨u,⟨hu,z,hz,ez⟩,_⟩ := hv.2.2 x.1
      obtain ⟨w,⟨hw,y,hy,ey⟩,_⟩ := hv.2.2 x.2
      refine ⟨(u,w), List.mem_toFinset.mpr (List.mem_product.mpr ⟨hu,hw⟩),
        (fun i => (z i, y i)), ?_, ?_⟩
      · intro i _
        refine (hf n s d K a j h i c u w e (z i,y i)).mpr ⟨hz i,hy i,?_⟩
        simpa only [ez,ey,Pi.add_apply,scale]
          using (Y_components h e x).mp hx i
      · exact Prod.ext (h.2.1 ((Lmap u z hz).trans ez.symm))
          (h.2.1 ((Lmap w y hy).trans ey.symm))
    · rintro ⟨p,_,z,hz,rfl⟩
      obtain ⟨h₁,h₂⟩ := okz p z hz
      apply (Y_components h e _).mpr
      intro i
      simp only [F, Lmap p.1 _ h₁, Lmap p.2 _ h₂, Pi.add_apply, scale]
      exact ((hf n s d K a j h i c p.1 p.2 e (z i)).mp (hz i (Set.mem_univ i))).2.2
  have inj (p : T × T) : Set.InjOn (F p) (D p) := by
    intro z hz y hy eq
    obtain ⟨hz₁,hz₂⟩ := okz p z hz
    obtain ⟨hy₁,hy₂⟩ := okz p y hy
    have e₁ := Linj p.1 _ _ hz₁ hy₁ (congrArg Prod.fst eq)
    have e₂ := Linj p.2 _ _ hz₂ hy₂ (congrArg Prod.snd eq)
    funext i
    exact Prod.ext (congrFun e₁ i) (congrFun e₂ i)
  refine (card_parts (Y n s e) (v.product v).toFinset D F cover inj ?_).trans ?_
  · intro p hp q hq z hz y hy eq
    obtain ⟨hp₁,hp₂⟩ := List.mem_product.mp (List.mem_toFinset.mp hp)
    obtain ⟨hq₁,hq₂⟩ := List.mem_product.mp (List.mem_toFinset.mp hq)
    obtain ⟨hz₁,hz₂⟩ := okz p z hz
    obtain ⟨hy₁,hy₂⟩ := okz q y hy
    exact Prod.ext (Lsep _ _ hp₁ hq₁ _ _ hz₁ hy₁ (congrArg Prod.fst eq))
      (Lsep _ _ hp₂ hq₂ _ _ hz₂ hy₂ (congrArg Prod.snd eq))
  · exact Finset.sum_congr rfl (fun _ _ => Set.encard_pi_eq_prod_encard)

end
end RC

namespace RC
namespace Totals

def plus (a b : ℕ) := if a = 0 then 0 else if b = 0 then 0 else (a-1)+(b-1)+1
def times (a b : ℕ) := if a = 1 then 1 else if b = 1 then 1 else
    if a = 0 then 0 else if b = 0 then 0 else (a-1)*(b-1)+1

open Primrec in
theorem plusC : Computable₂ plus :=
  (Primrec.ite (Primrec.eq.comp fst (const 0)) (const 0)
    (Primrec.ite (Primrec.eq.comp snd (const 0)) (const 0)
    (succ.comp (nat_add.comp (nat_sub.comp fst (const 1)) (nat_sub.comp snd (const 1)))))).to_comp.to₂

open Primrec in
theorem timesC : Computable₂ times :=
  (Primrec.ite (Primrec.eq.comp fst (const 1)) (const 1)
    (Primrec.ite (Primrec.eq.comp snd (const 1)) (const 1)
    (Primrec.ite (Primrec.eq.comp fst (const 0)) (const 0)
    (Primrec.ite (Primrec.eq.comp snd (const 0)) (const 0)
    (succ.comp (nat_mul.comp (nat_sub.comp fst (const 1)) (nat_sub.comp snd (const 1)))))))).to_comp.to₂

theorem plusS (a b : ℕ) : size (plus a b) = size a + size b := by
  cases a <;> cases b <;> simp [size, plus]

theorem timesS (a b : ℕ) : size (times a b) = size a * size b := by
  rcases a with _ | (_|a) <;> rcases b with _ | (_|b) <;>
    simp [size, times, ENat.mul_top, ENat.top_mul]

theorem aggregate {I : Type} [Primcodable I] {f : I × ℕ →. ℕ}
    (cf : Partrec f) (b : ℕ) {op : ℕ → ℕ → ℕ} (cop : Computable₂ op)
    {mul : ENat → ENat → ENat} (he : ∀ a b, size (op a b) = mul (size a) (size b)) :
    ∃ r : I × ℕ →. ℕ, Partrec r ∧ ∀ (i : I) (n : ℕ) (z : ℕ → ENat), size b = z 0 →
      (∀ k < n, ∃ m ∈ f (i,k), z (k+1) = mul (z k) (size m)) →
      ∃ m ∈ r (i,n), size m = z n := by
  let step := fun (i : I × ℕ) (p : ℕ × ℕ) => (f (i.1,p.1)).map (op p.2)
  have cs : Partrec₂ step := by
    change Partrec (fun z : (I × ℕ) × ℕ × ℕ => step z.1 z.2)
    open Computable in
      exact (cf.comp ((fst.comp fst).pair (fst.comp snd))).map
        (cop.comp (snd.comp (snd.comp fst)) snd).to₂
  let run := fun (i : I) (n : ℕ) => Nat.rec (motive := fun _ => Part ℕ)
    (Part.some b) (fun k acc => acc.bind fun a => (f (i,k)).map (op a)) n
  refine ⟨fun x => run x.1 x.2, Partrec.nat_rec Computable.snd (Computable.const b).partrec cs, ?_⟩
  intro i n z hb hs
  induction n with
  | zero => exact ⟨b, Part.mem_some _, hb⟩
  | succ n ih =>
    obtain ⟨a,ha,haz⟩ := ih (fun k hk => hs k (Nat.lt_succ_of_lt hk))
    obtain ⟨m,hm,hmz⟩ := hs n (Nat.lt_succ_self _)
    exact ⟨op a m,Part.mem_bind_iff.mpr ⟨a,ha,Part.mem_map (op a) hm⟩,by rw [he,haz,hmz]⟩

abbrev Ans := List (A × A) ⊕ (A × A)
def code (r : Ans) : ℕ := Sum.casesOn r (fun v => v.length+1) (fun _ => 0)

theorem codeC : Computable code :=
  Computable.id.sumCasesOn
    (Primrec.succ.to_comp.comp (Computable.list_length.comp Computable.snd)).to₂
    (Computable.const 0).to₂

theorem oracle {F : Solver} (cf : Partrec F) (hf : solves F) :
    ∃ g : A × B × List P →. ℕ, Partrec g ∧
      ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l →
        ∀ s : B, Algebra.adjoin ℚ (S a s) = ⊤ → ∀ e : List P,
        ∃ m ∈ g (l,s,e), size m = (X a s e).encard := by
  classical
  refine ⟨fun x => (F x).map code, cf.map (codeC.comp Computable.snd).to₂, ?_⟩
  intro K _ _ a l hl s hs e
  obtain ⟨r,hr,H⟩ := hf K a l hl s hs e
  refine ⟨code r, Part.mem_map code hr, ?_⟩
  cases r with
  | inl v =>
    dsimp only at H
    rw [← H.2, Set.encard_coe_eq_coe_finsetCard, List.toFinset_card_of_nodup H.1]
    simp [size,code]
  | inr u =>
    dsimp only at H
    rw [H.2.encard_eq]
    simp [size,code]

end Totals
end RC

namespace RC
namespace Totals
noncomputable section
abbrev Row := W × ℕ × (T × T) × E
abbrev Data := W × ℕ × List T × E

def query (f : Shift) (x : Row) (k : ℕ) :=
  let t := x.1.getD k ([],[])
  (t.1,t.2,f (t.2,x.2.1,x.2.2.1.1,x.2.2.1.2,x.2.2.2))

open Computable in
theorem queryC {f : Shift} (hf : Computable f) : Computable₂ (query f) := by
  have get : Computable (fun z : Row × ℕ => z.1.1.getD z.2 ([],[])) :=
    ((Primrec.list_getD ([],[])).comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to_comp
  have b := snd.comp get
  have tail : Computable (fun z : Row × ℕ => z.1.2.2) := snd.comp (snd.comp fst)
  exact ((fst.comp get).pair (b.pair (hf.comp (b.pair ((fst.comp (snd.comp fst)).pair
    ((fst.comp (fst.comp tail)).pair ((snd.comp (fst.comp tail)).pair (snd.comp tail)))))))).to₂

def rowValue (d : W) (K : Fin d.length → Type) [∀ i, Field (K i)]
    [∀ i, NumberField (K i)] (a : ∀ i, K i) (c : ℕ) (e : E) (f : Shift) (p : T × T) :=
  ∏ i : Fin d.length, (X (a i) (d.get i).2 (f ((d.get i).2,c,p.1,p.2,e))).encard

set_option maxHeartbeats 800000 in
theorem row {F : Solver} (cf : Partrec F) (hf : solves F) {f : Shift} (cg : Computable f) :
    ∃ q : Row →. ℕ, Partrec q ∧
    ∀ (d : W) (K : Fin d.length → Type) [∀ i, Field (K i)] [∀ i, NumberField (K i)]
      (a : ∀ i, K i),
      (∀ i, valid (a i) (d.get i).1 ∧ Algebra.adjoin ℚ (S (a i) (d.get i).2) = ⊤) →
      ∀ (c : ℕ) (e : E) (p : T × T), ∃ m ∈ q (d,c,p,e), size m = rowValue d K a c e f p := by
  obtain ⟨g,hg,hs⟩ := oracle cf hf
  obtain ⟨r,hr,hr'⟩ := aggregate (hg.comp ((queryC cg).comp Computable.fst Computable.snd)) 2 timesC timesS
  refine ⟨fun x => r (x,x.1.length),
    hr.comp (Computable.id.pair (Computable.list_length.comp Computable.fst)), ?_⟩
  intro d K _ _ a h c e p
  unfold rowValue
  rw [Finset.prod_fin_eq_prod_range]
  let t := fun i : Fin d.length => (X (a i) (d.get i).2 (f ((d.get i).2,c,p.1,p.2,e))).encard
  apply hr' (d,c,p,e) d.length (fun m => ∏ k ∈ Finset.range m, if h : k < d.length then t ⟨k,h⟩ else 1)
  · simp [size]
  intro k hk
  let i : Fin d.length := ⟨k,hk⟩
  obtain ⟨m,hm,hm'⟩ := hs (K i) (a i) (d.get i).1 (h i).1 (d.get i).2 (h i).2
    (f ((d.get i).2,c,p.1,p.2,e))
  refine ⟨m,?_,?_⟩
  · change m ∈ g (query f (d,c,p,e) k)
    simp only [query,List.getD_eq_getElem _ _ hk]
    exact hm
  · rw [Finset.prod_range_succ, dite_eq_left hk, hm']

open Primrec in
theorem pairsC : Computable (fun v : List T => v.product v) := by
  have h : Primrec (fun v : List T =>
      v.flatMap (fun a => v.map (fun b => (a,b)))) :=
    list_flatMap Primrec.id (list_map fst ((snd.comp fst).pair snd).to₂).to₂
  exact h.to_comp

def selectRow (x : Data × ℕ) : Row :=
  let p := x.1.2.2.1
  (x.1.1, x.1.2.1, (p.product p).getD x.2 ([],[]), x.1.2.2.2)

open Computable in
theorem selectC : Computable selectRow := by
  have v : Computable (fun x : Data × ℕ => x.1.2.2.1) := fst.comp (snd.comp (snd.comp fst))
  exact (fst.comp fst).pair ((fst.comp (snd.comp fst)).pair
    ((((Primrec.list_getD ([],[])).to_comp.comp (pairsC.comp v) snd)).pair
      (snd.comp (snd.comp (snd.comp fst)))))

set_option maxHeartbeats 800000 in
theorem count_ex {F : Solver} (cf : Partrec F) (hf : solves F) {f : Shift} (cg : Computable f) :
    ∃ q : Data →. ℕ, Partrec q ∧
    ∀ (d : W) (K : Fin d.length → Type) [∀ i, Field (K i)] [∀ i, NumberField (K i)]
      (a : ∀ i, K i),
      (∀ i, valid (a i) (d.get i).1 ∧ Algebra.adjoin ℚ (S (a i) (d.get i).2) = ⊤) →
      ∀ (c : ℕ) (v : List T) (e : E), v.Nodup →
      ∃ m ∈ q (d,c,v,e), size m = ∑ p ∈ (v.product v).toFinset, rowValue d K a c e f p := by
  obtain ⟨g,hg,hs⟩ := row cf hf cg
  obtain ⟨r,hr,hr'⟩ := aggregate (hg.comp selectC) 1 plusC plusS
  have l : Computable (fun x : Data => (x.2.2.1.product x.2.2.1).length) :=
    Computable.list_length.comp (pairsC.comp
      (Computable.fst.comp (Computable.snd.comp Computable.snd)))
  refine ⟨fun x => r (x,(x.2.2.1.product x.2.2.1).length), hr.comp (Computable.id.pair l), ?_⟩
  intro d K _ _ a h c v e hv
  let w := v.product v
  let z := fun k => ((w.take k).map (rowValue d K a c e f)).sum
  rw [List.sum_toFinset _ (show w.Nodup from hv.product hv)]
  have hz : z w.length = (w.map (rowValue d K a c e f)).sum := by unfold z; rw [List.take_length]
  rw [← hz]
  apply hr' (d,c,v,e) w.length z
  · simp [size,z]
  intro k hk
  obtain ⟨m,hm,hm'⟩ := hs d K a h c e w[k]
  refine ⟨m,?_,?_⟩
  · change m ∈ g (d,c,w.getD k ([],[]),e)
    rw [List.getD_eq_getElem _ _ hk]
    exact hm
  · unfold z
    rw [List.take_succ_eq_append_getElem hk, List.map_append, List.sum_append, hm']
    simp

end
end Totals
end RC

namespace RC
noncomputable section
namespace RecoverAux

open FieldSysCommon (allC mapC foldC eqA eqAC verifySys verifySysC)

abbrev Pair := T × T
abbrev Term := T × ℕ × ℕ
abbrev Args := ℕ × W × E × ℕ

def legalB (n : ℕ) (u : T) : Bool :=
  u.all (fun t => t.2.all fun i => decide (i < n))

def project (g : B) (p : List Term) : P :=
  p.map fun t => (evalT g t.1, t.2)

def checkAt (q : E × Pair) (b : A × B) : Bool :=
  verifySys (b.1, q.1.map (project b.2), evalT b.2 q.2.1, evalT b.2 q.2.2)

def solution (z : Args) (u : Pair) : Bool :=
  (legalB z.1 u.1 && legalB z.1 u.2) && z.2.1.all (checkAt (z.2.2.1, u))

def same (d : W) (p : T × T) : Bool :=
  d.all fun l => eqA l.1 (evalT l.2 p.1) (evalT l.2 p.2)

def different (d : W) (p : Pair × Pair) : Bool :=
  !(same d (p.1.1,p.2.1) && same d (p.1.2,p.2.2))

def distinctAux (d : W) (v : List Pair) : List Pair × Bool :=
  v.foldr (fun x r => (x :: r.1, (r.1.all fun y => different d (x,y)) && r.2)) ([],true)

def finiteB (z : Args) (v : List Pair) : Bool :=
  decide (z.2.2.2 = v.length + 1) && v.all (solution z) && (distinctAux z.2.1 v).2

def infiniteB (z : Args) (u : Pair) : Bool :=
  decide (z.2.2.2 = 0) && solution z u

def test (z : Args) (r : Result) : Bool :=
  Sum.casesOn r (finiteB z) (infiniteB z)

section
open Computable

lemma legalBC : Computable₂ legalB := by
  have step : Computable₂ (fun (x : (ℕ × T) × (ℤ × List ℕ)) (i : ℕ) =>
      decide (i < x.1.1)) :=
    (Primrec.nat_lt.decide.to_comp.comp snd (fst.comp (fst.comp fst))).to₂
  exact (allC snd (allC (snd.comp snd) step).to₂).to₂

lemma projectC : Computable₂ project := by
  have step : Computable₂ (fun (x : B × List Term) (t : Term) => (evalT x.1 t.1, t.2)) :=
    ((evalTC.comp (fst.comp fst) (fst.comp snd)).pair (snd.comp snd)).to₂
  exact (mapC snd step).to₂

lemma checkAtC : Computable₂ checkAt := by
  let D := (E × Pair) × A × B
  have step : Computable₂ (fun (x : D) (p : List Term) => project x.2.2 p) :=
    (projectC.comp (snd.comp (snd.comp fst)) snd).to₂
  have es : Computable (fun x : D => x.1.1.map (project x.2.2)) :=
    mapC (fst.comp fst) step
  have u : Computable (fun x : D => evalT x.2.2 x.1.2.1) :=
    evalTC.comp (snd.comp snd) (fst.comp (snd.comp fst))
  have v : Computable (fun x : D => evalT x.2.2 x.1.2.2) :=
    evalTC.comp (snd.comp snd) (snd.comp (snd.comp fst))
  exact (verifySysC.comp ((fst.comp snd).pair (es.pair (u.pair v)))).to₂

lemma solutionC : Computable₂ solution := by
  have step : Computable₂ (fun (x : Args × Pair) (b : A × B) =>
      checkAt (x.1.2.2.1, x.2) b) :=
    (checkAtC.comp ((fst.comp (snd.comp (snd.comp (fst.comp fst)))).pair (snd.comp fst)) snd).to₂
  have legal : Computable (fun x : Args × Pair => legalB x.1.1 x.2.1 && legalB x.1.1 x.2.2) :=
    Primrec.and.to_comp.comp (legalBC.comp (fst.comp fst) (fst.comp snd))
      (legalBC.comp (fst.comp fst) (snd.comp snd))
  exact (Primrec.and.to_comp.comp legal (allC (fst.comp (snd.comp fst)) step)).to₂

lemma sameC : Computable₂ same := by
  have step : Computable₂ (fun (x : W × Pair) (l : A × B) =>
      eqA l.1 (evalT l.2 x.2.1) (evalT l.2 x.2.2)) :=
    (eqAC.comp ((fst.comp snd).pair
      ((evalTC.comp (snd.comp snd) (fst.comp (snd.comp fst))).pair
        (evalTC.comp (snd.comp snd) (snd.comp (snd.comp fst)))))).to₂
  exact (allC fst step).to₂

lemma differentC : Computable₂ different := by
  have a : Computable (fun x : W × Pair × Pair => same x.1 (x.2.1.1, x.2.2.1)) :=
    sameC.comp fst ((fst.comp (fst.comp snd)).pair (fst.comp (snd.comp snd)))
  have b : Computable (fun x : W × Pair × Pair => same x.1 (x.2.1.2, x.2.2.2)) :=
    sameC.comp fst ((snd.comp (fst.comp snd)).pair (snd.comp (snd.comp snd)))
  exact (Primrec.not.to_comp.comp (Primrec.and.to_comp.comp a b)).to₂

lemma distinctC : Computable₂ distinctAux := by
  let D := (W × List Pair) × Pair × List Pair × Bool
  have cmp : Computable₂ (fun (t : D) (y : Pair) => different t.1.1 (t.2.1, y)) :=
    (differentC.comp (fst.comp (fst.comp fst)) ((fst.comp (snd.comp fst)).pair snd)).to₂
  have step : Computable₂ (fun (x : W × List Pair) (p : Pair × List Pair × Bool) =>
      (p.1 :: p.2.1, (p.2.1.all fun y => different x.1 (p.1,y)) && p.2.2)) :=
    ((list_cons.comp (fst.comp snd) (fst.comp (snd.comp snd))).pair
      (Primrec.and.to_comp.comp (allC (fst.comp (snd.comp snd)) cmp)
        (snd.comp (snd.comp snd)))).to₂
  exact (foldC snd (const ([], true)) step).to₂

lemma finiteBC : Computable₂ finiteB := by
  have len : Computable (fun x : Args × List Pair => decide (x.1.2.2.2 = x.2.length + 1)) :=
    Primrec.eq.decide.to_comp.comp (snd.comp (snd.comp (snd.comp fst)))
      (Primrec.succ.to_comp.comp (list_length.comp snd))
  have sol : Computable (fun x : Args × List Pair => x.2.all (solution x.1)) :=
    allC snd (solutionC.comp (fst.comp fst) snd).to₂
  exact (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp len sol)
    (snd.comp (distinctC.comp (fst.comp (snd.comp fst)) snd))).to₂

lemma infiniteBC : Computable₂ infiniteB := by
  have flag : Computable (fun x : Args × Pair => decide (x.1.2.2.2 = 0)) :=
    Primrec.eq.decide.to_comp.comp (snd.comp (snd.comp (snd.comp fst))) (const 0)
  exact (Primrec.and.to_comp.comp flag (solutionC.comp fst snd)).to₂

lemma testC : Computable₂ test := by
  have l : Computable₂ (fun (x : Args × Result) (v : List Pair) => finiteB x.1 v) :=
    (finiteBC.comp (fst.comp fst) snd).to₂
  have r : Computable₂ (fun (x : Args × Result) (u : Pair) => infiniteB x.1 u) :=
    (infiniteBC.comp (fst.comp fst) snd).to₂
  exact (Computable.sumCasesOn snd l r).to₂
end

variable {n : ℕ} {s : List T} {d : W} {K : Fin d.length → Type}
    [∀ i, Field (K i)] [∀ i, NumberField (K i)] {a : ∀ i, K i}
    {j : Q n s →+* (∀ i, K i)}

lemma allIndex (b : A × B → Bool) :
    d.all b = true ↔ ∀ i : Fin d.length, b (d.get i) = true := by
  rw [List.all_eq_true]
  constructor
  · exact fun h i => h _ (List.get_mem d i)
  · intro h l hl
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hl
    exact h i

lemma legalB_iff (u : T) : legalB n u = true ↔ legal n u := by
  simp only [legalB, List.all_eq_true, decide_eq_true_eq, legal]

lemma same_iff (h : view n s d K a j) (u v : T) :
    same d (u,v) = true ↔ elem n s u = elem n s v := by
  rw [same, allIndex]
  have step (i : Fin d.length) :
      eqA (d.get i).1 (evalT (d.get i).2 u) (evalT (d.get i).2 v) = true ↔
      j (elem n s u) i = j (elem n s v) i := by
    rw [FieldSysCommon.eqA_iff (a i) (h.2.2.1 i).1.1]
    rw [← evalT_spec n s d K a j h i u, ← evalT_spec n s d K a j h i v]
    rfl
  exact ⟨fun e => h.2.1 (funext fun i => (step i).mp (e i)),
    fun e i => (step i).mpr (congrFun (congrArg j e) i)⟩

lemma different_iff (h : view n s d K a j) (x y : Pair) :
    different d (x,y) = true ↔ out n s y ≠ out n s x := by
  have he : (same d (x.1,y.1) && same d (x.2,y.2)) = true ↔ out n s x = out n s y := by
    rw [Bool.and_eq_true, same_iff h, same_iff h]
    exact Prod.mk.injEq _ _ _ _ |>.symm.to_iff
  rw [Ne, eq_comm (a := out n s y), ← he]
  change (!(same d (x.1,y.1) && same d (x.2,y.2))) = true ↔ _
  generalize (same d (x.1,y.1) && same d (x.2,y.2)) = b
  cases b <;> decide

lemma distinct_iff (h : view n s d K a j) (v : List Pair) :
    (distinctAux d v).1 = v ∧
    ((distinctAux d v).2 = true ↔ (v.map (out n s)).Nodup) := by
  induction v with
  | nil => simp [distinctAux]
  | cons x v ih =>
    change x :: (distinctAux d v).1 = x :: v ∧
      (((distinctAux d v).1.all (fun y => different d (x,y)) && (distinctAux d v).2) = true ↔ _)
    rw [ih.1, Bool.and_eq_true, ih.2, List.map_cons, List.nodup_cons]
    simp only [List.all_eq_true, different_iff h, List.mem_map, not_exists, not_and, ne_eq,
      true_and]

private lemma project_sum {U V : Type} [CommRing U] [CommRing V]
    (π : U →+* V) (c : T → U) (x y : U) (p : List Term) :
    π (p.map (fun t => c t.1 * x ^ t.2.1 * y ^ t.2.2)).sum =
      (p.map (fun t => π (c t.1) * π x ^ t.2.1 * π y ^ t.2.2)).sum := by
  simp only [map_list_sum, List.map_map, Function.comp_def, map_mul, map_pow]

lemma eval_iff (h : view n s d K a j) (i : Fin d.length) (p : List Term) (x : Pair) :
    FieldSysCommon.evalZero (d.get i).1 (project (d.get i).2 p)
      (evalT (d.get i).2 x.1) (evalT (d.get i).2 x.2) = true ↔
    j (p.map (fun t => elem n s t.1 * (out n s x).1 ^ t.2.1 *
      (out n s x).2 ^ t.2.2)).sum i = 0 := by
  let π : Q n s →+* K i := (Pi.evalRingHom K i).comp j
  have ev (u : T) : FieldSysCommon.val (a i) (evalT (d.get i).2 u) = π (elem n s u) :=
    evalT_spec n s d K a j h i u
  rw [FieldSysCommon.evalZero_iff (a i) (h.2.2.1 i).1.1]
  change _ ↔ π (p.map (fun t => elem n s t.1 * (out n s x).1 ^ t.2.1 *
      (out n s x).2 ^ t.2.2)).sum = 0
  rw [project_sum π (elem n s)]
  simp only [project, List.map_map, Function.comp_def, ev, out]

lemma solution_iff (h : view n s d K a j) (e : E) (m : ℕ) (x : Pair) :
    solution (n,d,e,m) x = true ↔ allowed n x ∧ out n s x ∈ Y n s e := by
  simp only [solution, Bool.and_eq_true, legalB_iff, allowed, allIndex]
  simp only [checkAt, FieldSysCommon.verifySys, List.all_eq_true, List.forall_mem_map, eval_iff h]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro hs p hp
    apply h.2.1
    funext i
    rw [show j 0 = 0 from j.map_zero']
    exact hs i p hp
  · intro hs i p hp
    rw [hs p hp, show j 0 = 0 from j.map_zero']
    rfl

lemma finite_iff (h : view n s d K a j) (e : E) (m : ℕ) (v : List Pair) :
    test (n,d,e,m) (.inl v) = true ↔
      m = v.length + 1 ∧ (∀ x ∈ v, allowed n x ∧ out n s x ∈ Y n s e) ∧
        (v.map (out n s)).Nodup := by
  change finiteB (n,d,e,m) v = true ↔ _
  simp only [finiteB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, solution_iff h,
    (distinct_iff h v).2, and_assoc]

lemma infinite_iff (h : view n s d K a j) (e : E) (m : ℕ) (x : Pair) :
    test (n,d,e,m) (.inr x) = true ↔ m = 0 ∧ allowed n x ∧ out n s x ∈ Y n s e := by
  change infiniteB (n,d,e,m) x = true ↔ _
  simp only [infiniteB, Bool.and_eq_true, decide_eq_true_eq, solution_iff h]

lemma lift_one (x : Q n s) : ∃ u : T, legal n u ∧ elem n s u = x := by
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨u, hu, hv⟩ := word_surj n f
  exact ⟨u, hu, by rw [elem, hv, hf]⟩

lemma lift_pair (x : Q n s × Q n s) : ∃ u : Pair, allowed n u ∧ out n s u = x := by
  obtain ⟨u, hu, hv⟩ := lift_one x.1
  obtain ⟨v, hv', hw⟩ := lift_one x.2
  exact ⟨(u,v), ⟨hu,hv'⟩, Prod.ext hv hw⟩

lemma test_exists (h : view n s d K a j) (e : E) (m : ℕ)
    (hm : (Y n s e).encard = size m) :
    ∃ r : Result, test (n,d,e,m) r = true := by
  cases m with
  | zero =>
    have hi : (Y n s e).Infinite := Set.encard_eq_top_iff.mp (by simpa [size] using hm)
    obtain ⟨x, hx⟩ := hi.nonempty
    obtain ⟨u, hu, hv⟩ := lift_pair x
    exact ⟨.inr u, (infinite_iff h e 0 u).mpr ⟨rfl, hu, hv.symm ▸ hx⟩⟩
  | succ m =>
    have hc : (Y n s e).encard = m := by simpa [size] using hm
    obtain ⟨f, hf, hf'⟩ := (Set.le_encard_iff_exists_fin_injective (Y n s e) m).mp hc.ge
    choose u hu he using fun i => lift_pair (f i)
    refine ⟨.inl (List.ofFn u), (finite_iff h e _ _).mpr ⟨by simp, ?_, ?_⟩⟩
    · intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      exact ⟨hu i, (he i).symm ▸ hf i⟩
    · have heq : out n s ∘ u = f := funext he
      rw [List.map_ofFn, heq]
      exact List.nodup_ofFn_ofInjective hf'

lemma test_sound (h : view n s d K a j) (e : E) (m : ℕ)
    (hm : (Y n s e).encard = size m) (r : Result)
    (hr : test (n,d,e,m) r = true) : correct n s e r := by
  classical
  cases r with
  | inr u =>
    obtain ⟨rfl, hu, hv⟩ := (infinite_iff h e m u).mp hr
    exact ⟨hu, hv, Set.encard_eq_top_iff.mp (by simpa [size] using hm)⟩
  | inl v =>
    obtain ⟨hlen, hv, hnd⟩ := (finite_iff h e m v).mp hr
    refine ⟨fun u hu => (hv u hu).1, hnd, ?_⟩
    apply (Finset.finite_toSet _).eq_of_subset_of_encard_le
    · intro x hx
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
      exact (hv u hu).2
    · rw [hm, hlen, Set.encard_coe_eq_coe_finsetCard, List.toFinset_card_of_nodup hnd,
        List.length_map]
      simp [size]

end RecoverAux

/-- Search directly for the required output. A positive size code fixes the
list length, so checking distinctness and membership also ensures completeness. -/
theorem recover : ∃ g : ℕ × W × E × ℕ →. Result, Partrec g ∧
    ∀ (n : ℕ) (s : List T) (d : W) (K : Fin d.length → Type)
    [∀ i, Field (K i)] [∀ i, NumberField (K i)] (a : ∀ i, K i)
    (j : Q n s →+* (∀ i, K i)), view n s d K a j →
      ∀ (e : E) (m : ℕ), (Y n s e).encard = size m →
        ∃ r ∈ g (n,d,e,m), correct n s e r := by
  obtain ⟨g, cg, hg⟩ := FieldSysCommon.search RecoverAux.testC
  refine ⟨g, cg, ?_⟩
  intro n s d K _ _ a j h e m hm
  obtain ⟨r, hr, ht⟩ := hg (n,d,e,m) (RecoverAux.test_exists h e m hm)
  exact ⟨r, hr, RecoverAux.test_sound h e m hm r ht⟩

end
end RC

namespace RC
noncomputable section

def SplitSpec : Prop :=
  ∃ f : ℕ × List T →. W, Partrec f ∧ ∀ (n : ℕ) (s : List T), ok n s →
    ∃ d ∈ f (n,s), ∃ (K : Fin d.length → Type) (_k : ∀ i, Field (K i))
      (_nf : ∀ i, NumberField (K i)) (a : ∀ i, K i) (j : Q n s →+* (∀ i, K i)),
      view n s d K a j

def CondSpec : Prop :=
  ∃ g : ℕ × List T × W →. ℕ, Partrec g ∧ ∀ (n : ℕ) (s : List T), ok n s →
    ∀ (d : W) (K : Fin d.length → Type) [∀ i, Field (K i)] [∀ i, NumberField (K i)]
      (a : ∀ i, K i) (j : Q n s →+* (∀ i, K i)), view n s d K a j →
      ∃ c ∈ g (n,s,d), RC.cond n s d K a j c

def RepsSpec : Prop :=
  ∃ g : ℕ × List T × W × ℕ →. List T, Partrec g ∧ ∀ (n : ℕ) (s : List T), ok n s →
    ∀ (d : W) (K : Fin d.length → Type) [∀ i, Field (K i)] [∀ i, NumberField (K i)]
      (a : ∀ i, K i) (j : Q n s →+* (∀ i, K i)), view n s d K a j →
      ∀ c : ℕ, RC.cond n s d K a j c → ∃ v ∈ g (n,s,d,c), reps n s d K a j c v

open Computable in
theorem classify (sp : SplitSpec) (co : CondSpec) (re : RepsSpec)
    (count : ∀ F : Solver, Partrec F → solves F →
      ∃ q : W × ℕ × List T × E →. ℕ, Partrec q ∧
        ∀ (n : ℕ) (s : List T) (d : W) (K : Fin d.length → Type)
          [∀ i, Field (K i)] [∀ i, NumberField (K i)] (a : ∀ i, K i)
          (j : Q n s →+* (∀ i, K i)), view n s d K a j →
        ∀ (c : ℕ) (v : List T), RC.cond n s d K a j c → reps n s d K a j c v →
        ∀ e : E, ∃ m ∈ q (d,c,v,e), (Y n s e).encard = size m)
    (recov : ∃ g : ℕ × W × E × ℕ →. Result, Partrec g ∧
      ∀ (n : ℕ) (s : List T) (d : W) (K : Fin d.length → Type) [∀ i, Field (K i)]
        [∀ i, NumberField (K i)] (a : ∀ i, K i) (j : Q n s →+* (∀ i, K i)),
        view n s d K a j → ∀ (e : E) (m : ℕ), (Y n s e).encard = size m →
          ∃ r ∈ g (n,d,e,m), correct n s e r) :
    (∃ F : Solver, Partrec F ∧ solves F) →
    (∃ h : input →. Result, Partrec h ∧
      ∀ (n : ℕ) (s : List T), ok n s → ∀ e : E, (∀ p ∈ e, ∀ t ∈ p, legal n t.1) →
        ∃ r ∈ h (n,s,e), correct n s e r) := by
  rintro ⟨F,hF,sF⟩
  obtain ⟨splitter,hs,ss⟩ := sp
  obtain ⟨conductor,hc,sc⟩ := co
  obtain ⟨residues,hv,sv⟩ := re
  obtain ⟨q,hq,sq⟩ := count F hF sF
  obtain ⟨g,hg,sg⟩ := recov
  -- Keep the input and the preceding outputs available as arguments to each bind.
  have cn : Computable (fun x : input => x.1) := fst
  have cs : Computable (fun x : input => x.2.1) := fst.comp snd
  have ce : Computable (fun x : input => x.2.2) := snd.comp snd
  have pd : Partrec (fun x : input => splitter (x.1,x.2.1)) := hs.comp (cn.pair cs)
  have pc : Partrec (fun x : input × W => conductor (x.1.1,x.1.2.1,x.2)) :=
    hc.comp ((cn.comp fst).pair ((cs.comp fst).pair snd))
  have pv : Partrec (fun x : (input × W) × ℕ =>
      residues (x.1.1.1,x.1.1.2.1,x.1.2,x.2)) :=
    hv.comp ((cn.comp (fst.comp fst)).pair
      ((cs.comp (fst.comp fst)).pair ((snd.comp fst).pair snd)))
  have pm : Partrec (fun x : ((input × W) × ℕ) × List T =>
      q (x.1.1.2,x.1.2,x.2,x.1.1.1.2.2)) :=
    hq.comp ((snd.comp (fst.comp fst)).pair ((snd.comp fst).pair
      (snd.pair (ce.comp (fst.comp (fst.comp fst))))))
  have pr : Partrec (fun x : (((input × W) × ℕ) × List T) × ℕ =>
      g (x.1.1.1.1.1,x.1.1.1.2,x.1.1.1.1.2.2,x.2)) :=
    hg.comp ((cn.comp (fst.comp (fst.comp (fst.comp fst)))).pair
      ((snd.comp (fst.comp (fst.comp fst))).pair
        ((ce.comp (fst.comp (fst.comp (fst.comp fst)))).pair snd)))
  refine ⟨_,pd.bind (pc.bind (pv.bind (pm.bind pr.to₂).to₂).to₂).to₂,?_⟩
  intro n s hok e _
  obtain ⟨d,hd,K,_,_,a,j,hj⟩ := ss n s hok
  obtain ⟨c,hc',hcnd⟩ := sc n s hok d K a j hj
  obtain ⟨v,hv',hrep⟩ := sv n s hok d K a j hj c hcnd
  obtain ⟨m,hm,hsize⟩ := sq n s d K a j hj c v hcnd hrep e
  obtain ⟨r,hr,hright⟩ := sg n s d K a j hj e m hsize
  exact ⟨r,Part.mem_bind_iff.mpr ⟨d,hd,Part.mem_bind_iff.mpr ⟨c,hc',
    Part.mem_bind_iff.mpr ⟨v,hv',Part.mem_bind_iff.mpr ⟨m,hm,hr⟩⟩⟩⟩,hright⟩

end
end RC

namespace RC
open Conjectures.CenterManuscripts in
set_option maxHeartbeats 2000000 in
theorem combined (sp : SplitSpec) :
    (∃ F : Solver, Partrec F ∧ solves F) →
    (∃ h : input →. Result, Partrec h ∧
      ∀ (n : ℕ) (s : List T), ok n s → ∀ e : E, (∀ p ∈ e, ∀ t ∈ p, legal n t.1) →
        ∃ r ∈ h (n,s,e), correct n s e r) := by
  refine RC.classify sp ReducedRingConductor ReducedRingResidues ?_ RC.recover
  intro F cf hf
  obtain ⟨f, cg, hg⟩ := RC.shift_ex
  obtain ⟨q, cq, hq⟩ := RC.Totals.count_ex cf hf cg
  refine ⟨q, cq, ?_⟩
  intro n s d K _ _ a j h c v hc hv e
  obtain ⟨m, hm, he⟩ := hq d K a (fun i => ⟨(h.2.2.1 i).1, (h.2.2.1 i).2.2.1⟩) c v e hv.1
  exact ⟨m, hm, (RC.card_eq h hc hv hg e).trans he.symm⟩
end RC

open Conjectures.CenterManuscripts in
set_option maxHeartbeats 2000000 in
theorem Conjectures.CenterManuscripts.ReducedRingClassification : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let B := List A; let S := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => (↑(s.map (val a)).toFinset : Set K); let R := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s); let O := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s ∪ {x : K | IsIntegral ℤ x}); let T := List (ℤ × List ℕ); let legal := fun (n : ℕ) (u : T) => ∀ t ∈ u, ∀ i ∈ t.2, i < n; let word := fun (n : ℕ) (u : T) => (u.map (fun t => (t.1 : MvPolynomial (Fin n) ℤ) * (t.2.map (fun i => if h : i < n then MvPolynomial.X (⟨i,h⟩ : Fin n) else 0)).prod : ℤ × List ℕ → MvPolynomial (Fin n) ℤ)).sum; let rel := fun n (s : List T) => Ideal.span (word n '' (↑s.toFinset : Set T)); let Q := fun n s => MvPolynomial (Fin n) ℤ ⧸ rel n s; let elem := fun n s u => Ideal.Quotient.mk (rel n s) (word n u); let ok := fun n s => (∀ u ∈ s, legal n u) ∧ Nontrivial (Q n s) ∧ IsReduced (Q n s) ∧ IsAddTorsionFree (Q n s) ∧ FiniteDimensional ℚ (TensorProduct ℤ ℚ (Q n s)); let E := List (List (T × ℕ × ℕ)); let input := ℕ × List T × E; let Y := fun (n : ℕ) (s : List T) (e : E) => {u : Q n s × Q n s | ∀ p ∈ e, (p.map (fun t => elem n s t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let out := fun n s (v : T × T) => (elem n s v.1, elem n s v.2); let allowed := fun n (v : T × T) => legal n v.1 ∧ legal n v.2; (∃ F : A × B × List P →. (List (A × A) ⊕ (A × A)), Partrec F ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ g : B, Algebra.adjoin ℚ (S a g) = ⊤ → ∀ e : List P, let X := {u : K × K | u.1 ∈ O a g ∧ u.2 ∈ O a g ∧ ∀ p ∈ e, u ∈ Z a p}; ∃ r ∈ F (l,g,e), (match r with | .inl v => let t := v.map (fun u => (val a u.1,val a u.2)); t.Nodup ∧ (↑t.toFinset : Set (K × K)) = X | .inr u => (val a u.1,val a u.2) ∈ X ∧ X.Infinite)) → (∃ h : input →. (List (T × T) ⊕ (T × T)), Partrec h ∧ ∀ (n : ℕ) (s : List T), ok n s → ∀ e : E, (∀ p ∈ e, ∀ t ∈ p, legal n t.1) → ∃ r ∈ h (n,s,e), (match r with | .inl v => (∀ t ∈ v, allowed n t) ∧ (v.map (out n s)).Nodup ∧ (↑(v.map (out n s)).toFinset : Set (Q n s × Q n s)) = Y n s e | .inr u => allowed n u ∧ out n s u ∈ Y n s e ∧ (Y n s e).Infinite))) := by
  classical
  intro A P pol valid val Z B S R O T legal word rel Q elem ok E input Y out allowed
  rintro ⟨F,cf,hF⟩
  have solve : RC.solves F := by
    intro K _ _ a l hl g hg e
    obtain ⟨r,hr,hh⟩ := hF K a l hl g hg e
    refine ⟨r,hr,?_⟩
    cases r <;> exact hh
  obtain ⟨f,cf,hs⟩ := RC.combined ReducedRingSplit ⟨F,cf,solve⟩
  refine ⟨f,cf,?_⟩
  intro n s h e he
  obtain ⟨r,hr,hh⟩ := hs n s h e he
  refine ⟨r,hr,?_⟩
  cases r <;> exact hh
