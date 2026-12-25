import Mathlib
import Conjectures.CenterManuscripts.FieldFactorLoci
import Conjectures.CenterManuscripts.FieldIrreduciblePositiveQuery
import Conjectures.CenterManuscripts.FieldZeroDimensionalList

/- For the number field reduction in Taoyu Zhu, Theorem 4.3 (53bd725dcc).
   Reuse the single-query solver and factorization via their public
   statements. The cancellation test uses ZeroCode from the verified
   FieldZeroDimensionalList.

   Nonadaptive disjunction of reductions. An oracle call is not
   used in the fold. Only certified inputs are ever passed to the
   computation. -/
namespace PositiveUnion
open ZeroCode (A val poly)
noncomputable section
abbrev P := List (A × ℕ × ℕ)
abbrev R := Bool × List P
abbrev Step := A × P →. R

def merge (r s : R) : R := (r.1 || s.1, r.2 ++ s.2)

def fold (f : Step) (l : A) (w : List P) (n : ℕ) : Part R :=
  Nat.rec (motive := fun _ => Part R) (Part.some (false,[]))
    (fun i t => t.bind fun r => (f (l,w.getD i [])).map (merge r)) n

open Computable in
lemma foldC {f : Step} (hf : Partrec f) :
    Partrec (fun t : A × List P => fold f t.1 t.2 t.2.length) := by
    have h : Computable₂ merge :=
      ((Primrec.or.to_comp.comp (fst.comp fst) (fst.comp snd)).pair
        (list_append.comp (snd.comp fst) (snd.comp snd))).to₂
    let D := (A × List P) × ℕ × R
    have e : Partrec fun t : D =>
        (f (t.1.1,t.1.2.getD t.2.1 [])).map (merge t.2.2) :=
      (hf.comp ((fst.comp fst).pair ((Primrec.list_getD []).to_comp.comp (snd.comp fst)
        (fst.comp snd)))).map (h.comp (snd.comp (snd.comp fst)) snd).to₂
    exact Partrec.nat_rec (list_length.comp snd)
      (Partrec.const' (Part.some (false,[]))) e.to₂

section
variable (ok yes : P → Prop)

def result (r : R) (goal : Prop) :=
  (∀ q ∈ r.2, ok q) ∧ (goal ↔ r.1 = true ∨ ∃ q ∈ r.2, yes q)

lemma combine {r s : R} {u v : Prop} (hr : result ok yes r u) (hs : result ok yes s v) :
    result ok yes (merge r s) (u ∨ v) := by
  unfold result at *
  simp only [merge,Bool.or_eq_true,List.mem_append,or_and_right,exists_or]
  exact ⟨fun q h => h.elim (hr.1 q) (hs.1 q),by rw [hr.2,hs.2]; exact or_or_or_comm⟩

lemma run {f : Step} {l : A} {w : List P}
    (valid : ∀ q ∈ w, ∃ r ∈ f (l,q), result ok yes r (yes q)) :
    ∃ r ∈ fold f l w w.length, result ok yes r (∃ p ∈ w, yes p) := by
  have run (n : ℕ) (h : n ≤ w.length) :
      ∃ r ∈ fold f l w n,
        result ok yes r (∃ i : ℕ, ∃ b : i < n, yes (w[i]'(b.trans_le h))) := by
    induction n with
    | zero => exact ⟨(false,[]),Part.mem_some _,by simp [result]⟩
    | succ n ih =>
      obtain ⟨r,hr,ur⟩ := ih (Nat.le_of_succ_le h)
      obtain ⟨s,hs,us⟩ := valid w[n] (List.getElem_mem h)
      have e : w.getD n [] = w[n] := by simp [List.getD_eq_getElem?_getD,show n < w.length from h]
      have hm : s ∈ f (l,w.getD n []) := by rw [e]; exact hs
      refine ⟨merge r s,Part.mem_bind hr (Part.mem_map _ hm),?_⟩
      obtain ⟨a,b⟩ := combine ok yes ur us
      refine ⟨a,Iff.trans ?_ b⟩
      constructor
      · rintro ⟨i,hi,hy⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl|rfl
        · exact Or.inl ⟨_,hl,hy⟩
        · exact Or.inr hy
      · rintro (⟨i,b,u⟩ | u)
        · exact ⟨i,Nat.lt_succ_of_lt b,u⟩
        · exact ⟨n,Nat.lt_succ_self _,u⟩
  obtain ⟨r,hr,a,b⟩ := run w.length le_rfl
  refine ⟨r,hr,a,Iff.trans ?_ b⟩
  constructor
  · rintro ⟨p,h,hp⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp h
    exact ⟨i,hi,hp⟩
  · rintro ⟨i,hi,hp⟩
    exact ⟨_,List.getElem_mem hi,hp⟩
end

open ZeroCode (T)
abbrev Term := A × ℕ × ℕ


def word (a : A) (i j : ℕ) : T := (a,List.replicate i 0 ++ List.replicate j 1)
def terms (p : P) := p.map fun t => word t.1 t.2.1 t.2.2
section
open Primrec
lemma copies {α : Type} [Primcodable α] :
    Primrec₂ (fun (a : α) (n : ℕ) => List.replicate n a) := by
  let g := fun (a : α) (t : ℕ × List α) => a :: t.2
  have cg : Primrec₂ g := (list_cons.comp fst (snd.comp snd)).to₂
  apply (nat_rec (const ([] : List α)) cg).of_eq
  intro a n
  induction n with
  | zero => rfl
  | succ n ih => simpa [g,List.replicate_succ] using ih

lemma wordP {β : Type} [Primcodable β] {a : β → A} {i j : β → ℕ}
    (ha : Primrec a) (hi : Primrec i) (hj : Primrec j) :
    Primrec fun b => word (a b) (i b) (j b) :=
  ha.pair (list_append.comp (copies.comp (const 0) hi) (copies.comp (const 1) hj))


lemma termsP : Primrec terms := list_map Primrec.id
    (wordP (fst.comp snd) (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd))).to₂
end
open MvPolynomial
def zero (t : A × P) := ZeroCode.isZero (t.1,2,terms t.2)
def solve (facts : A × P →. List P) (f : Step) (t : A × P) :=
  bif zero t then Part.some (true,([] : List P))
  else (facts t).bind fun w => fold f t.1 w w.length

open Computable in
lemma solveC {facts : A × P →. List P} {f : Step} (hc : Partrec facts)
    (hf : Partrec f) : Partrec (solve facts f) := by
  have z : Computable zero :=
    ZeroCode.isZeroC.comp (fst.pair ((const 2).pair (termsP.to_comp.comp snd)))
  exact Partrec.cond z (Partrec.const' _)
    (hc.bind ((foldC hf).comp ((fst.comp fst).pair snd)).to₂)

variable {K : Type} [Field K] [NumberField K]
def H (a : K) (p : P) : MvPolynomial (Fin 2) K :=
  (p.map (fun t => C (val a t.1) * X 0 ^ t.2.1 * X 1 ^ t.2.2)).sum

lemma test (a : K) (l : A) (h : minpoly ℚ a = ZeroCode.pol l) (p : P) :
    zero (l,p) = true ↔ H a p = 0 := by
  rw [zero,ZeroCode.isZero_spec a l h]
  simp [H,terms,word,ZeroCode.poly,Function.comp_def,mul_assoc]

lemma all_zero (a : K) (p : P) (h : H a p = 0) :
    {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}.Nonempty := by
  refine ⟨(0,0),?_⟩
  have e := congrArg (eval (fun _ => (0 : K))) h
  simpa [H,map_list_sum,Function.comp_def] using e

end
end PositiveUnion
open PositiveUnion

theorem Conjectures.CenterManuscripts.FieldPlanePositiveQueries : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let H := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let h : MvPolynomial (Fin 2) K := (p.map (fun t => MvPolynomial.C (val a t.1) * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum; h; let Abs := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (H a p)); let Sm := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => ∀ u ∈ Z a p, ∃ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (H a p)) ≠ 0; let Par := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let L := AlgebraicClosure K; let f := MvPolynomial.map (algebraMap K L) (H a p); ∃ x y : RatFunc L, MvPolynomial.aeval ![x,y] f = 0 ∧ ¬ (IsAlgebraic L x ∧ IsAlgebraic L y); let legal := fun {K : Type} [Field K] [NumberField K] (a : K) (q : P) => Abs a q ∧ ¬ Par a q ∧ Sm a q ∧ ∀ u : Fin 2 → AlgebraicClosure K, MvPolynomial.aeval u (H a q) = 0 → ∃ i : Fin 2, MvPolynomial.aeval u (MvPolynomial.pderiv i (H a q)) ≠ 0; ∃ f : A × P →. Bool × List P, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, ∃ r ∈ f (l,p), (∀ q ∈ r.2, legal a q) ∧ ((Z a p).Nonempty ↔ r.1 = true ∨ ∃ q ∈ r.2, (Z a q).Nonempty)) := by
  classical
  intro A P pol valid val Z H Abs Sm Par legal
  obtain ⟨F,cF,hF⟩ := Conjectures.CenterManuscripts.FieldFactorLoci
  obtain ⟨f,cf,hf⟩ := Conjectures.CenterManuscripts.FieldIrreduciblePositiveQuery
  refine ⟨solve F f,solveC cF cf,?_⟩
  intro K _ _ a l ha p
  by_cases hz : zero (l,p) = true
  · rw [solve,hz,Bool.cond_true]
    exact ⟨(true,[]),Part.mem_some _,by simp,iff_of_true
      (all_zero a p ((test a l ha.1 p).mp hz)) (Or.inl rfl)⟩
  have nz : H a p ≠ 0 := fun e => hz ((test a l ha.1 p).mpr e)
  obtain ⟨w,hw,irr,e⟩ := hF K a l ha p nz
  rw [solve,Bool.eq_false_iff.mpr hz,Bool.cond_false]
  have each : ∀ q ∈ w, ∃ r ∈ f (l,q),
      result (legal a) (fun z => (Z a z).Nonempty) r (Z a q).Nonempty := by
    intro q hq
    obtain ⟨r,hr,_,h⟩ := hf K a l ha q (irr q hq)
    exact ⟨r,hr,h⟩
  obtain ⟨r,hr,ok,sol⟩ := run _ _ each
  refine ⟨r,Part.mem_bind hw hr,ok,Iff.trans ?_ sol⟩
  change Z a p = ⋃ q ∈ w.toFinset, Z a q at e
  rw [e]
  simp only [Set.nonempty_iUnion,List.mem_toFinset,exists_prop]
