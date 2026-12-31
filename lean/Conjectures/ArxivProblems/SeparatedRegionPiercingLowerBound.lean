import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Powerset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Combinatorics.SetFamily.DualVC
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Order.Sum.Order
import Mathlib.Order.PiLex
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Conjectures.ArxivProblems.SeparatedRegionPiercingLowerBound.PartB

section
namespace PairWitness
open Finset
open scoped Classical
noncomputable section

variable {T A X : Type*} {q m s : ℕ}

lemma several [Fintype A] [Nonempty A] (B : Finset T) (P : T → A → Prop) (c : ℕ)
    (each : ∀ t ∈ B, Fintype.card A ≤ c*qty (P t)) :
    ∃ a, B.card ≤ c*(B.filter (fun t => P t a)).card := by
  have split :
      (∑ t ∈ B, qty (P t)) = ∑ a, (B.filter (fun t => P t a)).card := by
    simp only [qty_sum,card_filter]
    exact sum_comm
  have le := sum_le_sum each
  rw [← mul_sum,split,mul_sum] at le
  have eq : (∑ _t ∈ B, Fintype.card A) = ∑ _ : A, B.card := by simp [mul_comm]
  rw [eq] at le
  by_contra! h
  exact le.not_gt (sum_lt_sum_of_nonempty univ_nonempty (fun a _ => h a))

def remain [Fintype X] (E : Fin m → Finset X) (q : ℕ) : Finset (Book X q) :=
  marks fun b => ¬∃ i, Exposed E (root b) (page b) i

def append (E : Fin m → Finset X) (W : Finset X) :=
  Fin.snoc (α:=fun _ => Finset X) E W

@[simp] lemma append_old (E : Fin m → Finset X) (W : Finset X) (i : Fin m) :
    append E W i.castSucc = E i := Fin.snoc_castSucc _ _ _

@[simp] lemma append_new (E : Fin m → Finset X) (W : Finset X) :
    append E W (Fin.last m) = W := Fin.snoc_last _ _

def Legal (E : Fin m → Finset X) (s : ℕ) := Thin E ∧ ∀ i, (E i).card = s

lemma extend {E : Fin m → Finset X} {W : Finset X} (old : Legal E s) (b : Book X q)
    (gainful : gain b E s W) : Legal (append E W) s := by
  obtain ⟨sz,ok,_⟩ := gainful
  constructor
  · intro i j ne
    cases i using Fin.lastCases <;> cases j using Fin.lastCases
    · exact (ne rfl).elim
    · rename_i j
      rw [append_old,append_new]
      exact fun x xt hx y yt hy => ok j x hx xt y hy yt
    · rename_i i
      rw [append_old,append_new]
      exact ok i
    · rename_i i j
      rw [append_old,append_old]
      exact old.1 i j (fun e => ne (congrArg Fin.castSucc e))
  · intro i
    cases i using Fin.lastCases
    · rw [append_new,sz]
    · rw [append_old,old.2]

variable [Fintype X] (E : Fin m → Finset X)

lemma remain_sub (q s : ℕ) (W : Finset X) :
    remain (append E W) q ⊆ (remain E q).filter (fun b => ¬gain b E s W) := by
  intro b hb
  have live := mem_marks.mp hb
  apply mem_filter.mpr
  constructor
  · apply mem_marks.mpr
    rintro ⟨i,head,prev⟩
    apply live
    refine ⟨i.castSucc,?_⟩
    unfold Exposed
    rw [append_old]
    refine ⟨head,?_⟩
    intro j hj
    cases j using Fin.lastCases with
    | last => exact ((Fin.castSucc_lt_last i).not_ge hj.le).elim
    | cast j =>
      rw [append_old]
      exact prev j (Fin.castSucc_lt_castSucc_iff.mp hj)
  · rintro ⟨_,_,head,prev⟩
    apply live
    refine ⟨Fin.last m,?_⟩
    unfold Exposed
    rw [append_new]
    refine ⟨head,?_⟩
    intro j hj
    cases j using Fin.lastCases with
    | last => exact (lt_irrefl _ hj).elim
    | cast j => rw [append_old]; exact prev j

lemma kills_many [Nonempty X] (hs : 4*(q+1) ≤ s) (room : 4*q ≤ Fintype.card X)
    (sparse : 2^(s+1)*(s^2*(Fintype.card X+m*(s*(q+1))^2)) ≤ Fintype.card X^2)
    (old : Legal E s) (live : (remain E q).Nonempty) :
    ∃ W, Legal (append E W) s ∧ 2^(s+1)*(remain (append E W) q).card ≤
      (2^(s+1)-1)*(remain E q).card := by
  let B := remain E q
  let P (b : Book X q) (f : Fin s → X) := gain b E s (univ.image f)
  let c := 2^(s+1)
  have each (b : Book X q) (_ : b ∈ B) : Fintype.card (Fin s → X) ≤ c*qty (P b) := by
    have z := (Nat.mul_le_mul_left c (Nat.mul_le_mul_left (s^2)
      (forbid_bound b E (fun i => (old.2 i).le)))).trans sparse
    have h := enough (free b s) (forbidden b E) (show 2 ≤ s by omega) (free_size b hs room) z
    exact h.trans (Nat.mul_le_mul_left c (qty_mono fun f h =>
      good_draw b E (by omega) (fun i => (old.2 i).ge) f h.1 h.2))
  obtain ⟨f,bound⟩ := several B P c each
  let W := univ.image f
  have pos : 0 < B.card := card_pos.mpr live
  have non : (B.filter (fun b => P b f)).Nonempty := by
    by_contra no
    rw [not_nonempty_iff_eq_empty.mp no,card_empty,mul_zero] at bound
    omega
  obtain ⟨b,hb⟩ := non
  refine ⟨W,extend old b (mem_filter.mp hb).2,?_⟩
  let l := (B.filter (fun b => P b f)).card
  let r := (B.filter (fun b => ¬P b f)).card
  have eq : l+r = B.card := by
    unfold l r
    rw [card_filter,card_filter,← sum_add_distrib]
    trans ∑ _ ∈ B, (1:ℕ)
    · apply sum_congr rfl
      intro t _
      by_cases h : P t f <;> simp [h]
    · simp
  have small : (remain (append E W) q).card ≤ r := card_le_card (remain_sub E q s W)
  change c*_ ≤ (c-1)*B.card
  apply (Nat.mul_le_mul_left c small).trans
  rw [Nat.sub_mul,one_mul]
  apply Nat.le_sub_of_add_le
  change B.card ≤ c*l at bound
  exact (Nat.add_le_add_left bound _).trans_eq (by rw [← mul_add,add_comm r l,eq])

end
end PairWitness
end

section
namespace PairWitness
open Finset
open scoped Classical
noncomputable section

variable {X : Type*} [Fintype X] [Nonempty X] {q s : ℕ}

theorem eliminate (p : ℕ) (hs : 4*(q+1) ≤ s) (room : 4*q ≤ Fintype.card X)
    (sparse : 2^(s+1)*(s^2*(Fintype.card X+p*(s*(q+1))^2)) ≤ Fintype.card X^2) :
    ∃ m ≤ p, ∃ E : Fin m → Finset X, Legal E s ∧
      (2^(s+1))^p*(remain E q).card ≤ (2^(s+1)-1)^p*Fintype.card (Book X q) := by
  induction p with
  | zero =>
    refine ⟨0,le_rfl,Fin.elim0,⟨fun i => i.elim0,fun i => i.elim0⟩,?_⟩
    rw [pow_zero,pow_zero,one_mul,one_mul]
    exact card_le_univ _
  | succ p ih =>
    have prev := (Nat.mul_le_mul_left (2^(s+1)) (Nat.mul_le_mul_left (s^2)
      (Nat.add_le_add_left (Nat.mul_le_mul_right ((s*(q+1))^2) (Nat.le_succ p))
        (Fintype.card X)))).trans sparse
    obtain ⟨m,mp,E,old,bd⟩ := ih prev
    by_cases live : (remain E q).Nonempty
    · have pen := (Nat.mul_le_mul_left (2^(s+1)) (Nat.mul_le_mul_left (s^2)
        (Nat.add_le_add_left (Nat.mul_le_mul_right ((s*(q+1))^2) mp) (Fintype.card X)))).trans prev
      obtain ⟨W,ok,cut⟩ := kills_many E hs room pen old live
      refine ⟨m+1,Nat.succ_le_succ mp,append E W,ok,?_⟩
      let c := 2^(s+1)
      calc
        _ = c^p*(c*(remain (append E W) q).card) := by rw [pow_succ,mul_assoc]
        _ ≤ c^p*((c-1)*(remain E q).card) := Nat.mul_le_mul_left _ cut
        _ = (c-1)*(c^p*(remain E q).card) := by ring
        _ ≤ (c-1)*((c-1)^p*Fintype.card (Book X q)) := Nat.mul_le_mul_left _ bd
        _ = (c-1)^(p+1)*Fintype.card (Book X q) := by rw [pow_succ]; ring
    · exact ⟨m,mp.trans (Nat.le_succ _),E,old,by simp [not_nonempty_iff_eq_empty.mp live]⟩

theorem no_unary {p t : ℕ} (hs : 4*(q+1) ≤ s) (room : 4*q ≤ Fintype.card X)
    (sparse : 2^(s+1)*(s^2*(Fintype.card X+p*(s*(q+1))^2)) ≤ Fintype.card X^2)
    (iters : 2^(s+1)*t ≤ p)
    (few : (Fintype.card X+1)^(q*(Fintype.card X+1)) < 2^t) :
    ∃ m ≤ p, ∃ E : Fin m → Finset X, Legal E s ∧
      ∀ (R : Finset X) (F : X → Finset X), R.card ≤ q → (∀ x, (F x).card ≤ q) →
        ¬Correct E R F := by
  obtain ⟨m,mp,E,ok,bd⟩ := eliminate p hs room sparse
  refine ⟨m,mp,E,ok,?_⟩
  intro R F hR hF good
  let b : Book X q := fun z => match z with
    | none => ⟨R,hR⟩
    | some x => ⟨F x,hF x⟩
  have live : b ∈ remain E q := mem_marks.mpr ((unary_iff E R F).mp good)
  have pos : 1 ≤ (remain E q).card := card_pos.mpr ⟨b,live⟩
  let c := 2^(s+1)
  have cp : 1 < c := Nat.one_lt_two_pow (by omega)
  have book : Fintype.card (Book X q) < 2^t := lt_of_le_of_lt (book_count q) few
  have gap := Nat.mul_lt_mul_of_pos_left book (Nat.pow_pos (n:=p) (show 0 < c-1 by omega))
  rw [mul_comm _ (2^t)] at gap
  have fail := lt_of_lt_of_le gap (ProperList.miss_times (show 0 < c by omega) iters)
  apply fail.not_ge
  exact (Nat.le_mul_of_pos_right _ pos).trans bd

end
end PairWitness
end

section
namespace PairWitness
open Finset
noncomputable section

variable {q : ℕ}

private lemma s_le (hq : 0 < q) : 4*(q+1) ≤ 2^(3*q) := by
  calc
    _ ≤ 2^2*2^q := Nat.mul_le_mul_left 4 Nat.lt_two_pow_self
    _ = 2^(2+q) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

private lemma space (hq : 0 < q) :
    let N := 2^(64*q)
    let s := 4*(q+1)
    let p := 2^(96*q)
    2^(s+1)*(s^2*(N+p*(s*(q+1))^2)) ≤ N^2 := by
  let N := 2^(64*q)
  let s := 4*(q+1)
  let p := 2^(96*q)
  have a : s*(q+1) ≤ 2^(4*q) := by
    rw [show 4*q = 3*q+q by omega,pow_add]
    exact Nat.mul_le_mul (s_le hq) Nat.lt_two_pow_self
  have b : p*(s*(q+1))^2 ≤ 2^(104*q) := by
    apply (Nat.mul_le_mul_left p (Nat.pow_le_pow_left a 2)).trans
    unfold p
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have c : N+p*(s*(q+1))^2 ≤ 2^(105*q) := by
    have d : N ≤ 2^(104*q) := Nat.pow_le_pow_right (by decide) (by omega)
    apply (Nat.add_le_add d b).trans
    rw [← mul_two,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have d := Nat.mul_le_mul (Nat.pow_le_pow_left (s_le hq) 2) c
  apply (Nat.mul_le_mul_left (2^(s+1)) d).trans
  unfold s
  rw [← pow_mul,← pow_add,← pow_add,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private lemma catalog (hq : 0 < q) :
    let N := 2^(64*q)
    (N+1)^(q*(N+1)) < 2^(2^(86*q)) := by
  let N := 2^(64*q)
  have next : N+1 ≤ 2^(64*q+1) := by
    rw [pow_succ]
    have pos : 0 < N := Nat.pow_pos (by decide)
    unfold N at *
    omega
  have small : 64*q+1 ≤ 2^(7*q) := by
    calc
      _ ≤ 2^6*(q+1) := by omega
      _ ≤ 2^6*2^q := Nat.mul_le_mul_left _ Nat.lt_two_pow_self
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have exp : (64*q+1)*(q*(N+1)) < 2^(86*q) := by
    apply lt_of_le_of_lt (Nat.mul_le_mul small (Nat.mul_le_mul Nat.lt_two_pow_self.le next))
    rw [← pow_add,← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  apply lt_of_le_of_lt (Nat.pow_le_pow_left next (q*(N+1)))
  rw [← pow_mul]
  exact Nat.pow_lt_pow_right (by decide) exp

theorem sharp (hq : 0 < q) :
    ∃ m ≤ 2^(96*q), ∃ E : Fin m → Finset (Fin (2^(64*q))),
      (∀ i, (E i).card = 4*(q+1)) ∧ Thin E ∧ primal E ≤ 2 ∧ dual E ≤ 2 ∧
      ∀ R F, R.card ≤ q → (∀ x, (F x).card ≤ q) → ¬Correct E R F := by
  let N := 2^(64*q)
  let X := Fin N
  let s := 4*(q+1)
  let t := 2^(86*q)
  let p := 2^(96*q)
  have pos : 0 < N := Nat.pow_pos (by decide)
  let : Nonempty X := ⟨⟨0,pos⟩⟩
  have room : 4*q ≤ Fintype.card X := by
    rw [Fintype.card_fin]
    exact (show 4*q ≤ 4*(q+1) by omega).trans ((s_le hq).trans
      (Nat.pow_le_pow_right (by decide) (by omega)))
  have iters : 2^(s+1)*t ≤ p := by
    unfold t p s
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨m,mp,E,ok,bad⟩ := no_unary (p:=p) (s:=s) le_rfl room
    (by rw [Fintype.card_fin]; exact space hq) iters (by rw [Fintype.card_fin]; exact catalog hq)
  exact ⟨m,mp,E,ok.2,ok.1,ok.1.bounds.1,ok.1.bounds.2,bad⟩

end
end PairWitness
end

section
namespace PairWitness
open Finset
open scoped Classical
noncomputable section
variable {I X : Type*} {d : ℕ}

lemma fires_mono (R : Finset X) (L : X → X → Finset X) {B A : Finset X} (sub : B ⊆ A) :
    fires R L B ⊆ fires R L A := by
  intro z hz
  rcases mem_union.mp hz with h|h
  · exact header L A h
  obtain ⟨x,hx,p⟩ := mem_biUnion.mp h
  obtain ⟨y,hy,q⟩ := mem_biUnion.mp p
  exact emit R ⟨x,sub hx,y,sub hy,q⟩

lemma two_support (R : Finset X) (L : X → X → Finset X) {B : Finset X} {z : X}
    (hz : z ∈ fires R L B) : ∃ A ⊆ B, A.card ≤ 2 ∧ z ∈ fires R L A := by
  rcases mem_union.mp hz with h|h
  · exact ⟨∅,empty_subset _,by simp,header L _ h⟩
  obtain ⟨x,hx,p⟩ := mem_biUnion.mp h
  obtain ⟨y,hy,q⟩ := mem_biUnion.mp p
  refine ⟨{x,y},?_,(card_insert_le _ _).trans (by simp),?_⟩
  · intro u hu
    rcases mem_insert.mp hu with rfl|eq
    · exact hx
    · rw [mem_singleton.mp eq]; exact hy
  exact emit R ⟨x,mem_insert_self _ _,y,mem_insert_of_mem (mem_singleton_self _),q⟩

variable [Fintype X] [Fintype I] (E : I → Finset X)

lemma primal_image : primal E = (univ.image E).vcDim := by
  have eq : traces (fun i x => x ∈ E i) id = univ.image E := by
    ext S
    have h (i : I) : (marks fun x => id x ∈ E i) = E i := by ext x; simp
    simp only [mem_traces,h,mem_image,mem_univ,true_and]
  unfold primal dim
  rw [eq]

private lemma dim_eval {Z : Type*} [Fintype Z] [DecidableEq Z] (R : X → Z → Prop) :
    dim R = (traces R id).vcDim :=
  congrArg (fun f : DecidableEq Z => @Finset.vcDim Z f (traces R id)) (Subsingleton.elim _ _)

lemma indexed_dual (h : primal E ≤ d) : dual E ≤ 2^(d+1)-1 := by
  let A := univ.image E
  let R (x : X) (S : Finset X) := S ∈ A ∧ x ∈ S
  have f (i : I) : E i ∈ A := mem_image.mpr ⟨i,mem_univ _,rfl⟩
  have rel : (fun x i => R (id x) (E i)) = fun x i => x ∈ E i := by
    funext x i
    simp only [id_eq,R,f,true_and]
  have eq : traces R id = A.dualFamily univ := by
    have h' (x : X) : (marks fun S => R x (id S)) = A.filter fun S => x ∈ S := by
      ext S
      simp [R]
    ext S
    simp only [mem_traces,h',mem_dualFamily,mem_univ,true_and]
  have t := dim_pull R id E
  rw [rel] at t
  apply t.trans
  rw [dim_eval,eq]
  rw [primal_image] at h
  exact vcDim_dualFamily_le _ _ h

theorem first_error [LinearOrder I] (hd : primal E ≤ d) :
    ∃ P : Finset X → Finset X, Monotone P ∧
      (∀ B z, z ∈ P B → ∃ A ⊆ B, A.card ≤ 2 ∧ z ∈ P A) ∧
      (∀ B, (P B).card ≤ 2^35*(d+1)*(2^(d+1))^2*(1+B.card^2)) ∧
      ∀ B i, Before E B i → ¬Meets B (E i) → ¬Meets (P B) (E i) → E i = ∅ := by
  cases isEmpty_or_nonempty X with
  | inl empty =>
    refine ⟨fun _ => ∅,fun _ _ _ => le_rfl,fun _ _ h => (notMem_empty _ h).elim,
      fun _ => by simp,fun _ i _ _ _ => ?_⟩
    exact not_nonempty_iff_eq_empty.mp (fun ⟨x,_⟩ => isEmptyElim x)
  | inr ok =>
    let J := {i : I // (E i).Nonempty}
    let F (i : J) := E i.val
    have d1 : primal F ≤ d :=
      (dim_pull (fun i x => x ∈ E i) (fun i : J => i.val) id).trans hd
    have d2 := indexed_dual F d1
    obtain ⟨R,L,hits,bound⟩ := quadratic F (fun i => i.property)
    refine ⟨fires R L,fun _ _ sub => fires_mono R L sub,fun _ _ => two_support R L,fun B => ?_,?_⟩
    · have p : 0 < 2^(d+1) := Nat.pow_pos (by decide)
      have t : dual F+1 ≤ 2^(d+1) := by omega
      exact (bound B).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.add_le_add_right d1 _)) (Nat.pow_le_pow_left t _)))
    intro B i before _ fail
    apply not_nonempty_iff_eq_empty.mp
    intro hi
    exact fail (hits B ⟨i,hi⟩ fun j hj => before j.val hj)

end
end PairWitness
end

section
namespace PairWitness.Tree
open Finset
open scoped Classical
noncomputable section

variable {X P : Type} [Fintype X] [Fintype P]

def cell (f : X → P) (i : P) := marks fun x => f x = i

omit [Fintype P] in
@[simp] lemma in_cell {f : X → P} {i : P} {x : X} : x ∈ cell f i ↔ f x = i := mem_marks

abbrev Digits (b : P → ℕ) := (i : P) → Fin (b i)
abbrev Child (b : P → ℕ) := Σ i : P, Fin (b i)

def split (p : X → P) (b : P → ℕ) (x : X × Digits b) : Child b :=
  ⟨p x.1,x.2 (p x.1)⟩

lemma digit_uniform (b : P → ℕ) (i : P) (a : Fin (b i)) :
    b i * (cell (fun d : Digits b => d i) a).card = Fintype.card (Digits b) := by
  let replace (t : Fin (b i)) (d : Digits b) : Digits b :=
    Function.update d i (Equiv.swap a t (d i))
  have inv (t : Fin (b i)) : Function.Involutive (replace t) := by
    intro d
    funext j
    by_cases e : j = i
    · subst j
      simp [replace,Equiv.swap_apply_self]
    · simp [replace,e]
  have eq (t : Fin (b i)) :
      qty (fun d : Digits b => d i = t) = qty (fun d : Digits b => d i = a) := by
    rw [← qty_equiv ((inv t).toPerm (replace t)) (fun d => d i = a)]
    apply qty_congr
    intro d
    change d i = t ↔ replace t d i = a
    simp only [replace,Function.update_self]
    exact ⟨fun e => by rw [e,Equiv.swap_apply_right],
      fun h => (Equiv.swap a t).injective (h.trans (Equiv.swap_apply_right a t).symm)⟩
  have h := qty_swap (fun t : Fin (b i) => fun d : Digits b => d i = t)
  have each (d : Digits b) : qty (fun t => d i = t) = 1 := by
    have e : marks (fun t => d i = t) = {d i} := by ext x; simp [eq_comm]
    rw [qty,e,card_singleton]
  simp only [eq,each,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,mul_one] at h
  exact h

lemma child_size (p : X → P) (b : P → ℕ) (j : Child b) :
    b j.1 * (cell (split p b) j).card = (cell p j.1).card*Fintype.card (Digits b) := by
  rcases j with ⟨i,a⟩
  have eq : cell (split p b) ⟨i,a⟩ = cell p i ×ˢ cell (fun d : Digits b => d i) a := by
    ext x
    rw [mem_product,in_cell,in_cell,in_cell]
    by_cases e : p x.1 = i
    · subst i
      simp [split]
    · exact iff_of_false (fun h => e (congrArg Sigma.fst h)) (fun h => e h.1)
  rw [eq,card_product,mul_left_comm,digit_uniform]

omit [Fintype X] [Fintype P] in
lemma full_split {p : X → P} (onto : Function.Surjective p) {b : P → ℕ}
    (pos : ∀ i, 0 < b i) : Function.Surjective (split p b) := by
  intro j
  rcases j with ⟨i,a⟩
  obtain ⟨x,ex⟩ := onto i
  subst i
  let base : Digits b := fun i => ⟨0,pos i⟩
  refine ⟨(x,Function.update base (p x) a),?_⟩
  simp [split]

abbrev orderChild (b : P → ℕ) : LinearOrder (Child b) :=
  LinearOrder.lift' (fun j => toLex ((Fintype.equivFin P j.1).val,j.2.val)) (by
    intro i j h
    have eq := toLex.injective h
    have a : i.1 = j.1 := (Fintype.equivFin P).injective (Fin.ext (congrArg Prod.fst eq))
    exact Sigma.ext a ((Fin.heq_ext_iff (congrArg b a)).mpr (congrArg Prod.snd eq)))

variable [Nonempty X]

theorem refine_cells (p : X → P) (onto : Function.Surjective p) (c : ℕ) (hc : 0 < c) :
    ∃ (D J : Type) (_ : Fintype D) (_ : Nonempty D) (_ : Fintype J) (_ : LinearOrder J)
      (f : X × D → J) (parent : J → P), Function.Surjective f ∧
      (∀ x, parent (f x) = p x.1) ∧
      (∀ j, c*(cell f j).card ≤ Fintype.card D) ∧
      (∀ i j, i < j → c*(cell f j).card ≤ (cell f i).card ∨
        (parent i = parent j ∧ (cell f j).card ≤ (cell f i).card)) := by
  let n := Fintype.card X
  let rank (i : P) := (Fintype.equivFin P i).val
  let b (i : P) := (c*n)^(rank i+1)
  have cn : 0 < c*n := Nat.mul_pos hc Fintype.card_pos
  have pos (i : P) : 0 < b i := Nat.pow_pos cn
  let D := Digits b
  let J := Child b
  let f := split p b
  let : LinearOrder J := orderChild b
  let : Nonempty D := ⟨fun i => ⟨0,pos i⟩⟩
  refine ⟨D,J,inferInstance,inferInstance,inferInstance,inferInstance,f,Sigma.fst,
    full_split onto pos,fun _ => rfl,?_,?_⟩
  · intro j
    have a : c*(cell p j.1).card ≤ b j.1 := by
      apply (Nat.mul_le_mul_left c (card_le_univ _)).trans
      exact (pow_one (c*n)).symm.le.trans (Nat.pow_le_pow_right cn (by omega))
    apply Nat.le_of_mul_le_mul_left _ (pos j.1)
    rw [mul_left_comm,child_size,← mul_assoc]
    exact Nat.mul_le_mul_right _ a
  · intro i j lt
    have ord : toLex (rank i.1,i.2.val) < toLex (rank j.1,j.2.val) := lt
    rcases Prod.Lex.toLex_lt_toLex.mp ord with earlier|same
    · left
      have gap : b i.1*(c*n) ≤ b j.1 := by
        unfold b
        rw [← pow_succ]
        exact Nat.pow_le_pow_right cn (Nat.succ_le_succ earlier)
      have lower : Fintype.card D ≤ b i.1*(cell f i).card := by
        obtain ⟨x,hx⟩ := onto i.1
        rw [child_size]
        exact Nat.le_mul_of_pos_left _ (card_pos.mpr ⟨x,in_cell.mpr hx⟩)
      apply Nat.le_of_mul_le_mul_left _ (pos i.1)
      apply le_trans _ lower
      apply Nat.le_of_mul_le_mul_right _ (show 0 < n from Fintype.card_pos)
      calc
        _ = (b i.1*(c*n))*(cell f j).card := by ring
        _ ≤ b j.1*(cell f j).card := Nat.mul_le_mul_right _ gap
        _ = (cell p j.1).card*Fintype.card D := child_size p b j
        _ ≤ Fintype.card D*n := by rw [mul_comm]; exact Nat.mul_le_mul_left _ (card_le_univ _)
    · right
      have e : i.1 = j.1 := (Fintype.equivFin P).injective (Fin.ext same.1)
      refine ⟨e,?_⟩
      apply Nat.le_of_mul_le_mul_left _ (pos j.1)
      rw [child_size,← e,child_size]

end
end PairWitness.Tree
end

section
namespace PairWitness.Tree
open Finset
open scoped Classical
noncomputable section

variable {X D I P J : Type} {c r : ℕ}

def Feeds (w : X → X → ℕ) (U V : Finset X) := ∀ x ∈ U, 1 ≤ ∑ y ∈ V, w x y

def Serves [LinearOrder I] (E : I → Finset X) (w : X → X → ℕ) :=
  ∀ i, (∃ a, a < i) → ∃ j < i, Feeds w (E j) (E i)

def fee (p : X → P) (c r : ℕ) (x y : X) :=
  r + if p x = p y then 0 else c

def extra (f : X → J) (par : J → P) (c : ℕ) (x y : X) :=
  1 + if par (f x) = par (f y) ∧ f x ≠ f y then c else 0

lemma fee_step (f : X → J) (par : J → P) (x y : X) :
    fee f c (r+1) x y = fee (par ∘ f) c r x y + extra f par c x y := by
  by_cases h : f x = f y
  · simp [fee,extra,h]
  by_cases k : par (f x) = par (f y) <;> simp [fee,extra,h,k] <;> omega

variable [Fintype X] [Fintype D]

def bill (w : X → X → ℕ) (p : X → P) (c r : ℕ) :=
  ∑ y, ∑ x, fee p c r x y*w x y

def Costly [LinearOrder I] (E : I → Finset X) (p : X → P) (c r : ℕ) : Prop :=
  ∀ w, Serves E w → c*r*Fintype.card X ≤ bill w p c r

def slice (w : X × D → X × D → ℕ) (d : D) (x y : X) := ∑ v, w (x,d) (y,v)

lemma split_bill (w : X × D → X × D → ℕ) (p : X → P) :
    bill w (fun x => p x.1) c r = ∑ d, bill (slice w d) p c r := by
  unfold bill slice
  rw [sum_comm,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [sum_comm]
  rfl

lemma new_fee (w : X → X → ℕ) (U V : Finset X) (pay : X → X → ℕ)
    (funds : Feeds w U V) (z : ℕ) (high : ∀ x ∈ U, ∀ y ∈ V, z ≤ pay x y) :
    z*U.card ≤ ∑ y ∈ V, ∑ x, pay x y*w x y := by
  rw [sum_comm]
  apply le_trans _ (sum_le_sum_of_subset (subset_univ U))
  calc
    _ = ∑ _ ∈ U, z := by simp [mul_comm]
    _ ≤ _ := by
      apply sum_le_sum
      intro x hx
      apply le_trans (Nat.le_mul_of_pos_right z (funds x hx))
      rw [mul_sum]
      exact sum_le_sum fun y hy => Nat.mul_le_mul_right _ (high x hx y hy)

lemma charged (w : X → X → ℕ) (U : Finset X) (f : X → J) (par : J → P) (j : J)
    (funds : Feeds w U (cell f j))
    (kind : c*(cell f j).card ≤ U.card ∨
      ((cell f j).card ≤ U.card ∧ ∀ x ∈ U, par (f x) = par j ∧ f x ≠ j)) :
    c*(cell f j).card ≤ ∑ y ∈ cell f j, ∑ x, extra f par c x y*w x y := by
  rcases kind with large|⟨same,close⟩
  · apply le_trans _ (new_fee w U _ _ funds 1 ?_)
    · rw [one_mul]; exact large
    · intro x _ y _
      unfold extra
      omega
  · apply (Nat.mul_le_mul_left _ same).trans
    apply new_fee w U _ _ funds c
    intro x hx y hy
    have rel := close x hx
    have eq := in_cell.mp hy
    simp [extra,eq,rel.1,rel.2]

lemma add_cost [Fintype J] (w : X → X → ℕ) (f : X → J) (par : J → P)
    (covered : ∀ j, c*(cell f j).card ≤ ∑ y ∈ cell f j, ∑ x, extra f par c x y*w x y) :
    bill w (par ∘ f) c r + c*Fintype.card X ≤ bill w f c (r+1) := by
  have eq (v : X → ℕ) : ∑ j, ∑ y ∈ cell f j, v y = ∑ y, v y := by
    have aux (j : J) : cell f j = univ.filter fun y => f y = j := by ext y; simp
    simp_rw [aux]
    exact sum_fiberwise _ _ _
  have u : ∑ j, (cell f j).card = Fintype.card X := by
    simpa using eq (fun _ => 1)
  have b := sum_le_sum (s:=univ) (fun j _ => covered j)
  rw [← mul_sum,u,eq] at b
  unfold bill
  simp only [fee_step f par,add_mul,sum_add_distrib]
  exact Nat.add_le_add_left b _

end
end PairWitness.Tree
end

section
namespace PairWitness.Tree
open Finset
open scoped Classical
noncomputable section
variable {X I P D J : Type} {r c : ℕ}

def Nested (E : I → Finset X) :=
  ∀ i j, Meets (E i) (E j) → E i ⊆ E j ∨ E j ⊆ E i

def Stable (E : I → Finset X) (p : X → P) :=
  ∀ i x y, p x = p y → x ∈ E i → y ∈ E i

variable [Fintype X] [Fintype D] (E : I → Finset X) (f : X × D → J)

def adjoin (u : I ⊕ₗ J) : Finset (X × D) :=
  (ofLex u).elim (fun i => E i ×ˢ univ) (cell f)

@[simp] lemma old (i : I) : adjoin E f (toLex (.inl i)) = E i ×ˢ univ := rfl
@[simp] lemma new (j : J) : adjoin E f (toLex (.inr j)) = cell f j := rfl

lemma inhabited [Nonempty D] (inh : ∀ i, (E i).Nonempty) (onto : Function.Surjective f) :
    ∀ u, (adjoin E f u).Nonempty := by
  intro u
  obtain ⟨i|j,rfl⟩ := toLex.surjective u
  · obtain ⟨x,hx⟩ := inh i
    obtain ⟨d⟩ := (inferInstance : Nonempty D)
    exact ⟨(x,d),mem_product.mpr ⟨hx,mem_univ _⟩⟩
  obtain ⟨x,hx⟩ := onto j
  exact ⟨x,in_cell.mpr hx⟩

variable (p : X → P) (par : J → P)
    (lifted : ∀ x, par (f x) = p x.1)

include lifted in
lemma stable_next (ok : Stable E p) : Stable (adjoin E f) f := by
  intro u x y eq hx
  obtain ⟨i|j,rfl⟩ := toLex.surjective u
  · have e : p x.1 = p y.1 := by rw [← lifted x,← lifted y,eq]
    exact mem_product.mpr ⟨ok i _ _ e (mem_product.mp hx).1,mem_univ _⟩
  exact in_cell.mpr (eq.symm.trans (in_cell.mp hx))

include lifted in
lemma nest_next (ok : Stable E p) (nest : Nested E) : Nested (adjoin E f) := by
  have ext (i : I) (j : J) (x : X × D) (xi : x ∈ E i ×ˢ univ) (xj : x ∈ cell f j) :
      cell f j ⊆ E i ×ˢ univ := by
    intro y hy
    have eq : p x.1 = p y.1 := by rw [← lifted x,← lifted y,in_cell.mp xj,in_cell.mp hy]
    exact mem_product.mpr ⟨ok i _ _ eq (mem_product.mp xi).1,mem_univ _⟩
  rintro u v ⟨x,hx,hy⟩
  obtain ⟨i|i,rfl⟩ := toLex.surjective u <;> obtain ⟨j|j,rfl⟩ := toLex.surjective v
  · rcases nest i j ⟨x.1,(mem_product.mp hx).1,(mem_product.mp hy).1⟩ with ij|ji
    · exact Or.inl (fun _ h => mem_product.mpr ⟨ij (mem_product.mp h).1,mem_univ _⟩)
    exact Or.inr (fun _ h => mem_product.mpr ⟨ji (mem_product.mp h).1,mem_univ _⟩)
  · exact Or.inr (ext i j x hx hy)
  · exact Or.inl (ext j i x hy hx)
  · have eq : i = j := (in_cell.mp hx).symm.trans (in_cell.mp hy)
    rw [eq]
    exact .inl fun _ h => h

variable [LinearOrder I] [LinearOrder J]

lemma serves_old (w : X × D → X × D → ℕ) (use : Serves (adjoin E f) w) (d : D) :
    Serves E (slice w d) := by
  rintro i ⟨a,lt⟩
  obtain ⟨v,le,hit⟩ := use (toLex (.inl i))
    ⟨toLex (.inl a),Sum.Lex.inl_lt_inl_iff.mpr lt⟩
  obtain ⟨j|j,rfl⟩ := toLex.surjective v
  · refine ⟨j,Sum.Lex.inl_lt_inl_iff.mp le,fun x hx => ?_⟩
    have z := hit (x,d) (mem_product.mpr ⟨hx,mem_univ _⟩)
    rw [old,sum_product] at z
    exact z
  exact (Sum.Lex.not_inr_lt_inl le).elim

lemma serves_new [Nonempty I] (inh : ∀ i, (E i).Nonempty)
    (small : ∀ j, c*(cell f j).card ≤ Fintype.card D)
    (gap : ∀ i j, i < j → c*(cell f j).card ≤ (cell f i).card ∨
      (par i = par j ∧ (cell f j).card ≤ (cell f i).card))
    (w : X × D → X × D → ℕ) (use : Serves (adjoin E f) w) (j : J) :
    c*(cell f j).card ≤ ∑ y ∈ cell f j, ∑ x, extra f par c x y*w x y := by
  obtain ⟨a⟩ := (inferInstance : Nonempty I)
  obtain ⟨v,lt,hit⟩ := use (toLex (.inr j)) ⟨toLex (.inl a),Sum.Lex.inl_lt_inr _ _⟩
  apply charged w _ f par j hit
  obtain ⟨i|i,rfl⟩ := toLex.surjective v
  · left
    rw [old,card_product,card_univ]
    exact (small j).trans (Nat.le_mul_of_pos_left _ (card_pos.mpr (inh i)))
  rw [new]
  have earlier := Sum.Lex.inr_lt_inr_iff.mp lt
  rcases gap i j earlier with big|⟨eq,le⟩
  · exact .inl big
  exact .inr ⟨le,fun x hx => by rw [in_cell.mp hx]; exact ⟨eq,earlier.ne⟩⟩

include lifted in
theorem cost_next [Nonempty I] [Fintype J] (inh : ∀ i, (E i).Nonempty)
    (small : ∀ j, c*(cell f j).card ≤ Fintype.card D)
    (gap : ∀ i j, i < j → c*(cell f j).card ≤ (cell f i).card ∨
      (par i = par j ∧ (cell f j).card ≤ (cell f i).card))
    (prior : Costly E p c r) : Costly (adjoin E f) f c (r+1) := by
  intro w hit
  have charge := add_cost (r:=r) w f par (serves_new E f par inh small gap w hit)
  have before := sum_le_sum (s:=univ) (fun d _ => prior _ (serves_old E f w hit d))
  rw [← split_bill,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at before
  have eq : par ∘ f = fun x => p x.1 := funext lifted
  rw [eq] at charge
  apply le_trans _ charge
  apply le_trans _ (Nat.add_le_add_right before _)
  rw [Fintype.card_prod]
  exact le_of_eq (by ring)

end
end PairWitness.Tree
end

section
namespace PairWitness.Tree
open Finset
open scoped Classical
noncomputable section

theorem grow_tree (c : ℕ) (hc : 0 < c) (r : ℕ) :
    ∃ (X I P : Type) (_ : Fintype X) (_ : Nonempty X) (_ : Fintype I)
      (_ : Nonempty I) (_ : LinearOrder I) (_ : Fintype P) (E : I → Finset X) (p : X → P),
      (∀ i, (E i).Nonempty) ∧ Function.Surjective p ∧ Stable E p ∧
      Nested E ∧ Costly E p c r := by
  induction r with
  | zero =>
    refine ⟨Unit,Unit,Unit,inferInstance,inferInstance,inferInstance,inferInstance,
      inferInstance,inferInstance,fun _ => univ,id,fun _ => univ_nonempty,Function.surjective_id,
      fun _ _ _ _ _ => mem_univ _,fun _ _ _ => Or.inl (fun _ h => h),?_⟩
    intro _ _
    simp
  | succ r ih =>
    obtain ⟨X,I,P,_,_,_,_,_,_,E,p,inh,onto,flat,nest,bill⟩ := ih
    obtain ⟨D,J,_,_,_,_,f,par,all,lift,small,gap⟩ := refine_cells p onto c hc
    refine ⟨X × D,I ⊕ₗ J,J,inferInstance,inferInstance,inferInstance,inferInstance,
      inferInstance,inferInstance,adjoin E f,f,inhabited E f inh all,all,?_,?_,?_⟩
    · exact stable_next E f p par lift flat
    · exact nest_next E f p par lift flat nest
    exact cost_next E f p par lift inh small gap bill

variable {X I P : Type} [Fintype X] [Fintype I] (E : I → Finset X)

lemma dual_one (nest : Nested E) : dual E ≤ 1 := by
  unfold dual dim vcDim
  apply Finset.sup_le_iff.mpr
  intro A ha
  by_contra! big
  have sh := mem_shatterer.mp ha
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp big
  obtain ⟨U,hu,sub⟩ := sh.exists_superset
  obtain ⟨x,rfl⟩ := mem_traces.mp hu
  have xi := mem_marks.mp (sub hi)
  have xj := mem_marks.mp (sub hj)
  have anti (k l : I) (hk : k ∈ A) (hl : l ∈ A) (kl : k ≠ l) : ¬ E k ⊆ E l := by
    intro inside
    obtain ⟨B,hb,eq⟩ := sh.exists_inter_eq_singleton hk
    obtain ⟨y,rfl⟩ := mem_traces.mp hb
    have h : y ∈ E k := by
      have t : k ∈ A ∩ marks (fun i => y ∈ E (id i)) := by rw [eq]; simp
      have u := mem_marks.mp (mem_inter.mp t).2
      exact u
    have z : l ∈ A ∩ marks (fun i => y ∈ E (id i)) := mem_inter.mpr ⟨hl,mem_marks.mpr (inside h)⟩
    rw [eq] at z
    exact kl (mem_singleton.mp z).symm
  exact (nest i j ⟨x,xi,xj⟩).elim (anti i j hi hj ne) (anti j i hj hi ne.symm)

lemma primal_two (nest : Nested E) : primal E ≤ 2 := by
  rw [primal_image]
  unfold vcDim
  apply Finset.sup_le_iff.mpr
  intro A ha
  by_contra! big
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := two_lt_card.mp big
  have sh := mem_shatterer.mp ha
  have prep (v : X) (hv : v ∈ A) :
      ∃ i, x ∈ E i ∧ v ∈ E i ∧ ∀ u ∈ A, u ∈ E i → u = x ∨ u = v := by
    have pair : ({x,v} : Finset X) ⊆ A := by
      intro t ht
      rcases mem_insert.mp ht with rfl|p
      · exact hx
      rw [mem_singleton.mp p]; exact hv
    obtain ⟨B,hb,eq⟩ := sh pair
    obtain ⟨i,_,rfl⟩ := mem_image.mp hb
    have xok : x ∈ A ∩ E i := by rw [eq]; simp
    have vok : v ∈ A ∩ E i := by rw [eq]; simp
    refine ⟨i,(mem_inter.mp xok).2,(mem_inter.mp vok).2,fun u hu h => ?_⟩
    have z := mem_inter.mpr ⟨hu,h⟩
    rw [eq] at z
    simpa using z
  obtain ⟨i,xi,yi,onlyi⟩ := prep y hy
  obtain ⟨j,xj,zj,onlyj⟩ := prep z hz
  rcases nest i j ⟨x,xi,xj⟩ with ij|ji
  · exact (onlyj y hy (ij yi)).elim xy.symm yz
  exact (onlyi z hz (ji zj)).elim xz.symm yz.symm

def arrows (R : Finset X) (F : X → Finset X) (x y : X) : ℕ :=
  if y ∈ R ∪ G F x then 1 else 0

lemma total_fee {c r q : ℕ} (p : X → P) (R : Finset X) (F : X → Finset X)
    (hr : R.card ≤ q) (hf : ∀ x, (F x).card ≤ q) :
    bill (arrows R F) p c r ≤ Fintype.card X*((r+c)*(2*q+1)) := by
  unfold bill
  rw [sum_comm]
  have cost (x y : X) : fee p c r x y ≤ r+c := by
    unfold fee
    split <;> omega
  calc
    _ ≤ ∑ x : X, (r+c)*(2*q+1) := by
      apply sum_le_sum
      intro x _
      apply (sum_le_sum (fun y _ => Nat.mul_le_mul_right _ (cost x y))).trans
      rw [← mul_sum]
      apply Nat.mul_le_mul_left
      have eq : ∑ y, arrows R F x y = (R ∪ G F x).card := by
        unfold arrows
        rw [← card_filter]
        congr 1
        ext y
        simp
      rw [eq]
      have sz := (card_union_le R (G F x)).trans
        (Nat.add_le_add hr ((card_insert_le _ _).trans (Nat.add_le_add_right (hf x) 1)))
      exact sz.trans (by omega)
    _ = _ := by simp

variable [LinearOrder I]

lemma arrows_serve
    (R : Finset X) (F : X → Finset X) (ok : Correct E R F) :
    Serves E (arrows R F) := by
  rintro i ⟨a,ai⟩
  have h := (unary_iff _ _ _).mp ok
  have use (j : I) (hit : ∀ x ∈ E j, Meets (R ∪ G F x) (E i)) :
      Feeds (arrows R F) (E j) (E i) := by
    intro x hx
    obtain ⟨y,hy,hi⟩ := hit x hx
    have one : arrows R F x y = 1 := by simp [arrows,hy]
    exact one.ge.trans (single_le_sum (fun _ _ => Nat.zero_le _) hi)
  by_cases meet : Meets R (E i)
  · obtain ⟨y,hy,hi⟩ := meet
    exact ⟨a,ai,use a fun x _ => ⟨y,mem_union_left _ hy,hi⟩⟩
  have earlier : ∃ j < i, ∀ x ∈ E j, Meets (G F x) (E i) := by
    by_contra! no
    exact h ⟨i,meet,no⟩
  obtain ⟨j,lt,send⟩ := earlier
  refine ⟨j,lt,use j ?_⟩
  intro x hx
  obtain ⟨y,hy,hi⟩ := send x hx
  exact ⟨y,mem_union_right _ hy,hi⟩

theorem dual_one_hard (q : ℕ) :
    ∃ (Y J : Type) (_ : Fintype Y) (_ : Fintype J) (_ : LinearOrder J) (A : J → Finset Y),
      (∀ i, (A i).Nonempty) ∧ Nested A ∧ primal A ≤ 2 ∧ dual A ≤ 1 ∧
      ∀ R F, R.card ≤ q → (∀ x, (F x).card ≤ q) → ¬Correct A R F := by
  let c := 4*q+3
  obtain ⟨Y,J,Q,_,ne,_,_,_,_,A,p,inh,_,_,nest,hard⟩ := grow_tree c (by unfold c; omega) c
  refine ⟨Y,J,inferInstance,inferInstance,inferInstance,A,inh,nest,primal_two A nest,dual_one A nest,?_⟩
  intro R F hr hf yes
  have pay := hard _ (arrows_serve A R F yes)
  have high := pay.trans (total_fee p R F hr hf)
  rw [mul_comm (Fintype.card Y)] at high
  have impossible := Nat.le_of_mul_le_mul_right high Fintype.card_pos
  unfold c at impossible
  nlinarith only [impossible,Nat.zero_le q]

end
end PairWitness.Tree
end

section
namespace PiecewiseHit
open Finset PairWitness SmallWitness
open scoped Classical
noncomputable section

open ThresholdWitness PairWitness.Tree

variable {X A B : Type} (E : B → A → Finset X)
variable [Fintype B] {p q h T l j w : ℕ}

lemma layer_bound (lam : ∀ i, Nested (E i)) :
    antichain_bound E (Fintype.card B) := by
  intro W src anti x
  let U := W.filter fun S => x ∈ S
  choose f a eq using fun S : ↥U => src S.val (mem_filter.mp S.property).1
  have inj : Function.Injective f := by
    intro S V same
    have y1 : x ∈ E (f S) (a S) := by rw [eq]; exact (mem_filter.mp S.property).2
    have y2 : x ∈ E (f S) (a V) := by rw [same,eq]; exact (mem_filter.mp V.property).2
    have pair := lam (f S) (a S) (a V) ⟨x,y1,y2⟩
    rw [eq,same,eq] at pair
    have s := (mem_filter.mp S.property).1
    have v := (mem_filter.mp V.property).1
    exact Subtype.ext (pair.elim (anti _ s _ v) fun sub => (anti _ v _ s sub).symm)
  exact (Fintype.card_coe U).ge.trans (Fintype.card_le_of_injective f inj)

def gather (a : A) := univ.biUnion fun i => E i a

lemma assembled : from_parts E (gather E) := by
  intro a x
  simp [gather]

variable [Fintype X] [Nonempty X] [Nonempty B] {F : A → Finset X}

theorem with_parts (built : from_parts E F) (depth : antichain_bound E h)
    (non : ∀ a, (F a).Nonempty) (pq : HasPQ F p q) (hq : 0 < q)
    (slots : (q-1)*(p-1) < j) (hl : 1 < l)
    (few : Forward (fun x a => x ∈ F a) q l q T)
    (gap : 2*T*Nat.choose (j+w) q < (w+1)*l^q) :
    Hit F (Fintype.card B*(2*(4*(q*l)))*h) := by
  have wt := hard_many _ few hq hl gap (on_positions F non pq hq slots)
  have eq : (fun a x => x ∈ missesOf (fun x a => x ∈ F a) a) =
      (fun a x => x ∈ F a) := by funext a x; simp [missesOf]
  rw [eq] at wt
  exact to_points E built depth wt

theorem layer_upper (lam : ∀ i, Nested (E i))
    (non : ∀ a, (gather E a).Nonempty) (pq : HasPQ (gather E) p q) (hq : 0 < q)
    (slots : (q-1)*(p-1) < j) (hl : 1 < l)
    (few : Forward (fun x a => x ∈ gather E a) q l q T)
    (gap : 2*T*Nat.choose (j+w) q < (w+1)*l^q) :
    Hit (gather E) (Fintype.card B*(2*(4*(q*l)))*Fintype.card B) :=
  with_parts E (assembled E) (layer_bound E lam) non pq hq slots hl few gap

end
end PiecewiseHit
end

section
namespace PiecewiseHit
open Finset PairWitness SmallWitness
open scoped Classical
noncomputable section

variable {X A B D U W : Type} (E : B → A → Finset X)
variable (test : D → U → B → A → X → Prop)

def chain_reads := ∀ i x y,
  (∀ u b a, test i u b a x → test i u b a y) ∨
  (∀ u b a, test i u b a y → test i u b a x)

def determined :=
  ∀ b a x y, (∀ i u, test i u b a x ↔ test i u b a y) → (x ∈ E b a ↔ y ∈ E b a)

variable [Fintype B] [Fintype U] [Fintype W] (z : W → A)

def flags (x : X) (i : D) := marks fun t : U × B × W => test i t.1 t.2.1 (z t.2.2) x

def level (x : X) (i : D) : Fin (Fintype.card U*(Fintype.card B*Fintype.card W)+1) :=
  ⟨(flags test z x i).card,Nat.lt_succ_of_le ((card_le_univ _).trans_eq (by
    rw [Fintype.card_prod,Fintype.card_prod]))⟩

lemma same_flags (chain : chain_reads test) {x y : X}
    (eq : level test z x = level test z y) (i : D) :
    flags test z x i = flags test z y i := by
  have sz : (flags test z x i).card = (flags test z y i).card := congrArg Fin.val (congrFun eq i)
  have cmp (a b : X) (ord : ∀ u j v, test i u j v a → test i u j v b) :
      flags test z a i ⊆ flags test z b i := by
    intro t ht
    simp only [flags,mem_marks] at ht ⊢
    exact ord _ _ _ ht
  rcases chain i x y with h|h
  · exact eq_of_subset_of_card_le (cmp _ _ h) sz.ge
  exact (eq_of_subset_of_card_le (cmp _ _ h) sz.le).symm

lemma recognized (chain : chain_reads test) (read : determined E test) {x y : X}
    (eq : level test z x = level test z y) (w : W) :
    x ∈ gather E (z w) ↔ y ∈ gather E (z w) := by
  rw [assembled,assembled]
  apply exists_congr
  intro b
  apply read
  intro i u
  have p := congrArg (fun S => (u,b,w) ∈ S) (same_flags test z chain eq i)
  simpa only [flags,mem_marks,eq_iff_iff] using p

variable [Fintype D] [Fintype X]

theorem trace_bound (chain : chain_reads test) (read : determined E test) :
    (traces (fun x a => x ∈ gather E a) z).card ≤
      (Fintype.card U*(Fintype.card B*Fintype.card W)+1)^Fintype.card D := by
  let T := traces (fun x a => x ∈ gather E a) z
  choose x src using fun S : ↥T => mem_traces.mp S.property
  have inj : Function.Injective (fun S => level test z (x S)) := by
    intro S V eq
    apply Subtype.ext
    rw [← src S,← src V]
    ext w
    simp only [mem_marks]
    exact recognized E test z chain read eq w
  have cmp := Fintype.card_le_of_injective _ inj
  rwa [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] at cmp

end
end PiecewiseHit
end

section
namespace PiecewiseHit
open Finset PairWitness SmallWitness
open scoped Classical
noncomputable section

open ThresholdWitness PairWitness.Tree
variable {X A B D U : Type} (E : B → A → Finset X)
variable {p q j w l : ℕ} [Fintype X] [Nonempty X] [Fintype B] [Nonempty B]
variable [Fintype D]

def ceiling (q l b : ℕ) := b*(2*(4*(q*l)))*b

theorem by_tests [Fintype U] (test : D → U → B → A → X → Prop)
    (lam : ∀ i, Nested (E i)) (chain : chain_reads test) (read : determined E test)
    (non : ∀ a, (gather E a).Nonempty) (pq : HasPQ (gather E) p q)
    (hq : 0 < q) (slots : (q-1)*(p-1) < j) (hl : 1 < l)
    (gap : 2*(Fintype.card U*(Fintype.card B*(q*l))+1)^Fintype.card D *
      Nat.choose (j+w) q < (w+1)*l^q) :
    Hit (gather E) (ceiling q l (Fintype.card B)) := by
  apply layer_upper E lam non pq hq slots hl _ gap
  intro z
  apply le_trans (basis_le _ _)
  have cmp := trace_bound E test z chain read
  rwa [Fintype.card_prod,Fintype.card_fin,Fintype.card_option,Fintype.card_fin,
    Nat.sub_add_cancel (show 1 ≤ l by omega)] at cmp

variable {L : Type*} [LinearOrder L]

def rectangular (coord : D → X → L) (lo hi : D → B → A → L) :=
  ∀ i a x, x ∈ E i a ↔ ∀ t, lo t i a ≤ coord t x ∧ coord t x ≤ hi t i a

def tests (coord : D → X → L) (lo hi : D → B → A → L)
    (t : D) (u : Bool) (i : B) (a : A) (x : X) :=
  if u then lo t i a ≤ coord t x else hi t i a < coord t x

theorem axis (coord : D → X → L) (lo hi : D → B → A → L)
    (shape : rectangular E coord lo hi) (lam : ∀ i, Nested (E i))
    (non : ∀ a, (gather E a).Nonempty) (pq : HasPQ (gather E) p q)
    (hq : 0 < q) (slots : (q-1)*(p-1) < j) (hl : 1 < l)
    (gap : 2*(2*(Fintype.card B*(q*l))+1)^Fintype.card D *
      Nat.choose (j+w) q < (w+1)*l^q) :
    Hit (gather E) (ceiling q l (Fintype.card B)) := by
  apply by_tests E (tests coord lo hi) lam _ _ non pq hq slots hl (w:=w)
  · rwa [Fintype.card_bool]
  · intro t x y
    have cmp (a b : X) (lt : coord t a ≤ coord t b) :
        ∀ u i z, tests coord lo hi t u i z a → tests coord lo hi t u i z b := by
      intro u i z
      cases u
      · exact fun h => lt_of_lt_of_le h lt
      exact fun h => le_trans h lt
    exact (le_total (coord t x) (coord t y)).imp (cmp _ _) (cmp _ _)
  intro i a x y eq
  rw [shape,shape]
  apply forall_congr'
  intro t
  have low : lo t i a ≤ coord t x ↔ lo t i a ≤ coord t y := eq t true
  have high : hi t i a < coord t x ↔ hi t i a < coord t y := eq t false
  exact and_congr low (by simpa only [not_lt] using not_congr high)

end
end PiecewiseHit
end

section
namespace WordBoxes
open Finset PairWitness SmallWitness
open scoped Classical
noncomputable section

open PiecewiseHit PairWitness.Tree

variable {d s m : ℕ} {B : Type} [LinearOrder B] [BoundedOrder B]

def padded (p : Fin m → B) (l : ℕ) (a : B) (i : Fin m) :=
  if i.val < l then p i else a

theorem interval (p x : Fin m → B) (l : ℕ) :
    (∀ i : Fin m, i.val < l → x i = p i) ↔
      toLex (padded p l ⊥) ≤ toLex x ∧ toLex x ≤ toLex (padded p l ⊤) := by
  constructor
  · intro h
    constructor
    · apply Pi.toLex_monotone
      intro i
      by_cases hi : i.val < l
      · simp [padded,hi,h i hi]
      simp [padded,hi]
    apply Pi.toLex_monotone
    intro i
    by_cases hi : i.val < l
    · simp [padded,hi,h i hi]
    simp [padded,hi]
  rintro ⟨low,high⟩ i hi
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have eq (a : B) (j : Fin m) (lt : j < i) : x j = padded p l a j := by
      have hj := lt_trans (show j.val < i.val from lt) hi
      simpa [padded,hj] using ih j lt hj
    have a := Pi.apply_le_of_toLex high (eq ⊤)
    have b := Pi.apply_le_of_toLex low (i:=i) (fun j lt => (eq ⊥ j lt).symm)
    simp [padded,hi] at a b
    exact le_antisymm a b

variable [Fintype B] [Nonempty B] {c : Color d s}

def part (c : Color d s) (v : Role d s) (x : Word d s B) :=
  marks fun y => wordAt c y v = x

omit [LinearOrder B] [BoundedOrder B] in
lemma one_layer (v : Role d s) : Nested (part (B:=B) c v) := by
  rintro a b ⟨y,ha,hb⟩
  simp only [part,mem_marks] at ha hb
  rw [← ha,← hb]
  exact .inl (Subset.refl _)

omit [LinearOrder B] [BoundedOrder B] in
lemma of_parts (c : Color d s) : gather (part (B:=B) c) = boxes c := by
  funext x
  ext y
  rw [assembled]
  simp [part,boxes]

def coordinate (i : Fin d) (y : Point d s B) := toLex (fun j => y (i,j))
def endpoint (c : Color d s) (a : B) (i : Fin d) (v : Role d s) (x : Word d s B) :=
  toLex (padded (fun j => x (c (i,j))) (lengths v i) a)

theorem shape (good : faithful c) :
    rectangular (part (B:=B) c) coordinate (endpoint c ⊥) (endpoint c ⊤) := by
  intro v x y
  simp only [part,mem_marks,cell good,coordinate,endpoint,← interval]
  constructor
  · intro h i j hj
    exact h (i,j) ((in_tiles _ _).mpr hj)
  rintro h ⟨i,j⟩ hz
  exact h i j ((in_tiles _ _).mp hz)

theorem closed_family {p : ℕ} (hd : 0 < d) (hs : 0 < s)
    (big : threshold d s (Fintype.card B) < p) :
    ∃ c : Color d s,
      rectangular (part (B:=B) c) coordinate (endpoint c ⊥) (endpoint c ⊤) ∧
      (∀ v, Nested (part (B:=B) c v)) ∧
      (∀ x, (gather (part (B:=B) c) x).Nonempty) ∧
      ThresholdWitness.HasPQ (gather (part (B:=B) c)) p (d+s) ∧
      (∀ y, qty (fun x => y ∈ gather (part (B:=B) c) x) ≤ d+s) ∧
      ∀ m, Hit (gather (part (B:=B) c)) m → Fintype.card B^len d s ≤ m*(d+s) := by
  obtain ⟨c,ok,non,pq,mult,lb⟩ := example_family hd hs big
  refine ⟨c,shape ok,one_layer,?_⟩
  rw [of_parts]
  exact ⟨non,pq,mult,lb⟩

end
end WordBoxes
end

section
namespace MultipleSamples
open Finset PairWitness ThinContainers
open scoped Classical
noncomputable section

variable {d t j : ℕ} {ρ : ℝ}

abbrev Shape (d t : ℕ) := ↥((univ : Finset (Fin d)).finsuppAntidiag t)

def number (d t : ℕ) := (d+t-1).choose t

theorem shape_size : Fintype.card (Shape d t) = number d t := by
  rw [Fintype.card_coe,card_finsuppAntidiag_nat_eq_choose,card_fin]
  rfl

lemma shape_pos (hd : 0 < d) : 0 < number d t := Nat.choose_pos (by omega)

abbrev Cell (d t : ℕ) := Fin d × Fin t

def profile (s : Shape d t) := WordBoxes.first (fun i => s.val i) t

lemma total (s : Shape d t) : ∑ i, s.val i = t := (mem_finsuppAntidiag.mp s.property).1

lemma length_le (s : Shape d t) (i : Fin d) : s.val i ≤ t :=
  (single_le_sum (f:=fun j => s.val j) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans (total s).le

lemma fixed (s : Shape d t) : (profile s).card = t := by
  rw [profile,WordBoxes.first_count _ (length_le s),total]

lemma member {s : Shape d t} {i : Fin d} {a : Fin t} :
    (i,a) ∈ profile s ↔ a.val < s.val i := mem_marks

lemma ordered {s h : Shape d t} (sub : profile s ⊆ profile h) (i : Fin d) :
    s.val i ≤ h.val i := by
  by_contra! lt
  let u : Fin t := ⟨h.val i,lt_of_lt_of_le lt (length_le s i)⟩
  have bad := member.mp (sub (member.mpr (show u.val < s.val i from lt)))
  exact lt_irrefl _ bad

theorem profile_injective : Function.Injective (profile (d:=d) (t:=t)) := by
  intro s h eq
  apply Subtype.ext
  exact Finsupp.ext (fun i => le_antisymm (ordered eq.le i) (ordered eq.ge i))

abbrev Tile (d t : ℕ) (B : Type) := Entry (profile (d:=d) (t:=t)) B
abbrev Site (d t : ℕ) (B : Type) := Cell d t → B

variable (B : Type) [Fintype B] [Nonempty B]

theorem prefix_design (hd : 0 < d)
    (fine : 1 ≤ tolerance j (level j) ρ * (Fintype.card B:ℝ)) :
    Design (read (B:=B) (profile (d:=d) (t:=t))) (Fintype.card B^t) (number d t)
      (Fintype.card B^(d*t-t)) j ρ := by
  have sz : Fintype.card (Cell d t) = d*t := by simp [Cell]
  have room : t ≤ Fintype.card (Cell d t) := by rw [sz]; exact Nat.le_mul_of_pos_left _ hd
  have design := coordinate_design (profile (d:=d) (t:=t)) B (j:=j) (ρ:=ρ) room fixed
    (distinct _ fixed profile_injective) (by rw [pow_one]; exact fine)
  simpa only [shape_size,sz] using design

theorem tile_pos (hd : 0 < d) : Nonempty (Tile d t B) := by
  apply Fintype.card_pos_iff.mp
  unfold Tile
  rw [entries _ B fixed,shape_size]
  exact Nat.mul_pos (Nat.pow_pos Fintype.card_pos) (shape_pos hd)

end
end MultipleSamples
end

section
namespace MultipleSamples
open Finset PairWitness ThinContainers
open scoped Classical
noncomputable section

variable {t v p A B H x y N T : ℕ}

def slow (p : ℕ) := Nat.log 2 p / (Nat.log 2 (Nat.log 2 p) + 1)

lemma between_costs (f : ℕ → ℕ) (low : ∀ x, T ≤ x → x ≤ f x) (base : f T ≤ N) :
    ∃ t, T ≤ t ∧ f t ≤ N ∧ N < f (t+1) := by
  let P (t : ℕ) := f t ≤ N
  let r := Nat.findGreatest P N
  have small : T ≤ N := (low T le_rfl).trans base
  have fit : P T := base
  have le : T ≤ r := Nat.le_findGreatest small fit
  refine ⟨r,le,Nat.findGreatest_spec small fit,?_⟩
  by_contra! ok
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self r) ((low _ (le.trans (Nat.le_succ r))).trans ok) ok

lemma step_size (ht : 2 ≤ t) (B : ℕ) :
    ((t+1)^B)^(t+1) ≤ (t^(4*B))^t := by
  have lo : 0 < t := by omega
  have a : t+1 ≤ t^2 := by nlinarith
  apply (Nat.pow_le_pow_left (Nat.pow_le_pow_left a B) _).trans
  apply le_trans (Nat.pow_le_pow_right (by positivity : 0 < (t^2)^B) (by omega : t+1 ≤ 2*t))
  simp only [← pow_mul]
  exact le_of_eq (by congr 1; ring)

theorem choose_length (hB : 0 < B) (large : 2 ≤ T) (base : (T^B)^T ≤ p) :
    ∃ t, T ≤ t ∧ (t^B)^t ≤ p ∧ p ≤ (t^(4*B))^t ∧ slow p ≤ (4*B)*t := by
  obtain ⟨t,lo,hi,next⟩ := between_costs (fun x => (x^B)^x) (fun x hx =>
    (Nat.le_pow hB).trans (Nat.le_pow (show 0 < x by omega))) base
  have ht := large.trans lo
  have upper := next.le.trans (step_size ht B)
  refine ⟨t,lo,hi,upper,?_⟩
  have lg : t ≤ Nat.log 2 p := Nat.le_log_of_pow_le (by decide)
    ((Nat.pow_le_pow_left (ht.trans (Nat.le_pow hB)) t).trans hi)
  let z := Nat.log 2 (Nat.log 2 p) + 1
  have cmp : t ≤ 2^z := lg.trans (Nat.lt_pow_succ_log_self (by decide) _).le
  have le := upper.trans (Nat.pow_le_pow_left (Nat.pow_le_pow_left cmp _) t)
  rw [← pow_mul,← pow_mul,mul_comm z] at le
  have h := Nat.log_mono_right (b:=2) le
  rw [Nat.log_pow (by decide)] at h
  exact Nat.le_of_mul_le_mul_left ((Nat.mul_div_le _ z).trans
    (h.trans_eq (mul_comm _ _))) (Nat.succ_pos _)

lemma consecutive (ht : 0 < t) (big : 2*t ≤ v) :
    (v+1)^t ≤ 2*v^t := by
  have le : (2*t)*(v+1) ≤ (2*t+1)*v := by nlinarith
  have a := Nat.pow_le_pow_left le t
  rw [mul_pow (2*t),mul_pow (2*t+1)] at a
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2*t)^t)
  apply a.trans
  exact le_trans (Nat.mul_le_mul_right _ (SignaturePool.factor_two t)) (le_of_eq (by ring))

theorem choose_base (ht : 0 < t) (ha : 0 < A) (large : 2*t ≤ x)
    (lo : A*x^t ≤ N) (hi : N ≤ y^t) :
    ∃ v, x ≤ v ∧ v ≤ y ∧ A*v^t ≤ N ∧ N ≤ (2*A)*v^t := by
  obtain ⟨v,fits,small,big⟩ := between_costs (fun v => A*v^t)
    (fun v _ => (Nat.le_pow ht).trans (Nat.le_mul_of_pos_left _ ha)) lo
  have cap := (Nat.le_mul_of_pos_left _ ha).trans (small.trans hi)
  refine ⟨v,fits,(Nat.pow_le_pow_iff_left ht.ne').mp cap,small,?_⟩
  apply big.le.trans
  apply (Nat.mul_le_mul_left A (consecutive ht (large.trans fits))).trans
  exact le_of_eq (by ring)

end
end MultipleSamples
end

section
namespace MultipleSamples
open Finset PairWitness ThinContainers
open scoped Classical
noncomputable section

variable {j k W M V : ℕ}

def constant (j : ℕ) := coefficient j * level j^(2*j)
def speed (j : ℕ) := reduction j (level j)

lemma constant_pos (j : ℕ) : 0 < constant j := mul_pos (coefficient_pos _) (pow_pos (valid _).1 _)

lemma speed_range (j : ℕ) : 0 < speed j ∧ speed j ≤ 1 := by
  obtain ⟨pos,le⟩ := decrease j (valid j).1
  exact ⟨pos,le.trans ((valid _).2.trans (by norm_num))⟩

def large (j W : ℕ) := 1 ≤ speed j * W ∧ 1 ≤ constant j * W

theorem start (j : ℕ) : ∃ T : ℕ, ∀ W, T ≤ W → large j W := by
  obtain ⟨a,ha⟩ := exists_nat_gt (1/speed j)
  obtain ⟨b,hb⟩ := exists_nat_gt (1/constant j)
  refine ⟨max a b,fun W h => ⟨?_,?_⟩⟩
  · rw [mul_comm]
    apply (div_le_iff₀ (speed_range j).1).mp
    exact ha.le.trans (by exact_mod_cast (max_le_iff.mp h).1)
  rw [mul_comm]
  apply (div_le_iff₀ (constant_pos j)).mp
  exact hb.le.trans (by exact_mod_cast (max_le_iff.mp h).2)

lemma decreasing (j n : ℕ) : (1-speed j)^n * (1+speed j*n) ≤ 1 := by
  obtain ⟨pos,le⟩ := speed_range j
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,mul_assoc,Nat.cast_succ]
    apply le_trans _ ih
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (sub_nonneg.mpr le) _)
    nlinarith [show 0 ≤ speed j^2*n by positivity]

def denom (k W : ℕ) := W^(k+5)
def qtyBits (k M W : ℕ) := M*W/denom k W+1
def rho (k W : ℕ) : ℝ := 1 / denom k W
def power (k j : ℕ) := (k+5)*j+1

lemma field_size (hw : 2 ≤ W) (enough : large j W) (size : W^power k j ≤ V) :
    1 ≤ tolerance j (level j) (rho k W) * (V:ℝ) := by
  have lo : (denom k W:ℝ)^j * W ≤ V := by
    rw [power,pow_succ,pow_mul] at size
    unfold denom
    exact_mod_cast size
  have h : 0 < (denom k W:ℝ) := by unfold denom; positivity
  rw [tolerance_eq]
  change 1 ≤ constant j * rho k W^j * V
  refine enough.2.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (constant_pos j).le
  rw [rho,div_pow,one_pow,one_div,inv_mul_eq_div]
  exact (le_div_iff₀ (pow_pos h _)).mpr ((mul_comm _ _).le.trans lo)

lemma rounds_ok (M : ℕ) (enough : large j W) :
    (1-reduction j (level j))^(W^2) * ((M*W:ℕ):ℝ) ≤ ((2*(j+1)*M:ℕ):ℝ) := by
  have largeW : (W:ℝ) ≤ 1+speed j*((W^2:ℕ):ℝ) := by
    rw [Nat.cast_pow]
    nlinarith [mul_le_mul_of_nonneg_right enough.1 (Nat.cast_nonneg (α:=ℝ) W)]
  have h := le_trans (mul_le_mul_of_nonneg_left largeW
    (pow_nonneg (sub_nonneg.mpr (speed_range j).2) (W^2))) (decreasing j _)
  rw [Nat.cast_mul,mul_comm (M:ℝ),← mul_assoc]
  have last : (M:ℝ) ≤ ((2*(j+1)*M:ℕ):ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_left M (by positivity : 0 < 2*(j+1))
  exact (mul_le_of_le_one_left (Nat.cast_nonneg _) h).trans last

theorem budget (k M : ℕ) (hw : 2 ≤ W) (enough : large j W) :
    Budget M W j (W^2) (denom k W) (qtyBits k M W) (rho k W) := by
  have h : (2:ℝ) ≤ denom k W := by
    exact_mod_cast hw.trans (Nat.le_pow (by omega : 0 < k+5))
  have pos : 0 < (denom k W:ℝ) := by linarith
  have hp : 0 < denom k W := by exact_mod_cast pos
  have hi := (Nat.lt_mul_div_succ (M*W) hp).le
  refine ⟨by unfold rho; positivity,?_,?_,hi,rounds_ok M enough⟩
  · exact div_le_div_of_nonneg_left zero_le_one (by norm_num) h
  rw [rho,one_div,inv_mul_eq_div]
  apply (div_le_iff₀ pos).mpr
  rw [mul_comm _ (denom k W:ℝ)]
  exact_mod_cast hi

end
end MultipleSamples
end

section
namespace MultipleSamples
open Finset PairWitness ThinContainers
open scoped Classical
noncomputable section

variable {j k W M p : ℕ}

def cutoff (k j : ℕ) := 4*(k+8)*(j+1)*k

def bits (k j M W : ℕ) := (k+8)*W*(qtyBits k M W*((j+1)*W^2)*k)

lemma alphabet (hw : 2 ≤ W) (k : ℕ) : 4*(denom k W+1) ≤ 2^((k+8)*W) := by
  have pos : 0 < W := by omega
  have step : 4*(denom k W+1) ≤ 2^((k+5)*W)*2^3 := by
    have le : denom k W ≤ 2^((k+5)*W) := by
      rw [mul_comm,pow_mul]
      exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    have : 0 < denom k W := by unfold denom; positivity
    omega
  rw [← pow_add] at step
  exact step.trans (Nat.pow_le_pow_right (by decide) (by nlinarith))

lemma capacity (lo : denom k W ≤ M*W) :
    denom k W * qtyBits k M W ≤ 2*(M*W) := by
  rw [qtyBits,Nat.mul_succ]
  have := Nat.mul_div_le (M*W) (denom k W)
  omega

theorem short_records (hw : 2 ≤ W) (lo : denom k W ≤ M*W) (hi : M ≤ p*W^k)
    (enough : cutoff k j ≤ W) : 2*bits k j M W ≤ p := by
  have pos : 0 < W := by omega
  apply Nat.le_of_mul_le_mul_right _ (by unfold denom; positivity : 0 < denom k W)
  calc
    _ = (2*(k+8)*(j+1)*k*W^3) * (denom k W * qtyBits k M W) := by unfold bits; ring
    _ ≤ (2*(k+8)*(j+1)*k*W^3) * (2*(M*W)) := Nat.mul_le_mul_left _ (capacity lo)
    _ = cutoff k j * M * W^4 := by unfold cutoff; ring
    _ ≤ W*(p*W^k)*W^4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul enough hi)
    _ = p*denom k W := by rw [denom,pow_add]; ring

theorem few_products (hw : 2 ≤ W) (hp : 4 ≤ p) (lo : denom k W ≤ M*W) (hi : M ≤ p*W^k)
    (enough : cutoff k j ≤ W) :
    3*(copies j (W^2) (denom k W) (qtyBits k M W))^k ≤ 2^p := by
  have le := short_records hw lo hi enough
  unfold copies
  calc
    _ ≤ 2^2 * (((2^((k+8)*W))^(qtyBits k M W))^((j+1)*W^2))^k :=
      Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left
        (Nat.pow_le_pow_left (Nat.pow_le_pow_left (alphabet hw k) _) _) _)
    _ = 2^(2+bits k j M W) := by simp only [← pow_mul,← pow_add,bits,mul_assoc]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

end
end MultipleSamples
end

section
namespace MultipleSamples
open Finset PairWitness ThinContainers
open scoped Classical
noncomputable section

variable {d t k j p W : ℕ}

lemma number_eq (hd : 0 < d) : number d t = (d-1+t).choose (d-1) := by
  unfold number
  rw [show d+t-1 = d-1+t by omega,Nat.choose_symm_add]

lemma number_lower (hd : 2 ≤ d) : t ≤ number d t := by
  have le := Nat.choose_le_choose t (by omega : t+1 ≤ d+t-1)
  have eq : (t+1).choose t = t+1 := by rw [Nat.choose_symm_add,Nat.choose_one_right]
  exact (Nat.le_succ _).trans (eq.ge.trans le)

lemma number_upper (hd : 2 ≤ d) (ht : d ≤ t) : number d t ≤ t^(2*d) := by
  rw [number_eq (by omega : 0 < d)]
  apply (Nat.choose_le_pow _ _).trans
  have h : d-1+t ≤ t^2 := by nlinarith [hd.trans ht,show d-1 ≤ t by omega]
  apply (Nat.pow_le_pow_left h _).trans
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by omega)

lemma main_power (hd : 2 ≤ d) (t : ℕ) :
    t^(d-1) ≤ (d-1)^(d-1) * number d t := by
  let a := d-1
  have pos : 0 < a := by unfold a; omega
  have le : (t/a+1)*a ≤ d-1+t := by rw [mul_comm,Nat.mul_succ,add_comm]; exact Nat.add_le_add_left (Nat.mul_div_le _ _) _
  have small := SignaturePool.ratio_lower (Nat.succ_pos _) le
  rw [number_eq (by omega : 0 < d)]
  apply (Nat.pow_le_pow_left (Nat.lt_mul_div_succ t pos).le (d-1)).trans
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ small

def scale (d k j : ℕ) := 2*d*power k j+1
def maxBase (d k j : ℕ) := 4*scale d k j+2*d*k
def fee (k j : ℕ) := 16*(2*(j+1))^k

lemma left_room (hd : 2 ≤ d) (ht : d ≤ t) (high : (t^scale d k j)^t ≤ p)
    (fee_ok : fee k j ≤ t) :
    fee k j * (number d t ^ power k j)^t ≤ p*number d t^k := by
  have pos : 0 < t := by omega
  apply le_trans _ (Nat.le_mul_of_pos_right p (Nat.pow_pos (shape_pos (by omega : 0 < d))))
  apply le_trans _ high
  rw [scale,pow_succ',mul_pow,pow_mul t (2*d)]
  exact Nat.mul_le_mul (fee_ok.trans (Nat.le_pow pos))
    (Nat.pow_le_pow_left (Nat.pow_le_pow_left (number_upper hd ht) _) _)

lemma right_room (hd : 2 ≤ d) (ht : d ≤ t) (low : p ≤ (t^(4*scale d k j))^t) :
    p*number d t^k ≤ (t^maxBase d k j)^t := by
  have pos : 0 < t := by omega
  rw [maxBase,pow_add,mul_pow,pow_mul t (2*d)]
  exact Nat.mul_le_mul low ((Nat.pow_le_pow_left (number_upper hd ht) k).trans (Nat.le_pow pos))

lemma base_large (hw : 2 ≤ W) (hj : 0 < j) (k : ℕ) :
    2*W ≤ W^power k j ∧ denom k W ≤ W^power k j := by
  have steps : k+5 ≤ power k j := (Nat.le_mul_of_pos_right _ hj).trans (Nat.le_succ _)
  have pos : 0 < W := by omega
  refine ⟨?_,Nat.pow_le_pow_right pos steps⟩
  apply (Nat.mul_le_mul_right W hw).trans
  rw [← sq]
  exact Nat.pow_le_pow_right pos (by omega)

end
end MultipleSamples
end

section
namespace CutBoxes
open Finset PairWitness SmallWitness
open scoped Classical
noncomputable section

variable {X D L R A : Type} [LinearOrder L] (u : D → X → L)

def full := ∀ f : D → X, ∃ y, ∀ i, u i y = u i (f i)

def Box (S : Finset X) :=
  ∀ x, (∀ i, ∃ y ∈ S, ∃ z ∈ S, u i y ≤ u i x ∧ u i x ≤ u i z) → x ∈ S

variable (e : D) [Fintype X]

def foot (S : Finset X) := marks fun x => ∃ y ∈ S, ∀ i, i ≠ e → u i x = u i y

omit [LinearOrder L] in
lemma on_foot {S : Finset X} {x : X} (hx : x ∈ S) : x ∈ foot u e S :=
  mem_marks.mpr ⟨x,hx,fun _ _ => rfl⟩

def projection_bound (F : A → Finset (Finset X)) (h : ℕ) :=
  ∀ x, qty (fun W : Finset X => x ∈ W ∧ ∃ a, ∃ S ∈ F a, foot u e S = W) ≤ h

def decomposition (F : A → Finset (Finset X)) (E : A → Finset X) (k : ℕ) :=
  (∀ a, (F a).card ≤ k) ∧ (∀ a, ∀ S ∈ F a, Box u S) ∧
  ∀ a x, x ∈ E a ↔ ∃ S ∈ F a, x ∈ S

variable (same : R → D → X → X → Prop)

def partitioned :=
  ∀ r i, Equivalence (same r i) ∧
    ∀ x y z, u i x ≤ u i y → u i y ≤ u i z → same r i x z → same r i x y

def strip (r : R) (S : Finset X) :=
  (∀ x ∈ S, ∀ y ∈ S, ∀ i, i ≠ e → same r i x y) ∧
  ∀ x ∈ S, ∀ y ∈ S, ∀ z, u e x ≤ u e z → u e z ≤ u e y →
    (∀ i, i ≠ e → same r i x z) → z ∈ S

omit [Fintype X] in
lemma strip_box (valid : partitioned u same) {r : R} {S : Finset X}
    (ok : strip u e same r S) : Box u S := by
  intro x between
  obtain ⟨a,ha,b,hb,lo,hi⟩ := between e
  refine ok.2 a ha b hb x lo hi ?_
  intro i ne
  obtain ⟨c,hc,f,hf,l,h⟩ := between i
  exact (valid r i).1.trans (ok.1 a ha c hc i ne)
    ((valid r i).2 c x f l h (ok.1 c hc f hf i ne))

omit [Fintype X] in
lemma by_value (valid : partitioned u same) (r : R) (i : D) {x y : X}
    (eq : u i x = u i y) : same r i x y :=
  (valid r i).2 x y x eq.le eq.ge ((valid r i).1.refl x)

lemma foot_read (valid : partitioned u same) (grid : full u) {r : R} {S : Finset X}
    (ok : strip u e same r S) {x : X} (hx : x ∈ S) (z : X) :
    z ∈ foot u e S ↔ ∀ i, i ≠ e → same r i x z := by
  constructor
  · intro hz i ne
    obtain ⟨y,hy,eq⟩ := mem_marks.mp hz
    exact (valid r i).1.trans (ok.1 x hx y hy i ne) (by_value u same valid r i (eq i ne).symm)
  intro h
  obtain ⟨y,hy⟩ := grid fun i => if i = e then x else z
  have first : u e y = u e x := by simpa using hy e
  have rest (i) (ne : i ≠ e) : u i z = u i y := by simpa [ne] using (hy i).symm
  refine mem_marks.mpr ⟨y,ok.2 x hx x hx y first.ge first.le ?_,rest⟩
  exact fun i ne => (valid r i).1.trans (h i ne) (by_value u same valid r i (rest i ne))

lemma shared (valid : partitioned u same) (grid : full u) {r : R} {S T : Finset X}
    (hs : strip u e same r S) (ht : strip u e same r T)
    {x : X} (s : x ∈ foot u e S) (t : x ∈ foot u e T) :
    foot u e S = foot u e T := by
  obtain ⟨a,ha,_⟩ := mem_marks.mp s
  obtain ⟨b,hb,_⟩ := mem_marks.mp t
  have a' := foot_read u e same valid grid hs ha
  have b' := foot_read u e same valid grid ht hb
  ext z
  rw [a',b']
  have ab (i) (ne : i ≠ e) :=
    (valid r i).1.trans ((a' x).mp s i ne) ((valid r i).1.symm ((b' x).mp t i ne))
  exact ⟨fun h i ne => (valid r i).1.trans ((valid r i).1.symm (ab i ne)) (h i ne),
    fun h i ne => (valid r i).1.trans (ab i ne) (h i ne)⟩

theorem by_layers [Fintype R] (F : A → Finset (Finset X))
    (valid : partitioned u same) (grid : full u)
    (layers : ∀ a, ∀ S ∈ F a, ∃ r, strip u e same r S) :
    projection_bound u e F (Fintype.card R) := by
  intro x
  let M := marks (fun W : Finset X => x ∈ W ∧ ∃ a, ∃ S ∈ F a, foot u e S = W)
  have source (W : ↥M) : ∃ r S, strip u e same r S ∧ foot u e S = W.val ∧ x ∈ foot u e S := by
    obtain ⟨h,a,S,hs,eq⟩ := mem_marks.mp W.property
    obtain ⟨r,ok⟩ := layers a S hs
    exact ⟨r,S,ok,eq,eq.symm ▸ h⟩
  choose r S ok eq hit using source
  have inj : Function.Injective r := by
    intro W V same'
    apply Subtype.ext
    rw [← eq,← eq]
    have t := ok V
    rw [← same'] at t
    exact shared u e same valid grid (ok W) t (hit W) (hit V)
  exact (Fintype.card_coe M).ge.trans (Fintype.card_le_of_injective r inj)

end
end CutBoxes
end

section
namespace RealBoxes
open Finset PairWitness SmallWitness CutBoxes ThresholdWitness
open scoped Classical
noncomputable section

variable {D A : Type} {k p q m : ℕ}

abbrev Space (D : Type) := D → ℝ
abbrev Table (A D : Type) := A → Finset (Set (Space D))

def closed (S : Set (Space D)) :=
  S = ∅ ∨ ∃ l r : Space D, ∀ z, z ∈ S ↔ ∀ i, l i ≤ z i ∧ z i ≤ r i

def proj (e : D) (S : Set (Space D)) : Set (Space D) :=
  {z | ∃ y ∈ S, ∀ i, i ≠ e → z i = y i}

variable (F : Table A D)

def has (a : A) (z : Space D) := ∃ S ∈ F a, z ∈ S

def local_meet (p q : ℕ) :=
  ∀ U : Finset A, U.card = p → ∃ z, q ≤ (U.filter fun a => has F a z).card

def pierce (m : ℕ) := ∃ Z : Finset (Space D), Z.card ≤ m ∧ ∀ a, ∃ z ∈ Z, has F a z

structure legal (k p q : ℕ) : Prop where
  budget : ∀ a, (F a).card ≤ k
  shape : ∀ a, ∀ S ∈ F a, closed S
  live : ∀ a, ∃ z, has F a z
  meet : local_meet F p q

variable [Fintype A]

def pieces := univ.biUnion F

lemma mem_pieces {S : Set (Space D)} : S ∈ pieces F ↔ ∃ a, S ∈ F a := by
  simp [pieces]

def faces (e : D) (z : Space D) := ((pieces F).image (proj e)).filter fun U => z ∈ U

lemma mem_faces (e : D) (z : Space D) {U : Set (Space D)} :
    U ∈ faces F e z ↔ z ∈ U ∧ ∃ a, ∃ S ∈ F a, proj e S = U := by
  rw [faces,mem_filter,mem_image]
  constructor
  · rintro ⟨⟨S,h,eq⟩,inU⟩
    obtain ⟨a,ha⟩ := (mem_pieces F).mp h
    exact ⟨inU,a,S,ha,eq⟩
  rintro ⟨h,a,S,hs,eq⟩
  exact ⟨⟨S,(mem_pieces F).mpr ⟨a,hs⟩,eq⟩,h⟩

def shallow (e : D) (h : ℕ) := ∀ z, (faces F e z).card ≤ h

omit [Fintype A] in
lemma on_grid {X : Type} (f : X → Space D) {E : A → Finset X}
    (visible : ∀ a x, x ∈ E a → has F a (f x)) (meet : HasPQ E p q) :
    local_meet F p q := by
  intro U sz
  obtain ⟨x,hx⟩ := meet U sz
  refine ⟨f x,hx.trans (card_le_card ?_)⟩
  intro a ha
  exact mem_filter.mpr ⟨(mem_filter.mp ha).1,visible _ _ (mem_filter.mp ha).2⟩

omit [Fintype A] in
lemma from_grid {X : Type} (f : X → Space D) {E : A → Finset X}
    (visible : ∀ a x, x ∈ E a → has F a (f x)) (hit : Hit E m) :
    pierce F m := by
  obtain ⟨Z,sz,ok⟩ := hit
  refine ⟨Z.image f,card_image_le.trans sz,fun a => ?_⟩
  obtain ⟨x,hx,h⟩ := ok a
  exact ⟨f x,mem_image_of_mem f hx,visible _ _ h⟩

end
end RealBoxes
end

section
namespace RealBoxes
open Finset PairWitness SmallWitness CutBoxes ThresholdWitness
open scoped Classical
noncomputable section

variable {X D A : Type} (u : D → X → ℝ)

def spans (S : Finset X) (i : D) (r : ℝ) :=
  ∃ x ∈ S, ∃ y ∈ S, u i x ≤ r ∧ r ≤ u i y

def hull (S : Finset X) : Set (Space D) := {z | ∀ i, spans u S i (z i)}

def up (x : X) : Space D := fun i => u i x

lemma into {S : Finset X} {x : X} (h : x ∈ S) : up u x ∈ hull u S :=
  fun _ => ⟨x,h,x,h,le_rfl,le_rfl⟩

theorem hull_closed [Nonempty D] (S : Finset X) : closed (hull u S) := by
  rcases eq_empty_or_nonempty S with rfl|live
  · left
    obtain ⟨i⟩ := (inferInstance : Nonempty D)
    ext z
    exact ⟨fun h => by obtain ⟨_,hz,_⟩ := h i; exact (notMem_empty _ hz).elim,
      fun h => (Set.notMem_empty _ h).elim⟩
  choose l hl first using fun i => exists_min_image S (u i) live
  choose r hr last using fun i => exists_max_image S (u i) live
  right
  refine ⟨fun i => u i (l i),fun i => u i (r i),fun z => ?_⟩
  constructor
  · intro h i
    obtain ⟨x,hx,y,hy,lo,hi⟩ := h i
    exact ⟨(first i x hx).trans lo,hi.trans (last i y hy)⟩
  exact fun h i => ⟨_,hl i,_,hr i,h i⟩

variable [Fintype X] [Nonempty X]

def between (z : Space D) (x : X) :=
  ∀ i a b, u i a ≤ z i → z i ≤ u i b → u i a ≤ u i x ∧ u i x ≤ u i b

lemma round_one (i : D) (r : ℝ) :
    ∃ y, ∀ a b, u i a ≤ r → r ≤ u i b → u i a ≤ u i y ∧ u i y ≤ u i b := by
  let S := marks fun a => u i a ≤ r
  by_cases live : S.Nonempty
  · obtain ⟨y,hy,last⟩ := exists_max_image S (u i) live
    have le : u i y ≤ r := by simpa [S] using hy
    exact ⟨y,fun a _ h g => ⟨last a (mem_marks.mpr h),le.trans g⟩⟩
  exact ⟨Classical.choice inferInstance,fun a _ h _ => (live ⟨a,mem_marks.mpr h⟩).elim⟩

theorem round_all (grid : full u) (z : Space D) : ∃ x, between u z x := by
  choose y best using fun i => round_one u i (z i)
  obtain ⟨x,hx⟩ := grid y
  exact ⟨x,fun i a b h g => by rw [hx]; exact best i a b h g⟩

omit [Fintype X] [Nonempty X] in
theorem to_grid {S : Finset X} {z : Space D} {x : X} (shape : Box u S)
    (good : between u z x) (hit : z ∈ hull u S) : x ∈ S := by
  apply shape
  intro i
  obtain ⟨a,ha,b,hb,h,g⟩ := hit i
  exact ⟨a,ha,b,hb,good i a b h g⟩

variable (e : D)

omit [Fintype X] [Nonempty X] in
theorem footprint (S : Finset X) (z : Space D) :
    z ∈ proj e (hull u S) ↔ S.Nonempty ∧ ∀ i, i ≠ e → spans u S i (z i) := by
  constructor
  · rintro ⟨w,hw,eq⟩
    obtain ⟨x,hx,_⟩ := hw e
    exact ⟨⟨x,hx⟩,fun i h => by rw [eq i h]; exact hw i⟩
  rintro ⟨⟨x,hx⟩,ok⟩
  let w (i : D) := if i = e then u i x else z i
  refine ⟨w,?_,fun i h => by simp [w,h]⟩
  intro i
  by_cases h : i = e
  · simp only [w,h,↓reduceIte]
    exact into u hx e
  simpa only [w,h,↓reduceIte] using ok i h

omit [Nonempty X] in
lemma compare_proj {S T : Finset X} (eq : foot u e S = foot u e T) :
    proj e (hull u S) ⊆ proj e (hull u T) := by
  intro z hz
  have move (x) (hx : x ∈ S) : ∃ y ∈ T, ∀ i, i ≠ e → u i x = u i y := by
    have h := on_foot u e hx
    rw [eq] at h
    simpa only [foot,mem_marks] using h
  rw [footprint] at hz ⊢
  obtain ⟨⟨x,hx⟩,ok⟩ := hz
  obtain ⟨y,hy,_⟩ := move x hx
  refine ⟨⟨y,hy⟩,fun i ne => ?_⟩
  obtain ⟨a,ha,b,hb,lo,hi⟩ := ok i ne
  obtain ⟨c,hc,ac⟩ := move a ha
  obtain ⟨d,hd,bd⟩ := move b hb
  exact ⟨c,hc,d,hd,by rwa [← ac i ne],by rwa [← bd i ne]⟩

omit [Nonempty X] in
lemma proj_round (grid : full u) {S : Finset X} {z : Space D} {x : X}
    (shape : Box u S) (good : between u z x) (hit : z ∈ proj e (hull u S)) :
    x ∈ foot u e S := by
  obtain ⟨⟨a,ha⟩,ok⟩ := (footprint u e S z).mp hit
  obtain ⟨y,hy⟩ := grid fun i => if i = e then a else x
  refine mem_marks.mpr ⟨y,shape y ?_,fun i ne => by simpa [ne] using (hy i).symm⟩
  intro i
  rw [hy]
  by_cases ne : i = e
  · simp only [ne,↓reduceIte]
    exact ⟨a,ha,a,ha,le_rfl,le_rfl⟩
  simp only [ne,↓reduceIte]
  obtain ⟨b,hb,c,hc,lo,hi⟩ := ok i ne
  exact ⟨b,hb,c,hc,good i b c lo hi⟩

end
end RealBoxes
end

section
namespace RealBoxes
open Finset PairWitness SmallWitness CutBoxes ThresholdWitness
open scoped Classical
noncomputable section

variable {A D X L : Type} {k h : ℕ} [Fintype X] [LinearOrder L]
variable (u : D → X → L)

def below (i : D) (x : X) := marks fun y => u i y < u i x

def coord (i : D) (x : X) : ℝ := ((below u i x).card : ℝ)

lemma mem_below {i : D} {x y : X} : y ∈ below u i x ↔ u i y < u i x := mem_marks

lemma monotone (i : D) {x y : X} (le : u i x ≤ u i y) : below u i x ⊆ below u i y :=
  fun _ h => (mem_below u).mpr (lt_of_lt_of_le ((mem_below u).mp h) le)

lemma same_order (i : D) (x y : X) :
    coord u i x ≤ coord u i y ↔ u i x ≤ u i y := by
  rw [coord,coord,Nat.cast_le]
  refine ⟨fun le => ?_,fun h => card_le_card (monotone _ _ h)⟩
  by_contra! lt
  have sub : below u i y ⊂ below u i x := by
    refine ⟨monotone _ _ lt.le,fun rev => ?_⟩
    have bad : y ∈ below u i y := rev ((mem_below u).mpr lt)
    exact lt_irrefl _ ((mem_below u).mp bad)
  exact (card_lt_card sub).not_ge le

lemma same_pos (i : D) (x y : X) : coord u i x = coord u i y ↔ u i x = u i y := by
  simp only [le_antisymm_iff,same_order]

lemma full_rank (grid : full u) : full (coord u) := by
  intro f
  obtain ⟨y,hy⟩ := grid f
  exact ⟨y,fun i => (same_pos u i _ _).mpr (hy i)⟩

lemma foot_rank (e : D) (S : Finset X) : foot (coord u) e S = foot u e S := by
  ext z
  simp only [foot,mem_marks,same_pos]

lemma box_rank (S : Finset X) : Box (coord u) S ↔ Box u S := by
  simp only [Box,same_order]

lemma convert_grid {e : D} {F : A → Finset (Finset X)} {E : A → Finset X}
    (grid : full u) (parts : decomposition u F E k) (depth : projection_bound u e F h) :
    full (coord u) ∧ decomposition (coord u) F E k ∧ projection_bound (coord u) e F h := by
  refine ⟨full_rank _ grid,⟨parts.1,fun a S hs => (box_rank u S).mpr (parts.2.1 a S hs),parts.2.2⟩,?_⟩
  simpa only [projection_bound,foot_rank] using depth

end
end RealBoxes
end

section
namespace RealBoxes
open Finset PairWitness SmallWitness CutBoxes ThresholdWitness
open scoped Classical
noncomputable section

variable {X A D : Type} {k p q m h : ℕ} (u : D → X → ℝ) (F : A → Finset (Finset X))

def expand : Table A D := fun a => (F a).image (hull u)

lemma has_expansion (a : A) (z : Space D) :
    has (expand u F) a z ↔ ∃ S ∈ F a, z ∈ hull u S := by
  simp only [has,expand,exists_mem_image]

variable {E : A → Finset X} (parts : decomposition u F E k)

include parts in
lemma upward (a : A) (x) (hx : x ∈ E a) : has (expand u F) a (up u x) := by
  obtain ⟨S,hs,h⟩ := (parts.2.2 _ _).mp hx
  exact (has_expansion _ _ _ _).mpr ⟨S,hs,into _ h⟩

include parts in
theorem legal_expansion [Nonempty D] (live : ∀ a, (E a).Nonempty) (pq : HasPQ E p q) :
    legal (expand u F) k p q := by
  refine ⟨fun a => card_image_le.trans (parts.1 a),?_,?_,
    on_grid _ _ (upward u F parts) pq⟩
  · intro a S hS
    obtain ⟨T,_,rfl⟩ := mem_image.mp hS
    exact hull_closed u T
  intro a
  obtain ⟨x,hx⟩ := live a
  exact ⟨_,upward _ _ parts a x hx⟩

variable [Fintype X] [Nonempty X] (grid : full u)

include grid parts in
theorem return_points (hit : pierce (expand u F) m) : Hit E m := by
  obtain ⟨Z,sz,ok⟩ := hit
  choose round good using round_all u grid
  refine ⟨Z.image round,card_image_le.trans sz,fun a => ?_⟩
  obtain ⟨z,hz,inU⟩ := ok a
  obtain ⟨S,hS,inside⟩ := (has_expansion _ _ _ _).mp inU
  exact ⟨_,mem_image_of_mem round hz,(parts.2.2 a _).mpr
    ⟨S,hS,to_grid _ (parts.2.1 a S hS) (good z) inside⟩⟩

include grid parts in
theorem depth_expansion [Fintype A] {e : D} (depth : projection_bound u e F h) :
    shallow (expand u F) e h := by
  intro z
  obtain ⟨x,round⟩ := round_all u grid z
  let W := faces (expand u F) e z
  have origin (U : ↥W) : ∃ a S, S ∈ F a ∧ proj e (hull u S) = U.val ∧ x ∈ foot u e S := by
    obtain ⟨hit,a,T,hT,eq⟩ := (mem_faces _ _ _).mp U.property
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hT
    exact ⟨a,S,hs,eq,proj_round _ _ grid (parts.2.1 a S hs) round (eq.symm ▸ hit)⟩
  choose a S inside eq ok using origin
  let f (U : ↥W) := foot u e (S U)
  have inj : Function.Injective f := by
    intro U V same
    apply Subtype.ext
    rw [← eq U,← eq V]
    exact Set.Subset.antisymm (compare_proj u e same) (compare_proj u e same.symm)
  apply le_trans _ (depth x)
  have sub : univ.image f ⊆ marks (fun B : Finset X =>
      x ∈ B ∧ ∃ i, ∃ T ∈ F i, foot u e T = B) := by
    intro Y hY
    obtain ⟨U,_,rfl⟩ := mem_image.mp hY
    exact mem_marks.mpr ⟨ok U,a U,S U,inside U,rfl⟩
  have le := card_le_card sub
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe] at le
  exact le

end
end RealBoxes
end

section
namespace MultipleSamples
open Finset PairWitness ThinContainers
open scoped Classical
noncomputable section

open CutBoxes

variable {D Y L : Type} [LinearOrder L] {k : ℕ}
variable (u : D → Y → L) (e : D) (o : Fin k)

def axis (i : D) (z : Fin k × Y) :=
  toLex (if i = e then z.1 else o, u i z.2)

omit [LinearOrder L] in
lemma glued (grid : full u) : full (axis u e o) := by
  intro f
  obtain ⟨y,hy⟩ := grid (fun i => (f i).2)
  refine ⟨((f e).1,y),fun i => ?_⟩
  by_cases eq : i = e
  · subst i; simp [axis,hy]
  simp [axis,eq,hy]

lemma earlier {a z : Fin k × Y} (le : axis u e o e a ≤ axis u e o e z) : a.1 ≤ z.1 := by
  simpa [axis] using Prod.Lex.monotone_fst _ _ le

lemma inside {a z : Fin k × Y} {i : D} (same : a.1 = z.1)
    (le : axis u e o i a ≤ axis u e o i z) : u i a.2 ≤ u i z.2 := by
  exact (Prod.Lex.toLex_le_toLex'.mp le).2 (by simp [same])

variable [Fintype Y]

def block (i : Fin k) := marks fun z : Fin k × Y => z.1 = i

def slice (i : Fin k) (S : Finset Y) := marks fun z : Fin k × Y => z.1 = i ∧ z.2 ∈ S

lemma mem_block {i : Fin k} {z : Fin k × Y} : z ∈ block i ↔ z.1 = i := mem_marks

lemma distinct_blocks {i h : Fin k} {z : Fin k × Y} (a : z ∈ block i) (b : z ∈ block h) : i = h :=
  (show z.1 = i from mem_block.mp a).symm.trans (mem_block.mp b)

lemma block_box (i : Fin k) : Box (axis u e o) (block i) := by
  intro z mid
  obtain ⟨a,ha,b,hb,lo,hi⟩ := mid e
  have first : a.1 = i := mem_block.mp ha
  have last : b.1 = i := mem_block.mp hb
  exact mem_marks.mpr (le_antisymm ((earlier _ _ _ hi).trans last.le)
    (first.ge.trans (earlier _ _ _ lo)))

lemma part_of {i : Fin k} {S : Finset Y} : slice i S ⊆ block i :=
  fun _ h => mem_marks.mpr (mem_marks.mp h).1

lemma slice_box (i : Fin k) {S : Finset Y} (ok : Box u S) :
    Box (axis u e o) (slice i S) := by
  intro z mid
  have here : z ∈ block i := by
    apply block_box u e o i
    intro j
    obtain ⟨a,ha,b,hb,le⟩ := mid j
    exact ⟨a,part_of ha,b,part_of hb,le⟩
  have col : z.1 = i := mem_block.mp here
  apply mem_marks.mpr
  refine ⟨col,ok z.2 ?_⟩
  intro j
  obtain ⟨a,ha,b,hb,lo,hi⟩ := mid j
  obtain ⟨ai,as⟩ := mem_marks.mp ha
  obtain ⟨bi,bs⟩ := mem_marks.mp hb
  exact ⟨a.2,as,b.2,bs,inside _ _ _ (ai.trans col.symm) lo,inside _ _ _ (col.trans bi.symm) hi⟩

end
end MultipleSamples
end

section
namespace MultipleSamples
open Finset PairWitness ThinContainers
open scoped Classical
noncomputable section

open CutBoxes RealBoxes

variable {A D X Y L : Type} {n k : ℕ}

def divided (F : Table A D) (k : ℕ) :=
  ∃ (big : Fin k → Set (Space D)) (part : A → Fin k → Set (Space D)),
    (∀ i, closed (big i)) ∧ (∀ i h, i ≠ h → Disjoint (big i) (big h)) ∧
    (∀ a i, closed (part a i) ∧ part a i ⊆ big i) ∧
    ∀ a z, has F a z ↔ ∃ i, z ∈ part a i

lemma hull_mono {u : D → X → ℝ} {S T : Finset X} (sub : S ⊆ T) :
    hull u S ⊆ hull u T := by
  intro z hz i
  obtain ⟨x,hx,y,hy,ok⟩ := hz i
  exact ⟨x,sub hx,y,sub hy,ok⟩

variable [Fintype Y] (R : X → Y → Prop) (f : Fin n → Fin k → X)

def piecesAt (a : Fin n) (i : Fin k) := slice i (marks (R (f a i)))

def finiteParts (a : Fin n) := univ.image (piecesAt R f a)

lemma exact_pieces (a : Fin n) (z : Fin k × Y) :
    z ∈ family R f a ↔ ∃ S ∈ finiteParts R f a, z ∈ S := by
  constructor
  · intro hz
    refine ⟨_,mem_image_of_mem (piecesAt R f a) (mem_univ z.1),?_⟩
    exact mem_marks.mpr ⟨rfl,mem_marks.mpr ((mem_marks (p:=fun w => mark R w (f a))).mp hz)⟩
  rintro ⟨S,hS,hz⟩
  obtain ⟨i,_,rfl⟩ := mem_image.mp hS
  obtain ⟨eq,h⟩ := mem_marks.mp hz
  subst i
  exact mem_marks.mpr ((mem_marks (p:=R (f a z.1))).mp h)

variable [LinearOrder L] (u : D → Y → L) (e : D) (o : Fin k)

def ranked := coord (axis u e o)

theorem parts (shape : ∀ x, Box u (marks (R x))) :
    decomposition (ranked u e o) (finiteParts R f) (family R f) k := by
  refine ⟨fun _ => card_image_le.trans (card_fin _).le,?_,exact_pieces R f⟩
  intro a S hS
  obtain ⟨i,_,rfl⟩ := mem_image.mp hS
  exact (box_rank _ _).mpr (slice_box u e o i (shape _))

variable [Nonempty Y] [Nonempty D]

theorem regions (grid : full u) :
    divided (expand (ranked u e o) (finiteParts R f)) k := by
  let : Nonempty (Fin k) := ⟨o⟩
  let c := ranked u e o
  refine ⟨fun i => hull c (block i),fun a i => hull c (piecesAt R f a i),
    fun _ => hull_closed _ _,?_,fun _ _ => ⟨hull_closed _ _,hull_mono part_of⟩,?_⟩
  · intro i h ne
    apply Set.disjoint_left.mpr
    intro z zi zh
    obtain ⟨x,ok⟩ := round_all c (full_rank _ (glued u e o grid)) z
    have law (j : Fin k) : Box c (block j) :=
      (box_rank _ _).mpr (block_box u e o j)
    exact ne (distinct_blocks (to_grid c (law _) ok zi) (to_grid c (law _) ok zh))
  intro a z
  simp only [has_expansion,finiteParts,exists_mem_image,mem_univ,true_and,c]

end
end MultipleSamples
end

section
namespace MultipleSamples
open Finset PairWitness ThinContainers
open scoped Classical
noncomputable section

open CutBoxes RealBoxes

variable {X Y D L : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] [LinearOrder L]
variable {k n m p u v M W T j r l b : ℕ} {ρ : ℝ} {R : X → Y → Prop}

def obstruction (D : Type) (k n m p q : ℕ) :=
  ∃ F : Table (Fin n) D, legal F k p q ∧ divided F k ∧
    (∀ z, qty (fun a => has F a z) < m) ∧ ∀ h, pierce F h → n ≤ h*(m-1)

theorem real_product (e : D) (c : D → Y → L) (grid : full c)
    (shape : ∀ x, Box c (marks (R x)))
    (plan : Design R M W T j ρ) (ok : Budget M W j r l b ρ)
    (fit : Bounds M W (Fintype.card Y) k n m p u v j r l b) :
    obstruction D k n m p (j+1) := by
  let o : Fin k := ⟨0,fit.places⟩
  let : Nonempty (Fin k) := ⟨o⟩
  let : Nonempty D := ⟨e⟩
  obtain ⟨f,non,pq,light,lower⟩ := product plan ok fit
  let F := finiteParts R f
  let g := ranked c e o
  have full_g : full g := full_rank _ (glued c e o grid)
  have dec := parts R f c e o shape
  refine ⟨expand g F,legal_expansion g F dec non pq,regions R f c e o grid,?_,?_⟩
  · intro z
    obtain ⟨x,hx⟩ := round_all g full_g z
    apply lt_of_le_of_lt _ (light x)
    apply qty_mono
    intro a ha
    obtain ⟨S,hS,h⟩ := (has_expansion g F a z).mp ha
    exact (dec.2.2 a _).mpr ⟨S,hS,to_grid g (dec.2.1 _ _ hS) hx h⟩
  exact fun h hit => lower h (return_points g F dec full_g hit)

end
end MultipleSamples
end

section
namespace MultipleSamples
open Finset PairWitness ThinContainers
open scoped Classical
noncomputable section

open CutBoxes

variable {d t k n m p u v j r l b : ℕ} {ρ : ℝ} {B : Type}

def coordinate (i : Fin d) (z : Site d t B) := toLex (fun a => z (i,a))

lemma freely : full (coordinate (d:=d) (t:=t) (B:=B)) :=
  fun f => ⟨fun z => f z.1 z,fun _ => rfl⟩

def restriction (x : Tile d t B) := read profile x

lemma coordinates {x : Tile d t B} {z : Site d t B} (hz : restriction x z)
    (i : Fin d) (a : Fin t) (ha : a.val < x.1.val i) :
    z (i,a) = x.2 ⟨(i,a),member.mpr ha⟩ :=
  hz ⟨(i,a),member.mpr ha⟩

variable [Fintype B] [LinearOrder B] [BoundedOrder B]

lemma as_box (x : Tile d t B) : Box coordinate (marks (restriction x)) := by
  intro z mid
  apply mem_marks.mpr
  rintro ⟨⟨i,a⟩,ha⟩
  obtain ⟨y,hy,w,hw,lo,hi⟩ := mid i
  have first : restriction x y := mem_marks.mp hy
  have last : restriction x w := mem_marks.mp hw
  let f (u : Site d t B) (c : Fin t) := u (i,c)
  let len := x.1.val i
  have low := ((WordBoxes.interval (f y) (f y) len).mp (fun _ _ => rfl)).1
  have high := ((WordBoxes.interval (f y) (f w) len).mp
    (fun c hc => (coordinates last i c hc).trans (coordinates first i c hc).symm)).2
  have eq := (WordBoxes.interval (f y) (f z) len).mpr ⟨low.trans lo,hi.trans high⟩
  exact (eq a (member.mp ha)).trans (coordinates first i a (member.mp ha))

theorem boxes (B : Type) [Fintype B] [LinearOrder B] [BoundedOrder B] [Nonempty B]
    (hd : 0 < d) (fine : 1 ≤ tolerance j (level j) ρ * (Fintype.card B:ℝ))
    (ok : Budget (Fintype.card B^t) (number d t) j r l b ρ)
    (fit : Bounds (Fintype.card B^t) (number d t) (Fintype.card B^(d*t)) k n m p u v j r l b) :
    obstruction (Fin d) k n m p (j+1) := by
  let : Nonempty (Tile d t B) := tile_pos B hd
  have sz : Fintype.card (Site d t B) = Fintype.card B^(d*t) := by
    rw [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  apply real_product ⟨0,hd⟩ coordinate freely (as_box (d:=d) (t:=t) (B:=B))
      (prefix_design B hd fine) ok
  rw [sz]
  exact fit

end
end MultipleSamples
end

section
namespace MultipleSamples
open Finset PairWitness ThinContainers
open scoped Classical
noncomputable section

variable {d t k j p W v H : ℕ}

def width (H d : ℕ) := 8+H*d

lemma short_depth (ht : 2 ≤ t) (hk : 3*k ≤ t) (hi : v ≤ t^H) (d : ℕ) :
    3*(k*v^(d*t)) ≤ t^(width H d*t) := by
  have pos : 0 < t := by omega
  rw [← mul_assoc,width,add_mul,pow_add]
  apply Nat.mul_le_mul (hk.trans (Nat.le_pow (by omega : 0 < 8*t)))
  rw [mul_assoc,pow_mul t H]
  exact Nat.pow_le_pow_left hi _

lemma fit_bound (hk : 0 < k) (ht : 2 ≤ t) (hp : 4 ≤ p) (hw : 2 ≤ W) (enough : cutoff k j ≤ W)
    (lots : 3*k ≤ t) (full : denom k W ≤ v) (hi : v ≤ t^H) (small : fee k j*v^t ≤ p*W^k)
    (d : ℕ) :
    Bounds (v^t) W (v^(d*t)) k (v^t) (width H d*t) p t 2 j (W^2)
      (denom k W) (qtyBits k (v^t) W) := by
  have pos : 0 < t := by omega
  have cover : denom k W ≤ v^t * W :=
    (full.trans (Nat.le_pow pos)).trans (Nat.le_mul_of_pos_right _ (by omega))
  have cap := (Nat.le_mul_of_pos_left _ (by unfold fee; positivity : 0 < fee k j)).trans small
  refine ⟨hk,by unfold width; positivity,by omega,?_,?_,short_depth ht lots hi d,
    few_products hw hp cover cap enough⟩
  · rw [← mul_assoc,mul_comm t]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by unfold width; omega))
  apply le_trans _ small
  unfold fee
  exact le_of_eq (by ring)

theorem selection (hd : 2 ≤ d) (hk : 0 < k) (hj : 0 < j) (ht : d ≤ t)
    (hp : 4 ≤ p) (high : (t^scale d k j)^t ≤ p) (low : p ≤ (t^(4*scale d k j))^t)
    (fee_ok : fee k j ≤ t) (lots : 3*k ≤ t) (start_ok : cutoff k j ≤ t)
    (largeW : large j (number d t)) :
    ∃ n, p*number d t^k ≤ (2*fee k j)*n ∧
      obstruction (Fin d) k n (width (maxBase d k j) d*t) p (j+1) := by
  have ht2 := hd.trans ht
  have pos : 0 < t := by omega
  have lowW := number_lower (t:=t) hd
  have hw := ht2.trans lowW
  have largeV := base_large hw hj k
  obtain ⟨v,hv,hi,small,full⟩ := choose_base pos (by unfold fee; positivity : 0 < fee k j)
    ((Nat.mul_le_mul_left _ lowW).trans largeV.1)
    (left_room hd ht high fee_ok) (right_room hd ht low)
  have nv : 0 < v := lt_of_lt_of_le (by positivity : 0 < number d t ^ power k j) hv
  let : NeZero v := ⟨nv.ne'⟩
  have fit := fit_bound hk ht2 hp hw (start_ok.trans lowW) lots (largeV.2.trans hv) hi small d
  refine ⟨v^t,full,?_⟩
  apply boxes (Fin v) (by omega : 0 < d) (ρ:=rho k (number d t)) (r:=number d t^2)
    (l:=denom k (number d t)) (b:=qtyBits k (v^t) (number d t)) (u:=t) (v:=2)
  · rw [Fintype.card_fin]
    exact field_size hw largeW hv
  · rw [Fintype.card_fin]
    exact budget k _ hw largeW
  · rw [Fintype.card_fin]
    exact fit

end
end MultipleSamples
end

section
namespace MultipleSamples
open Finset PairWitness ThinContainers
open scoped Classical
noncomputable section

open RealBoxes

variable {d k j q t p n h : ℕ}

def degree (d k : ℕ) := k*(d-1)-1

def loss (d k j : ℕ) := (4*scale d k j)^degree d k * ((d-1)^(d-1))^k *
  (2*fee k j) * width (maxBase d k j) d

lemma lower_bound (hd : 2 ≤ d) (hk : 0 < k) (ht : 0 < t)
    (rate : slow p ≤ (4*scale d k j)*t)
    (lo : p*number d t^k ≤ (2*fee k j)*n)
    (cost : n ≤ h*(width (maxBase d k j) d*t-1)) :
    p*slow p^degree d k ≤ loss d k j * h := by
  let a := degree d k
  let L := (4*scale d k j)^a
  let C := ((d-1)^(d-1))^k
  let w := width (maxBase d k j) d
  have eq : a+1=(d-1)*k := by
    have pos : 0 < k*(d-1) := Nat.mul_pos hk (by omega)
    rw [mul_comm (d-1)]
    unfold a degree; omega
  have small : t^(a+1) ≤ C * number d t^k := by
    rw [eq,pow_mul]
    simpa only [mul_pow] using Nat.pow_le_pow_left (main_power hd t) k
  have bill : n ≤ h*(w*t) := cost.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  apply Nat.le_of_mul_le_mul_right _ ht
  calc
    _ ≤ p*((4*scale d k j*t)^a)*t :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left rate a))
    _ = p*L*t^(a+1) := by rw [mul_pow,pow_succ]; unfold L; ring
    _ ≤ p*L*(C*number d t^k) := Nat.mul_le_mul_left _ small
    _ = L*C*(p*number d t^k) := by ring
    _ ≤ L*C*((2*fee k j)*(h*(w*t))) :=
      Nat.mul_le_mul_left _ (lo.trans (Nat.mul_le_mul_left _ bill))
    _ = _ := by change _ = L*C*(2*fee k j)*w*h*t; ring

def grows (d k q : ℕ) :=
  ∃ C P : ℕ, 0 < C ∧ q ≤ P ∧ ∀ p : ℕ, P ≤ p →
    ∃ (n : ℕ) (F : Table (Fin n) (Fin d)), p ≤ n ∧ legal F k p q ∧ divided F k ∧
      ∀ h, pierce F h → p*slow p^degree d k ≤ C*h

theorem lower (hd : 2 ≤ d) (hk : 0 < k) (hq : 2 ≤ q) : grows d k q := by
  obtain _|j := q
  · omega
  have hj : 0 < j := by omega
  obtain ⟨T,good⟩ := start j
  let s := T+d+2*fee k j+3*k+cutoff k j+4+(j+1)
  have hs : 2 ≤ s := by unfold s; omega
  have pos : 0 < scale d k j := Nat.succ_pos _
  have le : s ≤ (s^scale d k j)^s :=
    (Nat.le_pow pos).trans (Nat.le_pow (by omega))
  have fee_pos : 0 < fee k j := by unfold fee; positivity
  have dpos : 0 < d-1 := by omega
  refine ⟨loss d k j,(s^scale d k j)^s,?_,?_,?_⟩
  · unfold loss width; positivity
  · exact le_trans (by unfold s; omega) le
  intro p hp
  obtain ⟨t,st,high,low,rate⟩ := choose_length pos hs hp
  have enough : 2*fee k j ≤ t := le_trans (by unfold s; omega) st
  have ht : d ≤ t := le_trans (by unfold s; omega) st
  have large_t := number_lower (t:=t) hd
  obtain ⟨n,lo,F,ok,divided,_,cost⟩ := selection hd hk hj ht (le_trans (by unfold s; omega) (le.trans hp))
    high low (by omega) (le_trans (by unfold s; omega) st) (le_trans (by unfold s; omega) st)
    (good _ (le_trans (by unfold s; omega) (st.trans large_t)))
  refine ⟨n,F,?_,ok,divided,fun h hit => lower_bound hd hk (by omega) rate lo (cost h hit)⟩
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2*fee k j)
  rw [mul_comm _ p]
  exact (Nat.mul_le_mul_left _ ((enough.trans large_t).trans (Nat.le_pow hk))).trans lo

end
end MultipleSamples
end

set_option maxHeartbeats 4000000 in
theorem Conjectures.ArxivProblems.SeparatedRegionPiercingLowerBound :
  (by
  classical
  exact ∀ d k q : ℕ, 2 ≤ d → 0 < k → 2 ≤ q →
    let X := Fin d → ℝ
    let box := fun S : Set X => S = ∅ ∨ ∃ l r : X, ∀ z, z ∈ S ↔ ∀ i, l i ≤ z i ∧ z i ≤ r i
    let T := fun A : Type => A → Finset (Set X)
    let has := fun (A : Type) (F : T A) (a : A) (z : X) => ∃ S ∈ F a, z ∈ S
    let count := fun (A : Type) (U : Finset A) (P : A → Prop) => (U.filter P).card
    let legal := fun (A : Type) (F : T A) (k p : ℕ) =>
      (∀ a, (F a).card ≤ k) ∧ (∀ a, ∀ S ∈ F a, box S) ∧ (∀ a, ∃ z, has A F a z) ∧
      ∀ U : Finset A, U.card = p → ∃ z, q ≤ count A U (fun a => has A F a z)
    let pierce := fun (A : Type) (F : T A) (m : ℕ) =>
      ∃ Z : Finset X, Z.card ≤ m ∧ ∀ a, ∃ z ∈ Z, has A F a z
    ∃ C P : ℕ, 0 < C ∧ q ≤ P ∧ ∀ p : ℕ, P ≤ p →
      ∃ (n : ℕ) (F : T (Fin n)), p ≤ n ∧ legal (Fin n) F k p ∧
      (∃ (big : Fin k → Set X) (part : Fin n → Fin k → Set X),
        (∀ i, box (big i)) ∧ (∀ i j, i ≠ j → Disjoint (big i) (big j)) ∧
        (∀ a i, box (part a i) ∧ part a i ⊆ big i) ∧
        ∀ a z, has (Fin n) F a z ↔ ∃ i, z ∈ part a i) ∧
      ∀ m, pierce (Fin n) F m →
        p*(Nat.log 2 p / (Nat.log 2 (Nat.log 2 p)+1))^(k*(d-1)-1) ≤ C*m) := by
  classical
  intro d k q hd hk hq X box T has count legal pierce
  have eq : ∀ (A : Type) (F : T A) k p, legal A F k p ↔ RealBoxes.legal F k p q := by
    intro A F k p
    constructor
    · rintro ⟨sz,sh,live,meet⟩
      exact ⟨sz,sh,live,meet⟩
    · intro u
      exact ⟨u.budget,u.shape,u.live,u.meet⟩
  obtain ⟨C,P,hC,hP,all⟩ := MultipleSamples.lower hd hk hq
  refine ⟨C,P,hC,hP,?_⟩
  intro p hp
  obtain ⟨n,F,hn,ok,div,low⟩ := all p hp
  exact ⟨n,F,hn,(eq _ _ _ _).mpr ok,div,low⟩
