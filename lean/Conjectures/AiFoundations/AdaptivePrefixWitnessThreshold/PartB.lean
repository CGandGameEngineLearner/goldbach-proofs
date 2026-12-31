import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Combinatorics.SetFamily.DualVC
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Combinatorics.Hall.Finite
import Conjectures.AiFoundations.AdaptivePrefixWitnessThreshold.PartA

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
namespace PairWitness
open Finset
open scoped Classical
noncomputable section

variable {X : Type*} [Fintype X] {h q : ℕ} (b : Book X q)

def width (h j : ℕ) := 16*h*2^j

lemma width_mono (h : ℕ) {i j : ℕ} (hij : i ≤ j) :
    width h i ≤ width h j := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hij)

lemma width_le (hh : 0 < h) : width h h ≤ 2^(6*h) := by
  calc
    _ ≤ 2^4*2^h*2^h := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le)
    _ ≤ _ := by
      rw [← pow_add,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

private lemma old_sum (h j : ℕ) : (∑ i ∈ range j, width h i) ≤ width h j := by
  induction j with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ]
    apply (Nat.add_le_add_right ih _).trans
    unfold width
    rw [pow_succ]
    exact le_of_eq (by ring)

lemma one_degree (h d : ℕ) :
    (∑ i ∈ range h, if width h i ≤ d then width h i else 0) ≤ 2*d := by
  let A := (range h).filter (fun i => width h i ≤ d)
  rw [← sum_filter]
  by_cases ne : A.Nonempty
  · let j := A.max' ne
    have hj : width h j ≤ d := (mem_filter.mp (A.max'_mem ne)).2
    have sub : A ⊆ range (j+1) := fun i hi =>
      mem_range.mpr (Nat.lt_succ_of_le (le_max' A i hi))
    apply (sum_le_sum_of_subset (f:=width h) sub).trans
    rw [sum_range_succ]
    have := old_sum h j
    omega
  · change ∑ i ∈ A, width h i ≤ _
    simp [not_nonempty_iff_eq_empty.mp ne]

theorem incidence (h : ℕ) :
    ∑ j ∈ range h, width h j*(crowd b (width h j)).card ≤ 2*(Fintype.card X*(q+1)) := by
  have hit (j : ℕ) :
      width h j*(crowd b (width h j)).card =
      ∑ x, if width h j ≤ (inbox b x).card then width h j else 0 := by
    unfold crowd marks
    rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm]
    congr 2
    ext x
    simp
  simp_rw [hit]
  rw [sum_comm]
  apply (sum_le_sum fun x _ => one_degree h (inbox b x).card).trans
  rw [← mul_sum]
  apply Nat.mul_le_mul_left
  let P (x y : X) := y ∈ span b x
  rw [show ∑ y, (inbox b y).card = ∑ y, qty (fun x => P x y) from rfl,← qty_swap P]
  trans ∑ _ : X, (q+1)
  · apply sum_le_sum
    intro x _
    have eq : marks (P x) = span b x := by ext y; rw [mem_marks]
    rw [qty,eq]
    exact span_size b x
  · simp

private lemma fraction {N u a h : ℕ} (ha : 0 < a)
    (mass : 3*a*(N-u) ≤ N) :
    N^(16*h*a) ≤ 2^(16*h)*u^(16*h*a) := by
  have rate : (2*a)*N ≤ (2*a+1)*u := by
    have t : (2*a+1)*(N-u) ≤ N :=
      (Nat.mul_le_mul_right _ (show 2*a+1 ≤ 3*a by omega)).trans mass
    rw [Nat.mul_sub] at t
    have u' := Nat.sub_le_iff_le_add.mp t
    nlinarith only [u']
  have one : N^a ≤ 2*u^a := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=a) (Nat.mul_pos (by decide) ha : 0 < 2*a))
    rw [← mul_pow]
    apply (Nat.pow_le_pow_left rate a).trans
    rw [mul_pow]
    apply (Nat.mul_le_mul_right _ (SignaturePool.factor_two a)).trans
    exact le_of_eq (by ring)
  rw [mul_comm (16*h),pow_mul N,pow_mul u,← mul_pow]
  exact Nat.pow_le_pow_left one _

def Vulnerable (h s : ℕ) : Prop :=
  Fintype.card X^s ≤ 2^(16*h)*(free b s).card^s

theorem weak_level (hh : 0 < h) (b : Book X (h^2))
    (room : width h h * h^2 ≤ h * Fintype.card X) :
    ∃ j < h, Vulnerable b h (width h j) := by
  let N := Fintype.card X
  have ex : ∃ j < h, width h j*(crowd b (width h j)).card ≤ 4*h*N := by
    by_contra! no
    have z := sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hh.ne')
      (fun i hi => no i (mem_range.mp hi))
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_id] at z
    have t : h*(4*h*N) < 2*(N*(h^2+1)) := lt_of_lt_of_le z (incidence b h)
    have t' : 1 ≤ h^2 := Nat.pow_pos hh
    nlinarith only [t,Nat.mul_le_mul_left N t']
  obtain ⟨j,hj,low⟩ := ex
  let s := width h j
  have h1 : s*(root b).card ≤ h*N :=
    (Nat.mul_le_mul (width_mono h hj.le) (b none).property).trans room
  have h2 : s*(N-(free b s).card) ≤ 5*h*N := by
    have diff : N-(free b s).card ≤ (crowd b s).card + (root b).card := by
      rw [free,card_sdiff_of_subset (subset_univ _),card_univ]
      apply le_trans _ (card_union_le _ _)
      unfold N
      omega
    apply (Nat.mul_le_mul_left s diff).trans
    rw [mul_add]
    change s*(crowd b s).card ≤ _ at low
    nlinarith only [low,h1]
  refine ⟨j,hj,fraction (Nat.pow_pos (by decide)) ?_⟩
  apply Nat.le_of_mul_le_mul_left _ hh
  change h*(3*2^j*(N-(free b s).card)) ≤ h*N
  unfold s width at h2 ⊢
  nlinarith only [h2,Nat.zero_le (h*N)]

end
end PairWitness
end

section
namespace PairWitness
open Finset
open scoped Classical
noncomputable section
variable {X : Type*} {q s S m n p h : ℕ}

def RangeOK (E : Fin m → Finset X) (s S : ℕ) :=
  Thin E ∧ ∀ i, s ≤ (E i).card ∧ (E i).card ≤ S

lemma grow {E : Fin m → Finset X} {W : Finset X}
    (old : RangeOK E s S) (le : s ≤ S) (b : Book X q)
    (gainful : gain b E s W) : RangeOK (append E W) s S := by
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
    · rw [append_new,sz]; exact ⟨le_rfl,le⟩
    · rw [append_old]; exact old.2 _

variable [Fintype X]

def atRisk (E : Fin m → Finset X) (q h s : ℕ) :=
  (remain E q).filter fun b => Vulnerable b h s

def safeCap (N q h p S : ℕ) : Prop :=
  2^(16*h+1)*(S^2*(N+p*(S*(q+1))^2)) ≤ N^2

lemma safeCap.mono {N : ℕ} (ok : safeCap N q h p S) (le : m ≤ p) :
    safeCap N q h m S :=
  (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ le) N))).trans ok

omit [Fintype X] in
private lemma purge (B : Finset (Book X q)) (P : Book X q → Prop) (c : ℕ)
    (good : B.card ≤ c*(B.filter P).card)
    (A : Finset (Book X q)) (sub : A ⊆ B.filter (fun b => ¬P b)) :
    c*A.card ≤ (c-1)*B.card := by
  let l := (B.filter P).card
  let r := (B.filter (fun b => ¬P b)).card
  have eq : l+r = B.card := by
    unfold l r
    rw [card_filter,card_filter,← sum_add_distrib]
    trans ∑ _ ∈ B, (1:ℕ)
    · apply sum_congr rfl
      intro t _
      by_cases h : P t <;> simp [h]
    · simp
  apply (Nat.mul_le_mul_left c (card_le_card sub)).trans
  rw [Nat.sub_mul,one_mul]
  apply Nat.le_sub_of_add_le
  change B.card ≤ c*l at good
  change c*r+_ ≤ _
  exact (Nat.add_le_add_left good _).trans_eq (by rw [← mul_add,add_comm r l,eq])

variable [Nonempty X] (E : Fin m → Finset X)

lemma focus (old : RangeOK E s S) (hs : 2 ≤ s) (le : s ≤ S)
    (capacity : safeCap (Fintype.card X) q h m S)
    (live : (atRisk E q h s).Nonempty) :
    ∃ W, RangeOK (append E W) s S ∧ remain (append E W) q ⊆ remain E q ∧
      2^(16*h+1)*(atRisk (append E W) q h s).card ≤
        (2^(16*h+1)-1)*(atRisk E q h s).card := by
  let B := atRisk E q h s
  let P (b : Book X q) (f : Fin s → X) := gain b E s (univ.image f)
  let c := 2^(16*h+1)
  have each (b : Book X q) (hb : b ∈ B) : Fintype.card (Fin s → X) ≤ c*qty (P b) := by
    have z := (Nat.mul_le_mul_left c (Nat.mul_le_mul (Nat.pow_le_pow_left le 2)
      (forbid_bound b E (fun i => (old.2 i).2)))).trans capacity
    have ready : Vulnerable b h s := (mem_filter.mp hb).2
    have good := enough_power (a:=16*h) (free b s) (forbidden b E) hs ready z
    exact good.trans (Nat.mul_le_mul_left c (qty_mono fun f g =>
      good_draw b E (by omega) (fun i => (old.2 i).1) f g.1 g.2))
  obtain ⟨f,bound⟩ := several B P c each
  let W := univ.image f
  have pos : 0 < B.card := card_pos.mpr live
  have non : (B.filter (fun b => P b f)).Nonempty := by
    by_contra no
    rw [not_nonempty_iff_eq_empty.mp no,card_empty,mul_zero] at bound
    omega
  obtain ⟨b,hb⟩ := non
  refine ⟨W,grow old le b (mem_filter.mp hb).2,(remain_sub E q s W).trans (filter_subset _ _),?_⟩
  apply purge B (fun t => P t f) c bound
  intro t ht
  obtain ⟨u,risk⟩ := mem_filter.mp ht
  obtain ⟨v,out⟩ := mem_filter.mp (remain_sub E q s W u)
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨v,risk⟩,out⟩

lemma rounds_level (old : RangeOK E s S) (hs : 2 ≤ s) (le : s ≤ S)
    (p : ℕ) (full : safeCap (Fintype.card X) q h (m+p) S) :
    ∃ n ≤ m+p, ∃ F : Fin n → Finset X, RangeOK F s S ∧ remain F q ⊆ remain E q ∧
      (2^(16*h+1))^p*(atRisk F q h s).card ≤
        (2^(16*h+1)-1)^p*Fintype.card (Book X q) := by
  induction p with
  | zero =>
    refine ⟨m,le_rfl,E,old,fun _ hx => hx,?_⟩
    rw [pow_zero,pow_zero,one_mul,one_mul]
    exact card_le_univ _
  | succ p ih =>
    have cap := full.mono (show m+p ≤ m+p.succ by omega)
    obtain ⟨n,bd,F,valid,prev,lim⟩ := ih cap
    by_cases live : (atRisk F q h s).Nonempty
    · obtain ⟨W,next,sub,cut⟩ := focus F valid hs le (cap.mono bd) live
      refine ⟨n+1,by omega,append F W,next,sub.trans prev,?_⟩
      let c := 2^(16*h+1)
      calc
        _ = c^p*(c*(atRisk (append F W) q h s).card) := by rw [pow_succ,mul_assoc]
        _ ≤ c^p*((c-1)*(atRisk F q h s).card) := Nat.mul_le_mul_left _ cut
        _ = (c-1)*(c^p*(atRisk F q h s).card) := by ring
        _ ≤ (c-1)*((c-1)^p*Fintype.card (Book X q)) := Nat.mul_le_mul_left _ lim
        _ = (c-1)^(p+1)*Fintype.card (Book X q) := by rw [pow_succ]; ring
    · exact ⟨n,by omega,F,valid,prev,by simp [not_nonempty_iff_eq_empty.mp live]⟩

end
end PairWitness
end

section
namespace PairWitness
open Finset
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [Nonempty X] {m q h p t : ℕ}
    (E : Fin m → Finset X)

theorem cascade (hh : 0 < h) (iters : 2^(16*h+1)*t ≤ p)
    (few : (Fintype.card X+1)^(q*(Fintype.card X+1)) < 2^t)
    (j : ℕ) (hj : j ≤ h) (old : RangeOK E (width h j) (width h h))
    (cap : safeCap (Fintype.card X) q h (m+j*p) (width h h)) :
    ∃ n ≤ m+j*p, ∃ F : Fin n → Finset X, RangeOK F (width h 0) (width h h) ∧
      remain F q ⊆ remain E q ∧ ∀ b ∈ remain F q, ∀ i < j, ¬Vulnerable b h (width h i) := by
  induction j generalizing m with
  | zero => exact ⟨m,by simp,E,old,fun _ hx => hx,fun _ _ _ bad => by omega⟩
  | succ j ih =>
    have hs : 2 ≤ width h j := by
      have pos : 1 ≤ 2^j := Nat.pow_pos (by decide)
      exact (show 2 ≤ 16*1*1 by decide).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hh) pos)
    have step : RangeOK E (width h j) (width h h) :=
      ⟨old.1,fun i => ⟨(width_mono h (Nat.le_succ j)).trans (old.2 i).1,(old.2 i).2⟩⟩
    rw [Nat.succ_mul] at cap ⊢
    obtain ⟨l,bd,U,ok,sub,bound⟩ := rounds_level E step hs (width_mono h (by omega)) p
      (cap.mono (by omega))
    have gone (b : Book X q) (hb : b ∈ remain U q) : ¬Vulnerable b h (width h j) := by
      intro bad
      have pos : 1 ≤ (atRisk U q h (width h j)).card :=
        card_pos.mpr ⟨b,mem_filter.mpr ⟨hb,bad⟩⟩
      let c := 2^(16*h+1)
      have cp : 1 < c := Nat.one_lt_two_pow (by omega)
      have book : Fintype.card (Book X q) < 2^t := lt_of_le_of_lt (book_count q) few
      have gap := Nat.mul_lt_mul_of_pos_left book (Nat.pow_pos (n:=p) (show 0 < c-1 by omega))
      rw [mul_comm _ (2^t)] at gap
      have fail := lt_of_lt_of_le gap (ProperList.miss_times (show 0 < c by omega) iters)
      exact fail.not_ge ((Nat.le_mul_of_pos_right _ pos).trans bound)
    obtain ⟨n,sz,F,valid,prev,live⟩ := ih U (by omega) ok (cap.mono (by omega))
    refine ⟨n,by omega,F,valid,prev.trans sub,?_⟩
    intro b hb i hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
    · exact live b hb i lt
    exact gone b (prev hb)

theorem many_scales (hh : 0 < h) (iters : 2^(16*h+1)*t ≤ p)
    (few : (Fintype.card X+1)^(h^2*(Fintype.card X+1)) < 2^t)
    (room : width h h * h^2 ≤ h*Fintype.card X)
    (cap : safeCap (Fintype.card X) (h^2) h (h*p) (width h h)) :
    ∃ n ≤ h*p, ∃ F : Fin n → Finset X, RangeOK F (width h 0) (width h h) ∧
      ∀ R G, R.card ≤ h^2 → (∀ x, (G x).card ≤ h^2) → ¬Correct F R G := by
  let empty : Fin 0 → Finset X := Fin.elim0
  obtain ⟨n,sz,F,valid,_,live⟩ := cascade empty hh iters few h le_rfl
    ⟨fun i => i.elim0,fun i => i.elim0⟩ (by rw [zero_add]; exact cap)
  rw [zero_add] at sz
  refine ⟨n,sz,F,valid,?_⟩
  intro R G hR hG yes
  let b : Book X (h^2) := fun z => match z with
    | none => ⟨R,hR⟩
    | some x => ⟨G x,hG x⟩
  have hb : b ∈ remain F (h^2) := mem_marks.mpr ((unary_iff _ _ _).mp yes)
  obtain ⟨j,hj,weak⟩ := weak_level hh b room
  exact live b hb j hj weak

end
end PairWitness
end

section
namespace PairWitness
noncomputable section
variable {h : ℕ}

lemma square_le : h^2+1 ≤ 2^(2*h) := by
  have a : h+1 ≤ 2^h := Nat.lt_two_pow_self
  rw [mul_comm,pow_mul]
  exact (show h^2+1 ≤ (h+1)^2 by nlinarith).trans (Nat.pow_le_pow_left a 2)

private lemma log_room (hh : 0 < h) : width h h * h^2 ≤ h*2^(128*h) := by
  have u := Nat.mul_le_mul (width_le hh) (Nat.le_of_succ_le (square_le (h:=h)))
  apply u.trans
  rw [← pow_add]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (show 6*h+2*h ≤ 128*h by omega)).trans
    (Nat.le_mul_of_pos_left _ hh)

private lemma log_sparse (hh : 0 < h) :
    safeCap (2^(128*h)) (h^2) h (h*2^(180*h)) (width h h) := by
  let s := width h h
  let m := h*2^(180*h)
  have u : s*(h^2+1) ≤ 2^(8*h) := by
    apply (Nat.mul_le_mul (width_le hh) square_le).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have v : m*(s*(h^2+1))^2 ≤ 2^(197*h) := by
    have w := Nat.mul_le_mul_right (2^(180*h)) (Nat.lt_two_pow_self (n:=h)).le
    apply (Nat.mul_le_mul w (Nat.pow_le_pow_left u 2)).trans
    rw [← pow_mul,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have z : 2^(128*h)+m*(s*(h^2+1))^2 ≤ 2^(198*h) := by
    apply (Nat.add_le_add (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 128*h ≤ 197*h by omega)) v).trans
    rw [← mul_two,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply (Nat.mul_le_mul_left (2^(16*h+1)) (Nat.mul_le_mul
    (Nat.pow_le_pow_left (width_le hh) 2) z)).trans
  rw [← pow_mul,← pow_add,← pow_add,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private lemma log_catalog (hh : 0 < h) :
    (2^(128*h)+1)^(h^2*(2^(128*h)+1)) < 2^(2^(154*h)) := by
  have next : 2^(128*h)+1 ≤ 2^(128*h+1) := by
    rw [pow_succ]
    have pos : 0 < 2^(128*h) := Nat.pow_pos (by decide)
    omega
  have small : 128*h+1 ≤ 2^(8*h) := by
    calc
      _ ≤ 2^7*(h+1) := by omega
      _ ≤ 2^7*2^h := Nat.mul_le_mul_left _ Nat.lt_two_pow_self
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have exp : (128*h+1)*(h^2*(2^(128*h)+1)) < 2^(154*h) := by
    apply lt_of_le_of_lt (Nat.mul_le_mul small (Nat.mul_le_mul (Nat.le_of_succ_le square_le) next))
    rw [← pow_add,← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  apply lt_of_le_of_lt (Nat.pow_le_pow_left next (h^2*(2^(128*h)+1)))
  rw [← pow_mul]
  exact Nat.pow_lt_pow_right (by decide) exp

theorem log_squared (hh : 0 < h) :
    ∃ n ≤ h*2^(180*h), ∃ E : Fin n → Finset (Fin (2^(128*h))),
      (∀ i, 16*h ≤ (E i).card ∧ (E i).card ≤ 16*h*2^h) ∧
      Thin E ∧ primal E ≤ 2 ∧ dual E ≤ 2 ∧
      ∀ R G, R.card ≤ h^2 → (∀ x, (G x).card ≤ h^2) → ¬Correct E R G := by
  let X := Fin (2^(128*h))
  let : Nonempty X := ⟨⟨0,Nat.pow_pos (by decide)⟩⟩
  have iters : 2^(16*h+1)*2^(154*h) ≤ 2^(180*h) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨n,sz,E,ok,bad⟩ := many_scales (X:=X) hh iters
    (by rw [Fintype.card_fin]; exact log_catalog hh)
    (by rw [Fintype.card_fin]; exact log_room hh)
    (by rw [Fintype.card_fin]; exact log_sparse hh)
  refine ⟨n,sz,E,?_,ok.1,ok.1.bounds.1,ok.1.bounds.2,bad⟩
  simpa only [width,pow_zero,mul_one] using ok.2

end
end PairWitness
end

section
namespace PairWitness
open Finset
open scoped Classical
noncomputable section

variable {X I : Type*} {r a u c k : ℕ}

lemma delegate (V : Finset X) (space : V.card ≤ k) (F : Fin k → Finset X)
    (low : ∀ x, qty (fun i => x ∈ F i) ≤ r) :
    ∃ L : X → Finset X, (∀ x, (L x).card ≤ r) ∧ ∀ B, (∀ i, Meets B (F i)) →
      ∀ z ∈ V, ∃ x ∈ B, z ∈ L x := by
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥V ≤ Fintype.card (Fin k) by simpa using space)
  let S (x : X) := marks (fun i => x ∈ F i)
  let A (x : X) := univ.filter fun z : ↥V => g z ∈ S x
  refine ⟨fun x => (A x).image Subtype.val,fun x => ?_,?_⟩
  · apply card_image_le.trans
    apply le_trans _ (low x)
    exact card_le_card_of_injOn g (fun _ h => (mem_filter.mp h).2) g.injective.injOn
  intro B hb z hz
  obtain ⟨x,hx,hf⟩ := hb (g ⟨z,hz⟩)
  exact ⟨x,hx,mem_image.mpr ⟨⟨z,hz⟩,mem_filter.mpr ⟨mem_univ _,mem_marks.mpr hf⟩,rfl⟩⟩

variable [LinearOrder I] [Fintype I] (E : I → Finset X)

def Paid (r : ℕ) (i : I) := ∃ V : Finset X, V.card ≤ r ∧ Before E V i

lemma next_set (inh : ∀ i, (E i).Nonempty) (r : ℕ) :
    ∃ V : Finset X, V.card ≤ r+1 ∧ ∀ i, Paid E r i → Meets V (E i) := by
  let A := univ.filter (Paid E r)
  by_cases h : A.Nonempty
  · let t := A.max' h
    obtain ⟨U,bd,good⟩ := (mem_filter.mp (A.max'_mem h)).2
    obtain ⟨x,hx⟩ := inh t
    refine ⟨insert x U,(card_insert_le _ _).trans (Nat.add_le_add_right bd 1),?_⟩
    intro i hi
    have le : i ≤ t := le_max' A i (mem_filter.mpr ⟨mem_univ _,hi⟩)
    rcases lt_or_eq_of_le le with lt|rfl
    · obtain ⟨y,hy,p⟩ := good i lt
      exact ⟨y,mem_insert_of_mem hy,p⟩
    · exact ⟨x,mem_insert_self _ _,hx⟩
  · exact ⟨∅,by simp,fun i hi => (h ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩).elim⟩

variable [Fintype X] [Nonempty X]

lemma choose_layer (inh : ∀ i, (E i).Nonempty)
    (size : Fintype.card X ≤ 2^a) (few : (univ.image E).card < 2^u) (pos : 0 < c) :
    ∃ L : X → Finset X, (∀ x, (L x).card ≤ 4*u+1+a) ∧ ∀ B i, Before E B i →
      ¬Paid E (2*c*u) i → Paid E (2*(c*2)*u) i → ∃ x ∈ B, Meets (L x) (E i) := by
  let P := univ.filter fun i => ¬Paid E (2*c*u) i
  by_cases h : P.Nonempty
  · let t := P.min' h
    let J := {i : I // i < t}
    let F (i : J) := E i.val
    have sub : univ.image F ⊆ univ.image E := by
      intro W hw
      obtain ⟨i,_,rfl⟩ := mem_image.mp hw
      exact mem_image.mpr ⟨i.val,mem_univ _,rfl⟩
    have avoid : ¬heavy (fun i x => x ∈ F i) (2*c) := by
      intro heavy
      obtain ⟨V,bd,all⟩ := weights_hit F (Nat.mul_pos (by decide) pos)
        (lt_of_le_of_lt (card_le_card sub) few) heavy
      have no : ¬Paid E (2*c*u) t := (mem_filter.mp (P.min'_mem h)).2
      exact no ⟨V,bd,fun i hi => all ⟨i,hi⟩⟩
    obtain ⟨f,low⟩ := few_rounds F pos size (4*u+1) avoid
    obtain ⟨V,bd,hits⟩ := next_set E inh (2*(c*2)*u)
    have space : V.card ≤ c*(4*u+1) := bd.trans (by nlinarith only [pos])
    obtain ⟨L,small,use⟩ := delegate V space (fun i => F (f i)) low
    refine ⟨L,small,?_⟩
    intro B i before unpaid paid
    have le : t ≤ i := min'_le P i (mem_filter.mpr ⟨mem_univ _,unpaid⟩)
    obtain ⟨z,hz,meet⟩ := hits i paid
    obtain ⟨x,hx,out⟩ := use B (fun j => before (f j).val (lt_of_lt_of_le (f j).property le)) z hz
    exact ⟨x,hx,z,out,meet⟩
  exact ⟨fun _ => ∅,fun x => by simp,fun _ i _ no => (h ⟨i,mem_filter.mpr ⟨mem_univ _,no⟩⟩).elim⟩

theorem unary_upper (inh : ∀ i, (E i).Nonempty) (size : Fintype.card X ≤ 2^a)
    (pos : 0 < u) (few : (univ.image E).card < 2^u) :
    ∃ R F, R.card ≤ 2*u+1 ∧ (∀ x, (F x).card ≤ a*(4*u+1+a)) ∧ Correct E R F := by
  choose L small use using fun j : ℕ =>
    choose_layer E inh size few (Nat.pow_pos (n:=j) (by decide : 0 < 2))
  let F (x : X) := (range a).biUnion fun j => L j x
  obtain ⟨R,bd,start⟩ := next_set E inh (2*u)
  refine ⟨R,F,bd,fun x => ?_,?_⟩
  · exact (card_biUnion_le_card_mul _ _ _ (fun j _ => small j x)).trans (by rw [card_range])
  intro B i before _
  have solve (j : ℕ) (bound : j ≤ a) (paid : Paid E (2*2^j*u) i) :
      Meets (unary R F B) (E i) := by
    induction j with
    | zero =>
      rw [pow_zero,mul_one] at paid
      obtain ⟨x,hx,hi⟩ := start i paid
      exact ⟨x,mem_union_left _ hx,hi⟩
    | succ j ih =>
      by_cases old : Paid E (2*2^j*u) i
      · exact ih (by omega) old
      rw [pow_succ] at paid
      obtain ⟨x,hx,z,hz,hit⟩ := use j B i before old paid
      have out : z ∈ F x := mem_biUnion.mpr ⟨j,mem_range.mpr bound,hz⟩
      exact ⟨z,mem_union_right _ (mem_biUnion.mpr ⟨x,hx,out⟩),hit⟩
  apply solve a le_rfl
  have big := size.trans (Nat.le_mul_of_pos_left _ (show 0 < 2 by decide))
  refine ⟨univ,by rw [card_univ]; exact big.trans (Nat.le_mul_of_pos_right _ pos),fun j _ => ?_⟩
  obtain ⟨x,hx⟩ := inh j
  exact ⟨x,mem_univ _,hx⟩

theorem unary_vc {d : ℕ} (inh : ∀ i, (E i).Nonempty) (size : Fintype.card X+1 ≤ 2^a)
    (vc : primal E ≤ d) :
    ∃ R F, R.card ≤ 2*(a*d+1)+1 ∧ (∀ x, (F x).card ≤ a*(4*(a*d+1)+1+a)) ∧ Correct E R F := by
  have cnt : (univ.image E).card ≤ (Fintype.card X + 1)^d := by
    have eq : traces (fun i x => x ∈ E i) id = univ.image E := by
      ext S
      have h (i : I) : (marks fun x => id x ∈ E i) = E i := by ext x; simp
      simp only [mem_traces,h,mem_image,mem_univ,true_and]
    rw [← eq]
    exact slots_bound _ _ vc
  apply unary_upper E inh (Nat.le_of_succ_le size) (Nat.succ_pos _)
  apply lt_of_le_of_lt (cnt.trans (Nat.pow_le_pow_left size d))
  rw [← pow_mul]
  exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)

end
end PairWitness
end

section
namespace WitnessRate
open Finset PairWitness
open scoped Classical
noncomputable section

variable {X I : Type*} [Fintype X] [Nonempty X] [LinearOrder I] [Fintype I]
variable (E : I → Finset X) {c u : ℕ}

def Extends (S : Mixture X) (start stop : ℕ) :=
  ∀ i, ∀ B j, Before E B j → ¬Paid E start j → Paid E stop j → Meets (S.output i B) (E j)

theorem stage (inh : ∀ i, (E i).Nonempty) (size : Fintype.card X ≤ 2^u)
    (few : (univ.image E).card < 2^u) (hu : 0 < u) (hc : 0 < c) :
    ∃ S : Mixture X, Cheap S (fun b => fee (17*u) (b+1) c) ∧
      Extends E S (8*c*u) (8*(c*2)*u) := by
  let P := univ.filter fun i => ¬Paid E (8*c*u) i
  by_cases h : P.Nonempty
  · let t := P.min' h
    let J := {i : I // i < t}
    let F (i : J) := E i.val
    have sub : univ.image F ⊆ univ.image E := by
      intro W hw
      obtain ⟨i,_,rfl⟩ := mem_image.mp hw
      exact mem_image.mpr ⟨i.val,mem_univ _,rfl⟩
    have avoid : ¬heavy (fun i x => x ∈ F i) (2*(4*c)) := by
      intro high
      obtain ⟨V,bd,all⟩ := weights_hit F (by positivity : 0 < 2*(4*c))
        (lt_of_le_of_lt (card_le_card sub) few) high
      have no : ¬Paid E (8*c*u) t := (mem_filter.mp (P.min'_mem h)).2
      rw [← mul_assoc 2 4 c] at bd
      exact no ⟨V,bd,fun i hi => all ⟨i,hi⟩⟩
    obtain ⟨f,low⟩ := few_rounds F (by positivity : 0 < 4*c) size u avoid
    obtain ⟨V,bd,hits⟩ := next_set E inh (8*(c*2)*u)
    have cost : Fintype.card ↥V ≤ 17*u*c := by
      rw [Fintype.card_coe]
      exact bd.trans (by nlinarith only [show 1 ≤ u*c from Nat.mul_pos hu hc])
    let A := Fin (4*c*u)
    let : Nonempty A := ⟨⟨0,by positivity⟩⟩
    let w (i : Fin (Fintype.card ↥V)) := ((Fintype.equivFin ↥V).symm i).val
    let D (i : A) := F (f i)
    let S : Mixture X := ⟨Fin (Fintype.card ↥V) → A × A, inferInstance,inferInstance,
      prizes w D,prizes_local w D⟩
    refine ⟨S,fun B => layer_cost w D hc hu (Fintype.card_fin _) low cost B,?_⟩
    intro g B i before no yes
    have le : t ≤ i := min'_le P i (mem_filter.mpr ⟨mem_univ _,no⟩)
    obtain ⟨x,hx,ok⟩ := hits i yes
    let j := Fintype.equivFin ↥V ⟨x,hx⟩
    have eq : w j = x := by simp [w,j]
    refine ⟨w j,?_,eq.symm ▸ ok⟩
    exact prizes_all w D g B (fun a => before (f a).val (lt_of_lt_of_le (f a).property le)) j
  exact ⟨blanks X,blank_ok _ _,fun _ _ i _ no => (h ⟨i,mem_filter.mpr ⟨mem_univ _,no⟩⟩).elim⟩

theorem stages (inh : ∀ i, (E i).Nonempty) (size : Fintype.card X ≤ 2^u)
    (few : (univ.image E).card < 2^u) (hu : 0 < u) (m : ℕ) (hc : 0 < c) :
    ∃ S : Mixture X, Cheap S (fun b => credit (17*u) (b+1) c+m) ∧
      Extends E S (8*c*u) (8*(c*2^m)*u) := by
  induction m generalizing c with
  | zero =>
    rw [pow_zero,mul_one]
    exact ⟨blanks X,blank_ok _ _,fun _ _ _ _ no yes => (no yes).elim⟩
  | succ m ih =>
    obtain ⟨S,cost,x⟩ := stage E inh size few hu hc
    obtain ⟨T,rest,y⟩ := ih (c:=c*2) (by positivity)
    refine ⟨combine S T,cheaper (cheap_union cost rest) (fun b => ?_),?_⟩
    · have a := charge_next hc (17*u) (b+1)
      omega
    intro i B j before no yes
    by_cases p : Paid E (8*(c*2)*u) j
    · obtain ⟨w,hw,ok⟩ := x i.1 B j before no p
      exact ⟨w,mem_union_left _ hw,ok⟩
    rw [show c*2^(m+1) = c*2*2^m by rw [pow_succ]; ring] at yes
    obtain ⟨w,hw,ok⟩ := y i.2 B j before p yes
    exact ⟨w,mem_union_right _ hw,ok⟩

end
end WitnessRate
end

section
namespace WitnessRate
open Finset PairWitness
open scoped Classical
noncomputable section

variable {A X : Type*} [Fintype A] {s : ℕ}

theorem repair (P : A → Prop) (large : Fintype.card A ≤ 2*qty P) :
    ∃ f : A → A, (∀ a, P (f a)) ∧ (∀ a, P a → f a = a) ∧
      ∀ Q : A → Prop, qty (fun a => Q (f a)) ≤ 2*qty Q := by
  let S := marks P
  let T := marks fun a => ¬ P a
  have bound : Fintype.card ↥T ≤ Fintype.card ↥S := by
    rw [Fintype.card_coe,Fintype.card_coe]
    change qty (fun a => ¬ P a) ≤ qty P
    have := qty_not P
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le bound
  let f (a : A) := if h : P a then a else (e ⟨a,mem_marks.mpr h⟩).val
  have fix (a) (ha : P a) : f a = a := dite_eq_left ha
  refine ⟨f,?_,fix,?_⟩
  · intro a
    by_cases ha : P a
    · rwa [fix a ha]
    rw [show f a = (e ⟨a,mem_marks.mpr ha⟩).val from dite_eq_right ha]
    exact mem_marks.mp (e _).property
  intro Q
  let v : ↥(marks fun a => Q (f a)) → Bool × ↥(marks Q) :=
    fun a => (decide (P a.val),⟨f a.val,mem_marks.mpr ((mem_marks (p:=fun a => Q (f a))).mp a.property)⟩)
  have inj : Function.Injective v := by
    intro a b eq
    have val : f a.val = f b.val := congrArg (fun t => t.2.val) eq
    have tag : decide (P a.val) = decide (P b.val) := congrArg Prod.fst eq
    by_cases ha : P a.val
    · have hb : P b.val := by simpa [ha] using tag.symm
      rw [fix _ ha,fix _ hb] at val
      exact Subtype.ext val
    have hb : ¬P b.val := by simpa [ha] using tag.symm
    simp only [f,dite_eq_right ha,dite_eq_right hb] at val
    exact Subtype.ext (congrArg (fun t : ↥T => t.val) (e.injective (Subtype.ext val)))
  have res := Fintype.card_le_of_injective v inj
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe,Fintype.card_coe] at res
  exact res

variable [Fintype X]

lemma all_in (W : Finset X) (s : ℕ) :
    qty (fun f : Fin s → X => univ.image f ⊆ W) ≤ W.card^s := by
  let A := marks (fun f : Fin s → X => univ.image f ⊆ W)
  let g : ↥A → Fin s → ↥W := fun f i =>
    ⟨f.val i,(mem_marks.mp f.property) (mem_image_of_mem f.val (mem_univ i))⟩
  have inj : Function.Injective g := by
    intro a b eq
    exact Subtype.ext (funext fun i => congrArg (fun u => (u i).val) eq)
  have le := Fintype.card_le_of_injective g inj
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,Fintype.card_coe] at le
  exact le

lemma snoc_count {m : ℕ} (P : (Fin (m+1) → X) → Prop)
    (Q : (Fin m → X) → Prop) (c d : ℕ)
    (row : ∀ u : Fin m → X,
      c*qty (fun x => P (Fin.snoc (α:=fun _ => X) u x)) ≤ if Q u then d else 0) :
    c*qty P ≤ d*qty Q := by
  let e := (Equiv.prodComm (Fin m → X) X).trans (Fin.snocEquiv (n:=m) fun _ => X)
  rw [← qty_equiv e P]
  change c*qty (fun v : (Fin m → X) × X => P (Fin.snoc (α:=fun _ => X) v.1 v.2)) ≤ _
  rw [qty_curry (fun u x => P (Fin.snoc (α:=fun _ => X) u x)),
    mul_sum,qty_sum Q,mul_sum]
  apply sum_le_sum
  intro u _
  apply (row u).trans
  by_cases h : Q u <;> simp [h]

lemma enough_product {m : ℕ} :
    Fintype.card (Fin (m+1) → A) = Fintype.card A * Fintype.card (Fin m → A) := by
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,pow_succ,mul_comm]

end
end WitnessRate
end

section
namespace WitnessRate
open Finset PairWitness
open scoped Classical
noncomputable section

variable {X : Type*} {s m t p : ℕ} (E : Fin m → Finset X)

def Fresh (W : Finset X) : Prop :=
  ∀ i, ∀ x ∈ E i, x ∈ W → ∀ z ∈ E i, z ∈ W → x = z

def Pass (b : Book X t) (H W : Finset X) : Prop :=
  ¬Meets W H ∧ ∀ i, ∀ x ∈ cloud b (E i), x ∈ W →
    ∀ z ∈ cloud b (E i), z ∈ W → x = z

def Admissible (f : Fin s → X) : Prop :=
  (univ.image f).card = s ∧ Fresh E (univ.image f)

lemma add_valid (h : Legal E s) {W : Finset X} (hw : W.card = s) (z : Fresh E W) :
    Legal (append E W) s := by
  constructor
  · intro i j ne
    cases i using Fin.lastCases <;> cases j using Fin.lastCases
    · exact (ne rfl).elim
    · rename_i j
      rw [append_old,append_new]
      exact fun x hx hy y tx ty => z j x hy hx y ty tx
    · rename_i i
      rw [append_new,append_old]
      exact z i
    · rename_i i j
      rw [append_old,append_old]
      exact h.1 i j (fun e => ne (congrArg Fin.castSucc e))
  · intro i
    cases i using Fin.lastCases
    · rwa [append_new]
    · rw [append_old,h.2]

variable [Fintype X]

def Spare (N s t p : ℕ) := 2^(s+1)*(s^2*(N+p*(s*(t+1))^2)) ≤ N^2

lemma accepted (b : Book X t) {H : Finset X} {f : Fin s → X}
    (away : ∀ i, f i ∈ univ \ H) (good : avoids (forbidden b E) f) :
    Admissible E f ∧ Pass E b H (univ.image f) := by
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    apply good i j ne
    rw [eq]
    exact mem_union_left _ (mem_image.mpr ⟨f j,mem_univ _,rfl⟩)
  have unique (i : Fin m) (x) (hx : x ∈ cloud b (E i)) (xt : x ∈ univ.image f)
      (z) (hz : z ∈ cloud b (E i)) (zt : z ∈ univ.image f) : x = z := by
    obtain ⟨a,_,rfl⟩ := mem_image.mp xt
    obtain ⟨c,_,rfl⟩ := mem_image.mp zt
    by_cases e : a = c
    · rw [e]
    exact (good a c e (mem_union_right _ (mem_biUnion.mpr
      ⟨i,mem_univ _,mem_product.mpr ⟨hx,hz⟩⟩))).elim
  refine ⟨⟨by rw [card_image_of_injective _ inj,card_fin],?_⟩,?_,unique⟩
  · have self (i : Fin m) : E i ⊆ cloud b (E i) :=
      fun x hx => mem_biUnion.mpr ⟨x,hx,mem_insert_self _ _⟩
    exact fun i x hx xt z hz zt => unique i x (self i hx) xt z (self i hz) zt
  · rintro ⟨x,hx,hy⟩
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    exact (mem_sdiff.mp (away a)).2 hy

lemma available (hs : 2 ≤ s) (sparse : Spare (Fintype.card X) s t p)
    (sz : m ≤ p) (h : Legal E s) (b : Book X t) (H : Finset X) (a : ℕ) (le : a ≤ s)
    (plenty : Fintype.card X^s ≤ 2^a*(univ \ H).card^s) :
    Fintype.card (Fin s → X) ≤ 2^(a+1) * qty (fun f : Fin s → X =>
      Admissible E f ∧ Pass E b H (univ.image f)) := by
  have bd : 2^(a+1)*(s^2*(forbidden b E).card) ≤ Fintype.card X^2 := by
    apply le_trans _ sparse
    apply Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
    apply Nat.mul_le_mul_left
    apply (forbid_bound b E (fun i => (h.2 i).le)).trans
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ sz) _
  exact (enough_power (univ \ H) (forbidden b E) hs plenty bd).trans
    (Nat.mul_le_mul_left _ (qty_mono fun _ g => accepted E b g.1 g.2))

structure Sampler (X : Type*) [Fintype X] (s t : ℕ) (E : Fin m → Finset X) where
  emit : (Fin s → X) → Finset X
  valid : ∀ f, (emit f).card = s ∧ Fresh E (emit f)
  target : ∀ (b : Book X t) (H : Finset X), 2*H.card ≤ Fintype.card X →
    Fintype.card (Fin s → X) ≤ 2^(s+1)*qty (fun f => Pass E b H (emit f))
  limited : ∀ K : Finset X, qty (fun f => emit f ⊆ K) ≤ 2*K.card^s

theorem sample_step (hs : 2 ≤ s) (sparse : Spare (Fintype.card X) s t p)
    (sz : m ≤ p) (h : Legal E s) : Nonempty (Sampler X s t E) := by
  let empty : Book X t := fun _ => ⟨∅,by simp⟩
  have big := available E hs sparse sz h empty ∅ 0 (by omega) (by simp)
  have ok : Fintype.card (Fin s → X) ≤ 2 * qty (Admissible (s:=s) E) :=
    big.trans (Nat.mul_le_mul_left _ (qty_mono fun _ g => g.1))
  obtain ⟨f,sound,same,cap⟩ := repair _ ok
  refine ⟨⟨fun a => univ.image (f a),sound,?_,fun K =>
    (cap fun g => univ.image g ⊆ K).trans (Nat.mul_le_mul_left _ (all_in K s))⟩⟩
  intro b H room
  have plenty : Fintype.card X^s ≤ 2^s*(univ \ H).card^s := by
    rw [← mul_pow,card_univ_sdiff]
    exact Nat.pow_le_pow_left (by omega) _
  apply (available E hs sparse sz h b H s le_rfl plenty).trans
  apply Nat.mul_le_mul_left
  exact qty_mono fun x hy => by rw [same x hy.1]; exact hy.2

end
end WitnessRate
end

section
namespace WitnessRate
open Finset PairWitness
open scoped Classical
noncomputable section

variable {X : Type*} {s m p t : ℕ}

def Escapes (E : Fin m → Finset X) (b : Book X t) (H : Finset X) : Prop :=
  ∃ i, ¬Meets (E i) H ∧ ∀ j < i, ∀ x ∈ cloud b (E j), x ∈ E i →
    ∀ z ∈ cloud b (E j), z ∈ E i → x = z

lemma reject (E : Fin m → Finset X) (W : Finset X) (b : Book X t) (H : Finset X)
    (bad : ¬Escapes (append E W) b H) :
    ¬Escapes E b H ∧ ¬Pass E b H W := by
  constructor
  · rintro ⟨i,ok,h⟩
    apply bad
    refine ⟨i.castSucc,by rwa [append_old],?_⟩
    intro j lt
    cases j using Fin.lastCases with
    | last => exact ((Fin.castSucc_lt_last i).not_ge lt.le).elim
    | cast j =>
      rw [append_old,append_old]
      exact h j (Fin.castSucc_lt_castSucc_iff.mp lt)
  · rintro ⟨ok,h⟩
    apply bad
    refine ⟨Fin.last m,by rwa [append_new],?_⟩
    intro j lt
    cases j using Fin.lastCases with
    | last => exact (lt_irrefl _ lt).elim
    | cast j =>
      rw [append_old,append_new]
      exact h j

def restriction (J : Finset (Fin (m+1))) :=
  univ.filter fun i : Fin m => i.castSucc ∈ J

lemma size_rest (J : Finset (Fin (m+1))) :
    (restriction J).card = (J.erase (Fin.last m)).card := by
  rw [← card_image_of_injective _ (Fin.castSucc_injective m)]
  congr 1
  ext i
  cases i using Fin.lastCases with
  | last =>
    constructor
    · rintro h
      obtain ⟨a,_,e⟩ := mem_image.mp h
      exact ((Fin.castSucc_lt_last a).ne e).elim
    · simp
  | cast i =>
    constructor
    · intro h
      obtain ⟨a,ha,e⟩ := mem_image.mp h
      rw [← e]
      exact mem_erase.mpr ⟨(Fin.castSucc_lt_last a).ne,(mem_filter.mp ha).2⟩
    · intro h
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,(mem_erase.mp h).2⟩,rfl⟩

def Inside (E : Fin m → Finset X) (J : Finset (Fin m)) (K : Finset X) :=
  ∀ i ∈ J, E i ⊆ K

abbrev Draw (X : Type*) (s m : ℕ) := Fin m → Fin s → X
abbrev Rows (X : Type*) (m : ℕ) := Fin m → Finset X

variable [Fintype X]

structure Stream (X : Type*) [Fintype X] (s t m : ℕ) where
  make : Draw X s m → Rows X m
  valid : ∀ u, Legal (make u) s
  misses : ∀ (b : Book X t) (H : Finset X), 2*H.card ≤ Fintype.card X →
    (2^(s+1))^m * qty (fun f => ¬Escapes (make f) b H) ≤
      (2^(s+1)-1)^m * Fintype.card (Draw X s m)
  rare : ∀ (J : Finset (Fin m)) (K : Finset X), (Fintype.card X^s)^J.card * qty (fun f => Inside (make f) J K) ≤
    (2*K.card^s)^J.card * Fintype.card (Draw X s m)

lemma empty_stream (X : Type*) [Fintype X] (s t : ℕ) : Nonempty (Stream X s t 0) := by
  refine ⟨⟨fun _ => Fin.elim0,fun _ => ⟨fun i => i.elim0,fun i => i.elim0⟩,?_,?_⟩⟩
  · intro b H hh
    rw [pow_zero,pow_zero,one_mul,one_mul]
    exact qty_le _
  intro J K
  have j : J.card = 0 := by
    have x := card_le_univ J
    rw [Fintype.card_fin] at x
    omega
  rw [j,pow_zero,pow_zero,one_mul,one_mul]
  exact qty_le _

variable (S : Stream X s t m) (next : ∀ f, Sampler X s t (S.make f))

def continued (u : Draw X s (m+1)) : Rows X (m+1) :=
  append (S.make (Fin.init u)) ((next (Fin.init u)).emit (u (Fin.last m)))

lemma next_row (u : Draw X s m) (x : Fin s → X) :
    continued S next (Fin.snoc (α:=fun _ => Fin s → X) u x) =
      append (S.make u) ((next u).emit x) := by
  let g (f : Draw X s m) := (next f).emit
  change append (S.make (Fin.init (Fin.snoc (α:=fun _ => Fin s → X) u x)))
    (g (Fin.init (Fin.snoc (α:=fun _ => Fin s → X) u x)) _ ) = _
  simp only [Fin.init_snoc,Fin.snoc_last]
  rfl

theorem lose (b : Book X t) (H : Finset X) (hh : 2*H.card ≤ Fintype.card X) :
    (2^(s+1))^(m+1) * qty (fun f => ¬Escapes (continued S next f) b H) ≤
      (2^(s+1)-1)^(m+1) * Fintype.card (Draw X s (m+1)) := by
  let c := 2^(s+1)
  let D := Fintype.card (Fin s → X)
  let P (f) := ¬Escapes (continued S next f) b H
  let Q (f) := ¬Escapes (S.make f) b H
  have step : c*qty P ≤ ((c-1)*D)*qty Q := by
    apply snoc_count
    intro u
    have sub (x) (hx : P (Fin.snoc (α:=fun _ => Fin s → X) u x)) :
        Q u ∧ ¬Pass (S.make u) b H ((next u).emit x) := by
      unfold P at hx
      rw [next_row] at hx
      exact reject _ _ _ _ hx
    by_cases hu : Q u
    · rw [ite_eq_left hu]
      apply (Nat.mul_le_mul_left _ (qty_mono fun x h => (sub x h).2)).trans
      have d := (next u).target b H hh
      have e := qty_not (fun x => Pass (S.make u) b H ((next u).emit x))
      change D ≤ c*_ at d
      change _ + _ = D at e
      have v := congrArg (fun z => c*z) e
      rw [mul_add] at v
      rw [Nat.sub_mul,one_mul]
      apply Nat.le_sub_of_add_le
      omega
    · rw [ite_eq_right hu]
      have z := qty_mono (P:=fun x => P (Fin.snoc (α:=fun _ => Fin s → X) u x))
        (Q:=fun _ => False) fun x h => (hu (sub x h).1).elim
      have h0 := Nat.eq_zero_of_le_zero (z.trans (show qty (fun _ : Fin s → X => False) ≤ 0 by simp [qty,marks]))
      rw [h0,mul_zero]
  have du : Fintype.card (Draw X s (m+1)) = D * Fintype.card (Draw X s m) :=
    enough_product
  calc
    _ = c^m * (c*qty P) := by rw [pow_succ,mul_assoc]
    _ ≤ c^m * (((c-1)*D)*qty Q) := Nat.mul_le_mul_left _ step
    _ = ((c-1)*D)*(c^m*qty Q) := by ring
    _ ≤ ((c-1)*D)*((c-1)^m * Fintype.card (Draw X s m)) :=
      Nat.mul_le_mul_left _ (S.misses b H hh)
    _ = _ := by rw [du,pow_succ]; dsimp [c]; ring

end
end WitnessRate
end

section
namespace WitnessRate
open Finset PairWitness
open scoped Classical
noncomputable section

variable {X : Type*} [Fintype X] {s m p t : ℕ}
variable (S : Stream X s t m) (next : ∀ f, Sampler X s t (S.make f))

theorem confined (J : Finset (Fin (m+1))) (K : Finset X) :
    (Fintype.card X^s)^J.card * qty (fun f => Inside (continued S next f) J K) ≤
    (2*K.card^s)^J.card * Fintype.card (Draw X s (m+1)) := by
  let P (u) := Inside (continued S next u) J K
  let Q (u) := Inside (S.make u) (restriction J) K
  let D := Fintype.card (Fin s → X)
  have du : Fintype.card (Draw X s (m+1)) = D * Fintype.card (Draw X s m) :=
    enough_product
  have dn : Fintype.card X^s = D := by simp [D]
  have old : D^(restriction J).card*qty Q ≤ (2*K.card^s)^(restriction J).card *
      Fintype.card (Draw X s m) := by rw [← dn]; exact S.rare _ K
  have back (u : Draw X s m) (x) (h : P (Fin.snoc (α:=fun _ => Fin s → X) u x)) :
      Q u ∧ (Fin.last m ∈ J → (next u).emit x ⊆ K) := by
    unfold P at h
    rw [next_row] at h
    constructor
    · intro i hi
      simpa only [append_old] using h i.castSucc (mem_filter.mp hi).2
    · intro hi
      simpa only [append_new] using h _ hi
  rw [du,dn]
  by_cases last : Fin.last m ∈ J
  · have step : 1*qty P ≤ (2*K.card^s)*qty Q := by
      apply snoc_count
      intro u
      rw [one_mul]
      by_cases h : Q u
      · rw [ite_eq_left h]
        exact (qty_mono fun x ok => (back u x ok).2 last).trans ((next u).limited K)
      rw [ite_eq_right h]
      apply le_trans _ (show qty (fun _ : Fin s → X => False) ≤ 0 by simp [qty,marks])
      exact qty_mono fun x ok => h (back u x ok).1
    rw [one_mul] at step
    have size : J.card = (restriction J).card+1 := by
      rw [size_rest,card_erase_add_one last]
    rw [size,pow_succ,pow_succ]
    calc
      _ ≤ _ := Nat.mul_le_mul_left _ step
      _ = (D*(2*K.card^s)) * (D^(restriction J).card * qty Q) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ old
      _ = _ := by ring
  have step : 1*qty P ≤ D*qty Q := by
    apply snoc_count
    intro u
    rw [one_mul]
    by_cases h : Q u
    · rw [ite_eq_left h]
      exact qty_le _
    rw [ite_eq_right h]
    apply le_trans _ (show qty (fun _ : Fin s → X => False) ≤ 0 by simp [qty,marks])
    exact qty_mono fun x ok => h (back u x ok).1
  rw [one_mul] at step
  have size : J.card = (restriction J).card := by
    rw [size_rest,erase_eq_of_notMem last]
  rw [size]
  calc
    _ ≤ _ := Nat.mul_le_mul_left _ step
    _ = D * (D^(restriction J).card * qty Q) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ old
    _ = _ := by ring

theorem stream_exists (hs : 2 ≤ s) (sparse : Spare (Fintype.card X) s t p) :
    Nonempty (Stream X s t p) := by
  suffices ∀ m ≤ p, Nonempty (Stream X s t m) from this _ le_rfl
  intro m
  induction m with
  | zero => exact fun _ => empty_stream _ _ _
  | succ m ih =>
    intro mp
    obtain ⟨S⟩ := ih (by omega)
    let draw (u) := Classical.choice (sample_step _ hs sparse (by omega) (S.valid u))
    refine ⟨⟨continued S draw,fun u => ?_,lose S draw,confined S draw⟩⟩
    exact add_valid _ (S.valid _) ((draw _).valid _).1 ((draw _).valid _).2

end
end WitnessRate
end

section
namespace WitnessRate
open Finset PairWitness
open scoped Classical
noncomputable section

variable {X A B : Type*} {s m t u l v : ℕ}

lemma add_losses [Fintype A] (S : Finset B) (Q : B → A → Prop) (c : ℕ)
    (bad : A → Prop) (ex : ∀ a, bad a → ∃ b ∈ S, Q b a)
    (each : ∀ b ∈ S, c*S.card*qty (Q b) ≤ Fintype.card A) :
    c*qty bad ≤ Fintype.card A := by
  by_cases h : 0 < S.card
  · apply Nat.le_of_mul_le_mul_left _ h
    have one := sum_le_sum each
    rw [← mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id] at one
    rw [← mul_assoc,mul_comm S.card]
    apply le_trans _ one
    apply Nat.mul_le_mul_left
    apply le_trans _ (card_biUnion_le (s:=S) (t:=fun b => marks (Q b)))
    apply card_le_card
    intro x hx
    obtain ⟨b,hb,ok⟩ := ex x (mem_marks.mp hx)
    exact mem_biUnion.mpr ⟨b,hb,mem_marks.mpr ok⟩
  have no : marks bad = ∅ := by
    refine eq_empty_of_forall_notMem fun a ha => ?_
    obtain ⟨b,hb,_⟩ := ex a (mem_marks.mp ha)
    exact h (card_pos.mpr ⟨b,hb⟩)
  rw [qty,no,card_empty,mul_zero]
  exact Nat.zero_le _

def Expansion (E : Rows X m) (l u : ℕ) :=
  ∀ J : Finset (Fin m), J.card ≤ u → l*J.card ≤ (J.biUnion E).card

variable [Fintype X]

def Complete (E : Rows X m) (t : ℕ) :=
  ∀ (H : Finset X) (b : Book X t), 2*H.card ≤ Fintype.card X → Escapes E b H

def Frame (E : Rows X m) (s t l u : ℕ) :=
  Legal E s ∧ Expansion E l u ∧ Complete E t

variable (S : Stream X s t m)

lemma exceptional (catalog : 4*2^Fintype.card X *
    (Fintype.card X+1)^(t*(Fintype.card X+1)) ≤ 2^v) (many : 2^(s+1)*v ≤ m) :
    4*qty (fun f => ¬ Complete (S.make f) t) ≤ Fintype.card (Draw X s m) := by
  let A := (Finset X) × Book X t
  let tests := univ.filter fun a : A => 2*a.1.card ≤ Fintype.card X
  let fail (a : A) (f) := ¬Escapes (S.make f) a.2 a.1
  apply add_losses tests fail
  · intro u h
    unfold Complete at h
    push Not at h
    obtain ⟨H,b,le,z⟩ := h
    exact ⟨(H,b),mem_filter.mpr ⟨mem_univ _,le⟩,z⟩
  intro a ha
  have few : 4*tests.card ≤ 2^v := by
    apply le_trans _ catalog
    apply le_trans (Nat.mul_le_mul_left _ (card_le_univ tests))
    unfold A
    rw [Fintype.card_prod,Fintype.card_finset,← mul_assoc]
    exact Nat.mul_le_mul_left _ (book_count _)
  have div := ProperList.miss_times (show 0 < 2^(s+1) by positivity) many
  have raw := S.misses a.2 a.1 (mem_filter.mp ha).2
  let z := 2^(s+1)-1
  have pos : 0 < z := Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=m) pos)
  rw [← mul_assoc]
  apply le_trans _ raw
  apply Nat.mul_le_mul_right
  rw [mul_comm (2^v)] at div
  exact (Nat.mul_le_mul_left _ few).trans div

def SmallSpace (N s m l u : ℕ) :=
  4*u*((m+1)*(N+1)^l)*(2*(l*u)^s) ≤ N^s

def cramped (E : Rows X m) (l j : ℕ) :=
  ∃ J : Finset (Fin m), J.card = j ∧ (J.biUnion E).card < l*j

lemma narrow [Nonempty X] {j : ℕ} (space : SmallSpace (Fintype.card X) s m l u)
    (pos : 0 < j) (size : j ≤ u) :
    4*u*qty (fun f => cramped (S.make f) l j) ≤ Fintype.card (Draw X s m) := by
  let N := Fintype.card X
  let M := (m+1)*(N+1)^l
  let small := univ.filter fun K : Finset X => K.card ≤ l*j
  let D : Finset (Finset (Fin m) × Finset X) := univ.powersetCard j ×ˢ small
  let P (d : Finset (Fin m) × Finset X) (f) := Inside (S.make f) d.1 d.2
  apply add_losses D P
  · rintro f ⟨J,hj,bd⟩
    refine ⟨(J,J.biUnion (S.make f)),mem_product.mpr
      ⟨mem_powersetCard.mpr ⟨subset_univ _,hj⟩,mem_filter.mpr ⟨mem_univ _,bd.le⟩⟩,?_⟩
    exact fun i hi _ hx => mem_biUnion.mpr ⟨i,hi,hx⟩
  rintro ⟨J,K⟩ hk
  obtain ⟨a,b⟩ := mem_product.mp hk
  have ji : J.card = j := (mem_powersetCard.mp a).2
  have kn : K.card ≤ l*j := (mem_filter.mp b).2
  have bd : D.card ≤ M^j := by
    unfold D M
    rw [card_product,mul_pow,← pow_mul]
    apply Nat.mul_le_mul
    · have w := count_slots (e:=j) (univ.powersetCard j : Finset (Finset (Fin m)))
        (fun _ h => (mem_powersetCard.mp h).2.le)
      rwa [Fintype.card_fin] at w
    · exact count_slots small fun _ h => (mem_filter.mp h).2
  have line : 4*u*M*(2*K.card^s) ≤ N^s := by
    apply le_trans _ space
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (kn.trans (Nat.mul_le_mul_left _ size)) _))
  have rate : 4*u*D.card*(2*K.card^s)^j ≤ (N^s)^j := by
    apply le_trans _ (Nat.pow_le_pow_left line j)
    rw [mul_pow (4*u*M) (2*K.card^s),mul_pow (4*u) M]
    have h : 4*u ≤ (4*u)^j := Nat.le_self_pow (by omega) _
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h bd)
  have low := S.rare J K
  rw [ji] at low
  have pn : 0 < (N^s)^j := Nat.pow_pos (Nat.pow_pos Fintype.card_pos)
  apply Nat.le_of_mul_le_mul_left _ pn
  rw [mul_left_comm]
  apply le_trans (Nat.mul_le_mul_left _ low)
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ rate

end
end WitnessRate
end

section
namespace WitnessRate
open Finset PairWitness
open scoped Classical
noncomputable section

variable {X I : Type*} [Fintype X] {u d a : ℕ}

def exceeds (P : Finset X → Finset X) (u : ℕ) (B : Finset X) :=
  100*u*(B.card+1) < (P B).card

lemma exceptional_mass (S : Mixture X) (size : Fintype.card X + 1 ≤ 2^u) (pos : 0 < u)
    (mom : Cheap S (fun b => credit (17*u) (b+1) 1+u)) (B : Finset X) :
    2*(Fintype.card X+1)*(Fintype.card X+1)^B.card *
       qty (fun i => exceeds (S.output i) u B) ≤ Fintype.card S.Index := by
  let k := 100*u*(B.card+1)
  let e := credit (17*u) (B.card+1) 1+u
  let D := 2*(Fintype.card X+1)*(Fintype.card X+1)^B.card
  let L := marks fun i => exceeds (S.output i) u B
  have main : L.card * 2^k ≤ Fintype.card S.Index * 2^e := by
    calc
      _ = ∑ _ ∈ L, 2^k := by simp
      _ ≤ ∑ i ∈ L, 2^(S.output i B).card :=
        sum_le_sum fun i hi => Nat.pow_le_pow_right (by decide)
          (le_of_lt ((mem_marks (p:=fun j => exceeds (S.output j) u B)).mp hi))
      _ ≤ ∑ i, 2^(S.output i B).card := sum_le_sum_of_subset (subset_univ _)
      _ ≤ _ := mom B
  have many : D * 2^e ≤ 2^k := by
    have a := Nat.mul_le_mul (Nat.mul_le_mul_left 2 size) (Nat.pow_le_pow_left size B.card)
    apply (Nat.mul_le_mul_right (2^e) a).trans
    change 2^1*2^u*(2^u)^B.card*2^e ≤ _
    rw [← pow_mul,← pow_add,← pow_add,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have z := first_credit (17*u) (B.card+1) (Nat.succ_pos _)
    unfold e k
    nlinarith only [z,pos,show (0:ℕ) ≤ u*B.card by omega]
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=e) (by decide : 0 < 2))
  change D*L.card*2^e ≤ _
  rw [mul_comm D,mul_assoc]
  exact (Nat.mul_le_mul_left _ many).trans main

theorem one_draw (S : Mixture X) (size : Fintype.card X+1 ≤ 2^u) (pos : 0 < u)
    (mom : Cheap S (fun b => credit (17*u) (b+1) 1+u)) :
    ∃ i, ∀ B, (S.output i B).card ≤ 100*u*(B.card+1) := by
  let N := Fintype.card X
  let fail (i : S.Index) := ∃ B, exceeds (S.output i) u B
  let F (b : ℕ) (i : S.Index) := ∃ B : Finset X, B.card = b ∧ exceeds (S.output i) u B
  have low : 2*qty fail ≤ Fintype.card S.Index := by
    apply add_losses (range (N+1)) F
    · rintro i ⟨B,h⟩
      exact ⟨B.card,mem_range.mpr (Nat.lt_succ_of_le (card_le_univ _)),B,rfl,h⟩
    intro b _
    rw [card_range]
    let A : Finset (Finset X) := univ.powersetCard b
    apply add_losses A (fun B i => exceeds (S.output i) u B)
    · rintro i ⟨B,eq,h⟩
      exact ⟨B,mem_powersetCard.mpr ⟨subset_univ _,eq⟩,h⟩
    intro B hb
    have le : A.card ≤ (N+1)^B.card := by
      rw [(mem_powersetCard.mp hb).2]
      exact count_slots A fun _ h => (mem_powersetCard.mp h).2.le
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ le)).trans
      (exceptional_mass S size pos mom B)
  by_contra! no
  have all : marks fail = univ := by
    apply eq_univ_of_forall
    intro i
    obtain ⟨B,h⟩ := no i
    exact mem_marks.mpr ⟨B,h⟩
  rw [qty,all,card_univ] at low
  have z : 0 < Fintype.card S.Index := Fintype.card_pos
  omega

variable [Nonempty X] [LinearOrder I] [Fintype I] (E : I → Finset X)

theorem rate_upper (live : ∀ i, (E i).Nonempty) (size : Fintype.card X+1 ≤ 2^u)
    (few : (univ.image E).card < 2^u) :
    ∃ P, Local P 2 ∧ (∀ B i, Before E B i → Meets (P B) (E i)) ∧
      ∀ B, (P B).card ≤ 128*u*(B.card+1) := by
  have pos : 0 < u := by
    have z : 0 < Fintype.card X := Fintype.card_pos
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at size
    omega
  obtain ⟨S,mom,ok⟩ := stages E live (Nat.le_of_succ_le size) few pos u
    (show 0 < 1 by decide)
  obtain ⟨a,lim⟩ := one_draw S size pos mom
  obtain ⟨R,small,hit⟩ := next_set E live (8*1*u)
  let unit : Finset X → Finset X := fun _ => R
  have lu : Local unit 2 := ⟨fun _ _ _ => fun _ h => h,fun _ _ h =>
    ⟨∅,empty_subset _,by simp,h⟩⟩
  refine ⟨_,local_union lu (S.legal a),?_,?_⟩
  · intro B i before
    by_cases paid : Paid E (8*1*u) i
    · obtain ⟨x,hx,xt⟩ := hit i paid
      exact ⟨x,mem_union_left _ hx,xt⟩
    have last : Paid E (8*(1*2^u)*u) i := by
      have big : Fintype.card X ≤ 8*(1*2^u)*u := by
        apply le_trans (Nat.le_of_succ_le size)
        rw [one_mul]
        exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 8)).trans
          (Nat.le_mul_of_pos_right _ pos)
      refine ⟨univ,by rw [card_univ];exact big,fun j _ => ?_⟩
      obtain ⟨x,hx⟩ := live j
      exact ⟨x,mem_univ _,hx⟩
    obtain ⟨x,hx,xt⟩ := ok a B i before paid last
    exact ⟨x,mem_union_right _ hx,xt⟩
  intro B
  apply (card_union_le R (S.output a B)).trans
  apply (Nat.add_le_add small (lim B)).trans
  nlinarith only [pos,show (0:ℕ) ≤ u*B.card by omega]

theorem rate_vc (live : ∀ i, (E i).Nonempty) (size : Fintype.card X+1 ≤ 2^a)
    (vc : primal E ≤ d) :
    ∃ P, Local P 2 ∧ Finds E P ∧ ∀ B, (P B).card ≤ 128*((d+1)*a)*(B.card+1) := by
  have cnt : (univ.image E).card ≤ (Fintype.card X + 1)^d := by
    have eq : traces (fun i x => x ∈ E i) id = univ.image E := by
      ext S
      have h (i : I) : (marks fun x => id x ∈ E i) = E i := by ext x; simp
      simp only [mem_traces,h,mem_image,mem_univ,true_and]
    rw [← eq]
    exact slots_bound _ _ vc
  have h : 0 < a := by
    have z : 0 < Fintype.card X := Fintype.card_pos
    by_contra! le
    rw [Nat.eq_zero_of_le_zero le,pow_zero] at size
    omega
  have b : Fintype.card X+1 ≤ 2^((d+1)*a) := size.trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left a (Nat.succ_pos _)))
  have c : (univ.image E).card < 2^((d+1)*a) := by
    apply lt_of_le_of_lt (cnt.trans (Nat.pow_le_pow_left size d))
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by nlinarith)
  obtain ⟨P,two,ok,small⟩ := rate_upper E live b c
  exact ⟨P,two,fun B i h _ => ok B i h,small⟩

end
end WitnessRate
end

section
namespace LocalSignals
open WitnessRate Finset PairWitness
open scoped Classical
noncomputable section

universe u
variable {X : Type u} {Y : Type*} {a r m n h v : ℕ}

def Supported (P : Finset X → Finset Y) (r : ℕ) :=
  Monotone P ∧ ∀ B, ∀ y ∈ P B, ∃ T ⊆ B, T.card ≤ r ∧ y ∈ P T

lemma merge_rules {P Q : Finset X → Finset Y}
    (p : Supported P r) (q : Supported Q r) :
    Supported (fun B => P B ∪ Q B) r := by
  refine ⟨fun _ _ e => union_subset_union (p.1 e) (q.1 e),?_⟩
  intro B y hy
  rcases mem_union.mp hy with l|l
  · obtain ⟨T,s,b,z⟩ := p.2 B y l
    exact ⟨T,s,b,mem_union_left _ z⟩
  obtain ⟨T,s,b,z⟩ := q.2 B y l
  exact ⟨T,s,b,mem_union_right _ z⟩

lemma constant_rule (V : Finset Y) : Supported (fun _ : Finset X => V) r :=
  ⟨fun _ _ _ => fun _ h => h,fun _ _ h => ⟨∅,empty_subset _,by simp,h⟩⟩

structure Test (X : Type u) where
  Index : Type u
  finite : Fintype Index
  live : Nonempty Index
  accepts : Index → Finset X → Prop

instance (b : Test X) : Fintype b.Index := b.finite
instance (b : Test X) : Nonempty b.Index := b.live

def Valid (T : Test X) (r : ℕ) :=
  (∀ i, Monotone (T.accepts i)) ∧
    ∀ i B, T.accepts i B → ∃ S ⊆ B, S.card ≤ r ∧ T.accepts i S

def Rare (T : Test X) (a h n : ℕ) :=
  ∀ B, h*(B.card+1) < n →
    4*n^2*(2^a*qty (fun i => T.accepts i B)) ≤
      (h*(B.card+1))^2*Fintype.card T.Index

def certain (X : Type u) (p : Finset X → Prop) : Test X where
  Index := PUnit.{u+1}
  finite := inferInstance
  live := inferInstance
  accepts _ := p

lemma rare_none (p : Finset X → Prop) (never : ∀ B, h*(B.card+1) < n → ¬p B) :
    Rare (certain X p) a h n := by
  intro B lt
  have nil : qty (fun i => (certain X p).accepts i B) = 0 := by
    rw [qty_sum]
    apply sum_eq_zero
    exact fun _ _ => ite_eq_right (never B lt)
  rw [nil,mul_zero,mul_zero]
  exact Nat.zero_le _

variable (T : Test X) (out : Fin m → Y)
def loaded (g : Fin m → T.Index) (B : Finset X) :=
  (marks fun i => T.accepts (g i) B).image out

lemma load_supported (ok : Valid T r) (g : Fin m → T.Index) :
    Supported (loaded T out g) r := by
  constructor
  · intro A B inc y hy
    obtain ⟨i,hi,e⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨i,mem_marks.mpr (ok.1 (g i) inc ((mem_marks (p:=fun i => T.accepts (g i) A)).mp hi)),e⟩
  intro B y hy
  obtain ⟨i,hi,e⟩ := mem_image.mp hy
  obtain ⟨C,sub,sz,acc⟩ := ok.2 (g i) B ((mem_marks (p:=fun i => T.accepts (g i) B)).mp hi)
  exact ⟨C,sub,sz,mem_image.mpr ⟨i,mem_marks.mpr acc,e⟩⟩

lemma load_every (g : Fin m → T.Index) (B : Finset X)
    (all : ∀ i, T.accepts i B) (i : Fin m) : out i ∈ loaded T out g B :=
  mem_image.mpr ⟨i,mem_marks.mpr (all _),rfl⟩

end
end LocalSignals
end

section
namespace PairWitness.Sparse
open Finset
open scoped Classical
noncomputable section

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] {k u : ℕ}

omit [DecidableEq A] [Fintype B] in
lemma events {P : A → Prop} (T : Finset B) (Q : B → A → Prop)
    (cover : ∀ a, P a → ∃ b ∈ T, Q b a) (hu : 0 < u)
    (small : ∀ b ∈ T, u*T.card*qty (Q b) ≤ Fintype.card A) :
    u*qty P ≤ Fintype.card A := by
  by_cases pos : 0 < T.card
  · have h := qty_union Q cover (n:=Fintype.card A/(u*T.card)) (fun b hb => by
      rw [Nat.le_div_iff_mul_le (Nat.mul_pos hu pos),mul_comm]
      exact small b hb)
    apply (Nat.mul_le_mul_left u h).trans
    rw [← mul_assoc]
    exact Nat.mul_div_le _ _
  · have z : qty P = 0 := by
      apply card_eq_zero.mpr
      apply not_nonempty_iff_eq_empty.mp
      rintro ⟨a,ha⟩
      obtain ⟨b,hb,_⟩ := cover a (mem_marks.mp ha)
      exact pos (card_pos.mpr ⟨b,hb⟩)
    simp [z]

lemma specified (P : B → Prop) (T : Finset A) :
    Fintype.card B^T.card*qty (fun f : A → B => ∀ i ∈ T, P (f i)) ≤
      qty P^T.card*Fintype.card (A → B) := by
  let ok := marks (fun f : A → B => ∀ i ∈ T, P (f i))
  let g : ↥ok → (↥T → ↥(marks P)) × ({i : A // i ∉ T} → B) :=
    fun v => (fun i => ⟨v.val i.val,mem_marks.mpr ((mem_marks.mp v.property) _ i.property)⟩,
      fun i => v.val i.val)
  have inj : Function.Injective g := by
    intro f h eq
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ T
    · exact congrArg (fun z => (z.1 ⟨i,hi⟩).val) eq
    · exact congrArg (fun z => z.2 ⟨i,hi⟩) eq
  have b := Fintype.card_le_of_injective g inj
  rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_coe,
    Fintype.card_coe,Fintype.card_subtype_compl (fun i => i ∈ T),Fintype.card_coe] at b
  apply (Nat.mul_le_mul_left _ b).trans
  rw [mul_left_comm,← pow_add,Nat.add_sub_of_le (card_le_univ T),Fintype.card_fun]
  exact le_rfl

omit [Fintype A] [Fintype B] [DecidableEq A] in
lemma ratio {n : ℕ} (k : ℕ) : k^k*n.choose k ≤ (8*n)^k := by
  by_cases hk : 0 < k
  · by_cases fit : k ≤ n
    · let d := n/k+1
      have hi : n ≤ d*k := by rw [mul_comm]; exact (Nat.lt_mul_div_succ _ hk).le
      have step : k*d ≤ 2*n := by
        unfold d
        rw [Nat.mul_succ]
        have := Nat.mul_div_le n k
        omega
      apply (Nat.mul_le_mul_left _ (SignaturePool.ratio_upper (Nat.succ_pos _) hi)).trans
      rw [← mul_pow]
      apply Nat.pow_le_pow_left
      change k*(4*d) ≤ 8*n
      nlinarith only [step]
    · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_le fit)]
  · simp [Nat.eq_zero_of_not_pos hk]

lemma many_hits [Nonempty B] (P : B → Prop) (k : ℕ) :
    Fintype.card B^k*qty (fun f : A → B => k ≤ qty (fun i => P (f i))) ≤
      (Fintype.card A).choose k*(qty P^k*Fintype.card (A → B)) := by
  let Q (T : Finset A) (f : A → B) := ∀ i ∈ T, P (f i)
  let C := powersetCard k (univ : Finset A)
  have cov (f : A → B) (bad : k ≤ qty (fun i => P (f i))) : ∃ T ∈ C, Q T f := by
    obtain ⟨T,sub,eq⟩ := exists_subset_card_eq bad
    exact ⟨T,mem_powersetCard_univ.mpr eq,fun _ h => (mem_marks (p:=fun i => P (f i))).mp (sub h)⟩
  have le := qty_union Q cov
    (n:=qty P^k * Fintype.card (A → B) / Fintype.card B^k) (fun T ht => by
      rw [Nat.le_div_iff_mul_le (Nat.pow_pos Fintype.card_pos),mul_comm,
        ← mem_powersetCard_univ.mp ht]
      exact specified _ _)
  apply (Nat.mul_le_mul_left _ le).trans
  rw [mul_left_comm,show C.card = (Fintype.card A).choose k by rw [card_powersetCard,card_univ]]
  exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)

theorem overload [Nonempty B] (P : B → Prop) (hk : 0 < k)
    (room : u*(8*Fintype.card A)*qty P ≤ k*Fintype.card B) :
    u^k*qty (fun f : A → B => k ≤ qty (fun i => P (f i))) ≤ Fintype.card (A → B) := by
  let C := (Fintype.card A).choose k
  let M := Fintype.card (A → B)
  let T := Fintype.card B
  let W := qty (fun f : A → B => k ≤ qty (fun i => P (f i)))
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=k) (Nat.mul_pos hk Fintype.card_pos : 0 < k*T))
  calc
    _ = (u^k*k^k)*(T^k*W) := by rw [mul_pow]; unfold W T; ring
    _ ≤ (u^k*k^k)*(C*(qty P^k*M)) := Nat.mul_le_mul_left _ (many_hits P k)
    _ = u^k*(k^k*C)*qty P^k*M := by ring
    _ ≤ u^k*(8*Fintype.card A)^k*qty P^k*M :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (ratio k)))
    _ = (u*(8*Fintype.card A)*qty P)^k*M := by simp only [mul_pow]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left room k)

end
end PairWitness.Sparse
end

section
namespace LocalSignals
open WitnessRate Finset PairWitness
open scoped Classical
noncomputable section

universe u
variable {X : Type u} {r t n : ℕ}

def crowded (r : ℕ) (f : X → Fin t) (B : Finset X) :=
  ∃ j : Fin t, r ≤ (B.filter fun x => f x = j).card

def buckets (X : Type u) [Fintype X] (r : ℕ) (pos : 0 < t) : Test X where
  Index := X → Fin t
  finite := by infer_instance
  live := ⟨fun _ => ⟨0,pos⟩⟩
  accepts := crowded r

lemma crowd_sub {f : X → Fin t} {B : Finset X} {j : Fin t}
    (high : r ≤ (B.filter fun x => f x = j).card) :
    ∃ S ∈ B.powersetCard r, ∀ x ∈ S, f x = j := by
  obtain ⟨S,sub,eq⟩ := exists_subset_card_eq high
  exact ⟨S,mem_powersetCard.mpr ⟨sub.trans (filter_subset _ _),eq⟩,
    fun x hx => (mem_filter.mp (sub hx)).2⟩

lemma buckets_ok [Fintype X] (pos : 0 < t) :
    Valid (buckets X r pos) r := by
  constructor
  · intro (f : X → Fin t) A B sub
    change crowded r f A → crowded r f B
    rintro ⟨j,h⟩
    exact ⟨j,h.trans (card_le_card (filter_subset_filter (fun x => f x = j) sub))⟩
  intro (f : X → Fin t) B good
  change crowded r f B at good
  obtain ⟨j,h⟩ := good
  obtain ⟨S,hS,same⟩ := crowd_sub h
  obtain ⟨sub,eq⟩ := mem_powersetCard.mp hS
  refine ⟨S,sub,eq.le,j,?_⟩
  have id : S.filter (fun x => f x = j) = S := filter_eq_self.mpr same
  rw [id,eq]

lemma pigeon (pos : 0 < t) (f : X → Fin t) (B : Finset X) (big : t*r ≤ B.card) :
    crowded r f B := by
  by_contra no
  have each (j) (_ : j ∈ univ) : (B.filter fun x => f x = j).card < r :=
    lt_of_not_ge fun h => no ⟨j,h⟩
  have eq := card_eq_sum_card_fiberwise (s:=B) (t:=univ) (f:=f) (fun _ _ => mem_univ _)
  have live : (univ : Finset (Fin t)).Nonempty := ⟨⟨0,pos⟩,mem_univ _⟩
  have bd := sum_lt_sum_of_nonempty live each
  rw [← eq,sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,Fintype.card_fin] at bd
  exact bd.not_ge big

lemma scale_union {A Y : Type*} [Fintype A] (C : Finset Y) (P : A → Prop)
    (Q : Y → A → Prop) (d z : ℕ) (cover : ∀ a, P a → ∃ y ∈ C, Q y a)
    (one : ∀ y ∈ C, d*qty (Q y) ≤ z) :
    d*qty P ≤ C.card*z := by
  have all := sum_le_sum one
  rw [← mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id] at all
  apply le_trans _ all
  apply Nat.mul_le_mul_left
  apply le_trans _ (card_biUnion_le (s:=C) (t:=fun y => marks (Q y)))
  apply card_le_card
  intro x hx
  obtain ⟨y,hy,ok⟩ := cover x (mem_marks.mp hx)
  exact mem_biUnion.mpr ⟨y,hy,mem_marks.mpr ok⟩

variable [Fintype X]
lemma crowd_bound (B : Finset X) :
    t^r*qty (fun f : X → Fin t => crowded r f B) ≤
      t*(B.card.choose r*Fintype.card (X → Fin t)) := by
  let Q (j : Fin t) (f : X → Fin t) := r ≤ (B.filter fun x => f x = j).card
  have a := scale_union univ (fun f : X → Fin t => crowded r f B) Q (t^r)
    (B.card.choose r*Fintype.card (X → Fin t)) (by rintro f ⟨j,h⟩; exact ⟨j,mem_univ _,h⟩)
  simp only [Fintype.card_fin,card_univ] at a
  apply a
  intro j _
  rw [← card_powersetCard r B]
  apply scale_union _ _ (fun S f => ∀ x ∈ S, f x = j)
  · exact fun f h => crowd_sub h
  intro S hs
  have one : qty (fun i : Fin t => i = j) = 1 := by
    have eq : marks (fun i : Fin t => i = j) = {j} := by ext; rw [mem_marks,mem_singleton]
    rw [qty,eq,card_singleton]
  have bd := Sparse.specified (fun i : Fin t => i = j) S
  rwa [one,(mem_powersetCard.mp hs).2,one_pow,one_mul,Fintype.card_fin] at bd

end
end LocalSignals
end

section
namespace PrefixSignals
open Finset PairWitness LocalSignals
open scoped Classical
noncomputable section

open PairWitness.Sparse
variable {X Y : Type*} [Fintype X] [Fintype Y] {a D b k : ℕ}

abbrev Toss (X Y : Type*) (a : ℕ) := Y → X → Fin (2^(3*a))

def sideCost (a : ℕ) := 2^(a*a)

lemma slots_fit (ha : 32 ≤ a) (hb : b ≤ 2^a) :
    sideCost a*(8*2^(20*a))*(2^(3*a)*b^a) ≤ (2^(3*a))^a := by
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb a))).trans
  unfold sideCost
  rw [show 8=(2:ℕ)^3 by decide,← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith

def active (a : ℕ) (B : Finset X) (t : Toss X Y a) :=
  marks fun y => crowded a (t y) B

lemma remote (ha : 32 ≤ a) (sy : Fintype.card Y ≤ 2^(20*a)) (B : Finset X)
    (hb : B.card ≤ 2^a) (hk : 0 < k) :
    (sideCost a)^k * qty (fun t : Toss X Y a => k ≤ (active a B t).card)
      ≤ Fintype.card (Toss X Y a) := by
  let L := 2^(3*a)
  have pos : 0 < L := by unfold L; positivity
  let : Nonempty (Fin L) := ⟨⟨0,pos⟩⟩
  let P (f : X → Fin L) := crowded a f B
  apply overload (A:=Y) P hk
  apply le_trans _ (Nat.le_mul_of_pos_left (Fintype.card (X → Fin L)) hk)
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=a) pos)
  rw [mul_left_comm]
  apply (Nat.mul_le_mul_left _ (crowd_bound (t:=L) (r:=a) B)).trans
  rw [← mul_assoc L,← mul_assoc]
  apply Nat.mul_le_mul_right
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 8 sy))
    (Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _))).trans (slots_fit ha hb)

def spills (a D : ℕ) (B : Finset X) (t : Toss X Y a) :=
  (D+3)*B.card < a*(active a B t).card

lemma too_many (ha : 32 ≤ a) (sx : Fintype.card X ≤ 2^(D*a))
    (sy : Fintype.card Y ≤ 2^(20*a)) (B : Finset X) (hb : B.card ≤ 2^a) :
    2^(a+2)*(Fintype.card X)^B.card*qty (spills (Y:=Y) a D B) ≤ Fintype.card (Toss X Y a) := by
  let k := ((D+3)*B.card)/a+1
  have pa : 0 < a := by omega
  have bound : 2^(a+2)*Fintype.card X^B.card ≤ sideCost a^k := by
    apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left sx B.card)).trans
    unfold sideCost
    rw [← pow_mul,← pow_add,← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    have u : (D+3)*B.card < k*a := (Nat.div_lt_iff_lt_mul pa).mp (lt_add_one _)
    by_cases z : B.card = 0
    · rw [z,mul_zero]
      have pos : 0 < k := Nat.succ_pos _
      nlinarith [Nat.le_mul_of_pos_right (a*a) pos]
    nlinarith only [Nat.mul_le_mul_left a u.le,Nat.le_mul_of_pos_right a
      (show 0 < B.card by omega),ha]
  refine le_trans (Nat.mul_le_mul bound (qty_mono ?_)) (remote ha sy B hb (Nat.succ_pos _))
  exact fun t h => (Nat.div_lt_iff_lt_mul pa).mpr (by rw [mul_comm _ a]; exact h)

lemma all_sizes (ha : 32 ≤ a) (sx : Fintype.card X ≤ 2^(D*a))
    (sy : Fintype.card Y ≤ 2^(20*a)) :
    ∃ t : Toss X Y a, ∀ B : Finset X, B.card ≤ 2^a →
      a*(active a B t).card ≤ (D+3)*B.card := by
  let risky (b : ℕ) (t : Toss X Y a) := ∃ B, B.card = b ∧ spills a D B t
  have each (b : ℕ) (hb : b ≤ 2^a) :
      2^(a+2)*qty (risky b) ≤ Fintype.card (Toss X Y a) := by
    apply events (powersetCard b univ) (spills a D)
      (by rintro t ⟨B,sz,no⟩; exact ⟨B,mem_powersetCard_univ.mpr sz,no⟩) (by positivity)
    intro B mem
    have eq := mem_powersetCard_univ.mp mem
    rw [card_powersetCard,card_univ,← eq]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _))).trans
      (too_many ha sx sy B (by omega))
  let bad (t : Toss X Y a) := ∃ b ∈ range (2^a+1), risky b t
  have rare : 2*qty bad ≤ Fintype.card (Toss X Y a) := by
    apply events (range (2^a+1)) risky (fun _ h => h) (by decide)
    intro b hb
    rw [card_range]
    rw [mem_range] at hb
    refine (Nat.mul_le_mul_right _ ?_).trans (each b (by omega))
    rw [pow_add]
    have : 0 < (2:ℕ)^a := by positivity
    omega
  have : Nonempty (Fin (2^(3*a))) := ⟨⟨0,by positivity⟩⟩
  have pos : 0 < Fintype.card (Toss X Y a) := Fintype.card_pos
  by_contra! none
  have eq : marks bad = univ := by
    apply eq_univ_of_forall
    intro t
    obtain ⟨B,le,hi⟩ := none t
    exact mem_marks.mpr ⟨B.card,mem_range.mpr (by omega),B,rfl,hi⟩
  rw [qty,eq,card_univ] at rare
  omega

theorem remote_table (ha : 32 ≤ a) (sx : Fintype.card X ≤ 2^(D*a))
    (sy : Fintype.card Y ≤ 2^(20*a)) :
    ∃ Q : Finset X → Finset Y, Supported Q a ∧
      (∀ B, 2^(4*a) ≤ B.card → Q B = univ) ∧
      ∀ B, B.card ≤ 2^a → a*(Q B).card ≤ (D+3)*B.card := by
  obtain ⟨t,ok⟩ := all_sizes ha sx sy
  have pos : 0 < (2:ℕ)^(3*a) := by positivity
  refine ⟨fun B => active a B t,⟨?_,?_⟩,?_,ok⟩
  · intro B C sub y hy
    have v := (buckets_ok (X:=X) (r:=a) pos).1 (t y) sub
    simp only [active,mem_marks] at hy ⊢
    exact v hy
  · intro B y hy
    simp only [active,mem_marks] at hy
    obtain ⟨T,sub,le,go⟩ := (buckets_ok (X:=X) (r:=a) pos).2 (t y) B hy
    refine ⟨T,sub,le,?_⟩
    simp only [active,mem_marks]
    exact go
  intro B large
  apply eq_univ_of_forall
  intro y
  simp only [active,mem_marks]
  apply pigeon pos
  apply le_trans _ large
  apply (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n:=a)).le).trans
  rw [← pow_add,show 3*a+a=4*a by omega]

end
end PrefixSignals
end

section
namespace LocalSignals
open WitnessRate Finset PairWitness
open scoped Classical
noncomputable section

universe u
variable {X : Type u} [Fintype X] {b t n A r L z D : ℕ}

lemma collision_power (hn : n ≤ 2*r*t) (room : t ≤ A^r)
    (rare : t^r*z ≤ t*(b.choose r*D)) :
    n^r*(2^r*z) ≤ (32*A*(b+1))^r*D := by
  have p : r^r*b.choose r ≤ (8*(b+1))^r :=
    (Sparse.ratio r).trans (Nat.pow_le_pow_left (by omega) _)
  calc
    _ ≤ (2*r*t)^r*(2^r*z) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn r)
    _ = 4^r*r^r*(t^r*z) := by rw [show (4:ℕ) = 2*2 by decide,mul_pow,mul_pow,mul_pow]; ring
    _ ≤ 4^r*r^r*(A^r*(b.choose r*D)) := Nat.mul_le_mul_left _ (rare.trans (Nat.mul_le_mul_right _ room))
    _ = 4^r*A^r*(r^r*b.choose r)*D := by ring
    _ ≤ 4^r*A^r*(8*(b+1))^r*D := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ p)
    _ = _ := by rw [← mul_pow,← mul_pow]; ring

lemma power_down (hr : 2 ≤ r) (far : 2*L < n)
    (ok : n^r*z ≤ L^r*D) : 4*n^2*z ≤ (2*L)^2*D := by
  have a := Nat.pow_le_pow_left (by omega : L ≤ n) (r-2)
  have lem : n^2*z ≤ L^2*D := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=r-2) (by omega : 0 < n))
    rw [← mul_assoc,← pow_add,Nat.sub_add_cancel hr,← mul_assoc]
    apply ok.trans
    apply Nat.mul_le_mul_right
    apply le_trans _ (Nat.mul_le_mul_right (L^2) a)
    rw [← pow_add,Nat.sub_add_cancel hr]
  nlinarith only [lem]

lemma buckets_rare (hr : 2 ≤ r) (room : n ≤ A^r) (pos : 0 < n/r) :
    Rare (buckets X r pos) r (64*A) n := by
  intro B far
  have bound : n ≤ 2*r*(n/r) := by
    have l := Nat.lt_mul_div_succ n (by omega : 0 < r)
    have a := Nat.le_mul_of_pos_right r pos
    nlinarith only [l,a]
  have s := collision_power bound ((Nat.div_le_self _ _).trans room) (crowd_bound B)
  have f : 2*(32*A*(B.card+1)) < n := by nlinarith only [far]
  have e := power_down hr f s
  rw [show 2*(32*A*(B.card+1)) = 64*A*(B.card+1) by ring] at e
  exact e

end
end LocalSignals
end

section
namespace LocalSignals
open WitnessRate Finset PairWitness
open scoped Classical
noncomputable section

universe u
variable {A Y : Type*} [Fintype A] {X : Type u} {a m h n v : ℕ}

lemma count_power (p : A → Prop) (a m : ℕ) :
    (∑ g : Fin m → A, 2^(a*qty (fun i => p (g i)))) ≤
      (Fintype.card A+2^a*qty p)^m := by
  let w (x) := (2:ℕ)^(a*(if p x then 1 else 0))
  have one : ∑ x, w x ≤ Fintype.card A + 2^a*qty p := by
    rw [qty_sum,← card_univ,mul_sum]
    trans ∑ x : A,(1 + 2^a*(if p x then 1 else 0) : ℕ)
    · apply sum_le_sum
      intro x _
      by_cases l : p x <;> simp [w,l]
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]
  have eq := Fintype.prod_sum (κ:=fun _ : Fin m => A) (fun _ => w)
  rw [prod_const,card_fin] at eq
  apply le_trans _ (Nat.pow_le_pow_left one m)
  rw [eq]
  apply sum_le_sum
  intro g _
  unfold w
  rw [prod_pow_eq_pow_sum,qty_sum,← mul_sum]

variable (T : Test X) (out : Fin m → Y)
lemma loaded_cost (pa : 0 < a) (hn : 0 < n) (hh : 0 < h)
    (rare : Rare T a h n) (bound : m ≤ v*n) (B : Finset X) :
    (∑ g, 2^(a*(loaded T out g B).card)) ≤
      Fintype.card (Fin m → T.Index)*2^fee (a*v) (h*(B.card+1)) n := by
  by_cases near : n ≤ h*(B.card+1)
  · rw [fee,ite_eq_left near,← card_univ]
    apply le_trans _ (le_of_eq (show (∑ _ ∈ (univ : Finset (Fin m → T.Index)),
      (2:ℕ)^(a*v*n)) = _ by simp))
    apply sum_le_sum
    intro g _
    apply Nat.pow_le_pow_right (by decide)
    have le : (loaded T out g B).card ≤ m := by
      apply card_image_le.trans
      simpa only [Fintype.card_fin] using card_le_univ (marks fun i => T.accepts (g i) B)
    rw [mul_assoc]
    exact Nat.mul_le_mul_left a (le.trans bound)
  let p (i) := T.accepts i B
  have small := rare B (lt_of_not_ge near)
  have sz : 2^a*qty p ≤ Fintype.card T.Index := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=2) (Nat.mul_pos hh (Nat.succ_pos B.card)))
    have ub : (h*(B.card+1))^2 ≤ 4*n^2 := (Nat.pow_le_pow_left
      (le_of_not_ge near) 2).trans (Nat.le_mul_of_pos_left _ (by decide))
    exact (Nat.mul_le_mul_right _ ub).trans small
  rw [Fintype.card_fun,Fintype.card_fin]
  apply le_trans _ (fee_bound hn (Nat.mul_pos hh (Nat.succ_pos B.card)) Fintype.card_pos sz
    (bound.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left v
      pa))) small)
  apply le_trans _ (count_power p a m)
  exact sum_le_sum fun _ _ => Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ card_image_le)

end
end LocalSignals
end

section
namespace LocalSignals
open WitnessRate Finset PairWitness
open scoped Classical
noncomputable section

universe u
variable {X : Type u} {Y : Type*} {r a : ℕ}

structure Batch (X : Type u) (Y : Type*) (r : ℕ) where
  Index : Type u
  finite : Fintype Index
  live : Nonempty Index
  output : Index → Finset X → Finset Y
  valid : ∀ i, Supported (output i) r

instance (b : Batch X Y r) : Fintype b.Index := b.finite
instance (b : Batch X Y r) : Nonempty b.Index := b.live

def Cost (S : Batch X Y r) (a : ℕ) (f : ℕ → ℕ) :=
  ∀ B, (∑ i, 2^(a*(S.output i B).card)) ≤ Fintype.card S.Index*2^f B.card

def joinBatch (S T : Batch X Y r) : Batch X Y r where
  Index := S.Index × T.Index
  finite := inferInstance
  live := inferInstance
  output p B := S.output p.1 B ∪ T.output p.2 B
  valid p := merge_rules (S.valid p.1) (T.valid p.2)

theorem join_cost {S T : Batch X Y r} {f g : ℕ → ℕ} (hs : Cost S a f) (ht : Cost T a g) :
    Cost (joinBatch S T) a fun b => f b + g b := by
  intro B
  change (∑ p : S.Index × T.Index, 2^(a*(S.output p.1 B ∪ T.output p.2 B).card)) ≤
    Fintype.card (S.Index × T.Index)*2^(f B.card + g B.card)
  rw [Fintype.sum_prod_type,Fintype.card_prod,pow_add]
  calc
    _ ≤ (∑ i, 2^(a*(S.output i B).card)) * ∑ j, 2^(a*(T.output j B).card) := by
      rw [sum_mul]
      apply sum_le_sum
      intro i _
      rw [mul_sum]
      apply sum_le_sum
      intro j _
      rw [← pow_add,← mul_add]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left a (card_union_le _ _))
    _ ≤ _ := (Nat.mul_le_mul (hs B) (ht B)).trans_eq (by ring)

def nothing (X : Type u) (Y : Type*) (r : ℕ) : Batch X Y r where
  Index := PUnit.{u+1}
  finite := inferInstance
  live := inferInstance
  output _ _ := ∅
  valid _ := constant_rule _

lemma zero_cost (X : Type u) (Y : Type*) (r a : ℕ) (f) : Cost (nothing X Y r) a f := by
  intro B
  change (∑ _ : PUnit.{u+1}, 2^(a*(∅ : Finset Y).card)) ≤ Fintype.card PUnit.{u+1} * _
  simp only [card_empty,mul_zero,pow_zero,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,mul_one]
  exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))

lemma enlarge {S : Batch X Y r} {f g : ℕ → ℕ} (hs : Cost S a f) (le : ∀ b, f b ≤ g b) :
    Cost S a g := fun B => (hs B).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) (le B.card)))

variable {h n v : ℕ}

lemma distribute (T : Test X) (V : Finset Y)
    (pa : 0 < a) (hh : 0 < h) (hn : 0 < n)
    (ok : Valid T r) (rare : Rare T a h n) (cap : V.card ≤ v*n) :
    ∃ S : Batch X Y r, Cost S a (fun b => fee (a*v) (h*(b+1)) n) ∧
      ∀ i B, (∀ j, T.accepts j B) → V ⊆ S.output i B := by
  let out (i : Fin (Fintype.card ↥V)) := ((Fintype.equivFin ↥V).symm i).val
  let S : Batch X Y r := ⟨Fin (Fintype.card ↥V) → T.Index,inferInstance,
    inferInstance,loaded T out,load_supported T out ok⟩
  refine ⟨S,loaded_cost T out pa hn hh rare (by rw [Fintype.card_coe]; exact cap),?_⟩
  intro g B every y hy
  have w := load_every T out g B every (Fintype.equivFin ↥V ⟨y,hy⟩)
  simpa only [out,Equiv.symm_apply_apply] using w

end
end LocalSignals
end

section
namespace LocalSignals
open WitnessRate Finset PairWitness
open scoped Classical
noncomputable section

universe u
variable {X : Type u} {Y : Type*} {a v h n m r : ℕ}
variable (need : ℕ → Finset X → Prop) (load : ℕ → Finset Y)

def Ready (a v h r n : ℕ) :=
  (load n).card ≤ v*n ∧ ∃ T : Test X, Valid T r ∧ Rare T a h n ∧
    ∀ B, need n B → ∀ i, T.accepts i B

def Serves (P : Finset X → Finset Y) (n m : ℕ) :=
  ∀ i < m, ∀ B, need (n*2^i) B → load (n*2^i) ⊆ P B

theorem spread (pa : 0 < a) (hh : 0 < h) (hn : 0 < n)
    (supply : ∀ i < m, Ready need load a v h r (n*2^i)) :
    ∃ S : Batch X Y r, Cost S a (fun b => credit (a*v) (h*(b+1)) n + m) ∧
      ∀ i, Serves need load (S.output i) n m := by
  induction m generalizing n with
  | zero => exact ⟨nothing X Y r,zero_cost _ _ _ _ _,fun _ _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ m ih =>
    have first := supply 0 (Nat.succ_pos _)
    rw [pow_zero,mul_one] at first
    obtain ⟨cap,T,ok,rare,yes⟩ := first
    obtain ⟨S,cost,x⟩ := distribute T (load n) pa hh hn ok rare cap
    have rest (i) (hi : i < m) : Ready need load a v h r (n*2*2^i) := by
      rw [mul_assoc,← pow_succ']
      exact supply (i+1) (Nat.succ_lt_succ hi)
    obtain ⟨U,cost',y⟩ := ih (show 0 < n*2 by omega) rest
    refine ⟨joinBatch S U,enlarge (join_cost cost cost') (fun b => ?_),?_⟩
    · have p := charge_next hn (a*v) (h*(b+1))
      omega
    intro g i hi B before
    cases i with
    | zero =>
      rw [pow_zero,mul_one] at before ⊢
      exact (x g.1 B (yes B before)).trans subset_union_left
    | succ i =>
      rw [pow_succ',← mul_assoc] at before ⊢
      exact (y g.2 i (Nat.lt_of_succ_lt_succ hi) B before).trans subset_union_right

lemma start (pa : 0 < a) (hh : 0 < h) (supply : ∀ n, 0 < n → Ready need load a v h r n) :
    ∃ S : Batch X Y r, Cost S a (fun b => 5*(a*(v*h))*(b+1)) ∧
      ∀ i, Serves need load (S.output i) 1 (a*(v*h)) := by
  obtain ⟨S,fee,all⟩ := spread need load pa hh (show 0 < 1 by decide)
    (m:=a*(v*h)) (fun i _ => supply _ (by rw [one_mul]; exact Nat.pow_pos (by decide)))
  refine ⟨S,enlarge fee ?_,all⟩
  intro b
  have bd := first_credit (a*v) (h*(b+1)) (Nat.mul_pos hh (Nat.succ_pos _))
  nlinarith only [bd,show 0 ≤ a*v*h*b by omega]

end
end LocalSignals
end

section
namespace LocalSignals
open WitnessRate Finset PairWitness
open scoped Classical
noncomputable section

universe u
variable {X : Type u} {Y : Type*} [Fintype X] {r a d h v : ℕ}

def tooLarge (P : Finset X → Finset Y) (a d : ℕ) (B : Finset X) :=
  8*d*(B.card+1) < a*(P B).card

lemma exception_count (S : Batch X Y r) (size : Fintype.card X + 1 ≤ 2^d) (pos : 0 < d)
    (mom : Cost S a (fun b => 5*d*(b+1))) (B : Finset X) :
    2*(Fintype.card X+1)*(Fintype.card X+1)^B.card *
       qty (fun i => tooLarge (S.output i) a d B) ≤ Fintype.card S.Index := by
  let k := 8*d*(B.card+1)
  let e := 5*d*(B.card+1)
  let D := 2*(Fintype.card X+1)*(Fintype.card X+1)^B.card
  let L := marks fun i => tooLarge (S.output i) a d B
  have main : L.card * 2^k ≤ Fintype.card S.Index * 2^e := by
    calc
      _ = ∑ _ ∈ L, 2^k := by simp
      _ ≤ ∑ i ∈ L, 2^(a*(S.output i B).card) :=
        sum_le_sum fun i hi => Nat.pow_le_pow_right (by decide)
          (le_of_lt ((mem_marks (p:=fun j => tooLarge (S.output j) a d B)).mp hi))
      _ ≤ ∑ i, 2^(a*(S.output i B).card) := sum_le_sum_of_subset (subset_univ _)
      _ ≤ _ := mom B
  have many : D * 2^e ≤ 2^k := by
    have z := Nat.mul_le_mul (Nat.mul_le_mul_left 2 size) (Nat.pow_le_pow_left size B.card)
    apply (Nat.mul_le_mul_right (2^e) z).trans
    change 2^1*2^d*(2^d)^B.card*2^e ≤ _
    rw [← pow_mul,← pow_add,← pow_add,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    unfold e k
    nlinarith only [pos,show (0:ℕ) ≤ d*B.card by omega]
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=e) (by decide : 0 < 2))
  change D*L.card*2^e ≤ _
  rw [mul_comm D,mul_assoc]
  exact (Nat.mul_le_mul_left _ many).trans main

theorem select_table (S : Batch X Y r) (size : Fintype.card X+1 ≤ 2^d) (pos : 0 < d)
    (mom : Cost S a (fun b => 5*d*(b+1))) :
    ∃ i, ∀ B, a*(S.output i B).card ≤ 8*d*(B.card+1) := by
  let N := Fintype.card X
  let fail (i : S.Index) := ∃ B, tooLarge (S.output i) a d B
  let F (b : ℕ) (i : S.Index) := ∃ B : Finset X, B.card = b ∧ tooLarge (S.output i) a d B
  have low : 2*qty fail ≤ Fintype.card S.Index := by
    apply add_losses (range (N+1)) F
    · rintro i ⟨B,h⟩
      exact ⟨B.card,mem_range.mpr (Nat.lt_succ_of_le (card_le_univ _)),B,rfl,h⟩
    intro b _
    rw [card_range]
    let A : Finset (Finset X) := univ.powersetCard b
    apply add_losses A (fun B i => tooLarge (S.output i) a d B)
    · rintro i ⟨B,eq,h⟩
      exact ⟨B,mem_powersetCard.mpr ⟨subset_univ _,eq⟩,h⟩
    intro B hb
    have le : A.card ≤ (N+1)^B.card := by
      rw [(mem_powersetCard.mp hb).2]
      exact count_slots A fun _ h => (mem_powersetCard.mp h).2.le
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ le)).trans
      (exception_count S size pos mom B)
  by_contra! no
  have all : marks fail = univ := by
    apply eq_univ_of_forall
    intro i
    obtain ⟨B,h⟩ := no i
    exact mem_marks.mpr ⟨B,h⟩
  rw [qty,all,card_univ] at low
  have z : 0 < Fintype.card S.Index := Fintype.card_pos
  omega

theorem assemble (need : ℕ → Finset X → Prop) (load : ℕ → Finset Y)
    (pa : 0 < a) (hh : 0 < h) (pv : 0 < v)
    (size : Fintype.card X+1 ≤ 2^(a*(v*h)))
    (supply : ∀ n, 0 < n → Ready need load a v h r n) :
    ∃ P, Supported P r ∧ Serves need load P 1 (a*(v*h)) ∧
      ∀ B, (P B).card ≤ 8*(v*h)*(B.card+1) := by
  obtain ⟨S,cost,all⟩ := start need load pa hh supply
  obtain ⟨i,cap⟩ := select_table S size (Nat.mul_pos pa (Nat.mul_pos pv hh)) cost
  refine ⟨S.output i,S.valid i,all i,?_⟩
  intro B
  apply Nat.le_of_mul_le_mul_left _ pa
  exact (cap B).trans_eq (by ring)

end
end LocalSignals
end

section
namespace LocalSignals
open WitnessRate Finset PairWitness
open scoped Classical
noncomputable section

universe u
variable {X : Type u} {Y : Type*} {v A r n b m : ℕ}

lemma below_power (hb : 0 < b) (small : b < 2^m) :
    ∃ i < m, 2^i ≤ b ∧ b < 2^i*2 := by
  induction m with
  | zero => simp only [pow_zero] at small; omega
  | succ m ih =>
    by_cases p : 2^m ≤ b
    · exact ⟨m,Nat.lt_succ_self _,p,by rwa [← pow_succ]⟩
    obtain ⟨i,f,g⟩ := ih (by omega)
    exact ⟨i,by omega,g⟩

def nonzero (P : Finset X → Finset Y) (B : Finset X) :=
  if B.Nonempty then P B else ∅

lemma drop_empty (hr : 0 < r) {P : Finset X → Finset Y} (ok : Supported P r) :
    Supported (nonzero P) r := by
  have non (B : Finset X) (y) (hy : y ∈ nonzero P B) : B.Nonempty ∧ y ∈ P B := by
    by_cases h : B.Nonempty
    · exact ⟨h,by simpa [nonzero,h] using hy⟩
    simp [nonzero,h] at hy
  constructor
  · intro B C sub y hy
    obtain ⟨pos,a⟩ := non B y hy
    rw [nonzero,ite_eq_left (pos.mono sub)]
    exact ok.1 sub a
  intro B y hy
  obtain ⟨pos,a⟩ := non B y hy
  obtain ⟨T,sub,sz,yes⟩ := ok.2 B y a
  by_cases ht : T.Nonempty
  · exact ⟨T,sub,sz,by rwa [nonzero,ite_eq_left ht]⟩
  obtain ⟨x,hx⟩ := pos
  rw [not_nonempty_iff_eq_empty.mp ht] at yes
  refine ⟨{x},singleton_subset_iff.mpr hx,by rw [card_singleton]; omega,?_⟩
  rw [nonzero,ite_eq_left (singleton_nonempty x)]
  exact ok.1 (empty_subset _) yes

variable [Fintype X]

lemma count_test (hr : 2 ≤ r) (pa : 0 < A) (room : Fintype.card X ≤ A^r) :
    ∃ T : Test X, Valid T r ∧ Rare T r (64*A) n ∧
      ∀ B : Finset X, n ≤ B.card → ∀ i, T.accepts i B := by
  by_cases too : Fintype.card X < n
  · refine ⟨certain X (fun _ => False),⟨fun _ _ _ _ h => h,fun _ _ h => h.elim⟩,
      rare_none _ (fun _ _ h => h.elim),?_⟩
    exact fun B le => False.elim (too.not_ge (le.trans (card_le_univ _)))
  by_cases rn : r ≤ n
  · have p : 0 < n/r := Nat.div_pos rn (by omega)
    refine ⟨buckets X r p,buckets_ok p,buckets_rare hr ((le_of_not_gt too).trans room) p,?_⟩
    exact fun B le f => pigeon p f B ((Nat.div_mul_le_self n r).trans le)
  let p (B : Finset X) := n ≤ B.card
  refine ⟨certain X p,?_,rare_none _ ?_,fun _ h _ => h⟩
  · refine ⟨fun _ _ _ sub h => le_trans h (card_le_card sub),?_⟩
    intro _ B big
    obtain ⟨S,sub,sz⟩ := exists_subset_card_eq (show n ≤ B.card from big)
    exact ⟨S,sub,by omega,sz.ge⟩
  intro B lt yes
  have a := Nat.le_mul_of_pos_left (B.card+1) (show 0 < 64*A by omega)
  unfold p at yes
  omega

theorem count_load (V : ℕ → Finset Y) (hr : 2 ≤ r) (pa : 0 < A) (pv : 0 < v)
    (room : Fintype.card X ≤ A^r) (cap : ∀ n, 0 < n → (V n).card ≤ v*n) :
    ∃ P : Finset X → Finset Y, Supported P r ∧
      (∀ B, B.Nonempty → ∃ n, n ≤ B.card ∧ B.card < n*2 ∧ V n ⊆ P B) ∧
      ∀ B, (P B).card ≤ 1024*v*A*B.card := by
  let need (n : ℕ) (B : Finset X) := n ≤ B.card
  have supply (n) (hn : 0 < n) : Ready need V r v (64*A) r n :=
    ⟨cap n hn,count_test hr pa room⟩
  have size : Fintype.card X+1 ≤ 2^(r*(v*(64*A))) := by
    apply Nat.succ_le_of_lt
    apply lt_of_le_of_lt room
    rw [mul_comm r,pow_mul]
    apply Nat.pow_lt_pow_left _ (by omega : r ≠ 0)
    exact lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide)
      ((show A ≤ 64*A by omega).trans (Nat.le_mul_of_pos_left _ pv)))
  obtain ⟨P,ok,get,cost⟩ := assemble need V (by omega : 0 < r) (by omega) pv size supply
  refine ⟨nonzero P,drop_empty (by omega) ok,?_,?_⟩
  · intro B hb
    obtain ⟨i,le,lo,hi⟩ := below_power (card_pos.mpr hb)
      (lt_of_le_of_lt (card_le_univ _) (Nat.lt_of_succ_le size))
    rw [nonzero,ite_eq_left hb]
    exact ⟨1*2^i,by simpa using lo,by simpa using hi,get i le B (by simpa [need] using lo)⟩
  intro B
  by_cases b : B.Nonempty
  · rw [nonzero,ite_eq_left b]
    have l := Nat.mul_le_mul_left (8*(v*(64*A)))
      (show B.card+1 ≤ 2*B.card by have := card_pos.mpr b; omega)
    exact (cost B).trans (l.trans_eq (by ring))
  simp [nonzero,b]

end
end LocalSignals
end

section
namespace LocalSignals
open WitnessRate Finset PairWitness
open scoped Classical
noncomputable section

universe u
variable {X : Type u} {I : Type*} [Fintype X] {A r : ℕ}

def Lights (P : Finset X → Finset ℕ) :=
  ∀ B, range B.card ⊆ P B ∧ P B ⊆ range (Fintype.card X)

theorem counting (hr : 1 ≤ r) (pa : 0 < A) (room : Fintype.card X ≤ A^r) :
    ∃ P : Finset X → Finset ℕ, Supported P r ∧ Lights P ∧
      ∀ B, (P B).card ≤ 2048*A*B.card := by
  let N := Fintype.card X
  by_cases large : 2 ≤ r
  · let V (n : ℕ) := range (min N (n*2))
    have cap (n) (_ : 0 < n) : (V n).card ≤ 2*n := by
      unfold V
      rw [card_range]
      omega
    obtain ⟨P,ok,get,small⟩ := count_load V large pa (by decide) room cap
    let S (B) := P B ∩ range N
    refine ⟨S,?_,fun B => ⟨?_,inter_subset_right⟩,?_⟩
    · refine ⟨fun _ _ inc => inter_subset_inter (ok.1 inc) (fun _ h => h),?_⟩
      intro B y hy
      obtain ⟨a,b⟩ := mem_inter.mp hy
      obtain ⟨T,sub,le,z⟩ := ok.2 B y a
      exact ⟨T,sub,le,mem_inter.mpr ⟨z,b⟩⟩
    · intro j hj
      have nj := card_le_univ B
      rw [mem_range] at hj
      obtain ⟨n,_,range',sub⟩ := get B (card_pos.mp (by omega))
      apply mem_inter.mpr
      exact ⟨sub (mem_range.mpr (lt_min (by exact lt_of_lt_of_le hj nj) (by omega))),
        mem_range.mpr (lt_of_lt_of_le hj nj)⟩
    intro B
    apply (card_le_card (show S B ⊆ P B from inter_subset_left)).trans
    exact (small B).trans_eq (by ring)
  have eq : r = 1 := by omega
  rw [eq,pow_one] at room
  refine ⟨nonzero (fun _ => range N),drop_empty hr (constant_rule _),?_,?_⟩
  · intro B
    by_cases h : B.Nonempty
    · rw [nonzero,ite_eq_left h]
      exact ⟨range_mono (card_le_univ B),fun _ a => a⟩
    rw [nonzero,ite_eq_right h,not_nonempty_iff_eq_empty.mp h]
    simp
  intro B
  by_cases h : B.Nonempty
  · rw [nonzero,ite_eq_left h,card_range]
    exact room.trans ((show A ≤ 2048*A by omega).trans
      (Nat.le_mul_of_pos_right _ (card_pos.mpr h)))
  simp [nonzero,h]

variable [LinearOrder I] [Fintype I] (E : I → Finset X)

theorem count_first (inh : ∀ i, (E i).Nonempty) (hr : 2 ≤ r)
    (pa : 0 < A) (room : Fintype.card X ≤ A^r) :
    ∃ P, Local P r ∧ (∀ B i, Before E B i → Meets (P B) (E i)) ∧
      ∀ B, (P B).card ≤ 1+3072*A*B.card := by
  choose V cap all using fun n : ℕ => next_set E inh (n*2)
  have fit (n) (pos : 0 < n) : (V n).card ≤ 3*n := (cap n).trans (by omega)
  obtain ⟨P,ok,get,low⟩ := count_load V hr pa (by decide) room fit
  refine ⟨fun B => V 0 ∪ P B,merge_rules (constant_rule _) ok,?_,?_⟩
  · intro B i before
    by_cases b : B.Nonempty
    · obtain ⟨n,_,hi,sub⟩ := get B b
      obtain ⟨x,hx,ex⟩ := all n i ⟨B,hi.le,before⟩
      exact ⟨x,mem_union_right _ (sub hx),ex⟩
    obtain ⟨x,hx,ex⟩ := all 0 i ⟨B,by simp [not_nonempty_iff_eq_empty.mp b],before⟩
    exact ⟨x,mem_union_left _ hx,ex⟩
  intro B
  exact (card_union_le _ _).trans ((Nat.add_le_add (cap 0) (low B)).trans_eq (by ring))

theorem linear_suffices (inh : ∀ i, (E i).Nonempty) (hr : 2 ≤ r)
    (size : Fintype.card X ≤ 2^r) :
    ∃ P, Local P r ∧ Finds E P ∧ ∀ B, (P B).card ≤ 6144*(B.card+1) := by
  obtain ⟨P,ok,hit,cap⟩ := count_first E inh hr (by decide) size
  exact ⟨P,ok,fun B i h _ => hit B i h,fun B => (cap B).trans (by omega)⟩

end
end LocalSignals
end

section
namespace PrefixSignals
open Finset PairWitness LocalSignals
open scoped Classical
noncomputable section

variable {X Y Z : Type*} {a r s D v : ℕ}

lemma meet_rules {P Q : Finset X → Finset Y} (left : Supported P r) (right : Supported Q s) :
    Supported (fun B => P B ∩ Q B) (r+s) := by
  refine ⟨fun _ _ sub => inter_subset_inter (left.1 sub) (right.1 sub),?_⟩
  intro B y hy
  obtain ⟨l,h⟩ := mem_inter.mp hy
  obtain ⟨T,sub,bnd,t⟩ := left.2 B y l
  obtain ⟨U,sub',bnd',u⟩ := right.2 B y h
  exact ⟨T ∪ U,union_subset sub sub',(card_union_le _ _).trans (Nat.add_le_add bnd bnd'),
    mem_inter.mpr ⟨left.1 subset_union_left t,right.1 subset_union_right u⟩⟩

lemma push_rules {P : Finset X → Finset Y} (left : Supported P r) (f : Y → Z) :
    Supported (fun B => (P B).image f) r := by
  refine ⟨fun _ _ sub => image_mono f (left.1 sub),?_⟩
  intro B z hz
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
  obtain ⟨U,hU,u,h⟩ := left.2 B y hy
  exact ⟨U,hU,u,mem_image_of_mem f h⟩

def Loaded (V : ℕ → Finset Y) (a : ℕ) :=
  (range (2^(8*a)+1)).biUnion V

lemma loaded_card (ha : 32 ≤ a) (vv : v ≤ 2^a) (V : ℕ → Finset Y)
    (cap : ∀ n, (V n).card ≤ v*(n+1)) : (Loaded V a).card ≤ 2^(20*a) := by
  let U := 2^(8*a)
  have up : U+1 ≤ 2^(9*a) := by
    have p : 0 < U := by unfold U; positivity
    apply le_trans (show U+1 ≤ U*2 by omega)
    unfold U
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have lots : (Loaded V a).card ≤ (range (U+1)).card*(v*(U+1)) := by
    apply card_biUnion_le_card_mul
    intro n h
    exact (cap n).trans (Nat.mul_le_mul_left _ (mem_range.mp h))
  rw [card_range] at lots
  apply lots.trans
  apply (Nat.mul_le_mul up (Nat.mul_le_mul vv up)).trans
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

def Bill (a D v b z : ℕ) :=
  z ≤ 2^(20*a) ∧ z ≤ 4096*v*b ∧ (b ≤ 2^a → a*z ≤ (D+3)*b)

def Window (a b : ℕ) := 2^(4*a) ≤ b ∧ b ≤ 2^(8*a)

variable [Fintype X]

theorem one_group (ha : 32 ≤ a) (pd : 0 < D) (pv : 0 < v) (vv : v ≤ 2^a)
    (V : ℕ → Finset Y) (cap : ∀ n, (V n).card ≤ v*(n+1)) (sx : Fintype.card X ≤ 2^(D*a)) :
    ∃ P : Finset X → Finset Y, Supported P ((D+1)*a) ∧
      (∀ B b, Window a b → b ≤ B.card → ∃ n, n ≤ B.card ∧ b < 2*n ∧ V n ⊆ P B) ∧
      ∀ B, Bill a D v B.card (P B).card := by
  let U := 2^(8*a)
  let W (n) := V (min n U)
  have sz (n) (p : 0 < n) : (W n).card ≤ 2*v*n := by
    apply (cap _).trans
    rw [mul_comm 2 v,mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  have hr : 2 ≤ D*a := (show 2 ≤ a by omega).trans (Nat.le_mul_of_pos_left _ pd)
  obtain ⟨P,ok,get,low⟩ := count_load W hr (by decide) (by positivity) sx sz
  have sy : Fintype.card ↥(Loaded V a) ≤ 2^(20*a) := by
    rw [Fintype.card_coe]; exact loaded_card ha vv V cap
  obtain ⟨Q,valid,full,cheap⟩ := remote_table ha sx sy
  let R (B) := (Q B).image Subtype.val
  refine ⟨fun B => P B ∩ R B,?_,?_,?_⟩
  · rw [add_mul,one_mul]
    exact meet_rules ok (push_rules valid Subtype.val)
  · intro B b win ge
    have live : 0 < B.card := lt_of_lt_of_le (by positivity) (win.1.trans ge)
    obtain ⟨n,small,big,sub⟩ := get B (card_pos.mp live)
    have hi : b ≤ U := win.2
    have pos : 0 < U := by unfold U; positivity
    refine ⟨min n U,by omega,by omega,fun y hy => mem_inter.mpr ⟨sub hy,?_⟩⟩
    have mem : y ∈ Loaded V a := mem_biUnion.mpr
      ⟨min n U,mem_range.mpr (show min n U < U+1 by omega),hy⟩
    unfold R
    rw [full B (win.1.trans ge)]
    exact mem_image.mpr ⟨⟨y,mem⟩,mem_univ _,rfl⟩
  intro B
  have left : (P B ∩ R B).card ≤ (P B).card := card_le_card inter_subset_left
  have right : (P B ∩ R B).card ≤ (Q B).card :=
    (card_le_card inter_subset_right).trans card_image_le
  refine ⟨right.trans ((card_le_univ _).trans sy),left.trans ((low B).trans_eq (by ring)),?_⟩
  exact fun h => (Nat.mul_le_mul_left _ right).trans (cheap B h)

end
end PrefixSignals
end

section
namespace PrefixSignals
open Finset PairWitness LocalSignals
open scoped Classical
noncomputable section

variable {u b v D H : ℕ}

def pitch (u i : ℕ) := 2*(u*2^i)

lemma pitch_low (u i : ℕ) : 2*u ≤ pitch u i :=
  Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by positivity))

lemma pitch_next (u i : ℕ) : pitch u (i+1) = 2*pitch u i := by
  unfold pitch
  rw [pow_succ]; ring

lemma geometric_sum (z : ℕ → ℕ) (M : ℕ) (bd : ∀ i, 2^i*z i ≤ M) :
    ∑ i ∈ range H, z i ≤ 2*M := by
  induction H generalizing z with
  | zero => simp
  | succ H ih =>
    have left := bd 0
    rw [pow_zero,one_mul] at left
    have tail := ih (fun i => 2*z (i+1)) (by
      intro i
      rw [← mul_assoc,← pow_succ]
      exact bd (i+1))
    rw [← mul_sum] at tail
    rw [sum_range_succ']
    omega

lemma telescopic (z g : ℕ → ℕ) (K : ℕ) (bound : ∀ i, g i ≤ b)
    (pay : ∀ i, z i + K*g i ≤ K*g (i+6)) :
    ∑ i ∈ range H, z i ≤ 6*(K*b) := by
  let f (i) := K*g i
  have total : (∑ i ∈ range H, z i)+(∑ i ∈ range H, f i) ≤
      ∑ i ∈ range H, f (i+6) := by
    rw [← sum_add_distrib]; exact sum_le_sum fun i _ => pay i
  have top : ∑ i ∈ range 6, f (H+i) ≤ 6*(K*b) := by
    simpa using sum_le_sum (s:=range 6) (f:=fun i => f (H+i)) (g:=fun _ => K*b)
      (fun i _ => Nat.mul_le_mul_left _ (bound (H+i)))
  have eq := sum_range_add f H 6
  rw [add_comm H, sum_range_add] at eq
  have swap : ∑ i ∈ range H, f (i+6) = ∑ i ∈ range H, f (6+i) :=
    sum_congr rfl fun i _ => by rw [add_comm i]
  omega

lemma early (hu : 0 < u) (hv : 0 < v) (i z : ℕ)
    (bill : Bill (pitch u i) D v b z) (large : 2^(pitch u i) ≤ b) :
    z+8192*v*min b (2^(u*2^i)) ≤ 8192*v*min b (2^(u*2^(i+6))) := by
  let w := min b (2^(u*2^(i+6)))
  have cover : 2^(20*pitch u i) ≤ 2^(u*2^(i+6)) := by
    apply Nat.pow_le_pow_right (by decide)
    rw [pitch,pow_add,← mul_assoc u]
    omega
  have twice : 2 * min b (2^(u*2^i)) ≤ w := by
    have q : 0 < u*2^i := by positivity
    have l : 2*2^(u*2^i) ≤ (2:ℕ)^(pitch u i) := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by decide) (by unfold pitch; omega)
    apply (Nat.mul_le_mul_left _ (min_le_right _ _)).trans
    apply l.trans
    exact le_min large ((Nat.pow_le_pow_right (by decide) (show pitch u i ≤ 20*pitch u i by omega)).trans cover)
  have small : z ≤ 4096*v*w := by
    unfold w
    rcases le_total b (2^(u*2^(i+6))) with h|h
    · rw [min_eq_left h]; exact bill.2.1
    rw [min_eq_right h]
    exact (bill.1.trans cover).trans (Nat.le_mul_of_pos_left _ (by omega))
  have step := Nat.mul_le_mul_left (4096*v) twice
  change _ ≤ 8192*v*w
  nlinarith only [step,small]

theorem total (hu : 0 < u) (hv : 0 < v) (z : ℕ → ℕ)
    (bill : ∀ i, Bill (pitch u i) D v b (z i)) :
    ∑ i ∈ range H, z i ≤ (49152*v+2*(D+3))*b := by
  let p (i : ℕ) := 2^(pitch u i) ≤ b
  let g (i : ℕ) := min b (2^(u*2^i))
  let l (i) := if p i then z i else 0
  let r (i) := if p i then 0 else z i
  have left : ∑ i ∈ range H, l i ≤ 6*(8192*v*b) := by
    apply telescopic l g (8192*v) (fun i => min_le_left _ _)
    intro i
    by_cases h : p i
    · rw [show l i = z i from ite_eq_left h]
      exact early hu hv i _ (bill i) h
    rw [show l i = 0 from ite_eq_right h,zero_add]
    apply Nat.mul_le_mul_left
    exact min_le_min le_rfl (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))))
  have right : ∑ i ∈ range H, r i ≤ 2*((D+3)*b) := by
    apply geometric_sum
    intro i
    by_cases h : p i
    · simp [r,h]
    have lo : 2^i ≤ pitch u i := (Nat.le_mul_of_pos_left _ hu).trans (Nat.le_mul_of_pos_left _ (by decide))
    rw [show r i = z i from ite_eq_right h]
    exact (Nat.mul_le_mul_right _ lo).trans ((bill i).2.2 (le_of_not_ge h))
  have eq : ∑ i ∈ range H, z i = (∑ i ∈ range H, l i)+(∑ i ∈ range H, r i) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by by_cases h : p i <;> simp [l,r,h]
  rw [eq]
  exact (Nat.add_le_add left right).trans_eq (by ring)

end
end PrefixSignals
end

section
namespace PrefixSignals
open Finset PairWitness LocalSignals
open scoped Classical
noncomputable section

variable {X Y Z : Type*} {D a r v : ℕ}

lemma pick_copy [DecidableEq Z] (f : X → Z) {B : Finset X} {U : Finset Z}
    (sub : U ⊆ B.image f) : ∃ T ⊆ B, T.card ≤ U.card ∧ U ⊆ T.image f := by
  choose g inside eq using fun z : ↥U => mem_image.mp (sub z.property)
  let T := univ.image g
  refine ⟨T,?_,card_image_le.trans (by rw [card_univ,Fintype.card_coe]),?_⟩
  · intro x hx
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    exact inside z
  intro z hz
  let q : ↥U := ⟨z,hz⟩
  exact mem_image.mpr ⟨_,mem_image_of_mem g (mem_univ q),eq q⟩

lemma pull [DecidableEq Z] (f : X → Z) {P : Finset Z → Finset Y} (ok : Supported P r) :
    Supported (fun B => P (B.image f)) r := by
  refine ⟨fun _ _ sub => ok.1 (image_mono f sub),?_⟩
  intro B y hy
  obtain ⟨U,sub,le,yes⟩ := ok.2 _ y hy
  obtain ⟨T,inc,small,hu⟩ := pick_copy f sub
  exact ⟨T,inc,small.trans le,ok.1 hu yes⟩

def Profile (need : ℕ → Finset X → Prop) (D a : ℕ) :=
  ∃ f : X → Fin (2^(D*a)), ∀ B b, Window a b → need b B → b ≤ (B.image f).card

lemma bill_up {b c z : ℕ} (bill : Bill a D v b z) (le : b ≤ c) : Bill a D v c z :=
  ⟨bill.1,bill.2.1.trans (Nat.mul_le_mul_left _ le),fun h =>
    (bill.2.2 (le.trans h)).trans (Nat.mul_le_mul_left _ le)⟩

theorem read_group (ha : 32 ≤ a) (pd : 0 < D) (pv : 0 < v) (vv : v ≤ 2^a)
    (V : ℕ → Finset Y) (cap : ∀ n, (V n).card ≤ v*(n+1))
    {need : ℕ → Finset X → Prop} (profile : Profile need D a) :
    ∃ P : Finset X → Finset Y, Supported P ((D+1)*a) ∧
      (∀ B b, Window a b → need b B → ∃ n, n ≤ B.card ∧ b < 2*n ∧ V n ⊆ P B) ∧
      ∀ B, Bill a D v B.card (P B).card := by
  obtain ⟨f,fit⟩ := profile
  obtain ⟨P,ok,get,low⟩ := one_group ha pd pv vv V cap (card_fin _).le
  refine ⟨fun B => P (B.image f),pull f ok,?_,fun B => bill_up (low _) card_image_le⟩
  intro B b win need'
  obtain ⟨n,small,lt,sub⟩ := get _ b win (fit B b win need')
  exact ⟨n,small.trans card_image_le,lt,sub⟩

end
end PrefixSignals
end
