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
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Combinatorics.SetFamily.DualVC
import Conjectures.AiFoundations.FirstMissSparseOutput.PartA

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
namespace PairWitness.Sparse
open Finset
open scoped Classical
noncomputable section
variable {X I : Type*} [Fintype I] [Fintype X] [Nonempty X] {r D e : ℕ}
    (E : I → Finset X)

theorem abundance (hr : 0 < r) (hd : 0 < D) (j : ℕ)
    (d1 : primal E ≤ D) (d2 : dual E ≤ e)
    (no : ¬∃ V : Finset X, V.card ≤ budget r D j ∧ ∀ i, Meets V (E i)) :
    ∃ a : Tag r (side r j) → I, ∀ x, qty (fun p => x ∈ E (a p)) ≤ slots r e := by
  let R (i : I) (x : X) := x ∈ E i
  let n := trials r j
  have hn : 0 < n := trials_big _ _
  have fail : ¬heavy R (2*(4*n)) := by
    rintro ⟨w,hw,hit⟩
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    let : Nonempty (Tickets w) := ⟨⟨x,⟨0,hw x⟩⟩⟩
    let Q (i : I) (a : Tickets w) := R i a.1
    have vc : dim Q ≤ D := (dim_pull R id (fun a : Tickets w => a.1)).trans d1
    have mass (i : I) : Fintype.card (Tickets w) ≤ 16*n*qty (Q i) := by
      change _ ≤ 16*n*qty (fun a : Tickets w => R i a.1)
      rw [ticket_count,ticket_hit w (R i)]
      exact (hit i).trans (Nat.mul_le_mul_right _ (show 2*(4*n) ≤ 16*n by omega))
    obtain ⟨a,ok⟩ := net_at Q hn (many_blocks r D j hd) vc (sample_room r D j hd) mass
    apply no
    refine ⟨univ.image (fun p => (a p).1),card_image_le.trans (card_fin _).le,fun i => ?_⟩
    obtain ⟨p,hp⟩ := ok i
    exact ⟨(a p).1,mem_image.mpr ⟨p,mem_univ _,rfl⟩,hp⟩
  obtain ⟨m,hm,f,cap⟩ := balance R (Nat.mul_pos (by decide) hn) fail
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let Q (x : X) (p : Fin m) := R (f p) x
  have vc : dim Q ≤ e := (dim_pull (fun x i => R i x) id f).trans d2
  have light (x : X) : 2*n*qty (Q x) ≤ Fintype.card (Fin m) := by
    rw [Fintype.card_fin]
    have u : 4*n*qty (Q x) ≤ 2*m := cap x
    nlinarith only [u]
  obtain ⟨a,ok⟩ := pack_at Q (side_big r j) vc (volume hr j) (load_room r e j) light
  exact ⟨fun p => f (a p),ok⟩

variable [LinearOrder I]

theorem live (hr : 0 < r) (hd : 0 < D) (j : ℕ) (d1 : primal E ≤ D) (d2 : dual E ≤ e) :
    ∃ f : X × Fin (slots r e) → Tag r (side r j), ∀ B i, Before E B i →
      ¬Paid E (budget r D j) i → ∀ w, ∃ p, p.1 ∈ B ∧ f p = w := by
  let P := univ.filter fun i => ¬Paid E (budget r D j) i
  let z : Tag r (side r j) :=
    (⟨0,lt_trans (by decide) (side_big _ _)⟩,
      ⟨0,Nat.pow_pos (lt_trans (by decide) (side_big _ _))⟩)
  by_cases h : P.Nonempty
  · let t := P.min' h
    let J := {i : I // i < t}
    let F (i : J) := E i.val
    have un : ¬∃ V : Finset X, V.card ≤ budget r D j ∧ ∀ i, Meets V (F i) := by
      rintro ⟨V,bd,all⟩
      have no : ¬Paid E (budget r D j) t := (mem_filter.mp (P.min'_mem h)).2
      exact no ⟨V,bd,fun i hi => all ⟨i,hi⟩⟩
    have d : primal F ≤ D :=
      (dim_pull (fun i x => x ∈ E i) (fun i : J => i.val) id).trans d1
    have a : dual F ≤ e :=
      (dim_pull (fun x i => x ∈ E i) id (fun i : J => i.val)).trans d2
    obtain ⟨g,cap⟩ := abundance F hr hd j d a un
    choose u spec using fun x => asSlots (marks fun p => x ∈ F (g p)) (cap x)
    refine ⟨fun p => (u p.1 p.2).getD z,?_⟩
    intro B i prev unpaid w
    have le : t ≤ i := min'_le P i (mem_filter.mpr ⟨mem_univ _,unpaid⟩)
    obtain ⟨x,hx,hit⟩ := prev (g w).val (lt_of_lt_of_le (g w).property le)
    obtain ⟨b,hb⟩ := (spec x w).mp (mem_marks.mpr hit)
    exact ⟨(x,b),hx,by simp [hb]⟩
  exact ⟨fun _ => z,fun _ i _ no => (h ⟨i,mem_filter.mpr ⟨mem_univ _,no⟩⟩).elim⟩

lemma finished (r j : ℕ) (hd : 0 < D) : j ≤ budget r D j := by
  have u := height_big r j
  apply le_trans _ (Nat.le_mul_of_pos_left (mix r D j)
    (Nat.mul_pos (by decide) (trials_big r j) : 0 < 32*trials r j))
  unfold mix
  exact (show j ≤ height r j+1 by omega).trans
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos (by decide) hd) (Nat.succ_pos _)))

end
end PairWitness.Sparse
end

section
namespace PairWitness.Sparse
open Finset
open scoped Classical
noncomputable section
variable {X I : Type*} {r D c k s e : ℕ}

def merge (T : Fin s → (X × Fin k) → (X × Fin k) → Finset X) (x y : X) :=
  univ.biUnion fun a : Fin s × Fin k × Fin k => T a.1 (x,a.2.1) (y,a.2.2)

lemma merge_hit {T : Fin s → (X × Fin k) → (X × Fin k) → Finset X}
    {B : Finset X} {a : Fin s} {p q : X × Fin k} {x : X} (R : Finset X)
    (hp : p.1 ∈ B) (hq : q.1 ∈ B) (h : x ∈ T a p q) :
    x ∈ fires R (merge T) B :=
  emit _ ⟨p.1,hp,q.1,hq,mem_biUnion.mpr ⟨(a,p.2,q.2),mem_univ _,h⟩⟩

lemma merge_size (T : Fin s → (X × Fin k) → (X × Fin k) → Finset X)
    (small : ∀ a, cheap (T a) r c) (R B : Finset X) (z : ℕ) (le : B.card*k ≤ z^r) :
    (fires R (merge T) B).card ≤ R.card+s*(c*(B.card*k-1)*z) := by
  let A := B ×ˢ (univ : Finset (Fin k))
  have size : A.card = B.card*k := by rw [card_product,card_fin]
  have sub : values (merge T) B ⊆ univ.biUnion (fun a => values (T a) A) := by
    intro x hx
    obtain ⟨u,hu,v,hv,h⟩ := occurs.mp hx
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨a.1,mem_univ _,occurs.mpr
      ⟨(u,a.2.1),mem_product.mpr ⟨hu,mem_univ _⟩,(v,a.2.2),mem_product.mpr
        ⟨hv,mem_univ _⟩,ha⟩⟩
  have each (a : Fin s) (_ : a ∈ univ) :
      (values (T a) A).card ≤ c*(B.card*k-1)*z := by
    rw [← size]
    exact small a A z (by rw [size]; exact le)
  have h := (card_le_card sub).trans (card_biUnion_le_card_mul _ _ _ each)
  rw [card_fin] at h
  change (R ∪ values (merge T) B).card ≤ _
  exact (card_union_le _ _).trans (Nat.add_le_add_left h _)

variable [Fintype I] [Fintype X] [Nonempty X] [LinearOrder I] (E : I → Finset X)

theorem subquadratic (hr : 0 < r) (hd : 0 < D) (inh : ∀ i, (E i).Nonempty)
    (d1 : primal E ≤ D) (d2 : dual E ≤ e) :
    ∃ R L, Detects E R L ∧ R.card ≤ bound r D ∧
      ∀ B z, B.card * slots r e ≤ z^r →
      (fires R L B).card ≤ bound r D + count r*(16*r*bound r D*(B.card*slots r e-1)*z) := by
  let N := Fintype.card X
  choose f ready using fun j => live E hr hd j d1 d2
  choose V small meets using fun j => next_set E inh (budget r D j)
  have first : (V 0).card ≤ bound r D := (small 0).trans (Nat.add_le_add_right (zero r D) _)
  have room (j : ℕ) : (V (j+1)).card ≤ copies r (side r j)*bound r D := by
    unfold bound
    rw [Nat.mul_succ]
    exact (small _).trans (Nat.add_le_add (next r D j)
      (Nat.pow_pos (lt_trans (by decide) (side_big r j))))
  choose tab fee use using fun a : Fin (count r) =>
    routes (side r) f (fun j => V (j+1)) hr (side_big _) room (rapid _) N a.val
      (fun _ => (0 : Fin 1)) (side_big r a.val)
  refine ⟨V 0,merge tab,?_,first,fun B z le =>
    (merge_size tab fee _ B z le).trans (Nat.add_le_add_right first _)⟩
  intro B i before
  have finish (j : ℕ) (bd : j ≤ N) (paid : Paid E (budget r D j) i) :
      Meets (fires (V 0) (merge tab) B) (E i) := by
    induction j with
    | zero =>
      obtain ⟨x,hx,hi⟩ := meets 0 i paid
      exact ⟨x,header _ B hx,hi⟩
    | succ j ih =>
      by_cases h : Paid E (budget r D j) i
      · exact ih (by omega) h
      obtain ⟨x,hx,hi⟩ := meets (j+1) i paid
      let a : Fin (count r) := ⟨j % count r,Nat.mod_lt _ (count_pos r)⟩
      have now := use a (j/count r) (lt_of_le_of_lt (Nat.div_le_self _ _) bd)
      rw [show a.val+count r*(j/count r)=j from Nat.mod_add_div _ _] at now
      obtain ⟨p,q,hp,hq,_,hit⟩ := now (fun v => v.1 ∈ B) (ready j B i before h) x hx
      exact ⟨x,merge_hit _ hp hq hit,hi⟩
  apply finish N le_rfl
  refine ⟨univ,by rw [card_univ]; exact finished _ _ hd,fun a _ => ?_⟩
  obtain ⟨x,hx⟩ := inh a
  exact ⟨x,mem_univ _,hx⟩

end
end PairWitness.Sparse
end

theorem Conjectures.AiFoundations.FirstMissSparseOutput :
  (by
  classical
  exact let dim := fun (I X : Type) [Fintype I] [Fintype X] (H : I → X → Prop) =>
      (Finset.univ.image (fun i => Finset.univ.filter (H i))).vcDim
    ∀ (I X : Type) [Fintype I] [Fintype X] [Nonempty X] [LinearOrder I]
        (E : I → Finset X) (d e : ℕ), (∀ i, (E i).Nonempty) →
      dim I X (fun i x => x ∈ E i) ≤ d → dim X I (fun x i => x ∈ E i) ≤ e →
      let hit := fun (S T : Finset X) => ∃ x ∈ S, x ∈ T
      let out := fun (R : Finset X) (L : X → X → Finset X) (B : Finset X) =>
        R ∪ B.biUnion (fun x => B.biUnion (L x))
      let good := fun (R : Finset X) (L : X → X → Finset X) =>
        ∀ (B : Finset X) i, (∀ j < i, hit B (E j)) → hit (out R L B) (E i)
      ∀ r : ℕ, 0 < r →
      let s := 16*r+1
      let k := (s+2)*(e+1)
      let c := 2^(s+18)*(s+1)*(d+1)+1
      ∃ (R : Finset X) (L : X → X → Finset X), good R L ∧ R.card ≤ c ∧
        ∀ (B : Finset X) (z : ℕ), B.card*k ≤ z^r →
          (out R L B).card ≤ c+4*s*s*(16*r*c*(B.card*k-1)*z)) := by
  classical
  intro dim I X _ _ _ _ E d e inh hd he hit out good r hr s k c
  exact PairWitness.Sparse.subquadratic E hr (Nat.succ_pos d) inh
    (Nat.le_succ_of_le hd) he
