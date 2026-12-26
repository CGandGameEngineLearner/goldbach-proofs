import Mathlib

import Conjectures.TriangleLogSaving.Oo02.Examples
import Conjectures.TriangleLogSaving.Oo02.Cover

/- Data for the maximal failures and the candidate sets come from OO02 and
   OF04. Grouping rows with identical membership masks makes it possible to
   count three-element sets while keeping track of disjointness. -/
namespace ThreeCutCount
open Finset OA07Frame OF02Frame OF04 OF05 OO02
open scoped Classical

def total {α : Type} (l : List α) (f : α → ℕ) := (l.map f).sum

def two {α : Type} (f : α → α → ℕ) : List α → ℕ
  | [] => 0
  | a :: l => total l (f a) + two f l

def three {α : Type} (f : α → α → α → ℕ) : List α → ℕ
  | [] => 0
  | a :: l => two (f a) l + three f l

def mult : ℕ := 10000000

abbrev Pack := ℕ × List Edge

def showItems (p : Pack) : List Item := p.2.map fun e => (e,p.1)

def bitPair (c : Edge) : ℕ := 2^c.1 ||| 2^c.2

def used : List ℕ → ℕ
  | [] => 0
  | x :: l => x ||| used l

def far (x y : ℕ) : Bool := x &&& y == 0

def cross (B : List ℕ) (a : ℕ) : ℕ :=
  if far a (used B) then B.length else total B (fun b => if far a b then 1 else 0)

def count2 (A B : List ℕ) : ℕ :=
  if far (used A) (used B) then A.length * B.length else total A (cross B)

def count3 (A B C : List ℕ) : ℕ :=
  if far (used A) (used B ||| used C) then A.length * count2 B C
  else if far (used B) (used A ||| used C) then B.length * count2 A C
  else if far (used C) (used A ||| used B) then C.length * count2 A B
  else total A (fun a => total B (fun b =>
    if far a b then cross C (a ||| b) else 0))

def pass (x y : ℕ) : Bool := (x &&& y != 0) && (x &&& y != x) && (x &&& y != y)
def closeMask (x y z : ℕ) : Bool := ((x &&& y) &&& z == 0) && (y &&& z != 0)
def tri (x y z : ℕ) : Bool := pass x y && pass x z && closeMask x y z

def value (a b c : Pack) : ℕ :=
  mult * a.2.length * b.2.length * c.2.length +
    count3 (a.2.map bitPair) (b.2.map bitPair) (c.2.map bitPair)

def cost (a b c : Pack) : ℕ :=
  if closeMask a.1 b.1 c.1 then value a b c else 0

def step (a : Pack) (l : List Pack) :=
  two (cost a) (l.filter (fun b => pass a.1 b.1))

def fast : List Pack → ℕ
  | [] => 0
  | a :: l => step a l + fast l

def segment : ℕ → List Pack → ℕ
  | 0, _ => 0
  | _+1, [] => 0
  | n+1, a :: l => step a l + segment n l

lemma part (n : ℕ) (l : List Pack) :
    fast l = segment n l + fast (l.drop n) := by
  induction n generalizing l with
  | zero => simp [segment]
  | succ n ih =>
    cases l with
    | nil => simp [fast, segment]
    | cons a l =>
      rw [fast,segment,List.drop_succ_cons, ih l,add_assoc]

section
variable {α β : Type}

@[simp] lemma tot_nil (f : α → ℕ) : total [] f = 0 := rfl

@[simp] lemma tot_cons (x : α) (l : List α) (f : α → ℕ) :
    total (x :: l) f = f x + total l f := by simp [total]

lemma tot_eq {l : List α} {f g : α → ℕ} (h : ∀ x ∈ l, f x = g x) :
    total l f = total l g := congrArg List.sum (List.map_congr_left h)

@[simp] lemma tot_const (l : List α) (a : ℕ) : total l (fun _ => a) = a * l.length := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [tot_cons, ih, List.length_cons, Nat.mul_succ, add_comm]

lemma tot_add (l : List α) (f g : α → ℕ) :
    total l (fun x => f x + g x) = total l f + total l g := List.sum_map_add

lemma tot_swap (l : List α) (m : List β) (f : α → β → ℕ) :
    total l (fun x => total m (f x)) = total m (fun y => total l (fun x => f x y)) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [tot_cons,tot_add,ih]

lemma tot_map (l : List α) (f : α → β) (g : β → ℕ) :
    total (l.map f) g = total l (fun x => g (f x)) := by
  simp [total, Function.comp_def]

lemma tot_append (l m : List α) (f : α → ℕ) :
    total (l ++ m) f = total l f + total m f := by simp [total]

lemma tot_flat (l : List α) (g : α → List β) (f : β → ℕ) :
    total (l.flatMap g) f = total l (fun p => total (g p) f) := by
  induction l <;> simp_all [tot_append]

lemma tot_zero {l : List α} {f : α → ℕ} (h : ∀ x ∈ l, f x = 0) : total l f = 0 := by
  rw [tot_eq (g := fun _ => 0) h,tot_const,zero_mul]

lemma two_left (l m : List α) (f : α → α → ℕ)
    (h : ∀ x ∈ l, ∀ y ∈ l, f x y = 0) :
    two f (l ++ m) = total l (fun x => total m (f x)) + two f m := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.cons_append,two,tot_append,tot_zero (l := l) (f := f x) ?_,zero_add,
        ih ?_,tot_cons,add_assoc]
    · exact fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    · exact fun a ha => h x (by simp) a (List.mem_cons_of_mem _ ha)

lemma three_left (l m : List α) (f : α → α → α → ℕ)
    (h : ∀ x ∈ l, ∀ y ∈ l, ∀ z, f x y z = 0) :
    three f (l ++ m) = total l (fun x => two (f x) m) + three f m := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx (y) (hy : y ∈ l) := h x (by simp) y (List.mem_cons_of_mem _ hy)
    have hz : two (f x) (l ++ m) = two (f x) m := by
      clear ih h
      induction l with
      | nil => rfl
      | cons y l ih' =>
        rw [List.cons_append,two,tot_zero (f := f x y) (fun a _ => hx y (by simp) a), zero_add]
        exact ih' (fun a ha => hx a (List.mem_cons_of_mem _ ha))
    rw [List.cons_append,three,hz,ih ?_,tot_cons,add_assoc]
    exact fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)

lemma two_swap (l : List α) (m : List β) (f : β → α → α → ℕ) :
    total m (fun p => two (f p) l) = two (fun a b => total m (fun p => f p a b)) l := by
  induction l with
  | nil => simp [two]
  | cons a l ih =>
    simp only [two,tot_add,ih]
    rw [tot_swap m l (fun p => f p a)]

lemma two_group (l : List α) (g : α → List β) (f : β → β → ℕ)
    (h : ∀ a, ∀ x ∈ g a, ∀ y ∈ g a, f x y = 0) :
    two f (l.flatMap g) =
      two (fun a b => total (g a) (fun x => total (g b) (f x))) l := by
  induction l with
  | nil => simp [two]
  | cons a l ih =>
    rw [List.flatMap_cons,two_left _ _ _ (h a),ih,two]
    simp only [tot_flat]
    rw [tot_swap (g a) l (fun x b => total (g b) (f x))]

lemma three_group (l : List α) (g : α → List β) (f : β → β → β → ℕ)
    (h : ∀ a, ∀ x ∈ g a, ∀ y ∈ g a, ∀ z, f x y z = 0)
    (h' : ∀ z, ∀ a, ∀ x ∈ g a, ∀ y ∈ g a, f z x y = 0) :
    three f (l.flatMap g) =
      three (fun a b c => total (g a) (fun x => total (g b) (fun y => total (g c) (f x y)))) l := by
  induction l with
  | nil => simp [three]
  | cons a l ih =>
    rw [List.flatMap_cons,three_left _ _ _ (h a),ih,three]
    congr 1
    refine Eq.trans (tot_eq (fun x _ => two_group l g (f x) (h' x))) ?_
    exact two_swap l (g a) (fun x b c => total (g b) (fun y => total (g c) (f x y)))
end

lemma far_comm (x y : ℕ) : far x y = far y x := by unfold far; rw [Nat.and_comm]

lemma far_or (x y z : ℕ) : far x (y ||| z) = true ↔ far x y = true ∧ far x z = true := by
  simp only [far,Nat.and_or_distrib_left,beq_iff_eq,Nat.or_eq_zero_iff]

lemma far_used {x : ℕ} {l : List ℕ} (h : far x (used l) = true) (y) (hy : y ∈ l) :
    far x y = true := by
  induction l with
  | nil => simp at hy
  | cons a l ih =>
    rw [used, far_or] at h
    rcases List.mem_cons.mp hy with rfl|hy
    · exact h.1
    · exact ih h.2 hy

lemma far_all {l m : List ℕ} (h : far (used l) (used m) = true)
    {x y} (hx : x ∈ l) (hy : y ∈ m) : far x y = true := by
  rw [far_comm]
  exact far_used (by rw [far_comm]; exact far_used h _ hy) x hx

def pairVal (x y : ℕ) := if far x y then 1 else 0
def sepVal (x y z : ℕ) := if far x y && far x z && far y z then 1 else 0

lemma cross_eq (a : ℕ) (B : List ℕ) : cross B a = total B (pairVal a) := by
  unfold cross
  split
  next h =>
    rw [tot_eq (f := pairVal a) (g := fun _ => 1) (by
      intro b hb; simp only [pairVal,far_used h _ hb, ite_true]),tot_const,one_mul]
  next => rfl

lemma count2_eq (A B : List ℕ) :
    count2 A B = total A (fun a => total B (pairVal a)) := by
  unfold count2
  split
  next h =>
    have he (a) (ha : a ∈ A) : total B (pairVal a) = B.length := by
      rw [tot_eq (g := fun _ => 1) (by
        intro b hb; simp [pairVal,far_all h ha hb]),tot_const,one_mul]
    rw [tot_eq he,tot_const,mul_comm]
  next => exact tot_eq fun a _ => cross_eq a B

def sumSep (A B C : List ℕ) :=
  total A (fun a => total B (fun b => total C (sepVal a b)))

lemma swapSep (A B C : List ℕ) : sumSep A B C = sumSep B A C := by
  unfold sumSep
  rw [tot_swap A B]
  exact tot_eq fun b _ => tot_eq fun a _ => tot_eq fun c _ => by
    simp only [sepVal,far_comm a b,Bool.and_assoc,Bool.and_comm (far a c)]

lemma rotateSep (A B C : List ℕ) : sumSep A B C = sumSep C A B := by
  unfold sumSep
  conv =>
    lhs
    arg 2
    ext a
    rw [tot_swap B C]
  rw [tot_swap A C]
  exact tot_eq fun c _ => tot_eq fun a _ => tot_eq fun b _ => by
    simp only [sepVal,far_comm a c,far_comm b c,Bool.and_assoc,
      Bool.and_comm,Bool.and_left_comm]

lemma sep_first {A B C : List ℕ} (h : far (used A) (used B ||| used C) = true) :
    A.length * count2 B C = sumSep A B C := by
  obtain ⟨hB,hC⟩ := (far_or _ _ _).mp h
  rw [mul_comm,← tot_const]
  apply tot_eq
  intro a ha
  rw [count2_eq]
  exact tot_eq fun b hb => tot_eq fun c hc => by
    simp [sepVal,far_all hB ha hb,far_all hC ha hc,pairVal]

lemma count3_eq (A B C : List ℕ) : count3 A B C = sumSep A B C := by
  unfold count3
  split
  next h => exact sep_first h
  split
  next h => exact (sep_first h).trans (swapSep _ _ _).symm
  split
  next h => exact (sep_first h).trans (rotateSep _ _ _).symm
  apply tot_eq
  intro a _
  apply tot_eq
  intro b _
  split
  next h =>
    rw [cross_eq]
    apply tot_eq
    intro c _
    simp only [pairVal,sepVal,h,Bool.true_and,Bool.and_eq_true_iff,
      far_comm (a ||| b),far_or,far_comm c a,far_comm c b]
  next h => exact (tot_zero fun c _ => by simp [sepVal,h]).symm

def contribution (x y z : Item) :=
  if tri x.2 y.2 z.2 then
    mult + sepVal (bitPair x.1) (bitPair y.1) (bitPair z.1)
  else 0

def packTerm (a b c : Pack) := if tri a.1 b.1 c.1 then value a b c else 0

lemma same_head (a : Pack) (x : Item) (h : x ∈ showItems a) : x.2 = a.1 := by
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp h
  rfl

lemma on_pack (a b c : Pack) :
    total (showItems a) (fun x => total (showItems b) (fun y =>
      total (showItems c) (contribution x y))) = packTerm a b c := by
  unfold packTerm
  simp only [showItems,tot_map,contribution]
  split
  next h =>
    simp only [tot_add,tot_const,value,count3_eq,sumSep,tot_map]
    ac_rfl
  next h => simp

lemma packs_ok (l : List Pack) :
    three contribution (l.flatMap showItems) = three packTerm l := by
  rw [three_group l showItems contribution ?_ ?_]
  · have h : (fun a b c : Pack => total (showItems a) (fun x =>
        total (showItems b) (fun y => total (showItems c) (contribution x y)))) = packTerm :=
      funext fun a => funext fun b => funext fun c => on_pack a b c
    rw [h]
  · intro a x hx y hy z
    simp [contribution,tri,pass,same_head a x hx,same_head a y hy]
  · intro z a x hx y hy
    simp only [contribution,tri,pass,closeMask,same_head a x hx,same_head a y hy,
      Nat.and_assoc,Nat.and_self]
    split
    next h =>
      simp only [Bool.and_eq_true_iff,beq_iff_eq,bne_iff_ne] at h
      exact (h.1.1.1.1 h.2.1).elim
    rfl

lemma total_filter {α : Type} (l : List α) (p : α → Bool) (f : α → ℕ) :
    total (l.filter p) f = total l (fun x => if p x then f x else 0) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases h : p x <;> simp [h,ih]

lemma step_eq (a : Pack) (l : List Pack) : step a l = two (packTerm a) l := by
  unfold step
  induction l with
  | nil => rfl
  | cons b l ih =>
    cases h : pass a.1 b.1 with
    | false =>
      rw [List.filter_cons_of_neg (by simp [h]),ih,two,tot_zero,zero_add]
      intro c _
      simp [packTerm,tri,h]
    | true =>
      rw [List.filter_cons_of_pos (p := fun b : Pack => pass a.1 b.1) h,two,ih,two,total_filter]
      congr 1
      apply tot_eq
      intro c _
      simp [packTerm,cost,tri,h,ite_and]

lemma fast_eq (l : List Pack) : fast l = three contribution (l.flatMap showItems) := by
  rw [packs_ok]
  induction l with
  | nil => rfl
  | cons a l ih => rw [fast,three,step_eq,ih]

section
variable {α β : Type} [DecidableEq β] {q : α → β}

def chooseSum (q : α → β) (n : ℕ) (l : List α) (w : Finset β → ℕ) :=
  ∑ H ∈ (l.map q).toFinset.powersetCard n, w H

lemma sum_next {x : α} {l : List α} (nd : ((x :: l).map q).Nodup)
    (n : ℕ) (w : Finset β → ℕ) :
    chooseSum q (n+1) (x :: l) w =
      chooseSum q n l (fun H => w (insert (q x) H)) + chooseSum q (n+1) l w := by
  rw [List.map_cons, List.nodup_cons] at nd
  have hx : q x ∉ (l.map q).toFinset := mt List.mem_toFinset.mp nd.1
  have no {H : Finset β} (h : H ∈ (l.map q).toFinset.powersetCard n) : q x ∉ H :=
    fun h' => hx ((mem_powersetCard.mp h).1 h')
  unfold chooseSum
  rw [List.map_cons,List.toFinset_cons,powersetCard_succ_insert hx,sum_union,
    sum_image,add_comm]
  · intro A ha B hb h
    have e := congrArg (fun S : Finset β => S.erase (q x)) h
    simpa [erase_insert (no ha),erase_insert (no hb)] using e
  · apply disjoint_left.mpr
    intro H hH h
    obtain ⟨G,hG,rfl⟩ := mem_image.mp h
    exact hx ((mem_powersetCard.mp hH).1 (mem_insert_self _ _))

lemma nil_sum (q : α → β) (n : ℕ) (w : Finset β → ℕ) : chooseSum q (n+1) [] w = 0 := by
  unfold chooseSum
  rw [powersetCard_eq_empty.mpr (by simp),sum_empty]

lemma singleton_sum {l : List α} (nd : (l.map q).Nodup) (w : Finset β → ℕ) :
    chooseSum q 1 l w = total l (fun a => w {q a}) := by
  induction l with
  | nil => exact nil_sum q 0 w
  | cons a l ih =>
    rw [sum_next nd 0 w,tot_cons,ih (List.nodup_cons.mp nd).2]
    simp [chooseSum]

lemma pair_sum {l : List α} (nd : (l.map q).Nodup)
    (w : Finset β → ℕ) (f : α → α → ℕ)
    (hf : ∀ a ∈ l, ∀ b ∈ l, q a ≠ q b → w {q a,q b} = f a b) :
    chooseSum q 2 l w = two f l := by
  induction l with
  | nil => exact nil_sum q 1 w
  | cons a l ih =>
    obtain ⟨hne,hnd⟩ := List.nodup_cons.mp nd
    rw [sum_next nd 1 w, singleton_sum hnd, two,
      ih hnd (fun x hx y hy => hf x (by simp [hx]) y (by simp [hy]))]
    congr 1
    refine tot_eq fun b hb => hf a (by simp) b (by simp [hb]) ?_
    exact fun he => hne (List.mem_map.mpr ⟨b,hb,he.symm⟩)

lemma triple_sum {l : List α} (nd : (l.map q).Nodup) (w : Finset β → ℕ)
    (f : α → α → α → ℕ)
    (hf : ∀ a ∈ l, ∀ b ∈ l, ∀ c ∈ l, q a ≠ q b → q a ≠ q c → q b ≠ q c →
      w {q a,q b,q c} = f a b c) :
    chooseSum q 3 l w = three f l := by
  induction l with
  | nil => exact nil_sum q 2 w
  | cons a l ih =>
    obtain ⟨hne,hnd⟩ := List.nodup_cons.mp nd
    rw [sum_next nd 2 w,three,
      ih hnd (fun x hx y hy z hz => hf x (by simp [hx]) y (by simp [hy]) z (by simp [hz]))]
    congr 1
    apply pair_sum hnd
    intro b hb c hc hbc
    exact hf a (by simp) b (by simp [hb]) c (by simp [hc])
      (fun he => hne (List.mem_map.mpr ⟨b,hb,he.symm⟩))
      (fun he => hne (List.mem_map.mpr ⟨c,hc,he.symm⟩)) hbc

end

def row (x : Item) := pairSet x.1
def InList (x : Item) := x ∈ items false ∧ x.2 < 2 ^ size false

def Min3 (H : Family) := works false H ∧ ∀ C ∈ H, ¬ works false (H.erase C)
def Separated (H : Family) := ∀ C ∈ H, ∀ E ∈ H, C ≠ E → Disjoint C E

noncomputable def wt (H : Family) := if Min3 H then mult + if Separated H then 1 else 0 else 0

lemma row_active {x} (h : InList x) : row x ∈ V false :=
  mem_filter.mpr (one (in_candidates h.1))

lemma tri_iff (x y z : ℕ) : tri x y z = true ↔
    (x &&& y) &&& z = 0 ∧ y &&& z ≠ 0 ∧ x &&& z ≠ 0 ∧ x &&& y ≠ 0 := by
  simp only [tri, pass,closeMask,Bool.and_eq_true_iff,beq_iff_eq,bne_iff_ne]
  constructor
  · exact fun h => ⟨h.2.1,h.2.2,h.1.2.1.1,h.1.1.1.1⟩
  rintro ⟨h,h1,h2,h3⟩
  have he : (x &&& z) &&& y = 0 := by
    rw [Nat.and_assoc,Nat.and_comm z y,← Nat.and_assoc,h]
  refine ⟨⟨⟨⟨h3,fun hx => h2 ?_⟩,fun hy => h1 ?_⟩,
    ⟨⟨h2,fun hx => h3 ?_⟩,fun hz => h1 ?_⟩⟩,h,h1⟩
  · rwa [hx] at h
  · rwa [hy] at h
  · rwa [hx] at he
  · rwa [hz,Nat.and_comm] at he

lemma bit_far (a b : Edge) : far (bitPair a) (bitPair b) = true ↔
    Disjoint (pairSet a) (pairSet b) := by
  have h (i j : ℕ) : (2^i : ℕ) &&& 2^j = 0 ↔ j ≠ i := by
    by_cases e : i = j
    · simp [e]
    · simp [Nat.and_two_pow,e,Ne.symm e]
  simp only [far,beq_iff_eq,bitPair,Nat.and_or_distrib_left,Nat.and_or_distrib_right,
    Nat.or_eq_zero_iff,h,pairSet,disjoint_insert_left,disjoint_singleton_left,mem_insert,mem_singleton]
  grind

lemma sep_iff' {A B C : Finset ℕ} (h1 : A ≠ B) (h2 : A ≠ C) (h3 : B ≠ C) :
    Separated {A,B,C} ↔ Disjoint A B ∧ Disjoint A C ∧ Disjoint B C := by
  constructor
  · intro h
    exact ⟨h A (by simp) B (by simp) h1,h A (by simp) C (by simp) h2,
      h B (by simp) C (by simp) h3⟩
  rintro ⟨hab,hac,hbc⟩ x hx y hy ne
  simp only [mem_insert, mem_singleton] at hx hy
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
    first | contradiction | assumption | exact hab.symm | exact hac.symm | exact hbc.symm

lemma sepVal_iff (a b c : Item) (h1 : row a ≠ row b) (h2 : row a ≠ row c) (h3 : row b ≠ row c) :
    sepVal (bitPair a.1) (bitPair b.1) (bitPair c.1) =
      if Separated {row a,row b,row c} then 1 else 0 := by
  simp only [sep_iff' h1 h2 h3]
  simp only [sepVal,Bool.and_eq_true_iff,bit_far,row,and_assoc]
  exact (show ∀ (p : Prop) (a b : Decidable p), @ite ℕ p a 1 0 = @ite ℕ p b 1 0 from
    fun p u v => congrArg (fun d => @ite ℕ p d 1 0) (Subsingleton.elim u v)) _ _ _

lemma subset_bad {t : Bool} {H : Family}
    (hb : ∀ i < size t, ¬ works t (block t i))
    (hh : H.Nonempty) {i : ℕ} (hi : i < size t) (hs : H ⊆ block t i) :
    ¬ works t H := by
  intro hw
  apply hb _ hi
  intro E _ w v pw pv hv
  by_cases he : E ∈ oldS ∪ H
  · have hm : oldS ∪ H ⊆ oldS ∪ block t i := union_subset_union Subset.rfl hs
    exact hw E he w v pw pv fun U hu => hv U (erase_subset_erase _ hm hu)
  · obtain ⟨C,hc⟩ := hh
    apply hw C (mem_union_right _ hc) w v pw pv
    intro U hu
    have h := (mem_erase.mp hu).2
    exact hv _ (mem_erase.mpr ⟨fun h' => he (h' ▸ h),union_subset_union Subset.rfl hs h⟩)


section
variable
  (hb : ∀ i < size false, ¬ works false (block false i))
  (hc : ∀ H ⊆ V false, 2 ≤ H.card → ¬ works false H → ∃ i < size false, H ⊆ block false i)
include hb hc

lemma fail_iff {H : Family} (hv : H ⊆ V false) (hh : 2 ≤ H.card)
    {z : ℕ} (hz : z < 2 ^ size false)
    (eq : ∀ i, z.testBit i = true ↔ H ⊆ block false i) :
    ¬works false H ↔ z ≠ 0 := by
  constructor
  · intro hw he
    obtain ⟨i,_,hi⟩ := hc H hv hh hw
    have h := (eq i).mpr hi
    simp [he] at h
  intro he
  exact subset_bad hb (card_pos.mp (by omega)) ((Nat.log2_lt he).mpr hz)
    ((eq _).mp (Nat.testBit_log2 he))

lemma fail_pair {x y : Item} (hx : InList x) (hy : InList y) (ne : row x ≠ row y) :
    ¬works false {row x,row y} ↔ x.2 &&& y.2 ≠ 0 := by
  refine fail_iff hb hc (by simp [insert_subset_iff,singleton_subset_iff,row_active hx,row_active hy]) (by simp [ne])
    (Nat.and_le_left.trans_lt hx.2) ?_
  intro i
  simp only [Nat.testBit_and,Bool.and_eq_true_iff,insert_subset_iff,singleton_subset_iff,
    row,has_bit hx.1,has_bit hy.1]

lemma minimal_iff {x y z : Item} (hx : InList x) (hy : InList y) (hz : InList z)
    (h1 : row x ≠ row y) (h2 : row x ≠ row z) (h3 : row y ≠ row z) :
    Min3 {row x,row y,row z} ↔ tri x.2 y.2 z.2 = true := by
  have bad : ¬ works false {row x,row y,row z} ↔ (x.2 &&& y.2) &&& z.2 ≠ 0 := by
    refine fail_iff hb hc (by simp [insert_subset_iff,singleton_subset_iff,row_active hx,row_active hy,row_active hz])
      (by simp [h1,h2,h3]) (Nat.and_le_left.trans (Nat.and_le_left) |>.trans_lt hx.2) ?_
    intro i
    simp only [Nat.testBit_and,Bool.and_eq_true_iff,insert_subset_iff,singleton_subset_iff,
      row,has_bit hx.1,has_bit hy.1,has_bit hz.1,and_assoc]
  have r1 : ({row x,row y,row z} : Family).erase (row x) = {row y,row z} :=
    erase_insert (by simp [h1,h2])
  have r2 : ({row x,row y,row z} : Family).erase (row y) = {row x,row z} := by
    rw [erase_insert_of_ne h1, erase_insert (by simp [h3])]
  have r3 : ({row x,row y,row z} : Family).erase (row z) = {row x,row y} := by
    rw [erase_insert_of_ne h2,erase_insert_of_ne h3,erase_singleton]
    rfl
  rw [Min3,tri_iff,← fail_pair hb hc hy hz h3,← fail_pair hb hc hx hz h2,
    ← fail_pair hb hc hx hy h1]
  simp only [forall_mem_insert,mem_singleton,forall_eq,r1,r2,r3]
  exact and_congr (not_iff_not.mp bad) Iff.rfl

lemma count_term {a b c : Item} (ha : InList a) (hb' : InList b) (hc' : InList c)
    (h1 : row a ≠ row b) (h2 : row a ≠ row c) (h3 : row b ≠ row c) :
    wt {row a,row b,row c} = contribution a b c := by
  simp only [wt,contribution,minimal_iff hb hc ha hb' hc' h1 h2 h3,sepVal_iff _ _ _ h1 h2 h3]

end

noncomputable def triples := ((V false).powersetCard 3).filter Min3

lemma value_eq :
    (∑ H ∈ (V false).powersetCard 3, wt H) =
    mult * triples.card + (triples.filter Separated).card := by
  have hr : mult * triples.card = ∑ _ ∈ triples, mult := by
    simp [mul_comm]
  rw [hr,card_eq_sum_ones (triples.filter Separated),sum_filter, ← sum_add_distrib]
  unfold triples
  rw [sum_filter]
  rfl

lemma rows_from_perm {l : List Item} (h : l.Perm (items false)) :
    (l.map row).Nodup ∧ (l.map row).toFinset = V false := by
  constructor
  · apply (h.map row).nodup_iff.mpr
    have hn : ((items false).map Prod.fst).Nodup := by rw [projection]; exact candidates_nodup _
    exact List.Nodup.map_on (fun _ hx _ hy hh => OO02.inject hx hy hh) hn.of_map
  ext C
  rw [List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨e,he,rfl⟩
    exact mem_filter.mpr (one (in_candidates (h.mem_iff.mp he)))
  · intro hc
    obtain ⟨e,he,hc'⟩ := included hc
    exact ⟨e,h.mem_iff.mpr he,hc'⟩


def blend : ℕ → List Item → List Item → List Item
  | 0, l, r => l ++ r
  | _+1, [], r => r
  | _+1, l, [] => l
  | k+1, a::l, b::r =>
    if 171*a.1.1 + a.1.2 ≤ 171*b.1.1 + b.1.2 then a :: blend k l (b::r)
    else b :: blend k (a::l) r

lemma blend_perm (n : ℕ) (l r : List Item) : (blend n l r).Perm (l ++ r) := by
  induction n generalizing l r with
  | zero => simp [blend]
  | succ n ih =>
    cases l with
    | nil => simp [blend]
    | cons a l =>
      cases r with
      | nil => simp [blend]
      | cons b r =>
        rw [blend]
        split
        · exact List.Perm.cons _ (ih _ _)
        · exact (List.Perm.cons _ (ih _ _)).trans (List.perm_middle.symm)

def reducePairs : List (List Item) → List (List Item)
  | [] => []
  | [l] => [l]
  | l :: r :: t => blend 2000 l r :: reducePairs t

lemma rp_perm (l : List (List Item)) : (reducePairs l).flatten.Perm l.flatten := by
  induction l using reducePairs.induct with
  | case1 => rfl
  | case2 => rfl
  | case3 a b t ih =>
    rw [reducePairs,List.flatten_cons,List.flatten_cons,List.flatten_cons,← List.append_assoc]
    exact (blend_perm _ _ _).append ih

def collapse : ℕ → List (List Item) → List Item
  | 0, l => l.flatten
  | n+1, l => collapse n (reducePairs l)

lemma collapse_perm (n : ℕ) (l : List (List Item)) : (collapse n l).Perm l.flatten := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih => exact (ih _).trans (rp_perm l)

def sortedData (l : List Pack) := collapse 8 (l.map showItems)

lemma sorted_perm (l : List Pack) : (sortedData l).Perm (l.flatMap showItems) := by
  rw [List.flatMap_def]
  exact collapse_perm _ _

def tabOK (l : List Pack) := sortedData l == items false &&
    (l.flatMap showItems).all fun x => decide (x.2 < 2 ^ size false)

theorem totals (l : List Pack)
    (hb : ∀ i < size false, ¬ works false (block false i))
    (hc : ∀ H ⊆ V false, 2 ≤ H.card → ¬ works false H → ∃ i < size false, H ⊆ block false i)
    (hv : tabOK l = true) (hx : fast l = 33017792954447) :
    triples.card = 3301779 ∧ (triples.filter Separated).card = 2954447 := by
  obtain ⟨hz,hbnd⟩ := Bool.and_eq_true_iff.mp hv
  have he : sortedData l = items false := beq_iff_eq.mp hz
  have hp : (l.flatMap showItems).Perm (items false) := by
    rw [← he]
    exact (sorted_perm _).symm
  have hi : ∀ a ∈ l.flatMap showItems, InList a :=
    fun a ha => ⟨hp.mem_iff.mp ha,of_decide_eq_true (List.all_eq_true.mp hbnd _ ha)⟩
  obtain ⟨nd,he'⟩ := rows_from_perm hp
  rw [fast_eq,← triple_sum nd wt contribution (fun a ha b hb' c hc' =>
    count_term hb hc (hi _ ha) (hi _ hb') (hi _ hc'))] at hx
  unfold chooseSum at hx
  rw [he',value_eq,mult] at hx
  have hs := card_le_card (filter_subset Separated triples)
  omega
def b0 : Pack := (536870912,[(150,164)])
def b1 : Pack := (2199023255552,[(100,112)])
def b2 : Pack := (17592186044416,[(106,112)])
def b3 : Pack := (9007199254740992,[(84,146)])
def b4 : Pack := (6,[(74,91)])
def b5 : Pack := (34,[(74,123)])
def b6 : Pack := (144,[(121,143)])
def b7 : Pack := (258,[(74,146)])
def b8 : Pack := (320,[(129,146)])
def b9 : Pack := (514,[(74,162)])
def b10 : Pack := (576,[(129,162)])
def b11 : Pack := (1040,[(121,163)])
def b12 : Pack := (138412032,[(89,112)])
def b13 : Pack := (536870920,[(111,164)])
def b14 : Pack := (146028888064,[(112,139)])
def b15 : Pack := (549756076032,[(104,128)])
def b16 : Pack := (4398046511105,[(88,144)])
def b17 : Pack := (17594333528064,[(106,135)])
def b18 : Pack := (703687441776640,[(141,142)])
def b19 : Pack := (1407374883553280,[(141,151)])
def b20 : Pack := (2814749767106560,[(142,164)])
def b21 : Pack := (3377699720527872,[(151,164)])
def b22 : Pack := (24584,[(111,144)])
def b23 : Pack := (286720,[(105,164)])
def b24 : Pack := (824633720960,[(143,168)])
def b25 : Pack := (4398046535680,[(144,147)])
def b26 : Pack := (824633868288,[(113,133)])
def b27 : Pack := (824633982977,[(88,164)])
def b28 : Pack := (824709218304,[(94,135)])
def b29 : Pack := (2286984185798656,[(139,164)])
def b30 : Pack := (13510798882111584,[(123,129)])
def b31 : Pack := (5222680256512,[(91,146)])
def b32 : Pack := (492581209391104,[(113,141)])
def b33 : Pack := (496979256016896,[(141,167)])
def b34 : Pack := (13515746684698624,[(108,128)])
def b35 : Pack := (150470656,[(93,112)])
def b36 : Pack := (553123840,[(132,164)])
def b37 : Pack := (824633966592,[(113,144)])
def b38 : Pack := (4398566604800,[(103,133)])
def b39 : Pack := (824709627904,[(94,113)])
def b40 : Pack := (105553132519424,[(139,141)])
def b41 : Pack := (13515197482799104,[(53,56)])
def b42 : Pack := (284688452,[(91,129)])
def b43 : Pack := (4468415255281728,[(129,140)])
def b44 : Pack := (8972014882652160,[(82,140)])
def b45 : Pack := (13510807488299008,[(83,112)])
def b46 : Pack := (16482312,[(111,166)])
def b47 : Pack := (902463225856,[(112,134)])
def b48 : Pack := (1373315792896,[(83,133)])
def b49 : Pack := (492581729599488,[(105,141)])
def b50 : Pack := (4468415792414720,[(128,148)])
def b51 : Pack := (4468965011357696,[(103,128)])
def b52 : Pack := (4472813301792776,[(111,148)])
def b53 : Pack := (4494803534348288,[(152,167)])
def b54 : Pack := (13510798898388992,[(77,81)])
def b55 : Pack := (520347648,[(144,165)])
def b56 : Pack := (492581225758721,[(88,141)])
def b57 : Pack := (4468415255306241,[(77,88)])
def b58 : Pack := (4468415255307264,[(101,163)])
def b59 : Pack := (4468415255429121,[(88,113)])
def b60 : Pack := (4468415255568384,[(89,151)])
def b61 : Pack := (4468415291195392,[(87,128)])
def b62 : Pack := (4468415524765760,[(86,129)])
def b63 : Pack := (4468415792177152,[(139,158)])
def b64 : Pack := (4469239889264640,[(86,136)])
def b65 : Pack := (4475012325310464,[(100,128)])
def b66 : Pack := (4486007441473536,[(106,113)])
def b67 : Pack := (4468415255568392,[(111,160)])
def b68 : Pack := (4468501154775040,[(113,134)])
def b69 : Pack := (4469239889027072,[(145,169)])
def b70 : Pack := (4469239889149952,[(113,151)])
def b71 : Pack := (4469240425873536,[(116,143)])
def b72 : Pack := (4470614815555584,[(77,113)])
def b73 : Pack := (4472813301817352,[(111,147)])
def b74 : Pack := (4473637935513728,[(137,143)])
def b75 : Pack := (4473637935775744,[(128,153)])
def b76 : Pack := (4468415255535616,[(151,160)])
def b77 : Pack := (4468965011431432,[(111,128)])
def b78 : Pack := (4469239889412096,[(113,132)])
def b79 : Pack := (4486593704624128,[(106,128)])
def b80 : Pack := (4468415255539712,[(147,151)])
def b81 : Pack := (4468415271534593,[(88,134)])
def b82 : Pack := (4468415775376384,[(118,163)])
def b83 : Pack := (4468415775637504,[(77,151)])
def b84 : Pack := (4468419566501888,[(107,170)])
def b85 : Pack := (4468415775399936,[(151,165)])
def b86 : Pack := (4468415775522816,[(113,153)])
def b87 : Pack := (4472813318045697,[(88,152)])
def b88 : Pack := (4472813318307840,[(86,96)])
def b89 : Pack := (13544884279701504,[(50,55)])
def b90 : Pack := (4468415775399944,[(85,111)])
def b91 : Pack := (4468432451551232,[(90,113)])
def b92 : Pack := (4468999387348992,[(109,128)])
def b93 : Pack := (4469239905256448,[(116,163)])
def b94 : Pack := (4469240409358336,[(128,134)])
def b95 : Pack := (4469239905280000,[(131,161)])
def b96 : Pack := (4469240409120768,[(93,106)])
def b97 : Pack := (13538560476999680,[(135,145)])
def b98 : Pack := (4468415775630336,[(120,163)])
def b99 : Pack := (4469395028066304,[(113,139)])
def b100 : Pack := (4470063449391104,[(113,169)])
def b101 : Pack := (13540759500484608,[(76,145)])
def b102 : Pack := (4480236632664064,[(26,46)])
def b103 : Pack := (17980587469463552,[(77,132)])
def b104 : Pack := (18013025747331072,[(46,52)])
def b105 : Pack := (18012198965929984,[(36,45)])
def b106 : Pack := (17988009710315520,[(103,106)])
def b107 : Pack := (824633720840,[(81,111),(108,111)])
def b108 : Pack := (13515196928622592,[(108,115),(108,142)])
def b109 : Pack := (16515072,[(125,144),(128,144)])
def b110 : Pack := (520355840,[(95,104),(95,149)])
def b111 : Pack := (4398062764032,[(105,110),(139,166)])
def b112 : Pack := (13510798898364416,[(80,83),(83,138)])
def b113 : Pack := (13510799402205184,[(91,140),(94,151)])
def b114 : Pack := (4468415255281666,[(74,86),(74,140)])
def b115 : Pack := (4468415255543816,[(98,111),(111,156)])
def b116 : Pack := (4472813302054912,[(128,155),(128,157)])
def b117 : Pack := (4468415255511040,[(114,148),(133,144)])
def b118 : Pack := (4472813301940224,[(98,113),(113,156)])
def b119 : Pack := (17979214137397248,[(90,145),(95,145)])
def b120 : Pack := (4472813318045696,[(98,125),(125,156)])
def b121 : Pack := (4472813821886464,[(98,153),(153,156)])
def b122 : Pack := (17979214153646080,[(77,145),(153,161)])
def b123 : Pack := (4468415271763968,[(115,151),(142,151)])
def b124 : Pack := (4469788571074560,[(115,142),(145,156)])
def b125 : Pack := (4469788571336704,[(115,128),(128,142)])
def b126 : Pack := (4498375873654784,[(117,145),(119,145)])
def b127 : Pack := (18014124185217024,[(44,50),(45,50)])
def b128 : Pack := (253952,[(115,133),(133,142),(144,151)])
def b129 : Pack := (16252929,[(88,104),(88,149),(88,166)])
def b130 : Pack := (16252936,[(104,111),(111,141),(111,149)])
def b131 : Pack := (824649973760,[(103,108),(122,168),(154,168)])
def b132 : Pack := (492581729337344,[(90,141),(125,141),(126,141)])
def b133 : Pack := (4468415255306248,[(89,111),(111,151),(111,165)])
def b134 : Pack := (4473637935513600,[(115,153),(142,153),(147,152)])
def b135 : Pack := (4468415271534600,[(103,111),(111,134),(111,152)])
def b136 : Pack := (4468415775375368,[(111,131),(111,132),(111,145)])
def b137 : Pack := (4468415271559168,[(85,165),(89,147),(89,160)])
def b138 : Pack := (13545158083868672,[(7,53),(7,54),(7,55)])
def b139 : Pack := (18013572818790400,[(42,44),(42,45),(42,46)])
def b140 : Pack := (18014397989386240,[(44,49),(45,49),(46,49)])
def b141 : Pack := (13511623515832320,[(76,132),(110,132),(132,135),(133,134)])
def b142 : Pack := (4468415792152576,[(77,125),(77,169),(115,148),(142,148)])
def b143 : Pack := (4468415271682048,[(95,113),(105,113),(113,125),(113,126)])
def b144 : Pack := (34359201755136,[(53,66),(53,67),(54,65),(55,65)])
def b145 : Pack := (4469239889002504,[(77,111),(90,111),(105,111),(106,111),(111,126)])
def b146 : Pack := (4502774457036800,[(53,65),(54,66),(54,67),(55,66),(55,67)])
def b147 : Pack := (229376,[(75,91),(82,91),(91,96),(108,150),(133,147),(133,160)])
def b148 : Pack := (18013024673589248,[(44,51),(44,52),(45,51),(45,52),(46,50),(46,51)])
def b149 : Pack := (18013573355661312,[(41,44),(41,45),(41,46),(43,44),(43,45),(43,46)])
def b150 : Pack := (1,[(76,88),(81,88),(88,94),(88,108),(88,110),(88,133),(88,135)])
def b151 : Pack := (4398046511104,[(80,150),(98,108),(108,156),(112,150),(121,154),(138,150),(144,148)])
def b152 : Pack := (4468415255282688,[(79,163),(102,163),(107,163),(122,163),(130,163),(154,163),(163,170)])
def b153 : Pack := (4468415271796736,[(77,85),(82,86),(83,128),(93,128),(107,120),(128,151),(128,158)])
def b154 : Pack := (8,[(76,111),(80,111),(94,111),(110,111),(111,112),(111,133),(111,135),(111,138)])
def b155 : Pack := (13510798882111488,[(76,81),(81,90),(81,95),(81,105),(81,110),(81,126),(81,135),(118,121)])
def b156 : Pack := (13515197465497600,[(53,57),(53,58),(54,56),(54,57),(54,58),(55,56),(55,57),(55,58)])
def b157 : Pack := (825154076672,[(90,104),(90,149),(93,108),(97,162),(104,126),(108,109),(108,158),(126,149)])
def b158 : Pack := (4468415255281792,[(102,143),(107,143),(118,143),(120,143),(122,143),(127,143),(130,143),(143,154)])
def b159 : Pack := (13543784768073728,[(50,53),(50,54),(51,53),(51,54),(51,55),(52,53),(52,54),(52,55)])
def b160 : Pack := (4471439465900032,[(26,44),(26,45),(27,44),(27,45),(27,46),(28,44),(28,45),(28,46)])
def b161 : Pack := (18012198965897216,[(35,44),(35,45),(35,46),(36,44),(36,46),(37,44),(37,45),(37,46)])
def b162 : Pack := (147456,[(76,113),(81,113),(104,113),(108,113),(110,113),(113,135),(113,149),(113,164),(113,166)])
def b163 : Pack := (13517395951882240,[(53,62),(53,63),(53,64),(54,62),(54,63),(54,64),(55,62),(55,63),(55,64)])
def b164 : Pack := (825153814528,[(76,139),(80,134),(95,166),(104,105),(105,149),(110,139),(125,166),(134,138),(135,139)])
def b165 : Pack := (2199560384512,[(26,53),(26,54),(26,55),(27,53),(27,54),(27,55),(28,53),(28,54),(28,55)])
def b166 : Pack := (4468415255429120,[(85,113),(113,117),(113,119),(113,124),(113,131),(113,145),(113,152),(113,165),(113,167)])
def b167 : Pack := (17983612720777216,[(44,56),(44,57),(44,58),(45,56),(45,57),(45,58),(46,56),(46,57),(46,58)])
def b168 : Pack := (17985811223674880,[(44,62),(44,63),(44,64),(45,62),(45,63),(45,64),(46,62),(46,63),(46,64)])
def b169 : Pack := (13538561014075392,[(38,53),(38,54),(38,55),(39,53),(39,54),(39,55),(40,53),(40,54),(40,55)])
def b170 : Pack := (13542959060381696,[(35,53),(35,54),(35,55),(36,53),(36,54),(36,55),(37,53),(37,54),(37,55)])
def b171 : Pack := (34358664884224,[(29,53),(29,54),(29,55),(30,53),(30,54),(30,55),(31,53),(31,54),(31,55)])
def b172 : Pack := (13518769267929088,[(32,53),(32,54),(32,55),(33,53),(33,54),(33,55),(34,53),(34,54),(34,55)])
def b173 : Pack := (35183851986944,[(44,65),(44,66),(44,67),(45,65),(45,66),(45,67),(46,65),(46,66),(46,67)])
def b174 : Pack := (18007800919590912,[(38,44),(38,45),(38,46),(39,44),(39,45),(39,46),(40,44),(40,45),(40,46)])
def b175 : Pack := (4503598570399744,[(29,44),(29,45),(29,46),(30,44),(30,45),(30,46),(31,44),(31,45),(31,46)])
def b176 : Pack := (17988009173444608,[(32,44),(32,45),(32,46),(33,44),(33,45),(33,46),(34,44),(34,45),(34,46)])
def b177 : Pack := (18012198966126592,[(23,44),(23,45),(23,46),(24,44),(24,45),(24,46),(25,44),(25,45),(25,46)])
def b178 : Pack := (18014397452511232,[(44,59),(44,60),(44,61),(45,59),(45,60),(45,61),(46,59),(46,60),(46,61)])
def b179 : Pack := (18014397989120000,[(44,68),(44,69),(44,70),(45,68),(45,69),(45,70),(46,68),(46,69),(46,70)])
def b180 : Pack := (4469240409096192,[(87,131),(95,152),(106,109),(106,158),(115,134),(117,139),(119,139),(125,152),(131,150),(134,142)])
def b181 : Pack := (13542959060606976,[(23,53),(23,54),(23,55),(24,53),(24,54),(24,55),(25,53),(25,54),(25,55),(87,166)])
def b182 : Pack := (13540760037355520,[(16,53),(16,54),(16,55),(17,53),(17,54),(17,55),(18,53),(18,54),(18,55),(19,53),(19,54),(19,55)])
def b183 : Pack := (18009999942871040,[(16,44),(16,45),(16,46),(17,44),(17,45),(17,46),(18,44),(18,45),(18,46),(19,44),(19,45),(19,46)])
def b184 : Pack := (24576,[(85,144),(87,133),(89,144),(91,162),(93,164),(101,168),(103,164),(115,166),(120,168),(121,170),(137,168),(142,166),(144,160)])
def b185 : Pack := (13545157546995712,[(42,53),(42,54),(42,55),(53,59),(53,60),(53,61),(54,59),(54,60),(54,61),(55,59),(55,60),(55,61),(110,145)])
def b186 : Pack := (262144,[(80,128),(81,128),(104,147),(104,153),(112,128),(128,133),(128,138),(128,141),(128,149),(128,164),(128,166),(146,159),(147,149),(149,153)])
def b187 : Pack := (4472813301792768,[(87,134),(93,150),(98,169),(100,115),(100,142),(115,155),(115,157),(120,154),(133,149),(136,140),(142,155),(142,157),(148,152),(156,169)])
def b188 : Pack := (17979214137393152,[(83,93),(83,109),(83,150),(83,158),(90,132),(95,132),(101,130),(105,132),(105,145),(126,132),(126,145),(127,154),(141,164),(144,164)])
def b189 : Pack := (4469239905255424,[(83,100),(83,155),(83,157),(85,124),(85,131),(87,147),(87,160),(89,114),(89,161),(95,169),(116,154),(122,137),(125,169),(132,153),(137,154),(145,165),(147,150),(150,160)])
def b190 : Pack := (4468415255281665,[(85,88),(88,90),(88,95),(88,98),(88,105),(88,106),(88,117),(88,119),(88,124),(88,125),(88,126),(88,131),(88,132),(88,139),(88,145),(88,151),(88,153),(88,156),(88,165),(88,167),(88,169)])
def b191 : Pack := (13545158083862528,[(10,53),(10,54),(10,55),(44,53),(44,54),(44,55),(45,53),(45,54),(45,55),(46,53),(46,54),(46,55),(53,68),(53,69),(53,70),(54,68),(54,69),(54,70),(55,68),(55,69),(55,70)])
def b192 : Pack := (520093696,[(76,153),(77,144),(77,164),(79,168),(81,85),(81,132),(81,145),(83,108),(90,166),(94,144),(95,141),(97,123),(104,125),(105,166),(110,153),(121,122),(124,144),(124,164),(125,149),(126,166),(135,153),(144,167),(164,165)])
def b193 : Pack := (4468415255281672,[(83,111),(87,111),(93,111),(95,111),(100,111),(109,111),(111,113),(111,114),(111,115),(111,117),(111,119),(111,124),(111,125),(111,139),(111,142),(111,150),(111,153),(111,155),(111,157),(111,158),(111,161),(111,167),(111,169)])
def b194 : Pack := (4468415255543808,[(75,86),(83,139),(89,128),(93,147),(93,153),(98,165),(100,160),(109,147),(109,153),(114,128),(118,154),(128,131),(128,139),(128,147),(128,150),(128,152),(128,160),(128,161),(128,167),(147,158),(153,158),(155,160),(156,165),(157,160)])
def b195 : Pack := (4468415775375360,[(79,137),(83,106),(89,131),(90,152),(94,164),(98,139),(100,134),(102,107),(105,152),(114,167),(117,153),(119,153),(122,170),(124,151),(126,152),(130,154),(134,153),(134,155),(134,157),(139,156),(139,169),(147,167),(148,167),(151,167),(153,169),(160,167),(161,167)])
def b196 : Pack := (4468415255306240,[(83,148),(85,151),(87,150),(90,105),(90,139),(93,109),(93,134),(93,158),(93,167),(95,105),(95,139),(102,120),(102,137),(103,109),(103,134),(103,158),(103,167),(105,106),(105,126),(105,134),(105,167),(106,139),(109,139),(115,150),(124,153),(125,145),(126,139),(142,150),(147,160)])
def b197 : Pack := (492581209243648,[(76,141),(77,141),(83,141),(85,141),(87,141),(98,141),(100,141),(104,141),(109,141),(110,141),(115,141),(117,141),(119,141),(124,141),(134,141),(135,141),(141,144),(141,145),(141,147),(141,148),(141,149),(141,150),(141,152),(141,155),(141,156),(141,157),(141,158),(141,160),(141,161),(141,165),(141,166)])
def b198 : Pack := (4469239889002496,[(76,133),(78,86),(84,86),(85,95),(85,125),(85,145),(87,89),(89,150),(89,152),(95,165),(106,148),(110,133),(114,147),(114,160),(117,132),(117,151),(119,132),(119,151),(124,152),(124,165),(124,169),(125,165),(131,165),(131,169),(132,134),(133,135),(134,151),(139,153),(145,152),(147,161),(151,153),(152,160),(160,161)])
def b199 : Pack := (824633720832,[(76,94),(76,144),(76,151),(77,104),(77,149),(78,123),(80,153),(81,93),(81,103),(81,104),(81,109),(81,148),(81,149),(81,158),(84,123),(89,166),(94,110),(94,117),(94,119),(94,134),(94,153),(108,148),(110,144),(110,151),(112,153),(117,133),(117,144),(119,133),(119,144),(123,136),(124,166),(133,153),(134,144),(135,144),(135,151),(138,153),(140,162),(144,153),(145,166),(147,166),(159,162),(160,166)])
def b200 : Pack := (16252928,[(76,90),(76,95),(76,105),(76,125),(76,126),(78,91),(80,93),(80,109),(80,151),(80,158),(81,87),(81,89),(81,94),(81,124),(81,150),(81,153),(81,165),(84,91),(85,94),(85,164),(90,110),(90,135),(90,144),(93,138),(94,132),(94,145),(94,167),(95,110),(95,135),(95,144),(100,144),(101,121),(104,139),(105,135),(105,144),(108,134),(109,112),(109,138),(110,125),(110,126),(112,151),(112,158),(114,164),(115,144),(125,135),(126,135),(126,144),(138,151),(138,158),(139,149),(142,144),(144,155),(144,157),(145,164),(147,164),(148,164),(160,164),(161,164)])
def b201 : Pack := (18014397989382144,[(0,44),(0,45),(0,46),(1,44),(1,45),(1,46),(2,44),(2,45),(2,46),(3,44),(3,45),(3,46),(4,44),(4,45),(4,46),(5,44),(5,45),(5,46),(6,44),(6,45),(6,46),(7,44),(7,45),(7,46),(8,44),(8,45),(8,46),(9,44),(9,45),(9,46),(10,44),(10,45),(10,46),(11,44),(11,45),(11,46),(12,44),(12,45),(12,46),(13,44),(13,45),(13,46),(14,44),(14,45),(14,46),(15,44),(15,45),(15,46),(20,44),(20,45),(20,46),(21,44),(21,45),(21,46),(22,44),(22,45),(22,46),(44,47),(44,48),(44,71),(44,72),(44,73),(45,46),(45,47),(45,48),(45,71),(45,72),(45,73),(46,47),(46,48),(46,71),(46,72),(46,73),(114,131),(127,170)])
def b202 : Pack := (13545158083866624,[(0,53),(0,54),(0,55),(1,53),(1,54),(1,55),(2,53),(2,54),(2,55),(3,53),(3,54),(3,55),(4,53),(4,54),(4,55),(5,53),(5,54),(5,55),(6,53),(6,54),(6,55),(8,53),(8,54),(8,55),(9,53),(9,54),(9,55),(11,53),(11,54),(11,55),(12,53),(12,54),(12,55),(13,53),(13,54),(13,55),(14,53),(14,54),(14,55),(15,53),(15,54),(15,55),(20,53),(20,54),(20,55),(21,53),(21,54),(21,55),(22,53),(22,54),(22,55),(41,53),(41,54),(41,55),(43,53),(43,54),(43,55),(47,53),(47,54),(47,55),(48,53),(48,54),(48,55),(49,53),(49,54),(49,55),(53,71),(53,72),(53,73),(54,55),(54,71),(54,72),(54,73),(55,71),(55,72),(55,73),(81,83)])
def b203 : Pack := (4468415271534592,[(77,167),(79,130),(79,170),(80,144),(81,164),(83,115),(83,142),(85,153),(87,114),(87,148),(87,161),(87,167),(89,148),(89,167),(90,98),(90,117),(90,119),(90,151),(90,156),(90,169),(93,100),(93,115),(93,142),(93,155),(93,157),(95,98),(95,117),(95,119),(95,151),(95,156),(98,105),(98,126),(100,109),(100,151),(100,158),(103,139),(105,117),(105,119),(105,151),(105,156),(105,169),(106,134),(107,118),(107,130),(109,115),(109,142),(109,155),(109,157),(112,144),(114,150),(114,153),(115,158),(117,125),(117,126),(118,127),(119,125),(119,126),(120,127),(124,132),(124,145),(124,167),(125,151),(126,151),(126,156),(126,169),(131,132),(131,145),(131,147),(131,148),(131,160),(131,167),(132,165),(138,144),(139,152),(140,159),(142,158),(145,153),(147,153),(148,150),(148,153),(150,161),(150,167),(151,155),(151,157),(153,160),(153,167),(155,158),(157,158),(165,167)])
def b204 : Pack := (4468415255281664,[(75,140),(76,108),(76,164),(77,90),(77,95),(77,98),(77,105),(77,106),(77,117),(77,119),(77,124),(77,126),(77,131),(77,134),(77,139),(77,152),(77,153),(77,156),(77,165),(78,140),(79,101),(79,107),(79,116),(79,122),(79,127),(80,81),(80,104),(80,141),(80,149),(80,166),(81,112),(81,133),(81,138),(83,87),(83,89),(83,103),(83,114),(83,131),(83,134),(83,147),(83,151),(83,152),(83,153),(83,160),(83,161),(83,167),(84,140),(85,90),(85,98),(85,105),(85,106),(85,117),(85,119),(85,126),(85,132),(85,134),(85,139),(85,152),(85,156),(85,167),(85,169),(86,97),(86,99),(86,159),(87,93),(87,100),(87,103),(87,106),(87,109),(87,115),(87,139),(87,142),(87,151),(87,152),(87,153),(87,155),(87,157),(87,158),(89,93),(89,100),(89,103),(89,106),(89,109),(89,115),(89,134),(89,139),(89,142),(89,153),(89,155),(89,157),(89,158),(90,95),(90,106),(90,124),(90,125),(90,126),(90,131),(90,134),(90,153),(90,165),(90,167),(92,111),(93,103),(93,114),(93,131),(93,139),(93,148),(93,151),(93,152),(93,160),(93,161),(94,108),(94,133),(95,106),(95,124),(95,125),(95,126),(95,131),(95,134),(95,153),(95,167),(96,140),(97,140),(98,106),(98,117),(98,119),(98,124),(98,131),(98,132),(98,134),(98,145),(98,151),(98,152),(98,156),(98,167),(99,140),(100,103),(100,106),(100,114),(100,131),(100,139),(100,147),(100,148),(100,150),(100,152),(100,153),(100,155),(100,157),(100,161),(100,167),(101,107),(101,116),(101,122),(101,127),(101,137),(101,170),(102,116),(102,118),(102,122),(102,127),(102,130),(102,154),(103,114),(103,115),(103,131),(103,142),(103,147),(103,148),(103,150),(103,151),(103,152),(103,153),(103,155),(103,157),(103,160),(103,161),(104,112),(104,133),(104,138),(104,164),(105,124),(105,125),(105,131),(105,139),(105,153),(105,165),(106,114),(106,115),(106,117),(106,119),(106,124),(106,125),(106,126),(106,131),(106,132),(106,142),(106,145),(106,147),(106,150),(106,155),(106,156),(106,157),(106,160),(106,161),(106,165),(106,167),(106,169),(107,116),(107,122),(107,154),(108,110),(108,135),(109,114),(109,131),(109,134),(109,148),(109,150),(109,151),(109,152),(109,158),(109,160),(109,161),(109,167),(110,164),(112,141),(112,149),(112,166),(114,115),(114,134),(114,139),(114,142),(114,151),(114,152),(114,155),(114,157),(114,158),(114,161),(115,131),(115,139),(115,147),(115,152),(115,160),(115,161),(115,167),(116,118),(116,120),(116,127),(116,130),(116,137),(116,170),(117,119),(117,124),(117,131),(117,134),(117,152),(117,156),(117,165),(117,167),(117,169),(118,120),(118,122),(118,130),(118,137),(119,124),(119,131),(119,134),(119,152),(119,156),(119,165),(119,167),(119,169),(120,122),(120,130),(120,137),(122,127),(122,130),(122,154),(124,125),(124,126),(124,131),(124,134),(124,139),(124,156),(125,126),(125,131),(125,132),(125,134),(125,139),(125,153),(125,167),(126,131),(126,134),(126,153),(126,165),(126,167),(127,137),(130,170),(131,134),(131,139),(131,142),(131,155),(131,156),(131,157),(131,158),(132,139),(132,145),(132,151),(132,152),(132,156),(132,167),(132,169),(133,141),(133,166),(134,145),(134,147),(134,148),(134,150),(134,152),(134,156),(134,158),(134,160),(134,161),(134,165),(134,167),(134,169),(135,164),(137,170),(138,141),(138,149),(138,166),(139,142),(139,145),(139,147),(139,148),(139,150),(139,151),(139,155),(139,157),(139,160),(139,161),(139,165),(142,147),(142,152),(142,160),(142,161),(142,167),(143,163),(145,151),(145,167),(147,148),(147,155),(147,157),(148,151),(148,155),(148,157),(148,158),(148,160),(148,161),(149,164),(150,151),(150,152),(150,153),(150,155),(150,157),(150,158),(151,152),(151,156),(151,158),(151,161),(151,169),(152,153),(152,155),(152,156),(152,157),(152,158),(152,161),(152,165),(152,169),(153,155),(153,157),(153,165),(155,157),(155,161),(155,167),(156,167),(157,161),(157,167),(158,160),(158,161),(158,167),(164,166),(165,169),(167,169)])
def b205 : Pack := (0,[(75,123),(75,146),(75,162),(76,77),(76,85),(76,98),(76,104),(76,106),(76,110),(76,117),(76,119),(76,124),(76,131),(76,134),(76,135),(76,149),(76,152),(76,156),(76,165),(76,166),(76,167),(76,169),(77,94),(77,108),(77,110),(77,133),(77,135),(77,166),(78,146),(78,162),(79,121),(80,87),(80,89),(80,100),(80,103),(80,106),(80,108),(80,112),(80,114),(80,115),(80,131),(80,133),(80,138),(80,139),(80,142),(80,147),(80,148),(80,152),(80,155),(80,157),(80,160),(80,161),(80,164),(80,167),(81,98),(81,100),(81,114),(81,115),(81,117),(81,119),(81,125),(81,134),(81,139),(81,141),(81,142),(81,144),(81,147),(81,151),(81,152),(81,155),(81,156),(81,157),(81,160),(81,161),(81,166),(81,167),(81,169),(82,123),(82,146),(82,162),(83,104),(83,144),(83,149),(83,164),(83,166),(84,162),(85,104),(85,108),(85,110),(85,133),(85,135),(85,149),(85,166),(86,123),(86,162),(87,104),(87,108),(87,112),(87,138),(87,144),(87,149),(87,164),(89,104),(89,108),(89,133),(89,138),(89,141),(89,149),(89,164),(90,94),(90,108),(90,133),(90,164),(91,97),(91,99),(91,123),(91,136),(91,159),(93,104),(93,133),(93,141),(93,144),(93,149),(93,166),(94,95),(94,98),(94,104),(94,105),(94,106),(94,124),(94,125),(94,126),(94,131),(94,139),(94,141),(94,149),(94,152),(94,156),(94,165),(94,166),(94,169),(95,108),(95,133),(95,164),(96,123),(96,146),(96,162),(97,146),(98,104),(98,110),(98,133),(98,135),(98,144),(98,149),(98,164),(98,166),(99,123),(99,146),(99,162),(100,104),(100,108),(100,133),(100,138),(100,149),(100,164),(100,166),(102,121),(102,168),(103,104),(103,112),(103,138),(103,141),(103,144),(103,149),(103,166),(104,109),(104,110),(104,114),(104,115),(104,117),(104,119),(104,124),(104,132),(104,134),(104,135),(104,142),(104,144),(104,145),(104,148),(104,149),(104,150),(104,151),(104,152),(104,155),(104,156),(104,157),(104,158),(104,160),(104,161),(104,165),(104,166),(104,167),(104,169),(105,108),(105,133),(106,108),(106,110),(106,133),(106,138),(106,164),(107,121),(108,112),(108,114),(108,117),(108,119),(108,124),(108,125),(108,126),(108,131),(108,132),(108,133),(108,138),(108,139),(108,145),(108,147),(108,155),(108,157),(108,160),(108,161),(108,164),(108,165),(108,167),(108,169),(109,133),(109,144),(109,149),(109,164),(109,166),(110,117),(110,119),(110,124),(110,131),(110,134),(110,135),(110,149),(110,152),(110,156),(110,165),(110,166),(110,167),(110,169),(112,114),(112,115),(112,131),(112,133),(112,138),(112,142),(112,147),(112,148),(112,152),(112,155),(112,157),(112,160),(112,161),(112,164),(112,167),(114,133),(114,138),(114,141),(114,144),(114,149),(114,166),(115,138),(115,149),(115,164),(116,121),(116,168),(117,135),(117,149),(117,164),(117,166),(118,168),(119,135),(119,149),(119,164),(119,166),(120,121),(121,130),(123,140),(123,146),(123,159),(123,162),(124,133),(124,135),(124,149),(125,133),(125,164),(126,133),(126,164),(127,168),(131,133),(131,135),(131,138),(131,164),(132,133),(132,141),(132,144),(132,149),(132,166),(133,138),(133,139),(133,145),(133,148),(133,150),(133,151),(133,152),(133,155),(133,156),(133,157),(133,158),(133,161),(133,164),(133,165),(133,167),(133,169),(134,135),(134,149),(134,166),(135,149),(135,152),(135,156),(135,165),(135,166),(135,167),(135,169),(136,146),(136,162),(138,139),(138,142),(138,147),(138,148),(138,152),(138,155),(138,157),(138,160),(138,161),(138,164),(138,167),(139,144),(140,146),(141,153),(141,169),(142,149),(144,145),(144,149),(144,150),(144,152),(144,156),(144,158),(144,161),(144,166),(144,169),(145,149),(146,162),(148,149),(148,166),(149,150),(149,151),(149,152),(149,155),(149,156),(149,157),(149,158),(149,160),(149,161),(149,165),(149,166),(149,167),(149,169),(150,166),(151,166),(152,164),(152,166),(153,164),(153,166),(155,164),(155,166),(156,164),(156,166),(157,164),(157,166),(158,164),(158,166),(161,166),(164,169),(165,166),(166,167),(166,169),(168,170)])
def l206 : List Pack := []
def l205 : List Pack := b205 :: l206
def l204 : List Pack := b204 :: l205
def l203 : List Pack := b203 :: l204
def l202 : List Pack := b202 :: l203
def l201 : List Pack := b201 :: l202
def l200 : List Pack := b200 :: l201
def l199 : List Pack := b199 :: l200
def l198 : List Pack := b198 :: l199
def l197 : List Pack := b197 :: l198
def l196 : List Pack := b196 :: l197
def l195 : List Pack := b195 :: l196
def l194 : List Pack := b194 :: l195
def l193 : List Pack := b193 :: l194
def l192 : List Pack := b192 :: l193
def l191 : List Pack := b191 :: l192
def l190 : List Pack := b190 :: l191
def l189 : List Pack := b189 :: l190
def l188 : List Pack := b188 :: l189
def l187 : List Pack := b187 :: l188
def l186 : List Pack := b186 :: l187
def l185 : List Pack := b185 :: l186
def l184 : List Pack := b184 :: l185
def l183 : List Pack := b183 :: l184
def l182 : List Pack := b182 :: l183
def l181 : List Pack := b181 :: l182
def l180 : List Pack := b180 :: l181
def l179 : List Pack := b179 :: l180
def l178 : List Pack := b178 :: l179
def l177 : List Pack := b177 :: l178
def l176 : List Pack := b176 :: l177
def l175 : List Pack := b175 :: l176
def l174 : List Pack := b174 :: l175
def l173 : List Pack := b173 :: l174
def l172 : List Pack := b172 :: l173
def l171 : List Pack := b171 :: l172
def l170 : List Pack := b170 :: l171
def l169 : List Pack := b169 :: l170
def l168 : List Pack := b168 :: l169
def l167 : List Pack := b167 :: l168
def l166 : List Pack := b166 :: l167
def l165 : List Pack := b165 :: l166
def l164 : List Pack := b164 :: l165
def l163 : List Pack := b163 :: l164
def l162 : List Pack := b162 :: l163
def l161 : List Pack := b161 :: l162
def l160 : List Pack := b160 :: l161
def l159 : List Pack := b159 :: l160
def l158 : List Pack := b158 :: l159
def l157 : List Pack := b157 :: l158
def l156 : List Pack := b156 :: l157
def l155 : List Pack := b155 :: l156
def l154 : List Pack := b154 :: l155
def l153 : List Pack := b153 :: l154
def l152 : List Pack := b152 :: l153
def l151 : List Pack := b151 :: l152
def l150 : List Pack := b150 :: l151
def l149 : List Pack := b149 :: l150
def l148 : List Pack := b148 :: l149
def l147 : List Pack := b147 :: l148
def l146 : List Pack := b146 :: l147
def l145 : List Pack := b145 :: l146
def l144 : List Pack := b144 :: l145
def l143 : List Pack := b143 :: l144
def l142 : List Pack := b142 :: l143
def l141 : List Pack := b141 :: l142
def l140 : List Pack := b140 :: l141
def l139 : List Pack := b139 :: l140
def l138 : List Pack := b138 :: l139
def l137 : List Pack := b137 :: l138
def l136 : List Pack := b136 :: l137
def l135 : List Pack := b135 :: l136
def l134 : List Pack := b134 :: l135
def l133 : List Pack := b133 :: l134
def l132 : List Pack := b132 :: l133
def l131 : List Pack := b131 :: l132
def l130 : List Pack := b130 :: l131
def l129 : List Pack := b129 :: l130
def l128 : List Pack := b128 :: l129
def l127 : List Pack := b127 :: l128
def l126 : List Pack := b126 :: l127
def l125 : List Pack := b125 :: l126
def l124 : List Pack := b124 :: l125
def l123 : List Pack := b123 :: l124
def l122 : List Pack := b122 :: l123
def l121 : List Pack := b121 :: l122
def l120 : List Pack := b120 :: l121
def l119 : List Pack := b119 :: l120
def l118 : List Pack := b118 :: l119
def l117 : List Pack := b117 :: l118
def l116 : List Pack := b116 :: l117
def l115 : List Pack := b115 :: l116
def l114 : List Pack := b114 :: l115
def l113 : List Pack := b113 :: l114
def l112 : List Pack := b112 :: l113
def l111 : List Pack := b111 :: l112
def l110 : List Pack := b110 :: l111
def l109 : List Pack := b109 :: l110
def l108 : List Pack := b108 :: l109
def l107 : List Pack := b107 :: l108
def l106 : List Pack := b106 :: l107
def l105 : List Pack := b105 :: l106
def l104 : List Pack := b104 :: l105
def l103 : List Pack := b103 :: l104
def l102 : List Pack := b102 :: l103
def l101 : List Pack := b101 :: l102
def l100 : List Pack := b100 :: l101
def l99 : List Pack := b99 :: l100
def l98 : List Pack := b98 :: l99
def l97 : List Pack := b97 :: l98
def l96 : List Pack := b96 :: l97
def l95 : List Pack := b95 :: l96
def l94 : List Pack := b94 :: l95
def l93 : List Pack := b93 :: l94
def l92 : List Pack := b92 :: l93
def l91 : List Pack := b91 :: l92
def l90 : List Pack := b90 :: l91
def l89 : List Pack := b89 :: l90
def l88 : List Pack := b88 :: l89
def l87 : List Pack := b87 :: l88
def l86 : List Pack := b86 :: l87
def l85 : List Pack := b85 :: l86
def l84 : List Pack := b84 :: l85
def l83 : List Pack := b83 :: l84
def l82 : List Pack := b82 :: l83
def l81 : List Pack := b81 :: l82
def l80 : List Pack := b80 :: l81
def l79 : List Pack := b79 :: l80
def l78 : List Pack := b78 :: l79
def l77 : List Pack := b77 :: l78
def l76 : List Pack := b76 :: l77
def l75 : List Pack := b75 :: l76
def l74 : List Pack := b74 :: l75
def l73 : List Pack := b73 :: l74
def l72 : List Pack := b72 :: l73
def l71 : List Pack := b71 :: l72
def l70 : List Pack := b70 :: l71
def l69 : List Pack := b69 :: l70
def l68 : List Pack := b68 :: l69
def l67 : List Pack := b67 :: l68
def l66 : List Pack := b66 :: l67
def l65 : List Pack := b65 :: l66
def l64 : List Pack := b64 :: l65
def l63 : List Pack := b63 :: l64
def l62 : List Pack := b62 :: l63
def l61 : List Pack := b61 :: l62
def l60 : List Pack := b60 :: l61
def l59 : List Pack := b59 :: l60
def l58 : List Pack := b58 :: l59
def l57 : List Pack := b57 :: l58
def l56 : List Pack := b56 :: l57
def l55 : List Pack := b55 :: l56
def l54 : List Pack := b54 :: l55
def l53 : List Pack := b53 :: l54
def l52 : List Pack := b52 :: l53
def l51 : List Pack := b51 :: l52
def l50 : List Pack := b50 :: l51
def l49 : List Pack := b49 :: l50
def l48 : List Pack := b48 :: l49
def l47 : List Pack := b47 :: l48
def l46 : List Pack := b46 :: l47
def l45 : List Pack := b45 :: l46
def l44 : List Pack := b44 :: l45
def l43 : List Pack := b43 :: l44
def l42 : List Pack := b42 :: l43
def l41 : List Pack := b41 :: l42
def l40 : List Pack := b40 :: l41
def l39 : List Pack := b39 :: l40
def l38 : List Pack := b38 :: l39
def l37 : List Pack := b37 :: l38
def l36 : List Pack := b36 :: l37
def l35 : List Pack := b35 :: l36
def l34 : List Pack := b34 :: l35
def l33 : List Pack := b33 :: l34
def l32 : List Pack := b32 :: l33
def l31 : List Pack := b31 :: l32
def l30 : List Pack := b30 :: l31
def l29 : List Pack := b29 :: l30
def l28 : List Pack := b28 :: l29
def l27 : List Pack := b27 :: l28
def l26 : List Pack := b26 :: l27
def l25 : List Pack := b25 :: l26
def l24 : List Pack := b24 :: l25
def l23 : List Pack := b23 :: l24
def l22 : List Pack := b22 :: l23
def l21 : List Pack := b21 :: l22
def l20 : List Pack := b20 :: l21
def l19 : List Pack := b19 :: l20
def l18 : List Pack := b18 :: l19
def l17 : List Pack := b17 :: l18
def l16 : List Pack := b16 :: l17
def l15 : List Pack := b15 :: l16
def l14 : List Pack := b14 :: l15
def l13 : List Pack := b13 :: l14
def l12 : List Pack := b12 :: l13
def l11 : List Pack := b11 :: l12
def l10 : List Pack := b10 :: l11
def l9 : List Pack := b9 :: l10
def l8 : List Pack := b8 :: l9
def l7 : List Pack := b7 :: l8
def l6 : List Pack := b6 :: l7
def l5 : List Pack := b5 :: l6
def l4 : List Pack := b4 :: l5
def l3 : List Pack := b3 :: l4
def l2 : List Pack := b2 :: l3
def l1 : List Pack := b1 :: l2
def l0 : List Pack := b0 :: l1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 260000000 in
lemma sorted_ok : tabOK l0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 250000000 in
lemma v0 : segment 6 l0 = 0 := by decide +kernel
lemma d0 : l0.drop 6 = l6 := by rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 250000000 in
lemma v6 : segment 6 l6 = 0 := by decide +kernel
lemma d6 : l6.drop 6 = l12 := by rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 250000000 in
lemma v12 : segment 6 l12 = 469410026551 := by decide +kernel
lemma d12 : l12.drop 6 = l18 := by rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 250000000 in
lemma v18 : segment 6 l18 = 229970011118 := by decide +kernel
lemma d18 : l18.drop 6 = l24 := by rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 250000000 in
lemma v24 : segment 6 l24 = 815540064397 := by decide +kernel
lemma d24 : l24.drop 6 = l30 := by rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 250000000 in
lemma v30 : segment 6 l30 = 1139200103279 := by decide +kernel
lemma d30 : l30.drop 6 = l36 := by rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 250000000 in
lemma v36 : segment 6 l36 = 1487600132577 := by decide +kernel
lemma d36 : l36.drop 6 = l42 := by rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 250000000 in
lemma v42 : segment 6 l42 = 1149280092680 := by decide +kernel
lemma d42 : l42.drop 6 = l48 := by rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 250000000 in
lemma v48 : segment 6 l48 = 1022430093202 := by decide +kernel
lemma d48 : l48.drop 6 = l54 := by rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 250000000 in
lemma v54 : segment 6 l54 = 977920091457 := by decide +kernel
lemma d54 : l54.drop 6 = l60 := by rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 250000000 in
lemma v60 : segment 6 l60 = 783590074488 := by decide +kernel
lemma d60 : l60.drop 6 = l66 := by rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 250000000 in
lemma v66 : segment 6 l66 = 1180140112359 := by decide +kernel
lemma d66 : l66.drop 6 = l72 := by rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 250000000 in
lemma v72 : segment 6 l72 = 1159630108177 := by decide +kernel
lemma d72 : l72.drop 6 = l78 := by rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 250000000 in
lemma v78 : segment 6 l78 = 782370073418 := by decide +kernel
lemma d78 : l78.drop 6 = l84 := by rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 250000000 in
lemma v84 : segment 6 l84 = 1225330118403 := by decide +kernel
lemma d84 : l84.drop 6 = l90 := by rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 250000000 in
lemma v90 : segment 6 l90 = 871980081379 := by decide +kernel
lemma d90 : l90.drop 6 = l96 := by rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 250000000 in
lemma v96 : segment 6 l96 = 782310074208 := by decide +kernel
lemma d96 : l96.drop 6 = l102 := by rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 250000000 in
lemma v102 : segment 6 l102 = 436810023171 := by decide +kernel
lemma d102 : l102.drop 6 = l108 := by rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 250000000 in
lemma v108 : segment 6 l108 = 1090780100267 := by decide +kernel
lemma d108 : l108.drop 6 = l114 := by rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 250000000 in
lemma v114 : segment 6 l114 = 1567320147646 := by decide +kernel
lemma d114 : l114.drop 6 = l120 := by rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 250000000 in
lemma v120 : segment 6 l120 = 2548520237703 := by decide +kernel
lemma d120 : l120.drop 6 = l126 := by rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 250000000 in
lemma v126 : segment 6 l126 = 990640045007 := by decide +kernel
lemma d126 : l126.drop 6 = l132 := by rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 250000000 in
lemma v132 : segment 6 l132 = 1569930150402 := by decide +kernel
lemma d132 : l132.drop 6 = l138 := by rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 250000000 in
lemma v138 : segment 6 l138 = 1656370156119 := by decide +kernel
lemma d138 : l138.drop 6 = l144 := by rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 250000000 in
lemma v144 : segment 6 l144 = 533210043229 := by decide +kernel
lemma d144 : l144.drop 6 = l150 := by rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 250000000 in
lemma v150 : segment 6 l150 = 119840011202 := by decide +kernel
lemma d150 : l150.drop 6 = l156 := by rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 250000000 in
lemma v156 : segment 6 l156 = 1654720152327 := by decide +kernel
lemma d156 : l156.drop 6 = l162 := by rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 250000000 in
lemma v162 : segment 6 l162 = 2279430206841 := by decide +kernel
lemma d162 : l162.drop 6 = l168 := by rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 250000000 in
lemma v168 : segment 6 l168 = 2354670219159 := by decide +kernel
lemma d168 : l168.drop 6 = l174 := by rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 250000000 in
lemma v174 : segment 6 l174 = 667170065088 := by decide +kernel
lemma d174 : l174.drop 6 = l180 := by rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 250000000 in
lemma v180 : segment 6 l180 = 483840045866 := by decide +kernel
lemma d180 : l180.drop 6 = l186 := by rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 250000000 in
lemma v186 : segment 6 l186 = 987840092727 := by decide +kernel
lemma d186 : l186.drop 6 = l192 := by rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 250000000 in
lemma v192 : segment 6 l192 = 0 := by decide +kernel
lemma d192 : l192.drop 6 = l198 := by rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 250000000 in
lemma v198 : segment 6 l198 = 0 := by decide +kernel
lemma d198 : l198.drop 6 = l204 := by rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 250000000 in
lemma v204 : segment 2 l204 = 0 := by decide +kernel
lemma d204 : l204.drop 2 = l206 := by rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
lemma evaluated : fast l0 = 33017792954447 := by
  rw [part 6 l0, v0, d0]
  rw [part 6 l6, v6, d6]
  rw [part 6 l12, v12, d12]
  rw [part 6 l18, v18, d18]
  rw [part 6 l24, v24, d24]
  rw [part 6 l30, v30, d30]
  rw [part 6 l36, v36, d36]
  rw [part 6 l42, v42, d42]
  rw [part 6 l48, v48, d48]
  rw [part 6 l54, v54, d54]
  rw [part 6 l60, v60, d60]
  rw [part 6 l66, v66, d66]
  rw [part 6 l72, v72, d72]
  rw [part 6 l78, v78, d78]
  rw [part 6 l84, v84, d84]
  rw [part 6 l90, v90, d90]
  rw [part 6 l96, v96, d96]
  rw [part 6 l102, v102, d102]
  rw [part 6 l108, v108, d108]
  rw [part 6 l114, v114, d114]
  rw [part 6 l120, v120, d120]
  rw [part 6 l126, v126, d126]
  rw [part 6 l132, v132, d132]
  rw [part 6 l138, v138, d138]
  rw [part 6 l144, v144, d144]
  rw [part 6 l150, v150, d150]
  rw [part 6 l156, v156, d156]
  rw [part 6 l162, v162, d162]
  rw [part 6 l168, v168, d168]
  rw [part 6 l174, v174, d174]
  rw [part 6 l180, v180, d180]
  rw [part 6 l186, v186, d186]
  rw [part 6 l192, v192, d192]
  rw [part 6 l198, v198, d198]
  rw [part 2 l204, v204, d204]
  rfl

theorem answer :
    triples.card = 3301779 ∧ (triples.filter Separated).card = 2954447 :=
  totals l0 (OO02.bad_all false) (OO02.cover false) sorted_ok evaluated

end ThreeCutCount

-- The transfer of the frozen data uses the same identities as the verified
-- OO02 proof and the preceding OF02 development.
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5500000 in

theorem Conjectures.TriangleLogSaving.Oo03 : (open scoped Classical in
letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
let D := Finset.range 171
let I := Finset.range 179
let tape : ℕ := 42882158278272245206145695092341156403660429561207476491625895752242165522945756696018230409974341125148045698009406393638226550736476580190131101500489828218457832321579624457184952244868966655812508442115022701423624696381022461508875864503891145046032156381465689105410984226832080074919877793762991364257955702837658089170667801542059078281368693350665756886136579475840568827858144963327892125530717457558699940358740963447319394162075870783531453173865867183058700480859617439203004484857304332384862856250173289290627894038271886198327515455965241369254640722433054778927249056793501678912529434897257126275120864714051280951173036307848896674391779072934640708833169722330313319783947566478200491960917987250143273300654091698266244800719436673353138056652417105181552762297150439276340588424124286322901868186797484123344508734244978809564506827561124182523689420203080442606461136135107241663772084887155142734698002155797163078899121241858540026488684478912674202109437973377873294999744232591213092998250635771134220536837083600850045340477054247132368028778240408593897507420548197462671097780432044390574636753972951273225497555862327821026229494214731074544412639619560755642884242306002035357827924661979284484675132526172077216780666093751924467746296342827118328715277085252550197267823286395833922662377131329320571461693153192336535515851615841981732921143666930476694169715444850643900032466903984185815873591932958589301680186820290563359288024837916853651472778483637823242158533629836230210786349216955789216891293231117439323911036575658746780426133636012828205375009789801117639853023427363456924021866194928130412428171421061475169102634133029256573148141675455406764196609402023581836226897683156633228287629675523974546980349776143721656594446360872291358126263335122562842222152479775553766322772435924952158204850109584797636195312471328028735849700950269049670447916687996279774939870789804354606021187869314885176479972235626838159271351914570826630017613537175060087572132283695896198026311692959578502796330144925279285225842560773030336277532383031493186952536075628445556846324345633129379558211218738018707051823868408873265066947897334102353946809567900117151740909321264407589612729029029751735262630523017869276070569281564394645714062969121649444685036539696832228735531566432045789670016328387388435171611735945423397478786288352503990235806712829889906078626681393135808675209826327596575861923355098531766892012293262474153217
let r := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
let lin := fun (U : Finset ℕ) (w : ℕ → ℝ) => ∑ x ∈ D, if x ∈ U then -w x else w x
let good := fun w : ℕ → ℝ => (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let eqD := fun w v : ℕ → ℝ => ∀ x ∈ D, w x = v x
let A : Finset ℕ := {76,77,79,80,81,83,85,87,88,89,90,92,93,94,95,98,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,124,125,126,127,128,130,131,132,133,134,135,137,138,139,141,142,143,144,145,147,148,149,150,151,152,153,154,155,156,157,158,160,161,163,164,165,166,167,168,169,170}
let B : Finset ℕ := {74,75,76,77,78,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,103,104,105,106,108,109,110,111,112,113,114,115,117,119,123,124,125,126,128,129,131,132,133,134,135,136,138,139,140,141,142,144,145,146,147,148,149,150,151,152,153,155,156,157,158,159,160,161,162,164,165,166,167,169}
let enc := fun U : Finset ℕ => Even (U ∩ A).card ∧ Even (U ∩ B).card
let old := I.image r
let cuts := (D.powersetCard 2).filter fun C => enc C ∧ C ∉ old
let inj := fun (p : (ℕ → ℝ) → Prop) (H : Finset (Finset ℕ)) =>
  ∀ w v, p w → p v → (∀ C ∈ H, (lin C w)^2 = (lin C v)^2) → eqD w v
let works := fun p (H : Finset (Finset ℕ)) =>
  ∀ E ∈ old ∪ H, inj p ((old ∪ H).erase E)
let active := fun p => cuts.filter fun C => inj p (insert C old)
let essential := fun p (H : Finset (Finset ℕ)) =>
  works p H ∧ ∀ C ∈ H, ¬ works p (H.erase C)
let triples := ((active good).powersetCard 3).filter (essential good)
triples.card = 3301779 ∧
  (triples.filter fun H => ∀ C ∈ H, ∀ E ∈ H, C ≠ E → Disjoint C E).card = 2954447) := by
  intro D' I' tape' r' lin' good' eqD' A' B' enc' old' cuts' inj' works' active' essential' triples'
  have hflt : ∀ (s : Finset ℕ) (p : ℕ → Prop) (d1 d2 : DecidablePred p),
      @Finset.filter ℕ p d1 s = @Finset.filter ℕ p d2 s := fun s p d1 d2 => by
    ext x; rw [@Finset.mem_filter _ p d1, @Finset.mem_filter _ p d2]
  have hA : A' = OF02Frame.ASet := by
    ext x; simp only [A', OF02Frame.ASet, Finset.mem_insert, Finset.mem_singleton]
  have hB : B' = OF02Frame.BSet := by
    ext x; simp only [B', OF02Frame.BSet, Finset.mem_insert, Finset.mem_singleton]
  have hrow : ∀ i ∈ OA07Frame.I, r' i = OA07Frame.R i := fun i hi => by
    have h1 : r' i = OA07Frame.oldRow i := by
      dsimp only [r', OA07Frame.oldRow, D', OA07Frame.D, tape', OA07Frame.tape]
      exact hflt _ _ _ _
    exact h1.trans (OA07Frame.oldRow_eq_R (Finset.mem_range.mp hi))
  have hold : old' = OF02Frame.oldS := by
    ext U
    simp only [old', OF02Frame.oldS, I', OA07Frame.I, Finset.mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, (hrow i hi).symm⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, hrow i hi⟩
  have henc : ∀ U, enc' U ↔ OF02Frame.encS U := by
    intro U
    dsimp only [enc', OF02Frame.encS]
    exact and_congr
      (iff_of_eq (congrArg Even (congrArg Finset.card (by ext x; simp only [@Finset.mem_inter, hA]))))
      (iff_of_eq (congrArg Even (congrArg Finset.card (by ext x; simp only [@Finset.mem_inter, hB]))))
  have hcuts : cuts' = OF02Frame.cutsS := by
    ext C
    dsimp only [cuts', OF02Frame.cutsS]
    rw [@Finset.mem_filter, @Finset.mem_filter]
    refine and_congr Iff.rfl (and_congr (henc C) (by rw [hold]))
  have hlin : ∀ U w, lin' U w = OF02Frame.linS U w := by
    intro U w
    dsimp only [lin', OF02Frame.linS, D', OA07Frame.D]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ U <;> simp [hx]
  have hgood_eq : ∀ w, good' w ↔ OF02Frame.goodS w := by
    intro w
    dsimp only [good', OF02Frame.goodS, D', OA07Frame.D, OF02Frame.live]
    rw [hflt (Finset.range 171) (fun x => 0 < w x) _ (Classical.decPred _)]
  have hinj : ∀ (q : (ℕ → ℝ) → Prop) (p : (ℕ → ℝ) → Prop), (∀ w, p w ↔ q w) →
      ∀ H, inj' p H ↔ OF02Frame.injS (q) H := by
    intro q p hp H
    constructor
    · intro h w v hw hv hsq
      exact h w v ((hp w).mpr hw) ((hp v).mpr hv) fun C hC => by
        rw [hlin, hlin]; exact hsq C hC
    · intro h w v hw hv hsq
      exact h w v ((hp w).mp hw) ((hp v).mp hv) fun C hC => by
        rw [← hlin, ← hlin]; exact hsq C hC
  have hworks : ∀ (t : Bool) (p : (ℕ → ℝ) → Prop), (∀ w, p w ↔ OF04.domain t w) →
      ∀ H, works' p H ↔ OF04.works t H := by
    intro t p hp H
    dsimp only [works', OF04.works]
    constructor
    · intro h E hE
      have hi := (hinj (OF04.domain t) p hp _).mp (h E (by
        rw [@Finset.mem_union]; rw [@Finset.mem_union] at hE; rwa [hold]))
      convert hi using 1
      ext U
      rw [@Finset.mem_erase, @Finset.mem_erase, @Finset.mem_union, @Finset.mem_union, hold]
    · intro h E hE
      have hE' : E ∈ OF02Frame.oldS ∪ H := by
        rw [@Finset.mem_union]; rw [@Finset.mem_union] at hE; rwa [← hold]
      have hi := (hinj (OF04.domain t) p hp _).mpr (h E hE')
      convert hi using 1
      ext U
      rw [@Finset.mem_erase, @Finset.mem_erase, @Finset.mem_union, @Finset.mem_union, hold]

  have ha : active' good' = OO02.V false := by
    ext C
    dsimp only [active', OO02.V]
    rw [hcuts]
    simp only [@Finset.mem_filter, hinj (OF04.domain false) good' hgood_eq]
    refine and_congr Iff.rfl ?_
    apply iff_of_eq
    apply congrArg (OF02Frame.injS (OF04.domain false))
    ext U
    simp only [@Finset.mem_insert, hold]
  have equiv (H : OO02.Family) : essential' good' H ↔ ThreeCutCount.Min3 H := by
    dsimp only [essential', ThreeCutCount.Min3]
    refine and_congr (hworks false good' hgood_eq H) ?_
    refine forall_congr' fun C => forall_congr' fun _ => not_congr ?_
    refine (hworks false good' hgood_eq _).trans ?_
    apply iff_of_eq
    apply congrArg (OF04.works false)
    ext U
    rw [@Finset.mem_erase, @Finset.mem_erase]
  have he : triples' = ThreeCutCount.triples := by
    ext H
    dsimp only [triples', ThreeCutCount.triples]
    rw [@Finset.mem_filter, @Finset.mem_filter, ha, equiv]
  rw [he]
  obtain ⟨h1,h2⟩ := ThreeCutCount.answer
  refine ⟨h1,Eq.trans (congrArg Finset.card ?_) h2⟩
  ext H
  rw [@Finset.mem_filter,@Finset.mem_filter]
  rfl
