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
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Order.Sum.Order
import Mathlib.Basic.Real.Basic
import Mathlib.Order.PiLex
import Mathlib.Order.Interval.Set.Basic
import Conjectures.BenGreen.RectangleWeakNet
import Conjectures.ArxivProblems.PlanarRectangleUnionPiercing.PartA

section
namespace PiecewiseHit
open Finset PairWitness SmallWitness
open scoped Classical
noncomputable section

variable {X A B : Type*} {h c : ℕ} (E : B → A → Finset X)

def from_parts (F : A → Finset X) :=
  ∀ a x, x ∈ F a ↔ ∃ i, x ∈ E i a

def antichain_bound (h : ℕ) :=
  ∀ W : Finset (Finset X), (∀ S ∈ W, ∃ i a, E i a = S) →
    (∀ S ∈ W, ∀ T ∈ W, S ⊆ T → S = T) →
    ∀ x, (W.filter (fun S => x ∈ S)).card ≤ h

variable [Fintype X] [Fintype B] [Nonempty B]
variable (w : X → ℕ)

def mass (S : Finset X) := ∑ x, if x ∈ S then w x else 0

lemma total (W : Finset (Finset X))
    (limit : ∀ x, (W.filter (fun S => x ∈ S)).card ≤ h) :
    ∑ S ∈ W, mass w S ≤ h * ∑ x, w x := by
  unfold mass
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro x _
  rw [← sum_filter (f:=fun _ => w x) (p:=fun S => x ∈ S),sum_const,nsmul_eq_mul,Nat.cast_id]
  exact Nat.mul_le_mul_right _ (limit x)

variable {F : A → Finset X}

lemma component (built : from_parts E F) (c : ℕ) (a : A)
    (enough : (∑ x, w x) ≤ c * mass w (F a)) :
    ∃ i, (∑ x, w x) ≤ Fintype.card B*c * mass w (E i a) := by
  have sum : mass w (F a) ≤ ∑ i, mass w (E i a) := by
    unfold mass
    rw [sum_comm]
    apply sum_le_sum
    intro x _
    by_cases hx : x ∈ F a
    · obtain ⟨i,hi⟩ := (built _ _).mp hx
      apply le_trans _ (single_le_sum (f:=fun j => if x ∈ E j a then w x else 0)
        (fun _ _ => Nat.zero_le _) (mem_univ i))
      simp [hx,hi]
    simp [hx]
  obtain ⟨i,_,max⟩ := exists_max_image (univ : Finset B) (fun i => mass w (E i a)) univ_nonempty
  have many := sum.trans (sum_le_sum max)
  rw [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at many
  exact ⟨i,enough.trans ((Nat.mul_le_mul_left _ many).trans_eq (by ring))⟩

def large (c : ℕ) :=
  marks fun S => (∃ i a, E i a = S) ∧ (∑ x, w x) ≤ c * mass w S

def minimal (U : Finset (Finset X)) :=
  U.filter fun S => ∀ T ∈ U, T ⊆ S → S ⊆ T

lemma extract {U : Finset (Finset X)} {S : Finset X} (inU : S ∈ U) :
    ∃ T ∈ minimal U, T ⊆ S := by
  let W := U.filter fun T => T ⊆ S
  obtain ⟨T,ht,min⟩ := exists_min_image W card ⟨S,mem_filter.mpr ⟨inU,Subset.refl _⟩⟩
  obtain ⟨h,sub⟩ := mem_filter.mp ht
  refine ⟨T,mem_filter.mpr ⟨h,?_⟩,sub⟩
  intro V hv inside
  exact (eq_of_subset_of_card_le inside (min V (mem_filter.mpr ⟨hv,inside.trans sub⟩))).symm.subset

omit [Fintype B] [Nonempty B] in
lemma few_large (pos : 0 < ∑ x, w x) (depth : antichain_bound E h) :
    (minimal (large E w c)).card ≤ c*h := by
  let W := minimal (large E w c)
  have ready (S : Finset X) (hs : S ∈ W) : (∃ i a, E i a = S) ∧ (∑ x, w x) ≤ c * mass w S :=
    by simpa only [large,mem_marks] using (mem_filter.mp hs).1
  have thin : ∀ S ∈ W, ∀ T ∈ W, S ⊆ T → S = T := by
    intro S hs T ht inc
    exact Subset.antisymm inc ((mem_filter.mp ht).2 _ (mem_filter.mp hs).1 inc)
  have enough := total w W (depth W (fun S hs => (ready _ hs).1) thin)
  have lim := sum_le_sum (s:=W) (fun S hS => (ready S hS).2)
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,← mul_sum] at lim
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [mul_assoc]
  exact lim.trans (Nat.mul_le_mul_left _ enough)

variable [Nonempty X]

theorem to_points (built : from_parts E F) (depth : antichain_bound E h)
    (massive : heavy (fun a x => x ∈ F a) c) :
    Hit F (Fintype.card B*c*h) := by
  obtain ⟨m,non,good⟩ := massive
  have pos : 0 < ∑ x, m x := sum_pos (fun x _ => non x) univ_nonempty
  let W := minimal (large E m (Fintype.card B*c))
  have live (T : ↥W) : T.val.Nonempty := by
    have high : (∑ x, m x) ≤ Fintype.card B*c * mass m T.val :=
      (mem_marks.mp (mem_filter.mp T.property).1).2
    by_contra! empty
    exact pos.not_ge (high.trans_eq (by simp [mass,empty]))
  choose y found using live
  refine ⟨univ.image y,card_image_le.trans ?_,?_⟩
  · rw [card_univ,Fintype.card_coe]
    exact few_large E m pos depth
  intro a
  have hi : (∑ x, m x) ≤ c * mass m (F a) := by
    convert! good a using 2
    unfold mass
    congr 2
    funext x
    by_cases h : x ∈ F a <;> simp [h]
  obtain ⟨i,ok⟩ := component E m built c a hi
  have accepted : E i a ∈ large E m (Fintype.card B*c) := mem_marks.mpr ⟨⟨i,a,rfl⟩,ok⟩
  obtain ⟨T,ht,sub⟩ := extract accepted
  let t : ↥W := ⟨T,ht⟩
  exact ⟨y t,mem_image_of_mem _ (mem_univ t),(built _ _).mpr ⟨i,sub (found t)⟩⟩

end
end PiecewiseHit
end

section
namespace PairWitness
open Finset
open scoped Classical
noncomputable section

variable {I X : Type*} {q m s : ℕ}

def unary (R : Finset X) (F : X → Finset X) (B : Finset X) : Finset X :=
  R ∪ B.biUnion F

def Correct [LinearOrder I] (E : I → Finset X) (R : Finset X) (F : X → Finset X) : Prop :=
  ∀ B i, Before E B i → ¬Meets B (E i) → Meets (unary R F B) (E i)

def G (F : X → Finset X) (x : X) := insert x (F x)

def Exposed [LinearOrder I] (E : I → Finset X) (R : Finset X) (F : X → Finset X)
    (i : I) : Prop :=
  ¬Meets R (E i) ∧ ∀ j < i, ∃ x ∈ E j, ¬Meets (G F x) (E i)

theorem unary_iff [Fintype X] [LinearOrder I] (E : I → Finset X) (R : Finset X)
    (F : X → Finset X) : Correct E R F ↔ ¬∃ i, Exposed E R F i := by
  constructor
  · rintro ok ⟨i,hr,bad⟩
    let B := marks (fun x => ¬Meets (G F x) (E i))
    have before : Before E B i := by
      intro j hj
      obtain ⟨x,hx,p⟩ := bad j hj
      exact ⟨x,mem_marks.mpr p,hx⟩
    have denied (x : X) (hx : x ∈ B) : ¬Meets (G F x) (E i) := by
      exact (mem_marks (p:=fun y => ¬Meets (G F y) (E i))).mp hx
    have miss : ¬Meets B (E i) := by
      rintro ⟨x,hx,hi⟩
      exact denied x hx ⟨x,mem_insert_self _ _,hi⟩
    obtain ⟨y,hy,hi⟩ := ok B i before miss
    rcases mem_union.mp hy with h|h
    · exact hr ⟨y,h,hi⟩
    obtain ⟨x,hx,ht⟩ := mem_biUnion.mp h
    exact denied x hx ⟨y,mem_insert_of_mem ht,hi⟩
  · intro safe B i before miss
    by_contra fail
    apply safe
    refine ⟨i,fun h => ?_,fun j hj => ?_⟩
    · obtain ⟨x,hx,hi⟩ := h
      exact fail ⟨x,mem_union_left _ hx,hi⟩
    · obtain ⟨x,hx,hj'⟩ := before j hj
      refine ⟨x,hj',?_⟩
      rintro ⟨y,hy,hi⟩
      rcases mem_insert.mp hy with rfl|p
      · exact miss ⟨_,hx,hi⟩
      exact fail ⟨y,mem_union_right _ (mem_biUnion.mpr ⟨x,hx,p⟩),hi⟩

def Thin (E : I → Finset X) : Prop :=
  ∀ i j, i ≠ j → ∀ x ∈ E i, x ∈ E j → ∀ y ∈ E i, y ∈ E j → x = y

theorem dim_two [Fintype I] [Fintype X] (R : I → X → Prop)
    (thin : ∀ i j, i ≠ j → ∀ x, R i x → R j x → ∀ y, R i y → R j y → x = y) :
    dim R ≤ 2 := by
  unfold dim vcDim
  apply Finset.sup_le_iff.mpr
  intro S hs
  by_contra! big
  obtain ⟨x,hx,y,hy,z,hz,ne,xz,yz⟩ := two_lt_card.mp big
  have sh := mem_shatterer.mp hs
  obtain ⟨A,ha,sub⟩ := sh.exists_superset
  obtain ⟨i,rfl⟩ := mem_traces.mp ha
  have pair : ({x,y} : Finset X) ⊆ S := by
    intro u hu
    rcases mem_insert.mp hu with rfl|h
    · exact hx
    · exact (mem_singleton.mp h).symm ▸ hy
  obtain ⟨B,hb,eq⟩ := sh pair
  obtain ⟨j,rfl⟩ := mem_traces.mp hb
  have use (u : X) (hu : u ∈ S) : R j u ↔ u=x ∨ u=y := by
    have w := congrArg (fun t => u ∈ t) eq
    simpa [hu] using w
  have all (u : X) (hu : u ∈ S) : R i u := by
    have h := mem_marks.mp (sub hu)
    exact h
  have ij : i ≠ j := by
    rintro rfl
    exact ((use z hz).mp (all z hz)).elim (Ne.symm xz) (Ne.symm yz)
  exact ne (thin i j ij x (all x hx) ((use x hx).mpr (.inl rfl)) y (all y hy)
    ((use y hy).mpr (.inr rfl)))

lemma Thin.bounds [Fintype I] [Fintype X] {E : I → Finset X} (h : Thin E) :
    primal E ≤ 2 ∧ dual E ≤ 2 := by
  refine ⟨dim_two _ h,dim_two _ ?_⟩
  intro x y xy i xi yi j xj yj
  by_contra ne
  exact xy (h i j ne x xi xj y yi yj)

abbrev Book (X : Type*) (q : ℕ) := Option X → {U : Finset X // U.card ≤ q}

def root (b : Book X q) : Finset X := (b none).val
def page (b : Book X q) (x : X) : Finset X := (b (some x)).val
def span (b : Book X q) (x : X) := G (page b) x

lemma span_size (b : Book X q) (x : X) : (span b x).card ≤ q+1 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right (b (some x)).property 1)

lemma book_count [Fintype X] (q : ℕ) :
    Fintype.card (Book X q) ≤ (Fintype.card X+1)^(q*(Fintype.card X+1)) := by
  rw [Fintype.card_fun,Fintype.card_option,pow_mul]
  apply Nat.pow_le_pow_left
  let A := univ.filter fun U : Finset X => U.card ≤ q
  rw [Fintype.card_subtype]
  exact count_slots A fun _ h => (mem_filter.mp h).2

end
end PairWitness
end

section
namespace PairWitness
open Finset
open scoped Classical
noncomputable section

variable {X : Type*} [Fintype X] {s : ℕ}

def avoids (D : Finset (X × X)) (f : Fin s → X) : Prop :=
  ∀ i j, i ≠ j → (f i,f j) ∉ D

lemma on_pair (D : Finset (X × X)) (i j : Fin s) (ne : i ≠ j) :
    qty (fun f : Fin s → X => (f i,f j) ∈ D) ≤ D.card*Fintype.card X^(s-2) := by
  let T := marks (fun f : Fin s → X => (f i,f j) ∈ D)
  let U : Finset (Fin s) := {i,j}
  let g : ↥T → ↥D × ({k : Fin s // k ∉ U} → X) := fun f =>
    (⟨(f.val i,f.val j),by have h := mem_marks.mp f.property; exact h⟩,fun k => f.val k.val)
  have inj : Function.Injective g := by
    intro u v eq
    apply Subtype.ext
    funext k
    by_cases h : k ∈ U
    · rcases mem_insert.mp h with rfl|h'
      · exact congrArg (fun p => p.1.val.1) eq
      rw [mem_singleton.mp h']
      exact congrArg (fun p => p.1.val.2) eq
    · exact congrArg (fun p => p.2 ⟨k,h⟩) eq
  have h := Fintype.card_le_of_injective g inj
  rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_coe,Fintype.card_fun,
    Fintype.card_subtype_compl (fun k => k ∈ U),Fintype.card_coe,Fintype.card_fin,card_pair ne] at h
  exact h

lemma conflict (D : Finset (X × X)) (s : ℕ) :
    qty (fun f : Fin s → X => ¬avoids D f) ≤ s^2*(D.card*Fintype.card X^(s-2)) := by
  let Q (p : Fin s × Fin s) (f : Fin s → X) :=
    p.1 ≠ p.2 ∧ (f p.1,f p.2) ∈ D
  have cover (f : Fin s → X) (h : ¬avoids D f) : ∃ p ∈ univ, Q p f := by
    unfold avoids at h
    push Not at h
    obtain ⟨i,j,ne,p⟩ := h
    exact ⟨(i,j),mem_univ _,ne,p⟩
  have each (p : Fin s × Fin s) (_ : p ∈ univ) :
      qty (Q p) ≤ D.card*Fintype.card X^(s-2) := by
    by_cases h : p.1 = p.2
    · simp [qty_sum,Q,h]
    exact (qty_mono (fun _ hx => hx.2)).trans (on_pair D _ _ h)
  have h := qty_union Q cover each
  simpa only [card_univ,Fintype.card_prod,Fintype.card_fin,sq] using h

lemma clean_count (U : Finset X) (s : ℕ) :
    U.card^s ≤ qty (fun f : Fin s → X => ∀ i, f i ∈ U) := by
  let A := marks (fun f : Fin s → X => ∀ i, f i ∈ U)
  let v : (Fin s → ↥U) → ↥A := fun f =>
    ⟨fun i => (f i).val,mem_marks.mpr fun i => (f i).property⟩
  have inj : Function.Injective v := by
    intro f g eq
    funext i
    exact Subtype.ext (congrArg (fun a => a.val i) eq)
  have z := Fintype.card_le_of_injective v inj
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,Fintype.card_coe] at z
  exact z

theorem enough_power {a : ℕ} (U : Finset X) (D : Finset (X × X)) (hs : 2 ≤ s)
    (many : Fintype.card X^s ≤ 2^a*U.card^s)
    (sparse : 2^(a+1)*(s^2*D.card) ≤ Fintype.card X^2) :
    Fintype.card (Fin s → X) ≤
      2^(a+1)*qty (fun f : Fin s → X => (∀ i, f i ∈ U) ∧ avoids D f) := by
  let M := Fintype.card X
  let P (f : Fin s → X) := ∀ i, f i ∈ U
  let Q (f : Fin s → X) := avoids D f
  have lose : 2^(a+1)*qty (fun f => ¬Q f) ≤ M^s := by
    apply (Nat.mul_le_mul_left _ (conflict D s)).trans
    rw [← mul_assoc (s^2),← mul_assoc]
    apply (Nat.mul_le_mul_right _ sparse).trans
    rw [← pow_add,Nat.add_sub_of_le hs]
  have get : M^s ≤ 2^a*qty P := by
    apply many.trans
    exact Nat.mul_le_mul_left _ (clean_count U s)
  have split : qty P ≤ qty (fun f => P f ∧ Q f)+qty (fun f => ¬Q f) := by
    apply le_trans _ (card_union_le (marks (fun f => P f ∧ Q f)) (marks (fun f => ¬Q f)))
    apply card_le_card
    intro f hf
    by_cases h : Q f
    · exact mem_union_left _ (mem_marks.mpr ⟨mem_marks.mp hf,h⟩)
    exact mem_union_right _ (mem_marks.mpr h)
  rw [Fintype.card_fun,Fintype.card_fin]
  change M^s ≤ 2^(a+1)*qty (fun f => P f ∧ Q f)
  have b := Nat.mul_le_mul_left (2^a) split
  rw [mul_add] at b
  rw [pow_succ] at lose ⊢
  nlinarith only [b,get,lose]

theorem enough (U : Finset X) (D : Finset (X × X)) (hs : 2 ≤ s)
    (many : Fintype.card X ≤ 2*U.card)
    (sparse : 2^(s+1)*(s^2*D.card) ≤ Fintype.card X^2) :
    Fintype.card (Fin s → X) ≤
      2^(s+1)*qty (fun f : Fin s → X => (∀ i, f i ∈ U) ∧ avoids D f) := by
  apply enough_power U D hs _ sparse
  rw [← mul_pow]
  exact Nat.pow_le_pow_left many s

end
end PairWitness
end

section
namespace PairWitness
open Finset
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] {s q m : ℕ} (b : Book X q)

def inbox (y : X) := marks (fun x => y ∈ span b x)
def crowd (s : ℕ) := marks (fun y => s ≤ (inbox b y).card)

lemma crowd_bound (s : ℕ) : (crowd b s).card*s ≤ Fintype.card X*(q+1) := by
  let P (x y : X) := y ∈ span b x
  have mass : ∑ y, (inbox b y).card = ∑ x, (span b x).card := by
    rw [show ∑ y, (inbox b y).card = ∑ y, qty (fun x => P x y) from rfl,
      ← qty_swap P]
    apply sum_congr rfl
    intro x _
    have eq : marks (P x) = span b x := by ext y; rw [mem_marks]
    rw [qty,eq]
  calc
    _ = ∑ _ ∈ crowd b s, s := by simp
    _ ≤ ∑ y ∈ crowd b s, (inbox b y).card := by
      apply sum_le_sum
      intro y hy
      have h := mem_marks.mp hy
      exact h
    _ ≤ ∑ y, (inbox b y).card := sum_le_sum_of_subset (subset_univ _)
    _ = _ := mass
    _ ≤ ∑ _ : X, (q+1) := sum_le_sum fun x _ => span_size b x
    _ = _ := by simp

def free (s : ℕ) := univ \ (crowd b s ∪ root b)

lemma free_size (hs : 4*(q+1) ≤ s) (room : 4*q ≤ Fintype.card X) :
    Fintype.card X ≤ 2*(free b s).card := by
  have t := (Nat.mul_le_mul_left (crowd b s).card hs).trans (crowd_bound b s)
  have u : 4*(crowd b s).card ≤ Fintype.card X := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < q+1 by omega)
    apply le_trans _ t
    exact le_of_eq (by ring)
  have root_le : (root b).card ≤ q := (b none).property
  have z := card_union_le (crowd b s) (root b)
  rw [free,card_sdiff_of_subset (subset_univ _),card_univ]
  omega

def cloud (A : Finset X) := A.biUnion (span b)

variable (E : Fin m → Finset X)

def forbidden : Finset (X × X) :=
  univ.image (fun x : X => (x,x)) ∪ univ.biUnion fun i => cloud b (E i) ×ˢ cloud b (E i)

lemma forbid_bound (sz : ∀ i, (E i).card ≤ s) :
    (forbidden b E).card ≤ Fintype.card X + m*(s*(q+1))^2 := by
  unfold forbidden
  apply (card_union_le _ _).trans
  apply Nat.add_le_add (card_image_le.trans card_univ.le)
  have small (i : Fin m) : (cloud b (E i)).card ≤ s*(q+1) :=
    (card_biUnion_le_card_mul _ _ _ (fun x _ => span_size b x)).trans (Nat.mul_le_mul_right _ (sz i))
  apply (card_biUnion_le_card_mul _ _ ((s*(q+1))^2) (fun i _ => ?_)).trans
  · rw [card_fin]
  · rw [card_product,sq]; exact Nat.mul_le_mul (small i) (small i)

def gain (s : ℕ) (W : Finset X) : Prop :=
  W.card = s ∧ (∀ i, ∀ x ∈ E i, x ∈ W → ∀ y ∈ E i, y ∈ W → x = y) ∧
  ¬Meets (root b) W ∧ ∀ i, ∃ x ∈ E i, ¬Meets (span b x) W

theorem good_draw (hs : 0 < s) (sz : ∀ i, s ≤ (E i).card) (f : Fin s → X)
    (ok : ∀ p, f p ∈ free b s) (safe : avoids (forbidden b E) f) :
    gain (s:=s) b E (univ.image f) := by
  let W := univ.image f
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    apply safe i j ne
    rw [eq]
    exact mem_union_left _ (mem_image.mpr ⟨f j,mem_univ _,rfl⟩)
  have allowed (x : X) (hx : x ∈ W) : x ∉ crowd b s ∪ root b := by
    obtain ⟨p,_,rfl⟩ := mem_image.mp hx
    exact (mem_sdiff.mp (ok p)).2
  have unique (i : Fin m) (x : X) (hx : x ∈ cloud b (E i)) (xt : x ∈ W)
      (y : X) (hy : y ∈ cloud b (E i)) (yt : y ∈ W) : x = y := by
    obtain ⟨p,_,rfl⟩ := mem_image.mp xt
    obtain ⟨r,_,rfl⟩ := mem_image.mp yt
    by_contra ne
    exact safe p r (fun e => ne (congrArg f e)) (mem_union_right _
      (mem_biUnion.mpr ⟨i,mem_univ _,mem_product.mpr ⟨hx,hy⟩⟩))
  have sub (i : Fin m) : E i ⊆ cloud b (E i) :=
    fun x hx => mem_biUnion.mpr ⟨x,hx,mem_insert_self _ _⟩
  refine ⟨by rw [card_image_of_injective _ inj,card_fin],
    fun i x hx xt y hy yt => unique i x (sub i hx) xt y (sub i hy) yt,?_,?_⟩
  · rintro ⟨x,hx,xt⟩
    exact allowed x xt (mem_union_right _ hx)
  intro i
  by_cases h : Meets (cloud b (E i)) W
  · obtain ⟨y,hy,yt⟩ := h
    have small : ¬s ≤ (inbox b y).card := fun he =>
      allowed y yt (mem_union_left _ (mem_marks.mpr he))
    by_contra! fail
    apply small
    apply (sz i).trans
    apply card_le_card
    intro x hx
    obtain ⟨z,hz,zt⟩ := fail x hx
    have eq := unique i z (mem_biUnion.mpr ⟨x,hx,hz⟩) zt y hy yt
    exact mem_marks.mpr (eq ▸ hz)
  · obtain ⟨x,hx⟩ := card_pos.mp (hs.trans_le (sz i))
    refine ⟨x,hx,?_⟩
    rintro ⟨y,hy,yt⟩
    exact h ⟨y,mem_biUnion.mpr ⟨x,hx,hy⟩,yt⟩

end
end PairWitness
end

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
namespace WordBoxes
open Finset PairWitness SmallWitness
open scoped Classical
noncomputable section

variable {V R K : Type*} [Fintype R] [DecidableEq K] {q : ℕ} (key : R → V → K)

def bill (S : Finset V) := ∑ i, (S.image (key i)).card

def rich (S : Finset V) (q : ℕ) :=
  ∀ i, ∀ v ∈ S, q ≤ (S.filter fun w => key i w = key i v).card

lemma remove_fiber (S : Finset V) (a : R) {v : V} (hv : v ∈ S) :
    bill key (S.filter fun w => key a w ≠ key a v) + 1 ≤ bill key S := by
  let T := S.filter fun w => key a w ≠ key a v
  have sub (i) : T.image (key i) ⊆ S.image (key i) := image_mono _ (filter_subset _ _)
  apply Nat.succ_le_of_lt
  apply sum_lt_sum
  · exact fun i _ => card_le_card (sub i)
  refine ⟨a,mem_univ _,card_lt_card ⟨sub a,?_⟩⟩
  intro h
  obtain ⟨w,hw,eq⟩ := mem_image.mp (h (mem_image_of_mem _ hv))
  exact (mem_filter.mp hw).2 eq

theorem prune (S : Finset V) (budget : (q-1)*bill key S < S.card) :
    ∃ U ⊆ S, U.Nonempty ∧ rich key U q := by
  let P := S.powerset.filter fun T => (q-1)*bill key T < T.card
  have start : S ∈ P := mem_filter.mpr ⟨mem_powerset_self _,budget⟩
  obtain ⟨U,hU,min⟩ := exists_min_image P card ⟨S,start⟩
  obtain ⟨hs,low⟩ := mem_filter.mp hU
  have sub : U ⊆ S := mem_powerset.mp hs
  refine ⟨U,sub,card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) low),?_⟩
  intro i v hv
  by_contra! small
  let T := U.filter fun w => key i w ≠ key i v
  have save : (q-1)*bill key T + (q-1) ≤ (q-1)*bill key U := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (remove_fiber key U i hv)
  have eq : (U.filter fun w => key i w = key i v).card + T.card = U.card :=
    card_filter_add_card_filter_not _
  have okay : T ∈ P := mem_filter.mpr
    ⟨mem_powerset.mpr ((filter_subset _ _).trans sub),by omega⟩
  have decrease : T.card < U.card := card_lt_card
    ⟨filter_subset _ _,fun back => (mem_filter.mp (back hv)).2 rfl⟩
  exact decrease.not_ge (min T okay)

theorem enough [Fintype K] (S : Finset V)
    (many : (q-1)*(Fintype.card R*Fintype.card K) < S.card) :
    ∃ U ⊆ S, U.Nonempty ∧ rich key U q := by
  apply prune
  apply lt_of_le_of_lt _ many
  apply Nat.mul_le_mul_left
  have cap := sum_le_sum (s:=univ) fun i _ => card_le_univ (S.image (key i))
  rwa [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at cap

end
end WordBoxes
end

section
namespace WordBoxes
open Finset PairWitness SmallWitness
open scoped Classical
noncomputable section

variable {R D : Type*} [DecidableEq R] (view link : R → Finset D)

inductive Built : Finset R → Prop
  | empty : Built ∅
  | step {S : Finset R} {i : R} (prior : Built S) (new : i ∉ S)
      (overlap : ∀ v ∈ S, ∀ z ∈ view v, z ∈ view i → z ∈ link i)
      (carry : link i = ∅ ∨ ∃ v ∈ S, link i ⊆ view v) : Built (insert i S)

variable [Fintype R]

theorem by_rank (rank : R → ℕ) (inj : Function.Injective rank)
    (overlap : ∀ i v, rank v < rank i → ∀ z ∈ view v, z ∈ view i → z ∈ link i)
    (carry : ∀ i, link i = ∅ ∨ ∃ v, rank v < rank i ∧ link i ⊆ view v) :
    Built view link univ := by
  suffices all : ∀ S : Finset R, (∀ i ∈ S, ∀ v, rank v < rank i → v ∈ S) → Built view link S from
    all _ (fun _ _ v _ => mem_univ v)
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro earlier
    rcases eq_empty_or_nonempty S with rfl|live
    · exact Built.empty
    obtain ⟨i,hi,last⟩ := exists_max_image S rank live
    have less (v) (hv : v ∈ S.erase i) : rank v < rank i :=
      lt_of_le_of_ne (last v (mem_of_mem_erase hv)) (inj.ne (mem_erase.mp hv).1)
    have prev (v) (hv : rank v < rank i) : v ∈ S.erase i :=
      mem_erase.mpr ⟨fun eq => hv.ne (congrArg rank eq),earlier i hi v hv⟩
    have built := ih (S.erase i) (erase_ssubset hi) (fun a ha b hb => prev b (hb.trans (less _ ha)))
    rw [← insert_erase hi]
    exact Built.step built (notMem_erase _ _) (fun v hv => overlap i v (less v hv))
      ((carry i).imp_right fun ⟨v,hv,sub⟩ => ⟨v,prev v hv,sub⟩)

variable {L : ℕ} [DecidableEq D]

omit [Fintype R] in
lemma extend_color (S T : Finset D) (card : T.card = L) (color : D → Fin L)
    (ok : Set.InjOn color ↑(T ∩ S)) :
    ∃ c : D → Fin L, (∀ z ∈ S, c z = color z) ∧ Set.InjOn c ↑T := by
  let A := univ.filter fun z : ↥T => z.val ∈ S
  have size : Fintype.card ↥T = (univ : Finset (Fin L)).card := by rw [Fintype.card_coe,card_fin,card]
  have inj : Set.InjOn (fun z : ↥T => color z.val) ↑A := by
    intro x hx y hy eq
    exact Subtype.ext (ok (mem_inter.mpr ⟨x.property,(mem_filter.mp hx).2⟩)
      (mem_inter.mpr ⟨y.property,(mem_filter.mp hy).2⟩) eq)
  obtain ⟨g,hg⟩ := exists_equiv_extend_of_card_eq size (subset_univ _) inj
  let c (z : D) := if h : z ∈ T then (g ⟨z,h⟩).val else color z
  refine ⟨c,?_,?_⟩
  · intro z hz
    by_cases h : z ∈ T
    · simp only [c,dite_eq_left h]
      exact hg ⟨z,h⟩ (mem_filter.mpr ⟨mem_univ _,hz⟩)
    simp [c,h]
  intro x hx y hy eq
  change x ∈ T at hx
  change y ∈ T at hy
  simp only [c,dite_eq_left hx,dite_eq_left hy] at eq
  exact congrArg Subtype.val (g.injective (Subtype.ext eq))

omit [Fintype R] in
lemma color_partial (hl : 0 < L) (size : ∀ v, (view v).card = L)
    (A : Finset R) (steps : Built view link A) :
    ∃ c : D → Fin L, ∀ i ∈ A, Set.InjOn c ↑(view i) := by
  induction steps with
  | empty => exact ⟨fun _ => ⟨0,hl⟩,by simp⟩
  | @step S i _ _ overlap carry ih =>
    obtain ⟨c,ok⟩ := ih
    let U := S.biUnion view
    have within {z} (hz : z ∈ view i ∩ U) : z ∈ link i := by
      obtain ⟨a,b⟩ := mem_inter.mp hz
      obtain ⟨p,hp,hz⟩ := mem_biUnion.mp b
      exact overlap _ hp _ hz a
    have inj : Set.InjOn c ↑(view i ∩ U) := by
      intro x hx y hy eq
      rcases carry with out|⟨v,hv,sub⟩
      · exact (notMem_empty _ (out ▸ within hx)).elim
      exact ok v hv (sub (within hx)) (sub (within hy)) eq
    obtain ⟨g,same,good⟩ := extend_color U (view i) (size i) c inj
    refine ⟨g,?_⟩
    intro v hv
    rcases mem_insert.mp hv with rfl|hv
    · exact good
    intro x hx y hy eq
    rw [same _ (mem_biUnion.mpr ⟨v,hv,hx⟩),same _ (mem_biUnion.mpr ⟨v,hv,hy⟩)] at eq
    exact ok v hv hx hy eq

theorem coloring (hl : 0 < L) (size : ∀ v, (view v).card = L)
    (steps : Built view link univ) :
    ∃ c : D → Fin L, ∀ i, Set.InjOn c ↑(view i) ∧ (view i).image c = univ := by
  obtain ⟨c,ok⟩ := color_partial view link hl size _ steps
  refine ⟨c,fun i => ⟨ok i (mem_univ _),?_⟩⟩
  exact eq_univ_of_card _ ((card_image_of_injOn (ok i (mem_univ _))).trans
    ((size i).trans (Fintype.card_fin _).symm))

end
end WordBoxes
end

section
namespace WordBoxes
open Finset PairWitness SmallWitness
open scoped Classical
noncomputable section

variable {s d a b t : ℕ}

def clip (s a t i : ℕ) := min t (i*s-a)

def spanAt (s a t i : ℕ) := clip s a t (i+1) - clip s a t i

lemma span_sum (endpt : a+t ≤ d*s) : ∑ i : Fin d, spanAt s a t i.val = t := by
  have inc : Monotone (clip s a t) := by
    intro x y h
    exact min_le_min_left _ (Nat.sub_le_sub_right (Nat.mul_le_mul_right _ h) _)
  rw [Fin.sum_univ_eq_sum_range (f:=spanAt s a t),show spanAt s a t =
    fun i => clip s a t (i+1)-clip s a t i from rfl,sum_range_tsub inc]
  simp [clip,show t ≤ d*s-a by omega]

lemma span_max (i : ℕ) : spanAt s a t i ≤ s := by
  unfold spanAt clip
  rw [Nat.succ_mul]; omega

lemma span_peak (i : ℕ) {u v w : ℕ} (uv : u ≤ v) (vw : v ≤ w) :
    min (spanAt s u t i) (spanAt s w t i) ≤ spanAt s v t i := by
  unfold spanAt clip
  omega

lemma span_next (i : ℕ) :
    min (spanAt s a (s+b) i) (spanAt s (a+b) (s+b) i) = spanAt s (a+b) s i := by
  unfold spanAt clip
  rw [Nat.succ_mul]
  omega

lemma span_full (i : ℕ) (left : a ≤ i*s) (right : i*s ≤ a+b) :
    spanAt s a (s+b) i = s := by
  unfold spanAt clip
  rw [Nat.succ_mul]; omega

def len (d s : ℕ) := s+(d-1)
def height (u : Fin s) (i : Fin d) := spanAt s (u.val*(d-1)) (len d s) i.val

lemma window_end (u : Fin s) (hd : 0 < d) : u.val*(d-1)+len d s ≤ d*s := by
  have le := Nat.mul_le_mul_right (d-1) u.isLt
  change (u.val+1)*(d-1) ≤ _ at le
  rw [Nat.succ_mul,mul_comm s,Nat.sub_mul,one_mul] at le
  have pos : s ≤ d*s := by simpa using Nat.mul_le_mul_right s hd
  unfold len; omega

lemma height_total (u : Fin s) (hd : 0 < d) : ∑ i : Fin d, height u i = len d s :=
  span_sum (window_end u hd)

lemma full_block (i : Fin d) (hs : 0 < s) : ∃ u : Fin s, height u i = s := by
  let U := (range s).filter fun u => u*(d-1) ≤ i.val*s
  have live : U.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr hs,by simp⟩⟩
  obtain ⟨u,hu,last⟩ := exists_max_image U id live
  obtain ⟨lt,left⟩ := mem_filter.mp hu
  have lt := mem_range.mp lt
  refine ⟨⟨u,lt⟩,span_full i.val left ?_⟩
  change i.val*s ≤ u*(d-1)+(d-1)
  by_contra! bad
  have lt' : u+1 < s := by
    by_contra! no
    have le := Nat.mul_le_mul_right s (show i.val ≤ d-1 by omega)
    rw [mul_comm (d-1),show s*(d-1)=u*(d-1)+(d-1) by rw [show s=u+1 by omega,Nat.succ_mul]] at le
    omega
  have absurd : u+1 ≤ u := last (u+1) (mem_filter.mpr ⟨mem_range.mpr lt',by rw [Nat.succ_mul]; exact bad.le⟩)
  omega

lemma adjacent_total (u v : Fin s) (step : u.val+1=v.val) (hd : 0 < d) :
    ∑ i : Fin d, min (height u i) (height v i) = s := by
  have eq : v.val*(d-1)=u.val*(d-1)+(d-1) := by rw [← step,Nat.succ_mul]
  have endv := window_end v hd
  unfold len at endv
  have sub : u.val*(d-1)+(d-1)+s ≤ d*s := by omega
  simp only [height,len,eq,span_next]
  exact span_sum sub

lemma convex_levels (u v w : Fin s) (i : Fin d) (uv : u.val ≤ v.val) (vw : v.val ≤ w.val) :
    min (height u i) (height w i) ≤ height v i :=
  span_peak i.val (Nat.mul_le_mul_right _ uv) (Nat.mul_le_mul_right _ vw)

end
end WordBoxes
end

section
namespace WordBoxes
open Finset PairWitness SmallWitness
open scoped Classical
noncomputable section

variable {s d t m : ℕ}

abbrev Role (d s : ℕ) := Fin s ⊕ Fin d
abbrev Grid (d s : ℕ) := Fin d × Fin (len d s)

lemma role_count : Fintype.card (Role d s) = d+s := by
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,add_comm]

def first (f : Fin d → ℕ) (t : ℕ) :=
  marks fun z : Fin d × Fin t => z.2.val < f z.1

lemma first_count (f : Fin d → ℕ) (room : ∀ i, f i ≤ t) :
    (first f t).card = ∑ i, f i := by
  rw [show (first f t).card = qty (fun z : Fin d × Fin t => z.2.val < f z.1) from rfl,
    qty_curry (fun i (z : Fin t) => z.val < f i)]
  apply sum_congr rfl
  intro i _
  let g (b : Fin (f i)) : Fin t := b.castLE (room i)
  have img : marks (fun b : Fin t => b.val < f i) = univ.image g := by
    ext b
    constructor
    · intro hb
      have lt : b.val < f i := by simpa using hb
      exact mem_image.mpr ⟨⟨b.val,lt⟩,mem_univ _,rfl⟩
    intro hb
    obtain ⟨a,_,rfl⟩ := mem_image.mp hb
    exact mem_marks.mpr a.isLt
  have inj : Function.Injective g := fun _ _ eq => Fin.ext (congrArg (@Fin.val t) eq)
  rw [qty,img,card_image_of_injective _ inj,card_fin]

def lengths : Role d s → Fin d → ℕ
  | .inl u => height u
  | .inr v => fun i => if i = v then len d s else 0

def tiles (v : Role d s) : Finset (Grid d s) := first (lengths v) (len d s)

@[simp] lemma in_tiles (v : Role d s) (z : Grid d s) :
    z ∈ tiles v ↔ z.2.val < lengths v z.1 := mem_marks

lemma height_bound (u : Fin s) (i : Fin d) : height u i ≤ s := span_max _

lemma lengths_le (v : Role d s) (i : Fin d) : lengths v i ≤ len d s := by
  rcases v with u|v
  · exact (height_bound u i).trans (Nat.le_add_right _ _)
  simp only [lengths]; split <;> omega

lemma tile_count (hd : 0 < d) (v : Role d s) : (tiles v).card = len d s := by
  rw [tiles,first_count _ (lengths_le v)]
  rcases v with u|v
  · exact height_total u hd
  simp [lengths]

lemma common_size (hd : 0 < d) (u v : Fin s) (step : u.val+1=v.val) :
    ((tiles (Sum.inl u : Role d s)) ∩ tiles (Sum.inl v)).card = s := by
  let f (i : Fin d) := min (height u i) (height v i)
  have eq : (tiles (Sum.inl u : Role d s)) ∩ tiles (Sum.inl v) = first f (len d s) := by
    ext z
    simp [lengths,first,f,lt_min_iff]
  rw [eq,first_count f (fun i => (min_le_left _ _).trans (lengths_le (.inl u : Role d s) i))]
  exact adjacent_total u v step hd

def band (s : ℕ) (v : Fin d) : Finset (Grid d s) :=
  first (fun i => if i=v then s else 0) (len d s)

lemma band_size (v : Fin d) : (band s v).card = s := by
  unfold band
  rw [first_count]
  · simp
  intro i
  split <;> unfold len <;> omega

@[simp] lemma in_band (v : Fin d) (z : Grid d s) :
    z ∈ band s v ↔ z.1 = v ∧ z.2.val < s := by
  by_cases eq : z.1 = v <;> simp [band,first,eq]

end
end WordBoxes
end

section
namespace WordBoxes
open Finset PairWitness SmallWitness
open scoped Classical
noncomputable section

variable {R D V B K : Type*} {s : ℕ}
variable (link : R → Finset D) (read : V → D → B)

lemma records [Nonempty B] (width : ∀ i, (link i).card ≤ s) :
    ∃ key : R → V → Fin s → B,
      ∀ i u v, key i u = key i v → ∀ z ∈ link i, read u z = read v z := by
  let b := Classical.choice (inferInstance : Nonempty B)
  have inj (i) : Nonempty (↥(link i) ↪ Fin s) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_coe,Fintype.card_fin]; exact width i
  let e (i : R) := Classical.choice (inj i)
  let key (i u) := Function.extend (e i) (fun z : ↥(link i) => read u z.val) (fun _ => b)
  refine ⟨key,fun i u v eq z hz => ?_⟩
  have ans := congrFun eq (e i ⟨z,hz⟩)
  unfold key at ans
  rwa [(e i).injective.extend_apply,(e i).injective.extend_apply] at ans

variable [Fintype R] [DecidableEq R] [DecidableEq D] [DecidableEq K] [Nonempty B]
variable (view : R → Finset D) {key : R → V → K} {S : Finset V}

lemma place (fresh : ∀ i u v, key i u = key i v → ∀ z ∈ link i, read u z = read v z)
    (live : S.Nonempty) (many : rich key S (Fintype.card R)) (A : Finset R)
    (steps : Built view link A) :
    ∃ (f : R → V) (y : D → B), Set.InjOn f ↑A ∧
      (∀ i ∈ A, f i ∈ S) ∧ ∀ i ∈ A, ∀ z ∈ view i, y z = read (f i) z := by
  induction steps with
  | empty =>
    obtain ⟨v,_⟩ := live
    exact ⟨fun _ => v,fun _ => Classical.choice inferInstance,by simp,by simp,by simp⟩
  | @step U i _ new overlap carry ih =>
    obtain ⟨f,y,inj,good,fit⟩ := ih
    obtain ⟨v,hv,same⟩ : ∃ v ∈ S, ∀ z ∈ link i, y z = read v z := by
      rcases carry with empty|⟨p,hp,su⟩
      · obtain ⟨v,hv⟩ := live
        exact ⟨v,hv,by simp [empty]⟩
      exact ⟨f p,good p hp,fun z hz => fit _ hp _ (su hz)⟩
    let cand := S.filter fun w => key i w = key i v
    have room : (U.image f).card < cand.card := by
      have lt : U.card < Fintype.card R :=
        (card_insert_of_notMem new).ge.trans (card_le_univ _)
      exact lt_of_lt_of_le (lt_of_le_of_lt card_image_le lt) (many _ _ hv)
    obtain ⟨w,hw,out⟩ := exists_mem_notMem_of_card_lt_card room
    obtain ⟨win,weq⟩ := mem_filter.mp hw
    let g (p : R) := if p = i then w else f p
    let x (z : D) := if z ∈ view i then read w z else y z
    have old (p : R) (hp : p ∈ U) : g p = f p := ite_eq_right (show p ≠ i by rintro rfl; contradiction)
    have now : g i = w := ite_eq_left rfl
    refine ⟨g,x,?_,?_,?_⟩
    · intro a ha b hb h
      rcases mem_insert.mp ha with rfl|h1 <;> rcases mem_insert.mp hb with rfl|h2
      · rfl
      · rw [now,old _ h2] at h
        exact (out (mem_image.mpr ⟨b,h2,h.symm⟩)).elim
      · rw [old _ h1,now] at h
        exact (out (mem_image.mpr ⟨a,h1,h⟩)).elim
      rw [old _ h1,old _ h2] at h
      exact inj h1 h2 h
    · intro a ha
      rcases mem_insert.mp ha with rfl|ha
      · rwa [now]
      rw [old _ ha]
      exact good _ ha
    intro a ha z hz
    rcases mem_insert.mp ha with rfl|ha
    · rw [now]
      simp [x,hz]
    rw [old _ ha,← fit _ ha _ hz]
    by_cases inside : z ∈ view i
    · have mem := overlap _ ha _ hz inside
      simp [x,inside,fresh i _ _ weq _ mem,same _ mem]
    simp [x,inside]

theorem matching [Fintype B] (width : ∀ i, (link i).card ≤ s) (steps : Built view link univ)
    (big : (Fintype.card R-1)*(Fintype.card R*Fintype.card B^s) < S.card) :
    ∃ (f : R → V) (y : D → B), Function.Injective f ∧ (∀ i, f i ∈ S) ∧
      ∀ i, ∀ z ∈ view i, y z = read (f i) z := by
  obtain ⟨g,fresh⟩ := records link read width
  have cap : (Fintype.card R-1)*(Fintype.card R*Fintype.card (Fin s → B)) < S.card := by
    rwa [Fintype.card_fun,Fintype.card_fin]
  obtain ⟨T,sub,live,good⟩ := enough g S cap
  obtain ⟨f,y,inj,ok,eq⟩ := place link read view fresh live good univ steps
  exact ⟨f,y,fun _ _ e => inj (mem_univ _) (mem_univ _) e,
    fun i => sub (ok i (mem_univ _)),fun i => eq i (mem_univ _)⟩

end
end WordBoxes
end

section
namespace WordBoxes
open Finset PairWitness SmallWitness
open scoped Classical
noncomputable section

variable {d s : ℕ}

def earlier (u : Fin s) (h : 0 < u.val) : Fin s := ⟨u.val-1,by omega⟩

def border : Role d s → Finset (Grid d s)
  | .inl u => if h : 0 < u.val then tiles (.inl (earlier u h)) ∩ tiles (.inl u) else ∅
  | .inr i => band s i

def number : Role d s → ℕ
  | .inl u => u.val
  | .inr i => s+i.val

theorem width (hd : 0 < d) (v : Role d s) : (border v).card ≤ s := by
  rcases v with u|i
  · simp only [border]
    split
    · rename_i h
      exact (common_size hd (earlier u h) u (Nat.sub_add_cancel h)).le
    simp
  exact (band_size i).le

lemma number_inj : Function.Injective (number (d:=d) (s:=s)) := by
  rintro (i|i) (j|j) eq <;> simp only [number] at eq <;> simp <;> omega

lemma carry (hs : 0 < s) (v : Role d s) :
    border v = ∅ ∨ ∃ w, number w < number v ∧ border v ⊆ tiles w := by
  rcases v with u|i
  · simp only [border]
    split
    · rename_i h
      exact .inr ⟨.inl (earlier u h),by simp only [earlier,number]; omega,inter_subset_left⟩
    exact .inl rfl
  obtain ⟨u,full⟩ := full_block i hs
  right
  refine ⟨.inl u,by simp only [number]; omega,?_⟩
  intro z hz
  obtain ⟨eq,lt⟩ := (in_band _ _).mp hz
  rwa [in_tiles,lengths,eq,full]

lemma overlap (i v : Role d s) (lt : number v < number i)
    (z : Grid d s) (old : z ∈ tiles v) (new : z ∈ tiles i) : z ∈ border i := by
  rcases i with u|i
  · rcases v with a|j
    · change a.val < u.val at lt
      have h : 0 < u.val := by omega
      simp only [border,dite_eq_left h,mem_inter]
      refine ⟨?_,new⟩
      have eq := convex_levels a (earlier u h) u z.1 (by unfold earlier; simp; omega)
        (by unfold earlier; simp)
      exact (in_tiles _ _).mpr (lt_of_lt_of_le (lt_min ((in_tiles _ _).mp old) ((in_tiles _ _).mp new)) eq)
    simp only [number] at lt; omega
  have same : z.1 = i := by
    by_contra no
    simp [lengths,no] at new
  apply (in_band (s:=s) i z).mpr
  refine ⟨same,?_⟩
  rcases v with a|j
  · exact lt_of_lt_of_le ((in_tiles _ _).mp old) (height_bound a z.1)
  have ne : i ≠ j := by simp only [number] at lt; omega
  simp [lengths,same,ne] at old

theorem arranged (hs : 0 < s) :
    Built (tiles (d:=d) (s:=s)) border univ :=
  by_rank _ _ number number_inj overlap (carry hs)

def faithful (color : Grid d s → Fin (len d s)) :=
  ∀ i, Set.InjOn color ↑(tiles i) ∧ (tiles i).image color = univ

theorem colors (hd : 0 < d) (hs : 0 < s) : ∃ c : Grid d s → Fin (len d s), faithful c :=
  coloring _ _ (by unfold len; omega) (tile_count hd) (arranged hs)

end
end WordBoxes
end

section
namespace BoxDigits
open Finset PairWitness SmallWitness WordBoxes
open scoped Classical
noncomputable section

variable {d s : ℕ}

lemma anchor (i : Fin d) (hs : 0 < s) :
    ∃ u : Fin s, u.val*(d-1) ≤ i.val*s ∧ i.val*s ≤ u.val*(d-1)+(d-1) := by
  let U := (range s).filter fun u => u*(d-1) ≤ i.val*s
  have live : U.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr hs,by simp⟩⟩
  obtain ⟨u,hu,last⟩ := exists_max_image U id live
  obtain ⟨lt,left⟩ := mem_filter.mp hu
  have lt := mem_range.mp lt
  refine ⟨⟨u,lt⟩,left,?_⟩
  change i.val*s ≤ u*(d-1)+(d-1)
  by_contra! bad
  have lt' : u+1 < s := by
    by_contra! no
    have le := Nat.mul_le_mul_right s (show i.val ≤ d-1 by omega)
    rw [mul_comm (d-1),show s*(d-1)=u*(d-1)+(d-1) by rw [show s=u+1 by omega,Nat.succ_mul]] at le
    omega
  have absurd : u+1 ≤ u := last (u+1) (mem_filter.mpr ⟨mem_range.mpr lt',by rw [Nat.succ_mul]; exact bad.le⟩)
  omega

def flipAt (a t : Fin s) : Fin s :=
  if h : t.val < a.val then t else ⟨s-1+a.val-t.val,by omega⟩

lemma reverse_twice (a : Fin s) : Function.Involutive (flipAt a) := by
  intro t
  apply Fin.ext
  by_cases h : t.val < a.val
  · simp [flipAt,h]
  have g : ¬s-1+a.val-t.val < a.val := by omega
  simp [flipAt,h,g]
  omega

lemma reverse_inj (a : Fin s) : Function.Injective (flipAt a) := (reverse_twice a).injective

def pivot (hs : 0 < s) (i : Fin d) := (anchor i hs).choose

lemma pivot_left (hs : 0 < s) (i : Fin d) :
    (pivot hs i).val*(d-1) ≤ i.val*s := (anchor i hs).choose_spec.1

lemma pivot_right (hs : 0 < s) (i : Fin d) :
    i.val*s ≤ (pivot hs i).val*(d-1)+(d-1) := (anchor i hs).choose_spec.2

theorem fits (hs : 0 < s) (i a : Fin d) (t u : Fin s)
    (eq : i.val*s + t.val = u.val*d + a.val) :
    (flipAt (pivot hs i) t).val < height u i := by
  let c := pivot hs i
  have left : c.val*(d-1) ≤ i.val*s := pivot_left hs i
  have right : i.val*s ≤ c.val*(d-1)+(d-1) := pivot_right hs i
  have hd : 0 < d := by omega
  have offset (b : ℕ) : b*(d-1)+b = b*d := by
    rw [← Nat.mul_succ,show (d-1).succ=d by omega]
  have lift (b : ℕ) (h : b*d ≤ i.val*s+t.val) : b ≤ u.val := by
    by_contra! bad
    have le := Nat.mul_le_mul_right d bad
    rw [Nat.succ_mul] at le
    omega
  change (flipAt c t).val < _
  by_cases side : t.val < c.val
  · have low : t.val ≤ u.val := by
      apply lift
      rw [← offset]
      exact Nat.add_le_add_right ((Nat.mul_le_mul_right _ side.le).trans left) _
    have e := offset u.val
    simp only [flipAt,dite_eq_left side,WordBoxes.height,len,spanAt,clip,Nat.succ_mul]
    omega
  have mid : c.val ≤ u.val := lift _ (by rw [← offset]; omega)
  have top : u.val ≤ t.val := by
    by_contra! bad
    have g := Nat.mul_le_mul_right d bad
    have h := Nat.mul_le_mul_right (d-1) (le_of_not_gt side)
    have b := offset t.val
    rw [Nat.succ_mul] at g
    omega
  have e := offset u.val
  simp only [flipAt,dite_eq_right side,WordBoxes.height,len,spanAt,clip,Nat.succ_mul]
  omega

end
end BoxDigits
end

section
namespace BoxDigits
open Finset PairWitness SmallWitness WordBoxes
open scoped Classical
noncomputable section

variable {s d : ℕ}

abbrev Slot (d s : ℕ) := Fin d × Fin (d+s)

lemma early_bound (v : Fin s) (a : Fin d) :
    v.val*d + a.val < d*s := by
  have h := Nat.mul_le_mul_right d (show v.val+1 ≤ s from v.isLt)
  rw [Nat.succ_mul,mul_comm s] at h
  omega

def blockOf (hs : 0 < s) (v : Fin s) (a : Fin d) : Fin d :=
  ⟨(v.val*d+a.val)/s,(Nat.div_lt_iff_lt_mul hs).mpr (early_bound v a)⟩

def localOf (hs : 0 < s) (v : Fin s) (a : Fin d) : Fin s :=
  ⟨(v.val*d+a.val) % s,Nat.mod_lt _ hs⟩

lemma quotient (hs : 0 < s) (v : Fin s) (a : Fin d) :
    (blockOf hs v a).val*s+(localOf hs v a).val = v.val*d+a.val := by
  rw [mul_comm]
  exact Nat.div_add_mod _ _

def uniqueSlot (hs : 0 < s) : Role d s → Fin d → Slot d s
  | .inl v, a =>
    let i := blockOf hs v a
    let j := flipAt (pivot hs i) (localOf hs v a)
    (i,⟨j.val,by omega⟩)
  | .inr i, a => (i,⟨s+a.val,by omega⟩)

lemma raw_inj (u v : Fin s) (a b : Fin d)
    (eq : u.val*d+a.val = v.val*d+b.val) : u = v ∧ a = b := by
  rcases lt_trichotomy u.val v.val with lt|same|gt
  · have h := Nat.mul_le_mul_right d (show u.val+1 ≤ v.val from lt)
    rw [Nat.succ_mul] at h; omega
  · have uv := Fin.ext same
    subst v; exact ⟨rfl,Fin.ext (by omega)⟩
  have h := Nat.mul_le_mul_right d (show v.val+1 ≤ u.val from gt)
  rw [Nat.succ_mul] at h; omega

lemma early_inj (hs : 0 < s) {u v : Fin s} {a b : Fin d}
    (eq : uniqueSlot hs (.inl u) a = uniqueSlot hs (.inl v) b) : u = v ∧ a = b := by
  have i : blockOf hs u a = blockOf hs v b := congrArg Prod.fst eq
  have t : flipAt (pivot hs (blockOf hs u a)) (localOf hs u a) =
      flipAt (pivot hs (blockOf hs v b)) (localOf hs v b) :=
    Fin.ext (congrArg (fun z : Slot d s => z.2.val) eq)
  rw [i] at t
  have e := reverse_inj _ t
  apply raw_inj
  rw [← quotient hs u a,← quotient hs v b,i,e]

theorem exclusive (hs : 0 < s) :
    Function.Injective (fun z : Role d s × Fin d => uniqueSlot hs z.1 z.2) := by
  rintro ⟨u|i,a⟩ ⟨v|j,b⟩ eq
  · obtain ⟨rfl,rfl⟩ := early_inj hs eq
    rfl
  · have h := congrArg (fun z : Slot d s => z.2.val) eq
    simp only [uniqueSlot] at h
    omega
  · have h := congrArg (fun z : Slot d s => z.2.val) eq
    simp only [uniqueSlot] at h
    omega
  have ij : i = j := congrArg Prod.fst eq
  have h := congrArg (fun z : Slot d s => z.2.val) eq
  simp only [uniqueSlot] at h
  have ab : a = b := Fin.ext (by omega)
  rw [ij,ab]

end
end BoxDigits
end

section
namespace BoxDigits
open Finset PairWitness SmallWitness WordBoxes
open scoped Classical
noncomputable section

variable {d s : ℕ}

def extra : Role d s → Fin d → ℕ
  | .inl u => WordBoxes.height u
  | .inr v => fun i => if i = v then d+s else 0

def area (v : Role d s) : Finset (Slot d s) := first (extra v) (d+s)
def occupied (hs : 0 < s) (v : Role d s) := univ.image (uniqueSlot hs v)
def spare (hs : 0 < s) (v : Role d s) := area v \ occupied hs v

@[simp] lemma at_area (v : Role d s) (z : Slot d s) :
    z ∈ area v ↔ z.2.val < extra v z.1 := mem_marks

lemma area_bound (hd : 0 < d) (v : Role d s) : (area v).card ≤ d+s := by
  rw [area,first_count]
  · rcases v with u|i
    · have eq : ∑ t : Fin d, extra (.inl u) t = len d s := height_total u hd
      rw [eq]; unfold len; omega
    simp [extra]
  intro i
  rcases v with u|j
  · exact (height_bound u i).trans (Nat.le_add_left _ _)
  simp only [extra]; split <;> omega

lemma is_read (hs : 0 < s) (v : Role d s) (a : Fin d) :
    uniqueSlot hs v a ∈ area v := by
  rcases v with u|i
  · rw [at_area]
    exact fits hs (blockOf hs u a) a (localOf hs u a) u (quotient hs u a)
  simp [uniqueSlot,extra]; omega

lemma unique_in (hs : 0 < s) (v : Role d s) : Function.Injective (uniqueSlot hs v) := by
  intro a b eq
  exact congrArg Prod.snd (exclusive hs (d:=d) (a₁:=(v,a)) (a₂:=(v,b)) eq)

lemma fixed_size (hs : 0 < s) (v : Role d s) : (occupied hs v).card = d := by
  rw [occupied,card_image_of_injective _ (unique_in hs v),card_fin]

theorem spare_bound (hd : 0 < d) (hs : 0 < s) (v : Role d s) :
    (spare hs v).card ≤ s := by
  have sub : occupied hs v ⊆ area v := by
    intro z hz
    obtain ⟨a,_,rfl⟩ := mem_image.mp hz
    exact is_read hs v a
  rw [spare,card_sdiff_of_subset sub,fixed_size]
  have le := area_bound hd v
  omega

lemma aligned (v : Role d s) (i : Fin d) (j : ℕ) (hj : j < len d s) :
    j < extra v i ↔ j < lengths v i := by
  rcases v with u|t
  · rfl
  have le : j < d+s := by unfold len at hj; omega
  by_cases h : i = t <;> simp [extra,lengths,h,hj,le]

end
end BoxDigits
end

section
namespace WordBoxes
open Finset PairWitness SmallWitness
open scoped Classical
noncomputable section

variable {d s : ℕ} {B V : Type*} [Nonempty B]

abbrev Word (d s : ℕ) (B : Type*) := Fin (len d s) → B
abbrev Point (d s : ℕ) (B : Type*) := Grid d s → B
abbrev Color (d s : ℕ) := Grid d s → Fin (len d s)

variable {c : Color d s}

def wordAt (c : Color d s) (y : Point d s B) (v : Role d s) : Word d s B :=
  Function.extend (fun z : ↥(tiles v) => c z.val)
    (fun z => y z.val) (fun _ => Classical.choice inferInstance)

lemma at_tile (good : faithful c) (y : Point d s B) {v : Role d s}
    {z : Grid d s} (hz : z ∈ tiles v) : wordAt c y v (c z) = y z := by
  have inj : Function.Injective (fun t : ↥(tiles v) => c t.val) :=
    fun x x' eq => Subtype.ext ((good v).1 x.property x'.property eq)
  exact inj.extend_apply (fun t => y t.val) (fun _ => Classical.choice inferInstance) ⟨z,hz⟩

lemma cell (good : faithful c) (y : Point d s B) (v : Role d s) (x : Word d s B) :
    wordAt c y v = x ↔ ∀ z ∈ tiles v, y z = x (c z) := by
  constructor
  · rintro rfl z hz
    exact (at_tile good y hz).symm
  intro eq
  funext k
  obtain ⟨z,hz,rfl⟩ := mem_image.mp (show k ∈ (tiles v).image c from
    (good v).2.symm ▸ mem_univ k)
  exact (at_tile good y hz).trans (eq z hz)

variable [Fintype B]

def threshold (d s b : ℕ) := (d+s-1)*((d+s)*b^s)

theorem inject_roles (hd : 0 < d) (hs : 0 < s) (good : faithful c)
    (read : V → Word d s B) (S : Finset V) (big : threshold d s (Fintype.card B) < S.card) :
    ∃ (f : Role d s → V) (y : Point d s B), Function.Injective f ∧
      (∀ v, f v ∈ S) ∧ ∀ v, wordAt c y v = read (f v) := by
  unfold threshold at big
  rw [← role_count (d:=d) (s:=s)] at big
  obtain ⟨f,y,inj,ok,fit⟩ := matching border (fun x z => read x (c z)) tiles (width hd) (arranged hs) big
  exact ⟨f,y,inj,ok,fun v => (cell good y v _).mpr (fit v)⟩

end
end WordBoxes
end

section
namespace BoxDigits
open Finset PairWitness SmallWitness WordBoxes
open scoped Classical
noncomputable section

variable {d s : ℕ} {K B : Type*}
variable (hd : 0 < d) (hs : 0 < s)

abbrev Aux (d : ℕ) (K : Type*) := Fin d → K
abbrev Tail (s : ℕ) (K : Type*) := Fin s → K
abbrev Field (d s : ℕ) (K : Type*) := Slot d s → K

def value (g : Field d s K) (v : Role d s) : Aux d K := g ∘ uniqueSlot hs v

def indexOf (v : Role d s) : ↥(spare hs v) ↪ Fin s :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_coe,Fintype.card_fin]; exact spare_bound hd hs v))

variable [Nonempty K]

def label (g : Field d s K) (v : Role d s) : Tail s K :=
  Function.extend (indexOf hd hs v) (fun z => g z.val) (fun _ => Classical.choice inferInstance)

lemma read_spare (g : Field d s K) {v : Role d s} {z : Slot d s} (hz : z ∈ spare hs v) :
    label hd hs g v (indexOf hd hs v ⟨z,hz⟩) = g z :=
  (indexOf hd hs v).injective.extend_apply (fun w => g w.val) (fun _ => Classical.choice inferInstance) ⟨z,hz⟩

lemma same_area (g f : Field d s K) (v : Role d s) :
    (value hs g v = value hs f v ∧ label hd hs g v = label hd hs f v) ↔
      ∀ z ∈ area v, g z = f z := by
  constructor
  · rintro ⟨valEq,labEq⟩ z hz
    by_cases own : z ∈ occupied hs v
    · obtain ⟨a,_,rfl⟩ := mem_image.mp own
      exact congrFun valEq a
    have spare' : z ∈ spare hs v := mem_sdiff.mpr ⟨hz,own⟩
    rw [← read_spare hd hs g spare',← read_spare hd hs f spare',labEq]
  intro eq
  constructor
  · funext a
    exact eq _ (is_read hs v a)
  have arg : (fun z : ↥(spare hs v) => g z.val) = (fun z => f z.val) :=
    funext fun z => eq _ (mem_sdiff.mp z.property).1
  unfold label
  rw [arg]

theorem all_values (f : Role d s → Aux d K) :
    ∃ g : Field d s K, ∀ v, value hs g v = f v := by
  let view (t : Role d s × Fin d) := uniqueSlot hs t.1 t.2
  let src (t : Role d s × Fin d) := f t.1 t.2
  let deflt : Slot d s → K := fun _ => Classical.choice inferInstance
  refine ⟨Function.extend view src deflt,fun v => ?_⟩
  funext a
  exact (exclusive hs).extend_apply src deflt (v,a)

end
end BoxDigits
end
