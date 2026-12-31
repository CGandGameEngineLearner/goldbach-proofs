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
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Basic.Real.Basic

section
namespace PairWitness
open Finset
noncomputable section
variable {l c r : ℕ} {X U : Type*}

abbrev Grid (l : ℕ) := Fin l × Fin (2*l^4)
abbrev Line (l : ℕ) := Fin (l^3) × Fin (l^4)

lemma card_grid (l : ℕ) : Fintype.card (Grid l) = 2*l^5 := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  ring

lemma card_line (l : ℕ) : Fintype.card (Line l) = l^7 := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,← pow_add]

def atLine (a : Line l) (i : Fin l) : Grid l :=
  (i,⟨a.1.val*i.val+a.2.val,by
    have b : a.1.val*i.val ≤ l^4 :=
      (Nat.mul_le_mul a.1.isLt.le i.isLt.le).trans (by rw [← pow_succ])
    have t := a.2.isLt
    omega⟩)

lemma determine (a b : Line l) {i j : Fin l} (ne : i ≠ j)
    (p : atLine a i = atLine b i) (q : atLine a j = atLine b j) : a = b := by
  have hp : a.1.val*i.val+a.2.val = b.1.val*i.val+b.2.val :=
    congrArg (fun u => u.2.val) p
  have hq : a.1.val*j.val+a.2.val = b.1.val*j.val+b.2.val :=
    congrArg (fun u => u.2.val) q
  have ha : a.1.val = b.1.val := by
    have e : i.val ≠ j.val := fun x => ne (Fin.ext x)
    rcases lt_or_gt_of_ne e with lt|gt
    · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le lt.le
      apply Nat.mul_right_cancel (show 0 < d by omega)
      rw [hd,mul_add,mul_add] at hq
      omega
    · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le gt.le
      apply Nat.mul_right_cancel (show 0 < d by omega)
      rw [hd,mul_add,mul_add] at hp
      omega
  rw [ha] at hp
  exact Prod.ext (Fin.ext ha) (Fin.ext (Nat.add_left_cancel hp))

def through (p q : Grid l) (a : Line l) : Prop :=
  p.1 ≠ q.1 ∧ atLine a p.1 = p ∧ atLine a q.1 = q

def lookup (V : Finset X) (e : ↥V ↪ Line l × Fin c) (p q : Grid l) : Finset X := by
  classical
  exact (univ.filter fun x : ↥V => through p q (e x).1).image Subtype.val

lemma lookup_spec (V : Finset X) (e : ↥V ↪ Line l × Fin c) (x : ↥V) (p q : Grid l)
    (h : through p q (e x).1) : x.val ∈ lookup V e p q := by
  classical
  exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

lemma lookup_bound (V : Finset X) (e : ↥V ↪ Line l × Fin c) (p q : Grid l) :
    (lookup V e p q).card ≤ c := by
  classical
  unfold lookup
  apply card_image_le.trans
  apply le_trans _ (card_fin c).le
  apply card_le_card_of_injOn (fun x : ↥V => (e x).2) (fun _ _ => mem_univ _)
  intro x hx y hy eq
  obtain ⟨ne,px,qx⟩ := (mem_filter.mp hx).2
  obtain ⟨_,py,qy⟩ := (mem_filter.mp hy).2
  exact e.injective (Prod.ext (determine _ _ ne (px.trans py.symm) (qx.trans qy.symm)) eq)

lemma lookup_same (V : Finset X) (e : ↥V ↪ Line l × Fin c) (p : Grid l) :
    lookup V e p p = ∅ := by
  classical
  simp [lookup,through]

theorem lookup_all (V : Finset X) (e : ↥V ↪ Line l × Fin c)
    (prev : U → Fin r) (f : U → Grid l) (allowed : U → Prop)
    (short : r < l) (full : ∀ w : Grid l, ∃ u, allowed u ∧ f u = w) :
    ∀ x ∈ V, ∃ u v, allowed u ∧ allowed v ∧ prev u = prev v ∧
      x ∈ lookup V e (f u) (f v) := by
  intro x hx
  let a := (e ⟨x,hx⟩).1
  choose u ok eq using fun i => full (atLine a i)
  obtain ⟨i,j,ne,same⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i => prev (u i))
    (by simpa only [Fintype.card_fin] using short)
  refine ⟨u i,u j,ok i,ok j,same,?_⟩
  rw [eq i,eq j]
  exact lookup_spec V e ⟨x,hx⟩ _ _ ⟨ne,rfl,rfl⟩

end
end PairWitness
end

section
namespace PairWitness
open Finset
noncomputable section
variable {r c k s : ℕ} {X U : Type*}

def Recovers {l : ℕ} (prev : U → Fin r) (table : U → U → Finset X)
    (f : U → Grid l) (V : Finset X) : Prop :=
  ∀ A : U → Prop, (∀ w, ∃ u, A u ∧ f u = w) →
    ∀ x ∈ V, ∃ u v, A u ∧ A v ∧ prev u = prev v ∧ x ∈ table u v

lemma byRoute (l : ℕ → ℕ) (f : ∀ j, U → Grid (l j)) (V : ℕ → Finset X)
    (width : ∀ j, (V j).card ≤ (l j)^7*c)
    (rapid : ∀ j, l j * (2*(l j)^5) ≤ l (j+s))
    (steps j : ℕ) (prev : U → Fin r) (short : r < l j) :
    ∃ table : U → U → Finset X, (∀ u v, (table u v).card ≤ c) ∧
      ∀ i < steps, Recovers prev table (f (j+s*i)) (V (j+s*i)) := by
  classical
  induction steps generalizing j r with
  | zero => exact ⟨fun _ _ => ∅,fun _ _ => by simp,fun _ h => by omega⟩
  | succ steps ih =>
    let H := Fin r × Grid (l j)
    let enc := Fintype.equivFin H
    let push : U → Fin (Fintype.card H) := fun u => enc (prev u,f j u)
    have short' : Fintype.card H < l (j+s) := by
      rw [Fintype.card_prod,Fintype.card_fin,card_grid]
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right short
        (Nat.mul_pos (by decide) (Nat.pow_pos (show 0 < l j by omega)))) (rapid j)
    obtain ⟨T,bd,all⟩ := ih (j+s) push short'
    have room : Fintype.card ↥(V j) ≤ Fintype.card (Line (l j) × Fin c) := by
      rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin,card_line]
      exact width j
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le room
    let L (u v : U) := if f j u = f j v then T u v else lookup (V j) e (f j u) (f j v)
    refine ⟨L,fun u v => ?_,?_⟩
    · unfold L
      split
      · exact bd u v
      · exact lookup_bound _ _ _ _
    intro i hi
    cases i with
    | zero =>
      rw [mul_zero,add_zero]
      intro A ha x hx
      obtain ⟨u,v,hu,hv,eq,h⟩ := lookup_all _ e prev (f j) A short ha x hx
      refine ⟨u,v,hu,hv,eq,?_⟩
      unfold L
      split
      · rename_i same
        rw [same,lookup_same] at h
        exact False.elim (notMem_empty _ h)
      · exact h
    | succ i =>
      rw [show j+s*(i+1)=j+s+s*i by ring]
      intro A ha x hx
      obtain ⟨u,v,hu,hv,eq,h⟩ := all i (by omega) A ha x hx
      have both : (prev u,f j u) = (prev v,f j v) := enc.injective eq
      refine ⟨u,v,hu,hv,congrArg Prod.fst both,?_⟩
      simpa only [L,ite_eq_left (show f j u = f j v from congrArg Prod.snd both)] using h

theorem assemble (l : ℕ → ℕ) (f : ∀ j, (X × Fin k) → Grid (l j)) (V : ℕ → Finset X)
    (width : ∀ j, (V j).card ≤ (l j)^7*c) (large : ∀ j, 1 < l j)
    (routes : 0 < s) (rapid : ∀ j, l j * (2*(l j)^5) ≤ l (j+s)) (stop : ℕ) :
    ∃ L : X → X → Finset X, (∀ x y, (L x y).card ≤ s*(k*k)*c) ∧
      ∀ j < stop, ∀ B : Finset X, (∀ w, ∃ p, p.1 ∈ B ∧ f j p = w) →
        ∀ z ∈ V j, ∃ x ∈ B, ∃ y ∈ B, z ∈ L x y := by
  classical
  choose tab small use using fun a : Fin s =>
    byRoute l f V width rapid stop a.val (fun _ => (0 : Fin 1)) (large a.val)
  let I := Fin s × Fin k × Fin k
  let cell (x y : X) (a : I) := tab a.1 (x,a.2.1) (y,a.2.2)
  refine ⟨fun x y => univ.biUnion (cell x y),fun x y => ?_,?_⟩
  · apply (card_biUnion_le_card_mul _ _ c (fun a _ => small a.1 _ _)).trans
    simp [I]
  intro j hj B full z hz
  let a : Fin s := ⟨j % s,Nat.mod_lt _ routes⟩
  have h := use a (j/s) (lt_of_le_of_lt (Nat.div_le_self _ _) hj)
  have eq : a.val+s*(j/s)=j := Nat.mod_add_div _ _
  rw [eq] at h
  obtain ⟨p,q,hp,hq,_,hit⟩ := h (fun u => u.1 ∈ B) full z hz
  exact ⟨p.1,hp,q.1,hq,mem_biUnion.mpr ⟨(a,p.2,q.2),mem_univ _,hit⟩⟩

end
end PairWitness
end

section
namespace SignaturePool
open Finset

lemma ratio_lower {w n k : ℕ} (hw : 1 ≤ w) (le : w*k ≤ n) : w^k ≤ n.choose k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ] at le
    cases n with
    | zero => omega
    | succ n =>
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
      rw [← Nat.add_one_mul_choose_eq,pow_succ,mul_assoc,mul_comm (w^k)]
      exact Nat.mul_le_mul (by rw [Nat.mul_succ]; exact le) (ih (by omega))

private lemma gap (x m : ℕ) :
    (x+1)^(m+1) ≤ (x+1)*x^m+m*(x+1)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      _ = x*(x+1)^(m+1)+(x+1)^(m+1) := by rw [pow_succ _ (m+1)]; ring
      _ ≤ x*((x+1)*x^m+m*(x+1)^m)+(x+1)^(m+1) := by gcongr
      _ = (x+1)*x^(m+1)+(m+1)*(x+1)^(m+1)-m*(x+1)^m := by
        apply Eq.symm
        apply Nat.sub_eq_of_eq_add
        ring
      _ ≤ _ := Nat.sub_le _ _

lemma factor_two (d : ℕ) : (2*d+1)^d ≤ 2*(2*d)^d := by
  have l := gap (2*d) d
  rw [pow_succ] at l
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos d)
  change (d+1)*_ ≤ (d+1)*_
  nlinarith only [l,Nat.zero_le ((2*d)^d)]

lemma ratio_upper {d n r : ℕ} (hd : 0 < d) (le : n ≤ d*r) :
    n.choose r ≤ (4*d)^r := by
  refine (Nat.choose_le_choose r le).trans ?_
  have lo : r ≤ d*r := by nlinarith
  have term : (2*d)^(d*r-r)*(d*r).choose r ≤ (1+2*d)^(d*r) := by
    rw [add_pow]
    have h := single_le_sum (s := range (d*r+1))
      (f := fun m => (1:ℕ)^m*(2*d)^(d*r-m)*↑((d*r).choose m))
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le lo))
    simpa only [one_pow,one_mul,Nat.cast_id] using h
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := d*r-r) (show 0 < 2*d by omega))
  apply term.trans
  rw [add_comm 1,pow_mul]
  apply (Nat.pow_le_pow_left (factor_two d) r).trans
  rw [mul_pow,← pow_mul,show 4*d = 2*(2*d) by ring,mul_pow 2 (2*d) r,
    ← mul_assoc, mul_comm ((2*d)^(d*r-r)) (2^r),mul_assoc,
    ← pow_add,Nat.sub_add_cancel lo]

end SignaturePool
end

section
namespace PairWitness

def height : ℕ → ℕ
  | 0 => 1
  | j+1 => height j + (height j+15)/16

def side (j : ℕ) := 2^height j
def trials (l : ℕ) := 2*l^6
def blocks (D h : ℕ) := 256*D*(h+1)
def budget (D j : ℕ) := 32 * trials (side j) * blocks D (height j)
def cells (D : ℕ) := 2^22*D

lemma height_ge (j : ℕ) : j+1 ≤ height j := by
  induction j with
  | zero => simp [height]
  | succ j ih => rw [height]; omega

lemma side_gt (j : ℕ) : 1 < side j :=
  Nat.one_lt_two_pow (by have := height_ge j; omega)

lemma trials_pos (j : ℕ) : 0 < trials (side j) :=
  Nat.mul_pos (by decide) (Nat.pow_pos (lt_trans (by decide) (side_gt j)))

lemma height_step (i j : ℕ) :
    16*height j+i*height j ≤ 16*height (j+i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.succ_mul i,Nat.add_succ j i]
    change _ ≤ 16*(height (j+i)+(height (j+i)+15)/16)
    omega

lemma side_rapid (j : ℕ) : side j * (2*side j^5) ≤ side (j+64) := by
  have u (i : ℕ) : 2*height i ≤ height (i+16) := by
    have := height_step 16 i
    omega
  unfold side
  rw [← pow_mul,← mul_assoc,← pow_succ,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have a := u j
  have b := u (j+16)
  have c := u (j+32)
  have d := u (j+48)
  change 2*height (j+16) ≤ height (j+32) at b
  change 2*height (j+32) ≤ height (j+48) at c
  change 2*height (j+48) ≤ height (j+64) at d
  have := height_ge j
  omega

lemma budget_zero (D : ℕ) : budget D 0 ≤ cells D := by
  simp only [budget,blocks,trials,side,height,cells]
  omega

private lemma pay_log (h : ℕ) : h+(h+15)/16+1 ≤ 2^(h/2+2) := by
  rw [pow_add]
  have := Nat.lt_two_pow_self (n:=h/2)
  omega

lemma budget_next (D j : ℕ) : budget D (j+1) ≤ (side j)^7*cells D := by
  let h := height j
  have grow : height (j+1)=h+(h+15)/16 := rfl
  calc
    _ = 2^14*D*((2^height (j+1))^6)*(height (j+1)+1) := by
      unfold budget blocks trials side
      ring
    _ ≤ 2^14*D*((2^height (j+1))^6)*2^(h/2+2) :=
      Nat.mul_le_mul_left _ (by rw [grow]; exact pay_log h)
    _ = 2^(14+height (j+1)*6+(h/2+2))*D := by rw [pow_add 2 (14+height (j+1)*6),pow_add _ 14,pow_mul]; ring
    _ ≤ 2^(h*7+22)*D := by
      apply Nat.mul_le_mul_right
      apply Nat.pow_le_pow_right (by decide)
      omega
    _ = _ := by rw [pow_add,pow_mul]; unfold cells side h; ring

lemma traces_small (D h : ℕ) (hd : 0 < D) :
    let l := 2^h
    let m := 32*trials l*blocks D h
    2*(2*m+D).choose D < 2^(blocks D h/4) := by
  dsimp only
  let a := 2^16*(2^h)^6*(h+1)
  have ha : 0 < a := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos
    (Nat.pow_pos (by decide)))) (Nat.succ_pos _)
  have big : 2*(32*trials (2^h)*blocks D h)+D ≤ a*D := by
    unfold trials blocks a
    have z : 1 ≤ (2^h)^6*(h+1) := Nat.mul_pos (Nat.pow_pos (Nat.pow_pos (by decide)))
      (Nat.succ_pos _)
    nlinarith only [Nat.mul_le_mul_right D z]
  have base : 4*a ≤ 2^(18+7*h) := by
    calc
      _ = 2^18*(2^h)^6*(h+1) := by unfold a; ring
      _ ≤ 2^18*(2^h)^6*2^h := Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n:=h))
      _ = _ := by rw [← pow_mul,← pow_add,← pow_add]; congr 1; omega
  apply lt_of_le_of_lt (Nat.mul_le_mul_left 2 ((SignaturePool.ratio_upper ha big).trans
    (Nat.pow_le_pow_left base D)))
  rw [← pow_mul, mul_comm,← pow_succ]
  apply Nat.pow_lt_pow_right (by decide)
  unfold blocks
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
  nlinarith only [hd,Nat.zero_le (h*D)]

lemma dual_small (e l : ℕ) (hl : 1 < l) :
    2*(trials l+1)^e < l^(8*(e+1)) := by
  have p : 4 ≤ l^2 := Nat.pow_le_pow_left (show 2 ≤ l from hl) 2
  have q : 1 ≤ l^6 := Nat.pow_pos (show 0 < l by omega)
  have z : trials l+1 ≤ l^8 := by
    rw [show 8=6+2 by rfl,pow_add]
    unfold trials
    nlinarith only [q,Nat.mul_le_mul_left (l^6) p]
  rw [pow_mul,pow_succ,mul_comm (2:ℕ)]
  apply Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_left z _)
  · exact lt_of_lt_of_le (show 2 < 2^8 by decide) (Nat.pow_le_pow_left hl _)
  · exact Nat.pow_pos (Nat.pow_pos (show 0 < l by omega))

end PairWitness
end

section
namespace PairWitness
open Finset
noncomputable section
variable {X I : Type*} {D k : ℕ}

def Meets (V E : Finset X) : Prop := ∃ x ∈ V, x ∈ E

def Renders (E : I → Finset X) (j k : ℕ) : Prop :=
  ∃ f : X × Fin k → Grid (side j), ∀ B : Finset X, (∀ i, Meets B (E i)) →
    ∀ w, ∃ p, p.1 ∈ B ∧ f p = w

def Split (E : I → Finset X) (D k j : ℕ) : Prop :=
  (∃ V : Finset X, V.card ≤ budget D j ∧ ∀ i, Meets V (E i)) ∨ Renders E j k

def fires (R : Finset X) (L : X → X → Finset X) (B : Finset X) : Finset X := by
  classical
  exact R ∪ B.biUnion fun x => B.biUnion (L x)

lemma header {x : X} {R : Finset X} (L : X → X → Finset X) (B : Finset X) (hx : x ∈ R) :
    x ∈ fires R L B := by
  classical
  exact mem_union_left _ hx

lemma emit {z : X} (R : Finset X) {L : X → X → Finset X} {B : Finset X}
    (out : ∃ x ∈ B, ∃ y ∈ B, z ∈ L x y) : z ∈ fires R L B := by
  classical
  obtain ⟨x,hx,y,hy,h⟩ := out
  exact mem_union_right _ (mem_biUnion.mpr ⟨x,hx,mem_biUnion.mpr ⟨y,hy,h⟩⟩)

lemma fires_bound {c a : ℕ} {R : Finset X} {L : X → X → Finset X}
    (small : R.card ≤ a) (size : ∀ x y, (L x y).card ≤ c) (B : Finset X) :
    (fires R L B).card ≤ a + B.card*(B.card*c) := by
  classical
  apply (card_union_le _ _).trans
  exact Nat.add_le_add small (card_biUnion_le_card_mul _ _ _ fun x _ =>
    card_biUnion_le_card_mul _ _ _ fun y _ => size x y)

variable [LinearOrder I] (E : I → Finset X)

def Early (D j : ℕ) (i : I) : Prop :=
  ∃ V : Finset X, V.card ≤ budget D j ∧ ∀ a < i, Meets V (E a)

def Before (B : Finset X) (i : I) : Prop := ∀ a < i, Meets B (E a)

def Detects (R : Finset X) (L : X → X → Finset X) : Prop :=
  ∀ B i, Before E B i → Meets (fires R L B) (E i)

variable [Fintype I]

private lemma header_exists (inh : ∀ i, (E i).Nonempty) (D j : ℕ) :
    ∃ V : Finset X, V.card ≤ budget D j + 1 ∧ ∀ i, Early E D j i → Meets V (E i) := by
  classical
  let A := univ.filter (Early E D j)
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

private lemma trigger (j : ℕ)
    (dich : ∀ A : Finset I, Split (fun i : ↥A => E i) D k j) :
    ∃ f : X × Fin k → Grid (side j), ∀ B i, Before E B i → ¬Early E D j i →
      ∀ w, ∃ p, p.1 ∈ B ∧ f p = w := by
  classical
  let P := univ.filter fun i => ¬Early E D j i
  by_cases h : P.Nonempty
  · let a := P.min' h
    let A := univ.filter fun i => i < a
    rcases dich A with ⟨V,bd,good⟩|⟨f,ok⟩
    · have bad : ¬Early E D j a := (mem_filter.mp (P.min'_mem h)).2
      exact (bad ⟨V,bd,fun i hi => good ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩⟩).elim
    · refine ⟨f,?_⟩
      intro B i before late
      have le : a ≤ i := min'_le P i (mem_filter.mpr ⟨mem_univ _,late⟩)
      exact ok B fun p => before p.val (lt_of_lt_of_le (mem_filter.mp p.property).2 le)
  · have pos : 0 < side j := lt_trans (by decide) (side_gt j)
    let w : Grid (side j) := (⟨0,pos⟩,⟨0,Nat.mul_pos (by decide) (Nat.pow_pos pos)⟩)
    exact ⟨fun _ => w,fun _ i _ late => (h ⟨i,mem_filter.mpr ⟨mem_univ _,late⟩⟩).elim⟩

lemma last_budget (D j : ℕ) (hd : 0 < D) : j ≤ budget D j := by
  have z := height_ge j
  have w : j ≤ height j+1 := by omega
  apply w.trans
  unfold budget blocks
  rw [← mul_assoc]
  exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos (by decide) (trials_pos j))
    (Nat.mul_pos (by decide) hd))

theorem via_splits [Fintype X] (hd : 0 < D) (inh : ∀ i, (E i).Nonempty)
    (dich : ∀ j (A : Finset I), Split (fun i : ↥A => E i) D k j) :
    ∃ (R : Finset X) (L : X → X → Finset X), (R.card ≤ cells D + 1) ∧
      (∀ x y, (L x y).card ≤ 64*(k*k)*(cells D+1)) ∧ Detects E R L := by
  classical
  choose V small meets using header_exists E inh D
  choose f ready using fun j => trigger E j (dich j)
  have room (j : ℕ) : (V (j+1)).card ≤ side j^7*(cells D+1) := by
    rw [Nat.mul_succ]
    exact (small _).trans (Nat.add_le_add (budget_next D j)
      (Nat.pow_pos (lt_trans (by decide) (side_gt j))))
  let N := Fintype.card X
  obtain ⟨L,size,use⟩ := assemble side f (fun j => V (j+1)) room side_gt (by decide)
    side_rapid N
  refine ⟨V 0,L,(small 0).trans (Nat.add_le_add_right (budget_zero D) _),size,?_⟩
  intro B i before
  have finish (j : ℕ) (bound : j ≤ N) (early : Early E D j i) :
      Meets (fires (V 0) L B) (E i) := by
    induction j with
    | zero =>
      obtain ⟨x,hx,ex⟩ := meets 0 i early
      exact ⟨x,header L B hx,ex⟩
    | succ j ih =>
      by_cases h : Early E D j i
      · exact ih (by omega) h
      obtain ⟨x,hx,ex⟩ := meets (j+1) i early
      exact ⟨x,emit _ (use j bound B (ready j B i before h) x hx),ex⟩
  apply finish N le_rfl
  refine ⟨univ,by rw [card_univ]; exact last_budget _ _ hd,?_⟩
  intro a _
  obtain ⟨x,hx⟩ := inh a
  exact ⟨x,mem_univ _,hx⟩

end
end PairWitness
end

section
namespace PairWitness
open Finset
open scoped Classical
noncomputable section
variable {X I Y J : Type*} {d e : ℕ}

def marks [Fintype Y] (p : Y → Prop) : Finset Y := by
  classical
  exact univ.filter p

@[simp] lemma mem_marks [Fintype Y] {p : Y → Prop} {y : Y} : y ∈ marks p ↔ p y := by
  classical
  simp [marks]

def traces [Fintype I] [Fintype Y] (R : I → X → Prop) (g : Y → X) : Finset (Finset Y) := by
  classical
  exact univ.image (fun i => marks fun y => R i (g y))

lemma mem_traces [Fintype I] [Fintype Y] {R : I → X → Prop} {g : Y → X} {S : Finset Y} :
    S ∈ traces R g ↔ ∃ i, (marks fun y => R i (g y)) = S := by
  classical
  simp [traces]

def dim [Fintype I] [Fintype X] (R : I → X → Prop) : ℕ := by
  classical
  exact (traces R id).vcDim

theorem dim_pull [Fintype I] [Fintype X] [Fintype J] [Fintype Y]
    (R : I → X → Prop) (f : J → I) (g : Y → X) :
    dim (fun j y => R (f j) (g y)) ≤ dim R := by
  classical
  unfold dim vcDim
  apply Finset.sup_le_iff.mpr
  intro S hs
  have sh := mem_shatterer.mp hs
  have inj : Set.InjOn g ↑S := by
    intro x hx y hy eq
    obtain ⟨A,ha,inside⟩ := sh.exists_inter_eq_singleton hx
    obtain ⟨j,rfl⟩ := mem_traces.mp ha
    simp only [id_eq] at inside
    have hxy : x ∈ S ∩ (marks fun z => R (f j) (g z)) := by rw [inside]; simp
    have rx : R (f j) (g x) := (mem_marks (p:=fun z => R (f j) (g z))).mp (mem_inter.mp hxy).2
    rw [eq] at rx
    have hyx : y ∈ S ∩ (marks fun z => R (f j) (g z)) := mem_inter.mpr ⟨hy,mem_marks.mpr rx⟩
    rw [inside] at hyx
    exact (mem_singleton.mp hyx).symm
  have orig : (traces R id).Shatters (S.image g) := by
    intro A ha
    obtain ⟨B,hb,cut⟩ := sh (filter_subset (fun y => g y ∈ A) S)
    obtain ⟨j,rfl⟩ := mem_traces.mp hb
    refine ⟨marks (R (f j)),mem_traces.mpr ⟨f j,rfl⟩,?_⟩
    have iff (y : Y) (hy : y ∈ S) : R (f j) (g y) ↔ g y ∈ A := by
      have h := congrArg (fun t => y ∈ t) cut
      simpa only [mem_inter,mem_filter,mem_marks,hy,true_and,id_eq,eq_iff_iff] using h
    ext x
    rw [mem_inter,mem_marks]
    constructor
    · rintro ⟨hx,h⟩
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact (iff y hy).mp h
    · intro hx
      refine ⟨ha hx,?_⟩
      obtain ⟨y,hy,rfl⟩ := mem_image.mp (ha hx)
      exact (iff y hy).mpr hx
  rw [← card_image_of_injOn inj]
  exact orig.card_le_vcDim

theorem asSlots (S : Finset X) (hs : S.card ≤ e) :
    ∃ f : Fin e → Option X, ∀ x, x ∈ S ↔ ∃ b, f b = some x := by
  classical
  obtain ⟨inj⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥S ≤ Fintype.card (Fin e) by simpa using hs)
  refine ⟨fun b => (Function.partialInv inj b).map Subtype.val,?_⟩
  intro x
  constructor
  · intro hx
    refine ⟨inj ⟨x,hx⟩,?_⟩
    simp only [Function.partialInv_left inj.injective, Option.map_some]
  · rintro ⟨b,hb⟩
    cases h : Function.partialInv inj b with
    | none => simp [h] at hb
    | some y =>
      have eq : y.val = x := by simpa [h] using hb
      exact eq ▸ y.property

lemma count_slots [Fintype X] (A : Finset (Finset X)) (he : ∀ S ∈ A, S.card ≤ e) :
    A.card ≤ (Fintype.card X + 1)^e := by
  classical
  choose f hf using fun S : ↥A => asSlots S.val (he _ S.property)
  have inj : Function.Injective f := by
    intro S T eq
    apply Subtype.ext
    ext x
    rw [hf S x,hf T x,eq]
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_option,Fintype.card_fin] using
    Fintype.card_le_of_injective f inj

lemma count_padded [Fintype X] (A : Finset (Finset X)) (hd : ∀ S ∈ A, S.card ≤ d) :
    A.card ≤ (Fintype.card X + d).choose d := by
  classical
  let f (S : ↥A) : {s : Finset (X ⊕ Fin d) // s.card = d} :=
    let b := Fin.castLEEmb (show d-S.val.card ≤ d from Nat.sub_le _ _)
    ⟨S.val.disjSum (univ.map b),by
      rw [card_disjSum,card_map,card_fin,Nat.add_sub_of_le (hd _ S.property)]⟩
  have inj : Function.Injective f := by
    intro S T eq
    exact Subtype.ext (disjSum_inj.mp (congrArg Subtype.val eq)).1
  simpa only [Fintype.card_coe,Fintype.card_finset_len,Fintype.card_sum,Fintype.card_fin] using
    Fintype.card_le_of_injective f inj

variable [Fintype I] [Fintype X] [Fintype Y] (R : I → X → Prop) (g : Y → X)

lemma shatter_size (S : Finset Y) (hs : S ∈ (traces R g).shatterer) :
    S.card ≤ dim R := by
  classical
  exact (mem_shatterer.mp hs).card_le_vcDim.trans (dim_pull R id g)

lemma padded_bound (hd : dim R ≤ d) :
    (traces R g).card ≤ (Fintype.card Y+d).choose d := by
  classical
  exact (card_le_card_shatterer _).trans (count_padded _ fun S hs =>
    (shatter_size R g S hs).trans hd)

lemma slots_bound (he : dim R ≤ e) :
    (traces R g).card ≤ (Fintype.card Y+1)^e := by
  classical
  exact (card_le_card_shatterer _).trans (count_slots _ fun S hs =>
    (shatter_size R g S hs).trans he)

end
end PairWitness
end

section
namespace PairWitness
open Finset
open scoped Classical
noncomputable section

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

def qty (P : A → Prop) : ℕ := (marks P).card

lemma qty_sum (P : A → Prop) : qty P = ∑ x, if P x then 1 else 0 := by
  unfold qty marks
  rw [card_filter]

lemma qty_congr {P Q : A → Prop} (h : ∀ a, P a ↔ Q a) : qty P = qty Q := by
  rw [show P = Q by funext a; exact propext (h a)]

lemma qty_mono {P Q : A → Prop} (h : ∀ a, P a → Q a) : qty P ≤ qty Q := by
  apply card_le_card
  intro a ha
  exact mem_marks.mpr (h a (mem_marks.mp ha))

lemma qty_le (P : A → Prop) : qty P ≤ Fintype.card A := card_le_univ _

lemma qty_not (P : A → Prop) : qty P + qty (fun a => ¬P a) = Fintype.card A := by
  rw [qty_sum,qty_sum,← sum_add_distrib]
  trans ∑ _ : A, (1:ℕ)
  · apply sum_congr rfl
    intro x _
    by_cases h : P x <;> simp [h]
  · simp

lemma qty_equiv (e : A ≃ B) (P : B → Prop) : qty (fun a => P (e a)) = qty P := by
  rw [qty_sum,qty_sum]
  exact Fintype.sum_equiv e _ _ fun _ => rfl

lemma qty_curry (P : A → B → Prop) : qty (fun t : A × B => P t.1 t.2) = ∑ a, qty (P a) := by
  simp only [qty_sum,Fintype.sum_prod_type]

lemma qty_swap (P : A → B → Prop) : ∑ a, qty (P a) = ∑ b, qty (fun a => P a b) := by
  simp only [qty_sum]
  exact sum_comm

omit [Fintype B] in
lemma qty_union {P : A → Prop} {T : Finset B} (Q : B → A → Prop)
    (h : ∀ a, P a → ∃ b ∈ T, Q b a) {n : ℕ} (bd : ∀ b ∈ T, qty (Q b) ≤ n) :
    qty P ≤ T.card*n := by
  apply le_trans _ (card_biUnion_le_card_mul T (fun b => marks (Q b)) n bd)
  apply card_le_card
  intro a ha
  obtain ⟨b,hb,ok⟩ := h a (mem_marks.mp ha)
  exact mem_biUnion.mpr ⟨b,hb,mem_marks.mpr ok⟩

lemma qty_small_coord [DecidableEq B] (P : A → Prop) (b : B) :
    Fintype.card A * qty (fun f : B → A => P (f b)) =
      qty P * Fintype.card (B → A) := by
  let perm : A × (B → A) → A × (B → A) :=
    fun q => (q.2 b,Function.update q.2 b q.1)
  have inv : Function.Involutive perm := by
    intro t
    simp [perm]
  have eq := qty_equiv (inv.toPerm perm) (fun t => P t.1)
  change qty (fun t : A × (B → A) => P (t.2 b)) = qty (fun t : A × (B → A) => P t.1) at eq
  rw [qty_curry (fun _ : A => fun f : B → A => P (f b)),
    qty_curry (fun a : A => fun _ : B → A => P a)] at eq
  rw [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at eq
  rw [eq,qty_swap (fun a : A => fun _ : B → A => P a),sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,mul_comm]

lemma qty_pins [DecidableEq A] {W : Finset (A × B)} {k : ℕ} (big : k ≤ W.card) [Nonempty B] :
    Fintype.card B^k * qty (fun f : A → B => ∀ p ∈ W, f p.1 = p.2) ≤ Fintype.card (A → B) := by
  let ok := marks (fun f : A → B => ∀ p ∈ W, f p.1 = p.2)
  by_cases h : ok.Nonempty
  · obtain ⟨f,hf⟩ := h
    have pin := mem_marks.mp hf
    let R := W.image Prod.fst
    have same : R.card = W.card := by
      apply card_image_of_injOn
      intro x hx y hy eq
      exact Prod.ext eq ((pin x hx).symm.trans ((congrArg f eq).trans (pin y hy)))
    let g : ↥ok → ({a : A // a ∉ R} → B) := fun t a => t.val a.val
    have inj : Function.Injective g := by
      intro u v eq
      apply Subtype.ext
      funext a
      by_cases ha : a ∈ R
      · obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
        exact ((mem_marks.mp u.property) p hp).trans ((mem_marks.mp v.property) p hp).symm
      · exact congrFun eq ⟨a,ha⟩
    have u := Fintype.card_le_of_injective g inj
    rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_subtype_compl (fun a => a ∈ R),
      Fintype.card_coe] at u
    change _ * ok.card ≤ _
    apply (Nat.mul_le_mul_left _ u).trans
    rw [← pow_add,Fintype.card_fun]
    apply Nat.pow_le_pow_right Fintype.card_pos
    have hR := card_le_univ R
    omega
  · change _ * ok.card ≤ _
    simp [not_nonempty_iff_eq_empty.mp h]

end
end PairWitness
end

section
namespace PairWitness
open Finset
open scoped Classical
noncomputable section

variable {A B C X I : Type*} {k t : ℕ}

def rowSwap [DecidableEq B] (b : B) (f : A → B) : Equiv.Perm (A × B) :=
  let u (p : A × B) := (p.1,Equiv.swap b (f p.1) p.2)
  Function.Involutive.toPerm u (by
    intro p
    simp [u,Equiv.swap_apply_self])

def shuffle [DecidableEq B] (b : B) (f : A → B) : Equiv.Perm (A × B → X) :=
  (rowSwap b f).arrowCongr (Equiv.refl _)

def join : ((A → X) × (A × C → X)) ≃ (A × Option C → X) where
  toFun p a := match a.2 with
    | none => p.1 a.1
    | some c => p.2 (a.1,c)
  invFun u := (fun x => u (x,none),fun x => u (x.1,some x.2))
  left_inv _ := rfl
  right_inv u := by
    funext p
    rcases p with ⟨a,_|c⟩ <;> rfl

variable [Fintype A] [Fintype B] [Fintype I] (R : I → X → Prop)

def Alone (b : B) (k : ℕ) (T : A × B → X) : Prop :=
  ∃ W ∈ traces R T, k ≤ W.card ∧ ∀ p ∈ W, p.2 = b

lemma moved [DecidableEq B] {b : B} {T : A × B → X} {f : A → B}
    (h : Alone R b k (shuffle b f T)) :
    ∃ W ∈ traces R T, k ≤ W.card ∧ ∀ p ∈ W, f p.1 = p.2 := by
  obtain ⟨S,hs,bd,one⟩ := h
  obtain ⟨i,hi⟩ := mem_traces.mp hs
  let W := marks fun p => R i (T p)
  have pin (p : A × B) (hp : p ∈ S) : rowSwap b f p ∈ W := by
    rw [← hi] at hp
    have hx := mem_marks.mp hp
    exact mem_marks.mpr hx
  refine ⟨W,mem_traces.mpr ⟨i,rfl⟩,bd.trans (card_le_card_of_injOn (rowSwap b f)
    pin (rowSwap b f).injective.injOn),?_⟩
  intro p hp
  have hs' : rowSwap b f p ∈ S := by
    rw [← hi]
    apply mem_marks.mpr
    change R i (T ((rowSwap b f).symm (rowSwap b f p)))
    rw [Equiv.symm_apply_apply]
    have hx := mem_marks.mp hp
    exact hx
  have u : Equiv.swap b (f p.1) p.2 = b := one _ hs'
  apply (Equiv.swap b (f p.1)).injective
  rw [u,Equiv.swap_apply_right]

variable [DecidableEq A] [DecidableEq B]

lemma isolated_few [Nonempty B] (b : B) (T : A × B → X)
    (few : (traces R T).card ≤ t) (gap : 2*t < Fintype.card B^k) :
    2*qty (fun f => Alone R b k (shuffle b f T)) < Fintype.card (A → B) := by
  let m := Fintype.card (A → B)
  let u := Fintype.card B^k
  have pos : 0 < u := Nat.pow_pos Fintype.card_pos
  let Q (W : Finset (A × B)) (f : A → B) := k ≤ W.card ∧ ∀ p ∈ W, f p.1 = p.2
  have small (W : Finset (A × B)) (_ : W ∈ traces R T) : qty (Q W) ≤ m/u := by
    by_cases hw : k ≤ W.card
    · apply (Nat.le_div_iff_mul_le pos).mpr
      rw [mul_comm]
      exact (Nat.mul_le_mul_left _ (qty_mono fun _ h => h.2)).trans (qty_pins hw)
    · simp [qty_sum,Q,hw]
  have cover := qty_union (P:=fun f => Alone R b k (shuffle b f T)) Q
    (fun _ h => moved R h) small
  apply lt_of_le_of_lt (Nat.mul_le_mul_left 2 cover)
  rw [← mul_assoc]
  have big : 2*(traces R T).card < u := lt_of_le_of_lt (Nat.mul_le_mul_left _ few) gap
  by_cases nz : 0 < m/u
  · exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right big nz) (Nat.mul_div_le m u)
  · rw [show m/u = 0 from Nat.eq_zero_of_not_pos nz,mul_zero]
    exact Fintype.card_pos

lemma isolated_half [Nonempty X] [Fintype X] [Nonempty B] (b : B)
    (few : ∀ T : A × B → X, (traces R T).card ≤ t) (gap : 2*t < Fintype.card B^k) :
    2*qty (@Alone A B X I _ _ _ R b k) < Fintype.card (A × B → X) := by
  let P (T : A × B → X) (f : A → B) := Alone R b k (shuffle b f T)
  have h := sum_lt_sum_of_nonempty (univ_nonempty (α:=A × B → X))
    (fun T _ => isolated_few R b T (few T) gap)
  change ∑ T, 2*qty (P T) < ∑ _ : A × B → X, Fintype.card (A → B) at h
  rw [← mul_sum,qty_swap P] at h
  have eq (f : A → B) : qty (fun T => P T f) = qty (Alone R b k) :=
    qty_equiv (shuffle b f) _
  simp only [eq,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at h
  rw [mul_left_comm,mul_comm (Fintype.card (A × B → X))] at h
  exact Nat.lt_of_mul_lt_mul_left h

theorem good_column [DecidableEq C] [Nonempty X] [Fintype X] [Fintype C] (b : Option C)
    (few : ∀ T : A × Option C → X, (traces R T).card ≤ t)
    (gap : 2*t < Fintype.card (Option C)^k) :
    ∃ a : A → X, 2*qty (fun z : A × C → X => Alone R b k (join (a,z))) <
      Fintype.card (A × C → X) := by
  have h := isolated_half R b few gap
  rw [← qty_equiv join,← Fintype.card_congr (join (A:=A) (X:=X) (C:=C)),
    Fintype.card_prod,qty_curry (fun a z => Alone R b k (join (a,z))),mul_sum] at h
  by_contra! bad
  apply h.not_ge
  have le := sum_le_sum (s:=univ) (fun a _ => bad a)
  simpa only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] using le

end
end PairWitness
end

section
namespace ProperList
open Finset

private lemma first_terms (x n : ℕ) : (x+n+1)*x^n ≤ (x+1)^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ x n,pow_succ (x+1) (n+1)]
    calc
      _ ≤ (x+(n+1)+1)*(x^n*x)+(n+1)*x^n := Nat.le_add_right _ _
      _ = (x+n+1)*x^n*(x+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ih

lemma miss_half {c : ℕ} (hc : 0 < c) : 2*(c-1)^c ≤ c^c := by
  cases c with
  | zero => omega
  | succ x =>
    rw [Nat.succ_sub_one,pow_succ x,mul_left_comm]
    calc
      _ = (x+x)*x^x := by ring
      _ ≤ (x+x+1)*x^x := Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ ≤ _ := first_terms x x

lemma miss_times {c a t : ℕ} (hc : 0 < c) (h : c*t ≤ a) :
    2^t*(c-1)^a ≤ c^a := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add,pow_add c,← mul_assoc,pow_mul,pow_mul c,← mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (miss_half hc) _)
    (Nat.pow_le_pow_left (Nat.sub_le _ _) _)

variable {V J I : Type*} [Fintype V] [Fintype J]

lemma count_avoiding [DecidableEq V] (R : Finset V) (j : J) (bad : Finset (V → J))
    (avoid : ∀ f ∈ bad, ∀ x ∈ R, f x ≠ j) :
    bad.card ≤ (Fintype.card J-1)^R.card *
      Fintype.card J^(Fintype.card V-R.card) := by
  classical
  let g : ↥bad → (↥R → {y : J // y ≠ j}) × ({x : V // x ∉ R} → J) :=
    fun f => (fun x => ⟨f.val x.val,avoid f.val f.property x.val x.property⟩,
      fun x => f.val x.val)
  have inj : Function.Injective g := by
    intro f h eq
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ R
    · exact congrArg (fun v => (v.1 (⟨x,hx⟩ : ↥R)).val) eq
    · exact congrArg (fun v => v.2 (⟨x,hx⟩ : {x : V // x ∉ R})) eq
  have u := Fintype.card_le_of_injective g inj
  have neq : Fintype.card {y : J // y ≠ j} = Fintype.card J-1 := by
    rw [Fintype.card_subtype_compl (fun y => y = j),Fintype.card_subtype_eq]
  rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,neq,
    Fintype.card_subtype_compl (fun x => x ∈ R),Fintype.card_coe] at u
  exact u

theorem simultaneous [Fintype I] [Nonempty J] (sets : I → Finset V)
    (t a : ℕ) (size : Fintype.card J*t ≤ a)
    (few : Fintype.card I*Fintype.card J < 2^t) :
    ∃ paint : V → J, ∀ i, a ≤ (sets i).card →
      ∀ j, ∃ x ∈ sets i, paint x = j := by
  classical
  let c := Fintype.card J
  let b := c^Fintype.card V
  have hc : 0 < c := Fintype.card_pos
  have hb : 0 < b := Nat.pow_pos hc
  let bad := fun q : I × J => (univ : Finset (V → J)).filter fun f =>
    a ≤ (sets q.1).card ∧ ∀ x ∈ sets q.1, f x ≠ q.2
  have small (q : I × J) (_ : q ∈ (univ : Finset (I × J))) :
      (bad q).card ≤ b/2^t := by
    apply (Nat.le_div_iff_mul_le (by exact Nat.pow_pos (by decide))).mpr
    rw [mul_comm]
    by_cases ne : (bad q).Nonempty
    · obtain ⟨f,hf⟩ := ne
      have lo := (mem_filter.mp hf).2.1
      have bd := count_avoiding (sets q.1) q.2 (bad q) (fun _ h => (mem_filter.mp h).2.2)
      let n := (sets q.1).card
      calc
        _ ≤ 2^t*((c-1)^n*c^(Fintype.card V-n)) := Nat.mul_le_mul_left _ bd
        _ = (2^t*(c-1)^n)*c^(Fintype.card V-n) := (mul_assoc _ _ _).symm
        _ ≤ c^n * c^(Fintype.card V-n) := Nat.mul_le_mul_right _ (miss_times hc (size.trans lo))
        _ = b := by rw [← pow_add,Nat.add_sub_of_le (card_le_univ _)]
    · rw [not_nonempty_iff_eq_empty.mp ne,card_empty,mul_zero]
      exact Nat.zero_le _
  have union : (univ.biUnion bad).card < (univ : Finset (V → J)).card := by
    apply lt_of_le_of_lt (card_biUnion_le_card_mul univ bad _ small)
    rw [card_univ,Fintype.card_prod,card_univ,Fintype.card_fun]
    apply Nat.lt_of_mul_lt_mul_right (a := 2^t)
    rw [mul_assoc]
    calc
      _ ≤ (Fintype.card I*c)*b := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
      _ < 2^t*b := Nat.mul_lt_mul_of_pos_right few hb
      _ = b*2^t := mul_comm _ _
  obtain ⟨f,_,good⟩ := exists_mem_notMem_of_card_lt_card union
  refine ⟨f,fun i hi j => ?_⟩
  by_contra! skip
  exact good (mem_biUnion.mpr ⟨(i,j),mem_univ _,mem_filter.mpr ⟨mem_univ _,hi,skip⟩⟩)

end ProperList
end

section
namespace PairWitness
open Finset
open scoped Classical
noncomputable section
variable {X A : Type*} [Fintype X] [Fintype A] [DecidableEq A] {c k : ℕ}

lemma rare [Nonempty X] (P : X → Prop)
    (light : 2*Fintype.card A*qty P ≤ Fintype.card X) :
    Fintype.card (A → X) ≤ 2 * qty (fun f : A → X => ∀ i, ¬P (f i)) := by
  let Q (i : A) (f : A → X) := P (f i)
  let good (f : A → X) := ∀ i, ¬P (f i)
  have cov : ∀ f, ¬good f → ∃ i ∈ univ, Q i f := by
    intro f h
    by_contra! hn
    exact h fun i => hn i (mem_univ _)
  let N := Fintype.card X
  let m := Fintype.card (A → X)
  have pos : 0 < N := Fintype.card_pos
  have h := qty_union Q cov (n:=qty P*m/N) (fun i _ => by
    rw [Nat.le_div_iff_mul_le pos,mul_comm]
    exact (qty_small_coord P i).le)
  rw [card_univ] at h
  have bd : 2*qty (fun f => ¬good f) ≤ m := by
    apply Nat.le_of_mul_le_mul_right _ pos
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h)).trans
    calc
      _ = 2*Fintype.card A*(N*(qty P*m/N)) := by ring
      _ ≤ 2*Fintype.card A*(qty P*m) := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
      _ ≤ m*N := by rw [← mul_assoc,mul_comm m]; exact Nat.mul_le_mul_right _ light
  have split := qty_not good
  change m ≤ 2*qty good
  change _ = m at split
  omega

lemma mult_trials (w : X → ℕ) :
    (∑ x, w x)^Fintype.card A = ∑ f : A → X, ∏ a, w (f a) := by
  simpa only [prod_const,card_univ] using
    (Fintype.prod_sum (κ:=fun _ : A => X) (fun _ x => w x))

private lemma tail_rescale {S U n : ℕ} (pos : 0 < c)
    (scale : c*S ≤ (c-1)*U) (count : c*(k+1) ≤ n) :
    2^(k+1)*S^n ≤ U^n := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=n) pos)
  rw [mul_left_comm,← mul_pow]
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left scale n)).trans
  rw [mul_pow,← mul_assoc]
  exact Nat.mul_le_mul_right _ (ProperList.miss_times pos count)

theorem frequent (P : X → Prop) (pos : 0 < c)
    (dense : 2*Fintype.card X ≤ c*qty P) (count : c*(k+1) ≤ Fintype.card A) :
    Fintype.card (A → X) ≤ 2*qty (fun f : A → X => k ≤ qty (fun i => P (f i))) := by
  let w (x : X) : ℕ := if P x then 1 else 2
  let U := Fintype.card X
  let M := Fintype.card A
  let S := ∑ x, w x
  have step : S + qty P = 2*U := by
    unfold S U
    rw [qty_sum,← sum_add_distrib]
    have one : ∀ x, w x + (if P x then 1 else 0) = 2 := by
      intro x
      by_cases hx : P x <;> simp [w,hx]
    simp only [one,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,mul_comm]
  have rate : c*S ≤ (c-1)*(2*U) := by
    have r := congrArg (fun n => c*n) step
    change 2*U ≤ c*qty P at dense
    rw [Nat.sub_mul,one_mul]
    exact Nat.le_sub_of_add_le (by simpa only [mul_add] using
      (Nat.add_le_add_left dense (c*S)).trans_eq (by simpa only [mul_add] using r))
  have est := tail_rescale pos rate count
  let good (f : A → X) := k ≤ qty (fun i => P (f i))
  let Z := marks (fun f => ¬good f)
  have val (f : A → X) : (∏ i, w (f i)) = 2^qty (fun i => ¬P (f i)) := by
    have eq (i : A) : w (f i) = 2^(if ¬P (f i) then (1:ℕ) else 0) := by
      by_cases h : P (f i) <;> simp [w,h]
    simp only [eq,prod_pow_eq_pow_sum]
    congr 1
    rw [qty_sum]
    apply sum_congr rfl
    intro i _
    by_cases h : P (f i) <;> simp [h]
  have lo : Z.card*2^M ≤ 2^k*S^M := by
    rw [show S^M = ∑ f : A → X, ∏ i, w (f i) from mult_trials w,mul_sum]
    have bd (f : A → X) (hf : f ∈ Z) : 2^M ≤ 2^k*∏ i, w (f i) := by
      have bad : ¬k ≤ qty (fun i => P (f i)) := (mem_marks (p:=fun f => ¬good f)).mp hf
      rw [val,← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      rw [← show qty (fun i => P (f i)) + qty (fun i => ¬P (f i)) = M from
        qty_not (fun i => P (f i))]
      exact Nat.add_le_add_right (Nat.le_of_not_ge bad) _
    apply le_trans _ (sum_le_sum_of_subset (subset_univ Z))
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using sum_le_sum bd
  have upper : 2*Z.card ≤ Fintype.card (A → X) := by
    apply Nat.le_of_mul_le_mul_right _ (by exact Nat.pow_pos (n:=M) (show 0 < 2 by decide))
    rw [mul_assoc,Fintype.card_fun,mul_comm (Fintype.card X^_)]
    apply (Nat.mul_le_mul_left 2 lo).trans
    rw [← mul_assoc,mul_comm (2:ℕ) (2^k),← pow_succ,← mul_pow]
    exact est
  change 2*qty (fun f => ¬good f) ≤ _ at upper
  have split := qty_not good
  change _ ≤ 2*qty good
  omega

end
end PairWitness
end

section
namespace PairWitness
open Finset
open scoped Classical
noncomputable section

variable {A X I C : Type*} [Fintype I] [Fintype A] [Fintype C] [Fintype X]
    {k e D j : ℕ} (R : I → X → Prop)

omit [Fintype X] in
lemma alone_left (a : A → X) (z : A × C → X) (i : I)
    (big : k ≤ qty (fun p => R i (a p))) (clean : ∀ p, ¬R i (z p)) :
    Alone R none k (join (a,z)) := by
  let W := marks (fun p => R i (join (a,z) p))
  refine ⟨W,mem_traces.mpr ⟨i,rfl⟩,big.trans ?_,?_⟩
  · apply card_le_card_of_injOn (fun x : A => (x,none))
    · intro p hp
      have h := mem_marks.mp hp
      exact mem_marks.mpr h
    · exact (fun _ _ _ _ eq => congrArg Prod.fst eq)
  · rintro ⟨p,_|c⟩ hp
    · rfl
    · have h := mem_marks.mp hp
      exact (clean (p,c) h).elim

omit [Fintype X] in
lemma alone_right (a : A → X) (z : A × Unit → X) (i : I)
    (clean : ∀ p, ¬R i (a p)) (big : k ≤ qty (fun p => R i (z p))) :
    Alone R (some ()) k (join (a,z)) := by
  let W := marks (fun p => R i (join (a,z) p))
  refine ⟨W,mem_traces.mpr ⟨i,rfl⟩,big.trans ?_,?_⟩
  · apply card_le_card_of_injOn (fun x : A × Unit => (x.1,some x.2))
    · intro p hp
      have h := mem_marks.mp hp
      exact mem_marks.mpr h
    · exact fun _ _ _ _ eq => Prod.ext (congrArg (fun p : A × Option Unit => p.1) eq) (Subsingleton.elim _ _)
  · rintro ⟨p,_|c⟩ hp
    · have h := mem_marks.mp hp
      exact (clean p h).elim
    · rfl

variable [Nonempty X]

theorem net_at {n u : ℕ} (hn : 0 < n) (hu : 1 < u) (vc : dim R ≤ D)
    (lim : 2*(2*(32*n*u)+D).choose D < 2^(u/4))
    (mass : ∀ i, Fintype.card X ≤ 16*n*qty (R i)) :
    ∃ a : Fin (32*n*u) → X, ∀ i, ∃ p, R i (a p) := by
  let M := 32*n*u
  let t := (2*M+D).choose D
  have few (T : Fin M × Option Unit → X) : (traces R T).card ≤ t := by
    apply (padded_bound R T vc).trans
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_option,Fintype.card_unit,mul_comm]
  have gap : 2*t < Fintype.card (Option Unit)^(u/4) := by
    rw [Fintype.card_option,Fintype.card_unit]
    exact lim
  obtain ⟨a,good⟩ := good_column R (some ()) few gap
  refine ⟨a,fun i => ?_⟩
  by_contra! bad
  have sz : 32*n*(u/4+1) ≤ Fintype.card (Fin M × Unit) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_unit,mul_one]
    exact Nat.mul_le_mul_left _ (show u/4+1 ≤ u by omega)
  have freq := frequent (R i) (Nat.mul_pos (show 0 < 32 by decide) hn)
    (by have h : Fintype.card X ≤ 16*n*qty (R i) := mass i
        nlinarith only [h]) sz
  apply good.not_ge
  exact freq.trans (Nat.mul_le_mul_left 2 (qty_mono fun z hz => alone_right R a z i bad hz))

theorem net (j D : ℕ) (hd : 0 < D) (vc : dim R ≤ D)
    (mass : ∀ i, Fintype.card X ≤ 16*trials (side j)*qty (R i)) :
    ∃ a : Fin (budget D j) → X, ∀ i, ∃ p, R i (a p) := by
  apply net_at R (trials_pos j) _ vc (traces_small D (height j) hd) mass
  unfold blocks
  exact lt_of_lt_of_le (show 1 < 256*1*1 by decide)
    (Nat.mul_le_mul (Nat.mul_le_mul_left 256 hd) (Nat.succ_pos _))

theorem pack_at [DecidableEq A] {n l : ℕ} (hl : 1 < l) (vc : dim R ≤ e)
    (size : Fintype.card A*l=n) (lim : 2*(n+1)^e < l^k)
    (light : ∀ i, 2*n*qty (R i) ≤ Fintype.card X) :
    ∃ a : A → X, ∀ i, qty (fun p => R i (a p)) ≤ k := by
  let C := Fin (l-1)
  have hc : Fintype.card (Option C) = l := by
    rw [Fintype.card_option,Fintype.card_fin]
    omega
  have t : Fintype.card (A × Option C) = n := by
    rw [Fintype.card_prod,hc,size]
  have few (T : A × Option C → X) : (traces R T).card ≤ (n+1)^e := by
    have h := slots_bound R T vc
    rwa [t] at h
  have gap : 2*(n+1)^e < Fintype.card (Option C)^k := by
    rw [hc]
    exact lim
  obtain ⟨a,good⟩ := good_column R none few gap
  refine ⟨a,fun i => ?_⟩
  by_contra! bad
  have le : Fintype.card (A × C) ≤ n := by
    rw [← t,Fintype.card_prod A C,Fintype.card_prod A (Option C),Fintype.card_option]
    exact Nat.mul_le_mul_left _ (Nat.le_succ _)
  have h := rare (R i) ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 le)).trans (light i))
  apply good.not_ge
  exact h.trans (Nat.mul_le_mul_left 2 (qty_mono fun z hz => alone_left R a z i bad.le hz))

theorem pack (j e : ℕ) (vc : dim R ≤ e)
    (light : ∀ i, 2*trials (side j)*qty (R i) ≤ Fintype.card X) :
    ∃ a : Grid (side j) → X, ∀ i, qty (fun p => R i (a p)) ≤ 8*(e+1) := by
  apply pack_at R (side_gt j) vc _ (dual_small e _ (side_gt j)) light
  rw [card_grid]
  unfold trials
  ring

end
end PairWitness
end

section
namespace PairWitness
open Finset
open scoped Classical
noncomputable section
variable {X I : Type*} [Fintype X] {m d : ℕ}

abbrev Tickets (w : X → ℕ) := Σ x, Fin (w x)

lemma ticket_count (w : X → ℕ) : Fintype.card (Tickets w) = ∑ x, w x := by
  simp [Tickets,Fintype.card_sigma]

lemma ticket_hit (w : X → ℕ) (P : X → Prop) :
    qty (fun a : Tickets w => P a.1) = ∑ x, if P x then w x else 0 := by
  rw [qty_sum,Fintype.sum_sigma]
  apply sum_congr rfl
  intro x _
  by_cases h : P x <;> simp [h]

variable (R : I → X → Prop)

def heavy (q : ℕ) : Prop :=
  ∃ w : X → ℕ, (∀ x, 0 < w x) ∧ ∀ i, (∑ x, w x) ≤ q * ∑ x, if R i x then w x else 0

def weight (f : Fin m → I) (x : X) : ℕ := 2^qty (fun i => R (f i) x)

omit [Fintype X] in
lemma weight_step (f : Fin m → I) (x : X) (i : I) :
    weight R (Fin.cons (α:=fun _ => I) i f) x =
      weight R f x + if R i x then weight R f x else 0 := by
  unfold weight
  rw [qty_sum,Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]
  rw [← qty_sum (fun j => R (f j) x)]
  by_cases h : R i x
  · rw [ite_eq_left h,ite_eq_left h,pow_add,pow_one,two_mul]
  · simp [h]

theorem rounds (avoid : ¬heavy R (2*d)) (m : ℕ) :
    ∃ f : Fin m → I,
      (2*d)^m * (∑ x, weight R f x) ≤ (2*d+1)^m * Fintype.card X := by
  induction m with
  | zero =>
    refine ⟨Fin.elim0,?_⟩
    simp [weight,qty_sum]
  | succ m ih =>
    obtain ⟨f,h⟩ := ih
    have pos (x : X) : 0 < weight R f x := Nat.pow_pos (by decide)
    have step : ∃ i, 2*d*(∑ x, if R i x then weight R f x else 0) ≤ ∑ x, weight R f x := by
      by_contra! no
      exact avoid ⟨weight R f,pos,fun i => (no i).le⟩
    obtain ⟨i,hi⟩ := step
    refine ⟨Fin.cons (α:=fun _ => I) i f,?_⟩
    simp only [weight_step,sum_add_distrib]
    let a := ∑ x, weight R f x
    let b := ∑ x, if R i x then weight R f x else 0
    calc
      _ = (2*d)^m*(2*d*a+2*d*b) := by rw [pow_succ, mul_assoc,mul_add]
      _ ≤ (2*d)^m*(2*d*a+a) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hi _)
      _ = (2*d+1)*((2*d)^m*a) := by ring
      _ ≤ (2*d+1)*((2*d+1)^m*Fintype.card X) := Nat.mul_le_mul_left _ h
      _ = _ := by rw [pow_succ]; ring

theorem balance (hd : 0 < d) (avoid : ¬heavy R (2*d)) :
    ∃ (m : ℕ) (_ : 0 < m) (f : Fin m → I), ∀ x, d*qty (fun i => R (f i) x) ≤ 2*m := by
  let a := Fintype.card X+1
  obtain ⟨f,h⟩ := rounds R avoid (d*a)
  have h1 : (2*d+1)^(d*a) ≤ 2^a*(2*d)^(d*a) := by
    rw [pow_mul,pow_mul,← mul_pow]
    exact Nat.pow_le_pow_left (SignaturePool.factor_two d) a
  have total : (∑ x, weight R f x) ≤ 2^a*Fintype.card X := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=d*a) (Nat.mul_pos (by decide) hd : 0 < 2*d))
    apply (h.trans (Nat.mul_le_mul_right _ h1)).trans
    exact le_of_eq (by ring)
  refine ⟨d*a,Nat.mul_pos hd (Nat.succ_pos _),f,fun x => ?_⟩
  have one := single_le_sum (s:=univ) (f:=weight R f) (fun _ _ => Nat.zero_le _) (mem_univ x)
  have le : weight R f x < 2^(a+a) := by
    rw [pow_add]
    exact lt_of_le_of_lt (one.trans total) (Nat.mul_lt_mul_of_pos_left
      (lt_trans (show Fintype.card X < a by exact Nat.lt_succ_self _) Nat.lt_two_pow_self)
      (Nat.pow_pos (by decide)))
  have bd : qty (fun i => R (f i) x) < a+a := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp le
  exact (Nat.mul_le_mul_left d bd.le).trans_eq (by ring)

end
end PairWitness
end

section
namespace PairWitness
open Finset
open scoped Classical
noncomputable section
variable {I X : Type*} (E : I → Finset X) {j D e k : ℕ}

lemma load_slots (a : Grid (side j) → I)
    (light : ∀ x, qty (fun p => x ∈ E (a p)) ≤ k) : Renders E j k := by
  let S (x : X) := marks fun p => x ∈ E (a p)
  choose g hg using fun x => asSlots (S x) (light x)
  have hl : 0 < side j := lt_trans (by decide) (side_gt j)
  let zero : Grid (side j) := (⟨0,hl⟩,⟨0,Nat.mul_pos (by decide) (Nat.pow_pos hl)⟩)
  refine ⟨fun p => (g p.1 p.2).getD zero,fun B h w => ?_⟩
  obtain ⟨x,hx,hit⟩ := h (a w)
  obtain ⟨b,hb⟩ := (hg x w).mp (mem_marks.mpr hit)
  refine ⟨(x,b),hx,?_⟩
  simp [hb]

variable [Fintype I] [Fintype X]

def primal := dim (fun i x => x ∈ E i)
def dual := dim (fun x i => x ∈ E i)

theorem alternatives [Nonempty X] (j : ℕ) (pos : 0 < D) (d1 : primal E ≤ D) (d2 : dual E ≤ e) :
    Split E D (8*(e+1)) j := by
  let R (i : I) (x : X) := x ∈ E i
  let n := trials (side j)
  by_cases h : heavy R (2*(4*n))
  · left
    obtain ⟨w,hw,hit⟩ := h
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    let : Nonempty (Tickets w) := ⟨⟨x,⟨0,hw x⟩⟩⟩
    let Q (i : I) (a : Tickets w) := R i a.1
    have vc : dim Q ≤ D := (dim_pull R id (fun a : Tickets w => a.1)).trans d1
    have mass (i : I) : Fintype.card (Tickets w) ≤ 16*trials (side j)*qty (Q i) := by
      change _ ≤ 16*trials (side j)*qty (fun a : Tickets w => R i a.1)
      rw [ticket_count,ticket_hit w (R i)]
      exact (hit i).trans (Nat.mul_le_mul_right _ (show 2*(4*n) ≤ 16*n by omega))
    obtain ⟨a,ok⟩ := net Q j D pos vc mass
    refine ⟨univ.image (fun p => (a p).1),card_image_le.trans (card_fin _).le,fun i => ?_⟩
    obtain ⟨p,hp⟩ := ok i
    exact ⟨(a p).1,mem_image.mpr ⟨p,mem_univ _,rfl⟩,hp⟩
  · right
    have hn : 0 < n := trials_pos j
    obtain ⟨m,hm,f,cap⟩ := balance R (Nat.mul_pos (by decide) hn) h
    let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
    let Q (x : X) (p : Fin m) := R (f p) x
    have vc : dim Q ≤ e := (dim_pull (fun x i => R i x) id f).trans d2
    have light (x : X) : 2*trials (side j)*qty (Q x) ≤ Fintype.card (Fin m) := by
      rw [Fintype.card_fin]
      have u : 4*n*qty (Q x) ≤ 2*m := cap x
      change 2*n*qty (Q x) ≤ m
      nlinarith only [u]
    obtain ⟨a,ok⟩ := pack Q j e vc light
    exact load_slots E (fun p => f (a p)) ok

theorem first_pair [Nonempty X] [LinearOrder I]
    (inh : ∀ i, (E i).Nonempty) {d : ℕ} (d1 : primal E ≤ d) (d2 : dual E ≤ e) :
    ∃ (R : Finset X) (L : X → X → Finset X), R.card ≤ cells (d+1)+1 ∧
      (∀ x y, (L x y).card ≤ 64*((8*(e+1))*(8*(e+1)))*(cells (d+1)+1)) ∧
      Detects E R L := by
  apply via_splits E (Nat.succ_pos d) inh
  intro j A
  apply alternatives _ j (Nat.succ_pos d)
  · exact (dim_pull (fun i x => x ∈ E i) (fun i : ↥A => i.val) id).trans
      (d1.trans (Nat.le_succ d))
  · exact (dim_pull (fun x i => x ∈ E i) id (fun i : ↥A => i.val)).trans d2

theorem quadratic [Nonempty X] [LinearOrder I] (inh : ∀ i, (E i).Nonempty) :
    ∃ (R : Finset X) (L : X → X → Finset X), Detects E R L ∧ ∀ B,
      (fires R L B).card ≤ 2^35*(primal E+1)*(dual E+1)^2*(1+B.card^2) := by
  let d := primal E+1
  let a := dual E+1
  obtain ⟨R,L,base,lim,all⟩ := first_pair E inh le_rfl le_rfl
  refine ⟨R,L,all,fun B => ?_⟩
  apply (fires_bound base lim B).trans
  have h : cells d+1 ≤ 2^23*d := by
    have hd : 0 < d := Nat.succ_pos _
    unfold cells
    omega
  have z : 1 ≤ a^2 := Nat.pow_pos (Nat.succ_pos _)
  have extra : 2^23*d ≤ 2^35*d*a^2 := calc
    _ ≤ 2^35*d := Nat.mul_le_mul_right d (by decide)
    _ ≤ _ := Nat.le_mul_of_pos_right _ z
  apply (Nat.add_le_add (h.trans extra) (Nat.mul_le_mul_left B.card (Nat.mul_le_mul_left B.card
    (Nat.mul_le_mul_left (64*((8*a)*(8*a))) h)))).trans
  change _ ≤ 2^35*d*a^2*(1+B.card^2)
  exact le_of_eq (by ring)

end
end PairWitness
end

section
namespace PairWitness
open Finset
open scoped Classical
noncomputable section
variable {X I : Type*} [Fintype X] {a c u : ℕ}

lemma no_hits (P : X → Prop) (m : ℕ) :
    qty (fun f : Fin m → X => ∀ i, ¬P (f i)) = qty (fun x => ¬P x)^m := by
  let w (x : X) : ℕ := if ¬P x then 1 else 0
  have eq : qty (fun x => ¬P x) = ∑ x, w x := by
    rw [qty_sum]
    apply sum_congr rfl
    intro x _
    by_cases h : P x <;> simp [h,w]
  have val := mult_trials (A:=Fin m) w
  rw [Fintype.card_fin] at val
  rw [qty_sum,eq,val]
  apply sum_congr rfl
  intro f _
  unfold w
  rw [prod_ite_zero]
  by_cases h : ∀ i, ¬P (f i)
  · simp [h]
  · simp [h]

lemma miss_small (P : X → Prop) (hc : 0 < c) (hit : Fintype.card X ≤ c*qty P) (u : ℕ) :
    2^u*qty (fun f : Fin (c*u) → X => ∀ i, ¬P (f i)) ≤ Fintype.card (Fin (c*u) → X) := by
  let N := Fintype.card X
  let r := qty (fun x => ¬P x)
  have h : c*r ≤ (c-1)*N := by
    have z : qty P + r = N := qty_not P
    change N ≤ c*qty P at hit
    rw [Nat.sub_mul,one_mul]
    apply Nat.le_sub_of_add_le
    exact (Nat.add_le_add_left hit _).trans_eq (by rw [← mul_add,add_comm r,z])
  rw [no_hits,Fintype.card_fun,Fintype.card_fin]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=c*u) hc)
  rw [mul_left_comm,← mul_pow]
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h (c*u))).trans
  rw [mul_pow,← mul_assoc]
  exact Nat.mul_le_mul_right _ (ProperList.miss_times hc le_rfl)

theorem small_hits [Nonempty X] (A : Finset I) (P : I → X → Prop) (hc : 0 < c)
    (few : A.card < 2^u) (hit : ∀ i ∈ A, Fintype.card X ≤ c*qty (P i)) :
    ∃ f : Fin (c*u) → X, ∀ i ∈ A, ∃ j, P i (f j) := by
  let T := Fin (c*u) → X
  let Q (i : I) (f : T) := ∀ j, ¬P i (f j)
  by_contra! no
  have bad (f : T) (_ : True) : ∃ i ∈ A, Q i f := no f
  have h := qty_union Q bad (n:=Fintype.card T/2^u) (fun i hi => by
    rw [Nat.le_div_iff_mul_le (Nat.pow_pos (by decide)),mul_comm]
    exact miss_small _ hc (hit i hi) u)
  have full : qty (fun _ : T => True) = Fintype.card T := by simp [qty_sum]
  rw [full] at h
  let M := Fintype.card T
  have pos : 0 < M := Fintype.card_pos
  by_cases nz : 0 < M/2^u
  · exact (Nat.mul_lt_mul_of_pos_right few nz).not_ge ((Nat.mul_div_le M _).trans h)
  · rw [show Fintype.card T/2^u = 0 from Nat.eq_zero_of_not_pos nz,mul_zero] at h
    exact pos.not_ge h

variable [Fintype I] (E : I → Finset X)

theorem weights_hit [Nonempty X] (hc : 0 < c)
    (few : (univ.image E).card < 2^u) (mass : heavy (fun i x => x ∈ E i) c) :
    ∃ V : Finset X, V.card ≤ c*u ∧ ∀ i, Meets V (E i) := by
  obtain ⟨w,hw,good⟩ := mass
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  let : Nonempty (Tickets w) := ⟨⟨x,⟨0,hw x⟩⟩⟩
  let P (W : Finset X) (y : Tickets w) := y.1 ∈ W
  have hit (W : Finset X) (h : W ∈ univ.image E) :
      Fintype.card (Tickets w) ≤ c*qty (P W) := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    rw [ticket_count]
    change _ ≤ c*qty (fun y : Tickets w => (fun t => t ∈ E i) y.1)
    rw [ticket_hit]
    exact good i
  obtain ⟨f,ok⟩ := small_hits _ P hc few hit
  refine ⟨univ.image (fun p => (f p).1),card_image_le.trans (card_fin _).le,fun i => ?_⟩
  obtain ⟨p,hp⟩ := ok (E i) (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
  exact ⟨(f p).1,mem_image.mpr ⟨p,mem_univ _,rfl⟩,hp⟩

omit [Fintype I] in
theorem few_rounds (hc : 0 < c) (size : Fintype.card X ≤ 2^a) (k : ℕ)
    (avoid : ¬heavy (fun i x => x ∈ E i) (2*c)) :
    ∃ f : Fin (c*k) → I, ∀ x, qty (fun i => x ∈ E (f i)) ≤ k+a := by
  let R (i : I) (x : X) := x ∈ E i
  obtain ⟨f,h⟩ := rounds R avoid (c*k)
  have b : (2*c+1)^(c*k) ≤ 2^k*(2*c)^(c*k) := by
    rw [pow_mul,pow_mul,← mul_pow]
    exact Nat.pow_le_pow_left (SignaturePool.factor_two c) k
  have total : (∑ x, weight R f x) ≤ 2^(k+a) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=c*k) (Nat.mul_pos (by decide) hc : 0 < 2*c))
    apply (h.trans (Nat.mul_le_mul b size)).trans
    rw [pow_add]
    exact le_of_eq (by ring)
  refine ⟨f,fun x => ?_⟩
  have one := single_le_sum (s:=univ) (f:=weight R f) (fun _ _ => Nat.zero_le _) (mem_univ x)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (one.trans total)

end
end PairWitness
end

section
namespace SmallWitness
open Finset PairWitness
open scoped Classical
noncomputable section

variable {X I Y : Type*} [Fintype X] [Fintype I] [Fintype Y] {k d e : ℕ}
variable (E : I → Finset X)

abbrev Block (X : Type*) (k : ℕ) := Fin k → X

def misses (B : Block X k) (i : I) := ∀ j, B j ∉ E i

lemma expand_bound (g : Y → Block X k) (vc : primal E ≤ d) :
    (traces (fun i B => misses (k:=k) E B i) g).card ≤ (Fintype.card Y*k+1)^d := by
  let R (i : I) (x : X) := x ∈ E i
  let f (a : Y × Fin k) := g a.1 a.2
  let T := traces R f
  let lift (S : Finset (Y × Fin k)) := marks fun y => ∀ j, (y,j) ∉ S
  have sub : traces (fun i B => misses (k:=k) E B i) g ⊆ T.image lift := by
    intro S hs
    obtain ⟨i,rfl⟩ := mem_traces.mp hs
    refine mem_image.mpr ⟨marks fun a => R i (f a),mem_traces.mpr ⟨i,rfl⟩,?_⟩
    ext y
    simp [lift,R,f,misses]
  have l := slots_bound R f vc
  rw [Fintype.card_prod,Fintype.card_fin] at l
  exact (card_le_card sub).trans (card_image_le.trans l)

lemma combine_bound (g : Y → I) (vc : dual E ≤ e) (k : ℕ) :
    (traces (fun B i => misses (k:=k) E B i) g).card ≤
      ((Fintype.card Y+1)^e)^k := by
  let R (x : X) (i : I) := x ∈ E i
  let T := traces R g
  let enc (x : X) : ↥T := ⟨marks fun y => R x (g y),mem_traces.mpr ⟨x,rfl⟩⟩
  let lift (S : Fin k → ↥T) := marks fun y => ∀ j, y ∉ (S j).val
  have sub : traces (fun B i => misses (k:=k) E B i) g ⊆ univ.image lift := by
    intro S hs
    obtain ⟨B,rfl⟩ := mem_traces.mp hs
    refine mem_image.mpr ⟨fun j => enc (B j),mem_univ _,?_⟩
    ext y
    simp [lift,enc,R,misses]
  apply (card_le_card sub).trans
  apply card_image_le.trans
  rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
  exact Nat.pow_le_pow_left (slots_bound R g vc) k

end
end SmallWitness
end

section
namespace SmallWitness
open Finset PairWitness
open scoped Classical
noncomputable section

variable {X I A : Type*} [Fintype X] [Fintype I] [Fintype A] [Nonempty A]
variable {k j l d : ℕ}
variable (E : I → Finset X)

theorem join_blocks (f : A → Block X k) (vc : primal E ≤ d) (hl : 1 < l)
    (gap : 2*(j*l*k+1)^d < l^j)
    (light : ∀ i, 2*(j*l)*qty (fun y => misses E (f y) i) ≤ Fintype.card A) :
    ∃ g : Fin j → A, ∀ i, ∃ a b, f (g a) b ∈ E i := by
  let C := Fin (l-1)
  let R (i) (y) := misses E (f y) i
  have hc : Fintype.card (Option C) = l := by
    rw [Fintype.card_option,Fintype.card_fin]; omega
  have few (T : Fin j × Option C → A) : (traces R T).card ≤ (j*l*k+1)^d := by
    have h := expand_bound E (f ∘ T) vc
    rw [Fintype.card_prod,Fintype.card_fin,hc] at h
    exact h
  have bound : 2*(j*l*k+1)^d < Fintype.card (Option C)^j := by rwa [hc]
  obtain ⟨a,good⟩ := good_column R none few bound
  refine ⟨a,fun i => ?_⟩
  by_contra! bad
  have sz : Fintype.card (Fin j × C) ≤ j*l := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have clean := rare (R i) ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 sz)).trans (light i))
  have all : j ≤ qty (fun z => R i (a z)) := by
    have eq : marks (fun z => R i (a z)) = univ :=
      eq_univ_of_forall (fun z => mem_marks.mpr (bad z))
    rw [qty,eq,card_univ,Fintype.card_fin]
  apply good.not_ge
  exact clean.trans (Nat.mul_le_mul_left 2 (qty_mono fun z hz => alone_left R a z i all hz))

omit [Fintype A] [Nonempty A] [Fintype X] [Fintype I] in
lemma make_hits (f : A → Block X k) (g : Fin j → A)
    (ok : ∀ i, ∃ a b, f (g a) b ∈ E i) :
    ∃ V : Finset X, V.card ≤ j*k ∧ ∀ i, Meets V (E i) := by
  let Q (p : Fin j × Fin k) := f (g p.1) p.2
  refine ⟨univ.image Q,?_,fun i => ?_⟩
  · apply card_image_le.trans
    rw [card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  obtain ⟨x,y,h⟩ := ok i
  exact ⟨_,mem_image.mpr ⟨(x,y),mem_univ _,rfl⟩,h⟩

end
end SmallWitness
end

section
namespace SmallWitness
open Finset PairWitness
open scoped Classical
noncomputable section

variable {X I A : Type*} [Fintype X] [Fintype I] [Fintype A] [Nonempty A]
variable {k n u e : ℕ}
variable (E : I → Finset X)

theorem short_counter (f : A → I) (vc : dual E ≤ e) (hn : 0 < n) (hu : 1 < u)
    (gap : 2*((2*(32*n*u)+1)^e)^k < 2^(u/4))
    (mass : ∀ B : Block X k, Fintype.card A ≤ 16*n*qty (fun i => misses E B (f i))) :
    ∃ S : Finset I, S.card ≤ 32*n*u ∧ ∀ B : Block X k, ∃ i ∈ S, misses E B i := by
  let m := 32*n*u
  let R (B : Block X k) i := misses E B (f i)
  let b := ((2*m+1)^e)^k
  have few (T : Fin m × Option Unit → A) : (traces R T).card ≤ b := by
    have h := combine_bound E (f ∘ T) vc k
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_option,Fintype.card_unit,mul_comm] at h
    exact h
  have lim : 2*b < Fintype.card (Option Unit)^(u/4) := by
    rw [Fintype.card_option,Fintype.card_unit]
    exact gap
  obtain ⟨a,good⟩ := good_column R (some ()) few lim
  refine ⟨univ.image (f ∘ a),card_image_le.trans (card_fin _).le,fun B => ?_⟩
  suffices ∃ p, R B (a p) by
    obtain ⟨p,h⟩ := this
    exact ⟨f (a p),mem_image.mpr ⟨p,mem_univ _,rfl⟩,h⟩
  by_contra! bad
  have sz : 32*n*(u/4+1) ≤ Fintype.card (Fin m × Unit) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_unit,mul_one]
    exact Nat.mul_le_mul_left _ (show u/4+1 ≤ u by omega)
  have freq := frequent (R B) (Nat.mul_pos (show 0 < 32 by decide) hn)
    (by have h : Fintype.card A ≤ 16*n*qty (R B) := mass B
        nlinarith only [h]) sz
  apply good.not_ge
  exact freq.trans (Nat.mul_le_mul_left 2 (qty_mono fun z hz => alone_right R a z B bad hz))

end
end SmallWitness
end

section
namespace SmallWitness
open Finset PairWitness
open scoped Classical
noncomputable section

variable {X I : Type*} {k j l u d e : ℕ}

def Hit (E : I → Finset X) (b : ℕ) :=
  ∃ V : Finset X, V.card ≤ b ∧ ∀ i, Meets V (E i)

def Obstruction (E : I → Finset X) (k : ℕ) (S : Finset I) :=
  ∀ V : Finset X, V.card ≤ k → ∃ i ∈ S, ¬Meets V (E i)

variable [Fintype X] [Nonempty X] [Fintype I] (E : I → Finset X)
def badSet (B : Block X k) : Finset I := marks fun i => misses E B i

omit [Fintype X] [Fintype I] in
lemma all_short (S : Finset I) (test : ∀ B : Block X k, ∃ i ∈ S, misses E B i) :
    Obstruction E k S := by
  intro V le
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨f,exactly⟩ := asSlots V le
  let B (i) := (f i).getD x
  obtain ⟨i,hi,none⟩ := test B
  refine ⟨i,hi,?_⟩
  rintro ⟨y,hy,hit⟩
  obtain ⟨p,hp⟩ := (exactly y).mp hy
  exact none p (by simpa [B,hp] using hit)

omit [Nonempty X] in
theorem hard_weights (vc : primal E ≤ d) (hj : 0 < j) (hl : 1 < l)
    (gap : 2*(j*l*k+1)^d < l^j) (hard : ¬Hit E (j*k)) :
    heavy (fun (B : Block X k) i => i ∈ badSet E B) (2*(4*(j*l))) := by
  by_contra low
  let h := Fintype.card I+1
  have ph : 0 < h := Nat.succ_pos _
  have pc : 0 < 4*(j*l) := by positivity
  have cnt : Fintype.card I ≤ 2^h := (Nat.le_succ _).trans Nat.lt_two_pow_self.le
  obtain ⟨f,bd⟩ := few_rounds (badSet E (k:=k)) pc cnt h low
  have light (i) : 2*(j*l)*qty (fun y => misses E (f y) i) ≤
      Fintype.card (Fin (4*(j*l)*h)) := by
    have b := bd i
    have eq := qty_congr (fun y =>
      (mem_marks (p:=fun a => misses E (f y) a) (y:=i)))
    rw [← eq,Fintype.card_fin]
    exact (Nat.mul_le_mul_left _ b).trans_eq (by ring)
  let : Nonempty (Fin (4*(j*l)*h)) := ⟨⟨0,Nat.mul_pos pc ph⟩⟩
  obtain ⟨g,ok⟩ := join_blocks E f vc hl gap light
  exact hard (make_hits E f g ok)

theorem certificate (pr : primal E ≤ d) (du : dual E ≤ e) (hj : 0 < j)
    (hl : 1 < l) (hu : 1 < u)
    (first : 2*(j*l*k+1)^d < l^j)
    (second : 2*((2*(32*(j*l)*u)+1)^e)^k < 2^(u/4))
    (hard : ¬Hit E (j*k)) :
    ∃ S : Finset I, S.card ≤ 32*(j*l)*u ∧ Obstruction E k S := by
  obtain ⟨w,pos,large⟩ := hard_weights E pr hj hl first hard
  have live : Nonempty I := by
    by_contra h
    exact hard ⟨∅,by simp,fun i => (h ⟨i⟩).elim⟩
  obtain ⟨i⟩ := live
  let : Nonempty (Tickets w) := ⟨⟨i,⟨0,pos i⟩⟩⟩
  let f (x : Tickets w) := x.1
  have mass (B : Block X k) :
      Fintype.card (Tickets w) ≤ 16*(j*l)*qty (fun x => misses E B (f x)) := by
    have eq := qty_congr (fun y : Tickets w =>
      (mem_marks (p:=fun a => misses E B a) (y:=y.1)))
    unfold f
    rw [← eq,ticket_count,ticket_hit w (fun i => i ∈ marks fun a => misses E B a)]
    exact (large B).trans (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨S,cap,test⟩ := short_counter E f du (by positivity) hu second mass
  exact ⟨S,cap,all_short E S test⟩

end
end SmallWitness
end

section
namespace SmallWitness
open Finset PairWitness
open scoped Classical
noncomputable section

variable {X I : Type*} [Fintype X] [Nonempty X] [Fintype I]
variable (E : I → Finset X)
variable {d e k j l s : ℕ}

def depth (s : ℕ) := 2*s+2

def rounds (s e k : ℕ) := 4*(e*k*depth s+2)

lemma twice_below (bound : 256*(j*l)*(e*k+2)+1 ≤ 2^s) :
    2*((2*(32*(j*l)*rounds s e k)+1)^e)^k < 2^(rounds s e k/4) := by
  have p : depth s ≤ 2^(s+2) := by
    unfold depth
    rw [pow_add]
    have h := Nat.lt_two_pow_self (n:=s)
    omega
  have cnt : 2*(32*(j*l)*rounds s e k)+1 ≤ 2^(depth s) := calc
    _ ≤ (256*(j*l)*(e*k+2)+1)*depth s := by
      unfold rounds depth
      ring_nf
      omega
    _ ≤ 2^s * 2^(s+2) := Nat.mul_le_mul bound p
    _ = _ := by rw [← pow_add]; unfold depth; congr 1; omega
  have t := Nat.pow_le_pow_left (Nat.pow_le_pow_left cnt e) k
  apply lt_of_le_of_lt (Nat.mul_le_mul_left 2 t)
  rw [← pow_mul,← pow_mul,← pow_succ']
  apply Nat.pow_lt_pow_right (by decide : 1 < 2)
  unfold rounds
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
  rw [mul_comm (depth s)]
  omega

theorem bounded (pr : primal E ≤ d) (du : dual E ≤ e) (hj : 0 < j)
    (hl : 1 < l) (first : 2*(j*l*k+1)^d < l^j)
    (bound : 256*(j*l)*(e*k+2)+1 ≤ 2^s) (hard : ¬Hit E (j*k)) :
    ∃ S : Finset I, S.card ≤ 32*(j*l)*rounds s e k ∧ Obstruction E k S :=
  certificate E pr du hj hl (by unfold rounds; omega)
    first (twice_below bound) hard

lemma simple_first (hk : 0 < k) (hd : 2*d+1 ≤ j) :
    2*(j*(4*j*k)*k+1)^d < (4*j*k)^j := by
  let l := 4*j*k
  have hj : 0 < j := by omega
  have h : 2 < l := by
    have t := Nat.mul_pos hj hk
    unfold l; rw [mul_assoc]; omega
  have small : j*l*k+1 ≤ l^2 := by
    have eq : l^2 = 4*(j*l*k) := by unfold l; ring
    have : 0 < j*l*k := by positivity
    omega
  have pos : 0 < (l^2)^d := by positivity
  calc
    _ ≤ 2*(l^2)^d := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left small d)
    _ < l*(l^2)^d := Nat.mul_lt_mul_of_pos_right h pos
    _ = l^(2*d+1) := by rw [pow_succ' l (2*d),pow_mul]
    _ ≤ l^j := Nat.pow_le_pow_right (by omega) hd

theorem quadratic (pr : primal E ≤ d) (du : dual E ≤ e) (hd : 2*d+1 ≤ j)
    (hk : 0 < k) (bound : 256*(j*(4*j*k))*(e*k+2)+1 ≤ 2^s)
    (hard : ¬Hit E (j*k)) :
    ∃ S : Finset I, S.card ≤ 32*(j*(4*j*k))*rounds s e k ∧ Obstruction E k S := by
  have hj : 0 < j := by omega
  have t := Nat.mul_pos hj hk
  exact bounded E pr du hj (by rw [mul_assoc]; omega) (simple_first hk hd) bound hard

end
end SmallWitness
end

section
namespace ThresholdWitness
open Finset PairWitness SmallWitness
open scoped Classical
noncomputable section

variable {X I W : Type*} [Fintype I] [Fintype W]
variable (R : I → X → Prop) (T : W → X) {r t : ℕ}

def basis (r : ℕ) :=
  (traces R T).filter fun S =>
    r ≤ S.card ∧ ∀ U ∈ traces R T, r ≤ U.card → U ⊆ S → S ⊆ U

lemma shrink {S : Finset W} (hs : S ∈ traces R T) (big : r ≤ S.card) :
    ∃ U ∈ basis R T r, U ⊆ S := by
  let C := (traces R T).filter fun U => r ≤ U.card ∧ U ⊆ S
  have live : C.Nonempty := ⟨S,mem_filter.mpr ⟨hs,big,Subset.refl _⟩⟩
  obtain ⟨U,hU,min⟩ := exists_min_image C Finset.card live
  obtain ⟨src,low,sub⟩ := mem_filter.mp hU
  refine ⟨U,mem_filter.mpr ⟨src,low,?_⟩,sub⟩
  intro V hv large inside
  have cmp := min V (mem_filter.mpr ⟨hv,large,inside.trans sub⟩)
  exact (eq_of_subset_of_card_le inside cmp).symm.subset

lemma incompatible {A B : Finset W} (a : A ∈ basis R T r) (b : B ∈ basis R T r)
    (sub : A ⊆ B ∨ B ⊆ A) : A = B := by
  obtain ⟨sa,la,ma⟩ := mem_filter.mp a
  obtain ⟨sb,lb,mb⟩ := mem_filter.mp b
  rcases sub with h|h
  · exact Subset.antisymm h (mb _ sa la h)
  · exact Subset.antisymm (ma _ sb lb h) h

lemma chain_count {C : Type*} (f : I → C) (U : Finset C) (inside : ∀ i, f i ∈ U)
    (nested : ∀ i j, f i = f j → (∀ p, R i (T p) → R j (T p)) ∨
      (∀ p, R j (T p) → R i (T p))) :
    (basis R T r).card ≤ U.card := by
  let B := basis R T r
  choose i eq using fun S : ↥B => mem_traces.mp (mem_filter.mp S.property).1
  let g (S : ↥B) : ↥U := ⟨f (i S),inside _⟩
  have inj : Function.Injective g := by
    intro S V h
    apply Subtype.ext
    apply incompatible R T S.property V.property
    have inc (a b : ↥B) (sub : ∀ p, R (i a) (T p) → R (i b) (T p)) : a.val ⊆ b.val := by
      rw [← eq a,← eq b]
      intro p hp
      simpa only [mem_marks] using sub p ((mem_marks (p:=fun w => R (i a) (T w))).mp hp)
    exact (nested _ _ (show f (i S) = f (i V) from congrArg Subtype.val h)).imp (inc S V) (inc V S)
  have count := Fintype.card_le_of_injective g inj
  rwa [Fintype.card_coe,Fintype.card_coe] at count

lemma wide {S : Finset W} (hs : S ∈ basis R T r) : r ≤ S.card := (mem_filter.mp hs).2.1

lemma of_basis {S : Finset W} (hs : S ∈ basis R T r) : S ∈ traces R T := (mem_filter.mp hs).1

lemma basis_le : (basis R T r).card ≤ (traces R T).card := card_filter_le _ _

end
end ThresholdWitness
end

section
namespace ThresholdWitness
open Finset PairWitness SmallWitness
open scoped Classical
noncomputable section

variable {A B C X I : Type*} {k t : ℕ}
variable [Fintype A] [Fintype B] [Fintype I] (R : I → X → Prop)

variable [DecidableEq A] [DecidableEq B]

lemma few_shuffles [Nonempty B] (b : B) (T : A × B → X)
    (few : (basis R T k).card ≤ t) (gap : 2*t < Fintype.card B^k) :
    2*qty (fun f => Alone R b k (shuffle b f T)) < Fintype.card (A → B) := by
  let m := Fintype.card (A → B)
  let u := Fintype.card B^k
  have pos : 0 < u := Nat.pow_pos Fintype.card_pos
  let Q (W : Finset (A × B)) (f : A → B) := k ≤ W.card ∧ ∀ p ∈ W, f p.1 = p.2
  have small (W : Finset (A × B)) (_ : W ∈ basis R T k) : qty (Q W) ≤ m/u := by
    by_cases hw : k ≤ W.card
    · apply (Nat.le_div_iff_mul_le pos).mpr
      rw [mul_comm]
      exact (Nat.mul_le_mul_left _ (qty_mono fun _ h => h.2)).trans (qty_pins hw)
    · simp [qty_sum,Q,hw]
  have cover := qty_union (P:=fun f => Alone R b k (shuffle b f T)) Q
    (fun f h => by
      obtain ⟨S,hs,sz,pin⟩ := moved R h
      obtain ⟨W,hw,sub⟩ := shrink R T hs sz
      exact ⟨W,hw,wide R T hw,fun p hp => pin p (sub hp)⟩) small
  apply lt_of_le_of_lt (Nat.mul_le_mul_left 2 cover)
  rw [← mul_assoc]
  have big : 2*(basis R T k).card < u := lt_of_le_of_lt (Nat.mul_le_mul_left _ few) gap
  by_cases nz : 0 < m/u
  · exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right big nz) (Nat.mul_div_le m u)
  · rw [show m/u = 0 from Nat.eq_zero_of_not_pos nz,mul_zero]
    exact Fintype.card_pos

lemma small_fraction [Nonempty X] [Fintype X] [Nonempty B] (b : B)
    (few : ∀ T : A × B → X, (basis R T k).card ≤ t) (gap : 2*t < Fintype.card B^k) :
    2*qty (@Alone A B X I _ _ _ R b k) < Fintype.card (A × B → X) := by
  let P (T : A × B → X) (f : A → B) := Alone R b k (shuffle b f T)
  have h := sum_lt_sum_of_nonempty (univ_nonempty (α:=A × B → X))
    (fun T _ => few_shuffles R b T (few T) gap)
  change ∑ T, 2*qty (P T) < ∑ _ : A × B → X, Fintype.card (A → B) at h
  rw [← mul_sum,qty_swap P] at h
  have eq (f : A → B) : qty (fun T => P T f) = qty (Alone R b k) :=
    qty_equiv (shuffle b f) _
  simp only [eq,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at h
  rw [mul_left_comm,mul_comm (Fintype.card (A × B → X))] at h
  exact Nat.lt_of_mul_lt_mul_left h

theorem choose_column [DecidableEq C] [Nonempty X] [Fintype X] [Fintype C] (b : Option C)
    (few : ∀ T : A × Option C → X, (basis R T k).card ≤ t)
    (gap : 2*t < Fintype.card (Option C)^k) :
    ∃ a : A → X, 2*qty (fun z : A × C → X => Alone R b k (join (a,z))) <
      Fintype.card (A × C → X) := by
  have h := small_fraction R b few gap
  rw [← qty_equiv join,← Fintype.card_congr (join (A:=A) (X:=X) (C:=C)),
    Fintype.card_prod,qty_curry (fun a z => Alone R b k (join (a,z))),mul_sum] at h
  by_contra! bad
  apply h.not_ge
  have le := sum_le_sum (s:=univ) (fun a _ => bad a)
  simpa only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] using le

end
end ThresholdWitness
end

section
namespace ThresholdWitness
open Finset PairWitness SmallWitness
open scoped Classical
noncomputable section

universe u
variable {I : Type u} {A : Type*} [Fintype I] (R : I → A → Prop) {j l u r T F : ℕ}

def Forward (j l r T : ℕ) :=
  ∀ z : Fin j × Option (Fin (l-1)) → A, (basis R z r).card ≤ T

def Backward (m r F : ℕ) :=
  ∀ (H : Type u) [Fintype H] (f : H → A) (g : Fin m × Option Unit → I),
    (basis (fun h i => R i (f h)) g r).card ≤ F

def LocalPass (m : ℕ) := ∀ S : Finset I, S.card ≤ m → ∃ a, ∀ i ∈ S, ¬R i a

def Many (j r : ℕ) := ∃ a : Fin j → A, ∀ i, qty (fun p => R i (a p)) < r

lemma from_light {Y : Type*} [Fintype Y] [Nonempty Y]
    (f : Y → A) (few : Forward R j l r T) (hl : 1 < l)
    (gap : 2*T < l^r) (light : ∀ i, 2*(j*l)*qty (fun y => R i (f y)) ≤ Fintype.card Y) :
    Many R j r := by
  let C := Fin (l-1)
  let Q (i) (y) := R i (f y)
  have hc : Fintype.card (Option C) = l := by
    rw [Fintype.card_option,Fintype.card_fin]; omega
  have bd (z : Fin j × Option C → Y) : (basis Q z r).card ≤ T := by
    exact few (f ∘ z)
  have lim : 2*T < Fintype.card (Option C)^r := by rwa [hc]
  obtain ⟨a,good⟩ := choose_column Q none bd lim
  refine ⟨f ∘ a,fun i => ?_⟩
  by_contra! bad
  have sz : Fintype.card (Fin j × C) ≤ j*l := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have clean := rare (Q i) ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 sz)).trans (light i))
  apply good.not_ge
  exact clean.trans (Nat.mul_le_mul_left 2 (qty_mono fun z hz => alone_left Q a z i bad hz))

def missesOf (a) := marks fun i => R i a

lemma hard (few : Forward R j l r T) (hj : 0 < j) (hl : 1 < l) (gap : 2*T < l^r)
    (fail : ¬Many R j r) :
    heavy (fun a i => i ∈ missesOf R a) (2*(4*(j*l))) := by
  by_contra low
  let h := Fintype.card I+1
  have ph : 0 < h := Nat.succ_pos _
  have pc : 0 < 4*(j*l) := by positivity
  have cnt : Fintype.card I ≤ 2^h := (Nat.le_succ _).trans Nat.lt_two_pow_self.le
  obtain ⟨f,bd⟩ := few_rounds (missesOf R) pc cnt h low
  have light (i) : 2*(j*l)*qty (fun y => R i (f y)) ≤ Fintype.card (Fin (4*(j*l)*h)) := by
    have eq := qty_congr (fun y => (mem_marks (p:=fun a => R a (f y)) (y:=i)))
    rw [← eq,Fintype.card_fin]
    exact (Nat.mul_le_mul_left _ (bd i)).trans_eq (by ring)
  let : Nonempty (Fin (4*(j*l)*h)) := ⟨⟨0,Nat.mul_pos pc ph⟩⟩
  exact fail (from_light R f few hl gap light)

lemma from_heavy {Y : Type*} [Fintype Y] [Nonempty Y]
    (f : Y → I) (hn : 0 < j*l) (hu : 1 < u)
    (few : Backward R (32*(j*l)*u) (u/4) F) (gap : 2*F < 2^(u/4))
    (mass : ∀ a, Fintype.card Y ≤ 16*(j*l)*qty (fun y => R (f y) a)) :
    ¬ LocalPass R (32*(j*l)*u) := by
  intro localPass
  let m := 32*(j*l)*u
  let H := {S : Finset I // S.card ≤ m}
  choose act ok using fun S : H => localPass S.val S.property
  let Q (S : H) (y) := R (f y) (act S)
  have bound (z : Fin m × Option Unit → Y) : (basis Q z (u/4)).card ≤ F := few H act (f ∘ z)
  have lim : 2*F < Fintype.card (Option Unit)^(u/4) := by
    rw [Fintype.card_option,Fintype.card_unit]; exact gap
  obtain ⟨a,good⟩ := choose_column Q (some ()) bound lim
  let S : H := ⟨univ.image (f ∘ a),card_image_le.trans (card_fin m).le⟩
  have hit (p) : ¬ Q S (a p) := ok S (f (a p)) (mem_image_of_mem _ (mem_univ p))
  have sz : 32*(j*l)*(u/4+1) ≤ Fintype.card (Fin m × Unit) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_unit,mul_one]
    exact Nat.mul_le_mul_left _ (show u/4+1 ≤ u by omega)
  have freq := frequent (Q S) (Nat.mul_pos (show 0 < 32 by decide) hn)
    (by have h : Fintype.card Y ≤ 16*(j*l)*qty (Q S) := mass (act S)
        nlinarith only [h]) sz
  apply good.not_ge
  exact freq.trans (Nat.mul_le_mul_left 2 (qty_mono fun z hz => alone_right Q a z S hit hz))

theorem robust (hj : 0 < j) (hl : 1 < l) (hu : 1 < u)
    (rows : Forward R j l r T) (first : 2*T < l^r)
    (cols : Backward R (32*(j*l)*u) (u/4) F) (second : 2*F < 2^(u/4))
    (localPass : LocalPass R (32*(j*l)*u)) : Many R j r := by
  obtain ⟨a,_⟩ := localPass ∅ (by simp)
  by_contra fail
  obtain ⟨w,pos,high⟩ := hard R rows hj hl first fail
  have live : Nonempty I := by
    by_contra h
    exact fail ⟨fun _ => a,fun i => (h ⟨i⟩).elim⟩
  obtain ⟨i⟩ := live
  let : Nonempty (Tickets w) := ⟨⟨i,⟨0,pos i⟩⟩⟩
  let f (x : Tickets w) := x.1
  have mass (b) : Fintype.card (Tickets w) ≤ 16*(j*l)*qty (fun x => R (f x) b) := by
    have eq := qty_congr (fun y : Tickets w =>
      (mem_marks (p:=fun i => R i b) (y:=y.1)))
    unfold f
    rw [← eq,ticket_count,ticket_hit w (fun i => i ∈ marks fun a => R a b)]
    exact (high b).trans (Nat.mul_le_mul_right _ (by omega))
  exact from_heavy R f (by positivity) hu cols second mass localPass

end
end ThresholdWitness
end

section
namespace ThresholdWitness
open Finset PairWitness SmallWitness
open scoped Classical
noncomputable section

variable {I A B Y : Type*} [Fintype I] [Fintype B] [Fintype Y] [Nonempty Y]
variable {r t l : ℕ} (R : I → A → Prop)

lemma exact_axis [DecidableEq B] [Nonempty B] (b : B) (T : Fin r × B → A)
    (few : (basis R T r).card ≤ t) :
    qty (fun f => Alone R b r (shuffle b f T)) ≤ t := by
  let Q (W : Finset (Fin r × B)) (f : Fin r → B) := r ≤ W.card ∧ ∀ p ∈ W, f p.1 = p.2
  have one (W : Finset (Fin r × B)) (hw : W ∈ basis R T r) : qty (Q W) ≤ 1 := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=r) (Fintype.card_pos (α:=B)))
    rw [mul_one]
    have ub := qty_pins (wide R T hw)
    rw [Fintype.card_fun,Fintype.card_fin] at ub
    exact (Nat.mul_le_mul_left _ (qty_mono fun _ h => h.2)).trans ub
  have cov := qty_union (P:=fun f => Alone R b r (shuffle b f T)) Q
    (fun f h => by
      obtain ⟨S,hs,sz,pin⟩ := moved R h
      obtain ⟨W,hw,sub⟩ := shrink R T hs sz
      exact ⟨W,hw,wide R T hw,fun p hp => pin p (sub hp)⟩) one
  rw [mul_one] at cov
  exact cov.trans few

def joint (r : ℕ) (a : Fin r → A) := ∃ i, ∀ p, R i (a p)

lemma fraction (f : Y → A) (few : Forward R r l r t) (hl : 1 < l)
    (light : ∀ i, 2*(r*l)*qty (fun y => R i (f y)) ≤ Fintype.card Y) :
    l^r * qty (fun a : Fin r → Y => joint R r (f ∘ a)) ≤ 2*t*Fintype.card (Fin r → Y) := by
  let C := Fin (l-1)
  let Q (i) (y) := R i (f y)
  let W := Fin r × Option C
  let P (T : W → Y) (g : Fin r → Option C) := Alone (A:=Fin r) Q (none : Option C) r (shuffle none g T)
  have an (T : W → Y) : qty (P T) ≤ t :=
    exact_axis Q none T (show (basis Q T r).card ≤ t from few (f ∘ T))
  have count := sum_le_sum (s:=univ) fun T _ => an T
  rw [qty_swap P] at count
  have eq (g : Fin r → Option C) : qty (fun T => P T g) = qty (Alone (A:=Fin r) Q (none : Option C) r) :=
    qty_equiv (shuffle none g) _
  have card : Fintype.card (Fin r → Option C) = l^r := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_option,Fintype.card_fin,
      Nat.sub_add_cancel (show 1 ≤ l by omega)]
  simp only [eq,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,card] at count
  let bad (a : Fin r → Y) := joint R r (f ∘ a)
  let U := Fin r × C → Y
  have lift : Fintype.card U * qty bad ≤ 2*qty (Alone (A:=Fin r) Q (none : Option C) r) := by
    rw [← qty_equiv join,qty_curry (fun a z => Alone (A:=Fin r) Q (none : Option C) r (join (a,z))),qty_sum bad,
      mul_sum,mul_sum]
    apply sum_le_sum
    intro a _
    by_cases h : bad a
    · obtain ⟨i,miss⟩ := h
      have all : r ≤ qty (fun p => Q i (a p)) := by
        have src : marks (fun p => Q i (a p)) = univ := eq_univ_of_forall fun p => mem_marks.mpr (miss p)
        rw [qty,src,card_fin]
      rw [ite_eq_left (show bad a from ⟨i,miss⟩),mul_one]
      have sz : Fintype.card (Fin r × C) ≤ r*l := by
        rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have clean := rare (Q i) ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 sz)).trans (light i))
      exact clean.trans (Nat.mul_le_mul_left 2 (qty_mono fun z hz => alone_left Q a z i all hz))
    rw [ite_eq_right h,mul_zero]
    exact Nat.zero_le _
  have cw : Fintype.card (W → Y) = Fintype.card (Fin r → Y)*Fintype.card U := by
    rw [← Fintype.card_congr (join (A:=Fin r) (X:=Y) (C:=C)),Fintype.card_prod]
  rw [cw] at count
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α:=U))
  change l^r * qty bad * _ ≤ _
  rw [mul_assoc (l^r),mul_comm (qty bad)]
  apply (Nat.mul_le_mul_left _ lift).trans
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left _ count).trans_eq (by ring)

end
end ThresholdWitness
end

section
namespace SmallWitness
open Finset PairWitness
open scoped Classical
noncomputable section

variable {p b a c t h : ℕ}

lemma bernoulli_left (q : ℕ) (hq : q*a ≤ p) :
    p^q*(p-q*a) ≤ (p-a)^q*p := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul] at hq
    have e : p*(p-(q*a+a)) ≤ (p-q*a)*(p-a) := by
      rw [Nat.mul_sub,Nat.mul_sub,Nat.sub_mul, Nat.mul_add]
      have le := Nat.mul_le_mul_right a (Nat.sub_le p (q*a))
      rw [mul_comm (q*a)]
      omega
    rw [pow_succ,mul_assoc,Nat.succ_mul]
    apply (Nat.mul_le_mul_left _ e).trans
    rw [← mul_assoc,pow_succ (p-a),mul_right_comm _ (p-a)]
    exact Nat.mul_le_mul_right _ (ih (by omega))

lemma loss_exp (hp : 0 < p) (hc : 2 ≤ c) (lo : p ≤ c*(p-a)) :
    p^p ≤ c^(4*a)*(p-a)^p := by
  have ha : a < p := by
    by_contra! bad
    rw [Nat.sub_eq_zero_of_le bad,mul_zero] at lo
    omega
  by_cases za : a = 0
  · simp [za]
  by_cases small : 2*a ≤ p
  · let q := p/(2*a)
    have low : 2*(q*a) ≤ p := by
      rw [mul_comm q,← mul_assoc]; exact Nat.mul_div_le _ _
    have high : p ≤ q*(4*a) := by
      have s : 0 < q := Nat.div_pos small (by omega)
      have u : p < (q+1)*(2*a) := (Nat.div_lt_iff_lt_mul (by omega)).mp (lt_add_one q)
      have v := Nat.mul_le_mul_right (2*a) (show q+1 ≤ 2*q by omega)
      exact u.le.trans (v.trans_eq (by ring))
    have mid : p^q ≤ c*(p-a)^q := by
      apply Nat.le_of_mul_le_mul_right _ hp
      calc
        _ ≤ p^q*(2*(p-q*a)) := Nat.mul_le_mul_left _ (by omega)
        _ = 2*(p^q*(p-q*a)) := by ring
        _ ≤ c*((p-a)^q*p) := Nat.mul_le_mul hc (bernoulli_left q (by omega))
        _ = _ := by ring
    have up := Nat.pow_le_pow_left mid (4*a)
    rw [← pow_mul,mul_pow,← pow_mul] at up
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le high
    rw [hr,pow_add,pow_add,← mul_assoc] at up
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=r) (show 0 < p-a by omega))
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le _ _) r)).trans up
  · apply (Nat.pow_le_pow_left lo p).trans
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))

lemma product_bound (hp : 0 < p) (hc : 2 ≤ c) (f : Fin t → ℕ)
    (lo : ∀ i, p ≤ c*(p-f i)) (cost : 4*∑ i, f i ≤ h*p) :
    p^t ≤ c^h * ∏ i, (p-f i) := by
  apply (Nat.pow_le_pow_iff_left hp.ne').mp
  have P := prod_le_prod (s:=univ) (fun i _ => loss_exp hp hc (lo i))
  rw [prod_const,card_univ,Fintype.card_fin,prod_mul_distrib,prod_pow_eq_pow_sum,
    prod_pow,← mul_sum,← pow_mul,mul_comm p t,pow_mul] at P
  rw [mul_pow,← pow_mul c]
  exact P.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) cost))

end
end SmallWitness
end

section
namespace SmallWitness
open Finset PairWitness
open scoped Classical
noncomputable section

variable {p t j r : ℕ}

abbrev Sites (t p : ℕ) := Fin t × Fin p
abbrev Holes (t j : ℕ) := ↥(powersetCard j (univ : Finset (Fin t)))
abbrev Code (t p : ℕ) := Fin t → Fin p
abbrev Entry (t j p : ℕ) := Holes t j × Code t p

def penalty (j : ℕ) := (2*j+2)^(4*j+2)

lemma penalty_pos (j : ℕ) : 0 < penalty j := by unfold penalty; positivity

lemma holes_size (D : Holes t j) : D.val.card = j :=
  (mem_powersetCard.mp D.property).2

lemma holes_count : Fintype.card (Holes t j) ≤ t^j := by
  rw [Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin]
  exact Nat.choose_le_pow _ _

def strip (W : Finset (Sites t p)) (i : Fin t) :=
  marks fun a => (i,a) ∈ W

lemma strip_sum (W : Finset (Sites t p)) : ∑ i, (strip W i).card = W.card := by
  have q := qty_curry (fun i a => (i,a) ∈ W)
  have eq : marks (fun z : Sites t p => (z.1,z.2) ∈ W) = W := by ext; simp
  unfold qty at q
  rw [eq] at q
  exact q.symm

lemma choose_holes (hj : j ≤ t) (W : Finset (Sites t p)) (cost : 2*W.card ≤ (2*j+1)*p) :
    ∃ D : Holes t j, ∀ i ∉ D.val, p ≤ (2*j+2)*(p-(strip W i).card) := by
  let f (i : Fin t) := (strip W i).card
  let H := marks fun i => (2*j+1)*p < (2*j+2)*f i
  have thin : H.card ≤ j := by
    by_contra! high
    have big := sum_lt_sum_of_nonempty (f:=fun _ => (2*j+1)*p)
      (g:=fun i => (2*j+2)*f i) (card_pos.mp (show 0 < H.card by omega))
      (fun _ hi => by simpa [H] using hi)
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,← mul_sum] at big
    have sub : ∑ i ∈ H, f i ≤ W.card := by
      rw [← strip_sum W]
      exact sum_le_sum_of_subset (subset_univ _)
    apply big.not_ge
    calc
      _ ≤ (2*j+2)*W.card := Nat.mul_le_mul_left _ sub
      _ = (j+1)*(2*W.card) := by ring
      _ ≤ (j+1)*((2*j+1)*p) := Nat.mul_le_mul_left _ cost
      _ ≤ _ := Nat.mul_le_mul_right _ high
  have enough : j ≤ (univ : Finset (Fin t)).card := by simpa
  obtain ⟨D,sub,all,sz⟩ := exists_subsuperset_card_eq (subset_univ _) thin enough
  refine ⟨⟨D,mem_powersetCard.mpr ⟨all,sz⟩⟩,fun i out => ?_⟩
  have q : (2*j+2)*(strip W i).card ≤ (2*j+1)*p :=
    le_of_not_gt fun large => out (sub (mem_marks.mpr large))
  rw [Nat.mul_sub]
  have eq : (2*j+2)*p=(2*j+1)*p+p := by ring
  omega

def row (a : Entry t j p) :=
  marks fun z : Sites t p => z.1 ∉ a.1.val ∧ a.2 z.1 = z.2

def free (D : Holes t j) (W : Finset (Sites t p)) (i : Fin t) :=
  if i ∈ D.val then (∅ : Finset (Fin p)) else strip W i

lemma plenty_of_codes (hp : 0 < p) (hj : j ≤ t)
    (W : Finset (Sites t p)) (cost : 2*W.card ≤ (2*j+1)*p) :
    ∃ D : Holes t j, Fintype.card (Code t p) ≤ penalty j *
      qty (fun f : Code t p => ¬Meets W (row (D,f))) := by
  obtain ⟨D,bd⟩ := choose_holes hj W cost
  refine ⟨D,?_⟩
  let g (i) := (free D W i).card
  have lo (i) : p ≤ (2*j+2)*(p-g i) := by
    by_cases hi : i ∈ D.val
    · simp only [g,free,ite_eq_left hi,card_empty,Nat.sub_zero]
      exact Nat.le_mul_of_pos_left _ (by omega)
    · simpa [g,free,hi] using bd i hi
  have total : ∑ i, g i ≤ W.card := by
    rw [← strip_sum]
    apply sum_le_sum
    intro i _
    by_cases hi : i ∈ D.val <;> simp [g,free,hi]
  have sum : 4*∑ i, g i ≤ (4*j+2)*p := by
    rw [show (4*j+2)*p = 2*((2*j+1)*p) by ring]
    omega
  have good := product_bound hp (show 2 ≤ 2*j+2 by omega) g lo sum
  let A (i) := (free D W i)ᶜ
  have ok : Fintype.piFinset A ⊆ marks (fun f : Code t p => ¬Meets W (row (D,f))) := by
    intro f hf
    apply mem_marks.mpr
    rintro ⟨⟨i,a⟩,hw,ha⟩
    have z : i ∉ D.val ∧ f i = a := by simpa [row] using ha
    have miss : f i ∉ free D W i := mem_compl.mp (Fintype.mem_piFinset.mp hf i)
    exact miss (by simp [free,z.1,z.2,strip,hw])
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  apply good.trans
  apply Nat.mul_le_mul_left
  apply le_trans _ (card_le_card ok)
  rw [Fintype.card_piFinset]
  simp [A,g,card_compl]

end
end SmallWitness
end

section
namespace ThresholdWitness
open Finset PairWitness SmallWitness
open scoped Classical
noncomputable section

variable {A B Y I : Type*} {n r : ℕ}

lemma projected [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B] [Fintype Y]
    (P : (B → Y) → Prop) (e : B → A) (inj : Function.Injective e) :
    Fintype.card (B → Y) * qty (fun f : A → Y => P (f ∘ e)) =
      Fintype.card (A → Y) * qty P := by
  let swap : ((A → Y) × (B → Y)) → ((A → Y) × (B → Y)) :=
    fun t => (Function.extend e t.2 t.1,t.1 ∘ e)
  have inv : Function.Involutive swap := by
    intro t
    apply Prod.ext
    · funext a
      by_cases h : ∃ b, e b = a
      · obtain ⟨b,rfl⟩ := h
        exact inj.extend_apply (t.1 ∘ e) _ b
      simp only [swap,Function.extend_apply' _ _ _ h]
    funext b
    exact inj.extend_apply t.2 t.1 b
  have z := qty_equiv (inv.toPerm swap) (fun t => P t.2)
  change qty (fun t : (A → Y) × (B → Y) => P (t.1 ∘ e)) = qty (fun t : (A → Y) × (B → Y) => P t.2) at z
  rw [qty_curry (fun f : A → Y => fun _ : B → Y => P (f ∘ e)),qty_curry
    (fun _ : A → Y => fun g : B → Y => P g),qty_swap (fun f : A → Y => fun _ : B → Y => P (f ∘ e))] at z
  simpa only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] using z

def group_bad (R : I → A → Prop) (S : Holes n r) (f : Fin n → A) :=
  ∃ i, ∀ p ∈ S.val, R i (f p)

def slot (S : Holes n r) (i : Fin r) : Fin n :=
  ((equivFinOfCardEq (holes_size S)).symm i).val

lemma slot_inj (S : Holes n r) : Function.Injective (slot S) := by
  intro i j h
  exact (equivFinOfCardEq (holes_size S)).symm.injective (Subtype.ext h)

lemma slot_mem (S : Holes n r) (i : Fin r) : slot S i ∈ S.val :=
  ((equivFinOfCardEq (holes_size S)).symm i).property

lemma slot_onto (S : Holes n r) (u : Fin n) (h : u ∈ S.val) :
    ∃ i, slot S i = u := by
  refine ⟨equivFinOfCardEq (holes_size S) ⟨u,h⟩,?_⟩
  simp [slot]

lemma slot_count [Fintype Y] [Nonempty Y] {L D : ℕ}
    (R : I → A → Prop) (S : Holes n r) (f : Y → A)
    (small : L * qty (fun z : Fin r → Y => joint R r (f ∘ z)) ≤ D*Fintype.card (Fin r → Y)) :
    L*qty (fun z : Fin n → Y => group_bad R S (f ∘ z)) ≤ D*Fintype.card (Fin n → Y) := by
  let P (z : Fin r → Y) := joint R r (f ∘ z)
  have eq : qty (fun z : Fin n → Y => group_bad R S (f ∘ z)) =
      qty (fun z : Fin n → Y => P (z ∘ slot S)) := by
    apply qty_congr
    intro z
    constructor
    · rintro ⟨i,all⟩
      exact ⟨i,fun p => all _ (slot_mem S p)⟩
    rintro ⟨i,all⟩
    refine ⟨i,fun p hp => ?_⟩
    obtain ⟨q,rfl⟩ := slot_onto S p hp
    exact all q
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α:=Fin r → Y))
  rw [eq,mul_left_comm,projected P _ (slot_inj S),mul_left_comm L]
  exact (Nat.mul_le_mul_left (Fintype.card (Fin n → Y)) small).trans_eq (by ring)

end
end ThresholdWitness
end

section
namespace ThresholdWitness
open Finset PairWitness SmallWitness
open scoped Classical
noncomputable section

variable {A I Y : Type*} {j w r L D : ℕ} (R : I → A → Prop)

lemma alter (hr : 0 < r) (g : Fin (j+w) → A)
    (few : qty (fun S : Holes (j+w) r => group_bad R S g) ≤ w) :
    Many R j r := by
  let bad := marks (fun S : Holes (j+w) r => group_bad R S g)
  let pick (S : Holes (j+w) r) := slot S ⟨0,hr⟩
  let del := bad.image pick
  have cap : del.card ≤ w := card_image_le.trans few
  have rem : j ≤ ((univ : Finset (Fin (j+w))) \ del).card := by
    refine le_trans ?_ (le_card_sdiff _ _)
    rw [card_fin]
    omega
  obtain ⟨U,sub,sz⟩ := exists_subset_card_eq rem
  let W : Holes (j+w) j := ⟨U,mem_powersetCard.mpr ⟨subset_univ _,sz⟩⟩
  refine ⟨g ∘ slot W,fun i => ?_⟩
  by_contra! fail
  obtain ⟨P,all,card⟩ := exists_subset_card_eq fail
  have cp : (P.image (slot W)).card = r := (card_image_of_injective _ (slot_inj W)).trans card
  let Q : Holes (j+w) r := ⟨P.image (slot W),mem_powersetCard.mpr ⟨subset_univ _,cp⟩⟩
  have seen : Q ∈ bad := by
    refine mem_marks.mpr ⟨i,?_⟩
    intro p hp
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
    exact (mem_marks (p:=fun p => R i ((g ∘ slot W) p))).mp (all ht)
  have chosen : pick Q ∈ del := mem_image_of_mem _ seen
  have hq : pick Q ∈ P.image (slot W) := slot_mem Q _
  obtain ⟨p,_,eq⟩ := mem_image.mp hq
  exact (mem_sdiff.mp (sub (show pick Q ∈ U by rw [← eq]; exact slot_mem W p))).2 chosen

lemma rare_count [Fintype Y] [Nonempty Y] (f : Y → A) (hr : 0 < r)
    (small : L * qty (fun z : Fin r → Y => joint R r (f ∘ z)) ≤ D*Fintype.card (Fin r → Y))
    (gap : D*Nat.choose (j+w) r < (w+1)*L) : Many R j r := by
  let N := Fin (j+w) → Y
  let P (S : Holes (j+w) r) (z : N) := group_bad R S (f ∘ z)
  by_contra fail
  have large (z : N) : w+1 ≤ qty (fun S => P S z) := by
    exact Nat.lt_of_not_ge fun h => fail (alter R hr (f ∘ z) h)
  have many := sum_le_sum (s:=univ) (fun z _ => large z)
  rw [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,← qty_swap P] at many
  have once (S : Holes (j+w) r) : L*qty (P S) ≤ D*Fintype.card N := slot_count R S f small
  have total := sum_le_sum (s:=univ) (fun S _ => once S)
  rw [← mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,Fintype.card_coe,
    card_powersetCard,card_fin] at total
  have bad := (Nat.mul_le_mul_left L many).trans total
  exact (Nat.mul_lt_mul_of_pos_right gap (Fintype.card_pos (α:=N))).not_ge
    ((by ring : (w+1)*L*Fintype.card N = L*(Fintype.card N*(w+1))).trans_le
      (bad.trans_eq (by ring)))

end
end ThresholdWitness
end

section
namespace ThresholdWitness
open Finset PairWitness SmallWitness
open scoped Classical
noncomputable section

universe u
variable {I : Type u} {A : Type*} [Fintype I] (R : I → A → Prop) {j w l u r T F : ℕ}

lemma hard_many (few : Forward R r l r T) (hr : 0 < r) (hl : 1 < l) (gap : 2*T*Nat.choose (j+w) r < (w+1)*l^r)
    (fail : ¬Many R j r) :
    heavy (fun a i => i ∈ missesOf R a) (2*(4*(r*l))) := by
  by_contra low
  let h := Fintype.card I+1
  have ph : 0 < h := Nat.succ_pos _
  have pc : 0 < 4*(r*l) := by positivity
  have cnt : Fintype.card I ≤ 2^h := (Nat.le_succ _).trans Nat.lt_two_pow_self.le
  obtain ⟨f,bd⟩ := few_rounds (missesOf R) pc cnt h low
  have light (i) : 2*(r*l)*qty (fun y => R i (f y)) ≤ Fintype.card (Fin (4*(r*l)*h)) := by
    have eq := qty_congr (fun y => (mem_marks (p:=fun a => R a (f y)) (y:=i)))
    rw [← eq,Fintype.card_fin]
    exact (Nat.mul_le_mul_left _ (bd i)).trans_eq (by ring)
  let : Nonempty (Fin (4*(r*l)*h)) := ⟨⟨0,Nat.mul_pos pc ph⟩⟩
  exact fail (rare_count R f hr (fraction R f few hl light) gap)

theorem robust_many (hr : 0 < r) (hl : 1 < l) (hu : 1 < u)
    (rows : Forward R r l r T) (first : 2*T*Nat.choose (j+w) r < (w+1)*l^r)
    (cols : Backward R (32*(r*l)*u) (u/4) F) (second : 2*F < 2^(u/4))
    (localPass : LocalPass R (32*(r*l)*u)) : Many R j r := by
  obtain ⟨a,_⟩ := localPass ∅ (by simp)
  by_contra fail
  obtain ⟨weights,pos,high⟩ := hard_many R rows hr hl first fail
  have live : Nonempty I := by
    by_contra h
    exact fail ⟨fun _ => a,fun i => (h ⟨i⟩).elim⟩
  obtain ⟨i⟩ := live
  let : Nonempty (Tickets weights) := ⟨⟨i,⟨0,pos i⟩⟩⟩
  let f (x : Tickets weights) := x.1
  have mass (b) : Fintype.card (Tickets weights) ≤ 16*(r*l)*qty (fun x => R (f x) b) := by
    have eq := qty_congr (fun y : Tickets weights =>
      (mem_marks (p:=fun i => R i b) (y:=y.1)))
    unfold f
    rw [← eq,ticket_count,ticket_hit weights (fun i => i ∈ marks fun a => R a b)]
    exact (high b).trans (Nat.mul_le_mul_right _ (by omega))
  exact from_heavy R f (by positivity) hu cols second mass localPass

end
end ThresholdWitness
end

section
namespace ThresholdWitness
open Finset PairWitness SmallWitness
open scoped Classical
noncomputable section

universe u
variable {I : Type u} {X A L : Type*} [LinearOrder L] {k d e j l r s : ℕ}
variable (E : I → Finset X) (x : A → Fin k → X)
variable (score : A → Finset (Fin k) → L) (q : I → L)

def pattern (i : I) (a : A) := marks fun p => x a p ∈ E i
def failed (i : I) (a : A) := score a (pattern E x i a) < q i

variable [Fintype I] [Fintype X]

lemma first_bound (vc : primal E ≤ d) :
    Forward (failed E x score q) j l r ((j*(l-1+1)*k+1)^d) := by
  intro z
  let W := Fin j × Option (Fin (l-1))
  let f (w : W × Fin k) := x (z w.1) w.2
  let R (i : I) (y : X) := y ∈ E i
  let g (i : I) := marks fun w => R i (f w)
  have cmp : (traces R f).card ≤ (j*(l-1+1)*k+1)^d := by
    have t := slots_bound R f vc
    unfold W at t
    rwa [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_option,
      Fintype.card_fin,Fintype.card_fin] at t
  apply le_trans _ cmp
  apply chain_count _ _ g _ (fun i => mem_traces.mpr ⟨i,rfl⟩)
  intro i h eq
  have same (p : W) : pattern E x i (z p) = pattern E x h (z p) := by
    ext b
    have c := congrArg (fun U => (p,b) ∈ U) eq
    simpa [pattern,g,R,f] using c
  rcases le_total (q i) (q h) with le|le
  · left
    intro p hp
    unfold failed at *
    rw [← same]
    exact hp.trans_le le
  right
  intro p hp
  unfold failed at *
  rw [same]
  exact hp.trans_le le

def ScoreBound (s : ℕ) :=
  ∀ (H : Type u) [Fintype H] (f : H → A) (W : Type) [Fintype W]
    (M : W → Finset (Fin k)) (c : W → L),
    (traces (fun h w => score (f h) (M w) < c w) id).card ≤ (Fintype.card W+1)^s

lemma second_bound (du : dual E ≤ e) (cost : ScoreBound.{u} score s) (m r : ℕ) :
    Backward (failed E x score q) m r ((2*m+1)^(e*k+s)) := by
  intro H inst f g
  let W := Fin m × Option Unit
  let R (y : X) (i : I) := y ∈ E i
  let V := traces R g
  let loc (h : H) (p : Fin k) : ↥V :=
    ⟨marks (fun z => R (x (f h) p) (g z)),mem_traces.mpr ⟨x (f h) p,rfl⟩⟩
  let M (v : Fin k → ↥V) (w : W) := marks fun p => w ∈ (v p).val
  let U (v : Fin k → ↥V) := traces (fun h w => score (f h) (M v w) < q (g w)) id
  have card : Fintype.card W = 2*m := by
    unfold W
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_option,Fintype.card_unit,mul_comm]
  have size : (univ : Finset (Fin k → ↥V)).card ≤ (2*m+1)^(e*k) := by
    rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,pow_mul]
    have a := slots_bound R g du
    rw [card] at a
    exact Nat.pow_le_pow_left a k
  have sub : traces (fun h i => failed E x score q i (f h)) g ⊆ univ.biUnion U := by
    intro S hs
    obtain ⟨h,rfl⟩ := mem_traces.mp hs
    refine mem_biUnion.mpr ⟨loc h,mem_univ _,mem_traces.mpr ⟨h,?_⟩⟩
    have eq (w) : M (loc h) w = pattern E x (g w) (f h) := by
      ext p
      simp [pattern,M,loc,R]
    ext w
    simp [failed,eq]
  apply (basis_le _ _).trans
  apply (card_le_card sub).trans
  rw [pow_add]
  apply le_trans _ (Nat.mul_le_mul_right _ size)
  apply card_biUnion_le_card_mul
  intro v _
  have p := cost H f W (M v) (q ∘ g)
  rw [card] at p
  exact p

end
end ThresholdWitness
end

section
namespace ThresholdWitness
open Finset PairWitness SmallWitness
open scoped Classical
noncomputable section

universe u
variable {I : Type u} {X A L : Type*} [LinearOrder L] {k d e j l r s h : ℕ}
variable [Fintype X] [Fintype I] (E : I → Finset X) (x : A → Fin k → X)
variable (score : A → Finset (Fin k) → L) (q : I → L)

def lengthBound (j l h z : ℕ) := 32*(j*l)*SmallWitness.rounds h z 1

theorem criterion (vc : primal E ≤ d) (du : dual E ≤ e)
    (cost : ScoreBound.{u} score s) (hj : 0 < j) (hl : 1 < l)
    (gap : 2*(j*l*k+1)^d < l^r)
    (fit : 256*(j*l)*(e*k+s+2)+1 ≤ 2^h)
    (good : LocalPass (failed E x score q) (lengthBound j l h (e*k+s))) :
    Many (failed E x score q) j r := by
  have first := first_bound (j:=j) (l:=l) (r:=r) E x score q vc
  rw [Nat.sub_add_cancel (show 1 ≤ l by omega)] at first
  have space : 256*(j*l)*((e*k+s)*1+2)+1 ≤ 2^h := by simpa
  have endgame := twice_below space
  rw [pow_one] at endgame
  exact robust _ hj hl (by unfold SmallWitness.rounds; omega) first gap
    (second_bound E x score q du cost _ _) endgame good

lemma fixed (g : Finset (Fin k) → L) : ScoreBound.{u} (fun _ : A => g) 0 := by
  intro H inst f W order M c
  rw [pow_zero]
  let F := marks fun w => g (M w) < c w
  have sub : traces (fun _ : H => fun w => g (M w) < c w) id ⊆ {F} := by
    intro B hB
    obtain ⟨z,rfl⟩ := mem_traces.mp hB
    exact mem_singleton_self _
  exact (card_le_card sub).trans (card_singleton _).le

def lack (b : I → ℕ) (i : I) (a : A) :=
  qty (fun p => x a p ∈ E i) < b i

theorem multicover (b : I → ℕ) (vc : primal E ≤ d) (du : dual E ≤ e)
    (hj : 0 < j) (hl : 1 < l) (gap : 2*(j*l*k+1)^d < l^r)
    (fit : 256*(j*l)*(e*k+2)+1 ≤ 2^h)
    (good : LocalPass (lack E x b) (lengthBound j l h (e*k))) :
    ∃ f : Fin j → A, ∀ i, qty (fun p => lack E x b i (f p)) < r :=
  criterion E x (fun _ => Finset.card) b vc du (fixed Finset.card) hj hl gap fit good

end
end ThresholdWitness
end

section
namespace ThresholdWitness
open Finset PairWitness SmallWitness
open scoped Classical
noncomputable section

universe u
variable {Y H A : Type*} [Fintype Y] [Fintype H] {p k : ℕ}
variable (v : Y → Fin p → ℝ) (w : H → (Fin p → ℝ) →ₗ[ℝ] ℝ) (c : Y → ℝ)

lemma sign_control : dim (fun h y => w h (v y) < c y) ≤ p := by
  let R (h : H) (y : Y) := w h (v y) < c y
  unfold dim vcDim
  apply Finset.sup_le_iff.mpr
  intro U hu
  have sh : (traces R id).Shatters U := mem_shatterer.mp hu
  have repr (z : Y → Prop) : ∃ h, ∀ i : ↥U, w h (v i.val) < c i.val ↔ z i.val := by
    obtain ⟨S,hs,cut⟩ := sh (filter_subset z U)
    obtain ⟨h,rfl⟩ := mem_traces.mp hs
    refine ⟨h,fun i => ?_⟩
    have eq := congrArg (fun T => i.val ∈ T) cut
    simpa only [mem_inter,mem_filter,mem_marks,id_eq,i.property,true_and,R,eq_iff_iff] using eq
  let a (i : ↥U) := v i.val
  suffices ind : LinearIndependent ℝ a by
    have n := ind.fintype_card_le_finrank
    rwa [Fintype.card_coe,Module.finrank_pi,Fintype.card_fin] at n
  by_contra dep
  obtain ⟨b,zero,i,live⟩ := Fintype.not_linearIndependent_iff.mp dep
  have match_sign (q : ↥U → ℝ) :
      ∃ h, ∀ i : ↥U, w h (a i) < c i.val ↔ 0 < q i := by
    let z (y : Y) := ∃ h : y ∈ U, 0 < q ⟨y,h⟩
    obtain ⟨h,ok⟩ := repr z
    refine ⟨h,fun t => (ok t).trans ?_⟩
    constructor
    · rintro ⟨_,yes⟩
      exact yes
    exact fun yes => ⟨t.property,yes⟩
  obtain ⟨f,yes⟩ := match_sign b
  obtain ⟨g,no⟩ := match_sign (-b)
  have strict (z : ↥U) (nz : b z ≠ 0) : b z*w f (a z) < b z*w g (a z) := by
    rcases lt_or_gt_of_ne nz with l|h
    · have y : w g (a z) < c z.val := (no z).mpr (by simpa)
      have x := le_of_not_gt (mt (yes z).mp l.not_gt)
      exact mul_lt_mul_of_neg_left (lt_of_lt_of_le y x) l
    have x := (yes z).mpr h
    have y : c z.val ≤ w g (a z) := le_of_not_gt (mt (no z).mp (by simpa using h.le))
    exact mul_lt_mul_of_pos_left (lt_of_lt_of_le x y) h
  have weak (z : ↥U) (_ : z ∈ univ) : b z*w f (a z) ≤ b z*w g (a z) := by
    by_cases eq : b z = 0
    · simp [eq]
    exact (strict z eq).le
  have less := sum_lt_sum weak ⟨i,mem_univ _,strict i live⟩
  have eq (h : H) : ∑ z, b z*w h (a z) = 0 := by
    have t := congrArg (w h) zero
    simpa only [map_sum,map_smul,map_zero,smul_eq_mul] using t
  rw [eq,eq] at less
  exact (lt_irrefl _ less)

lemma features (F : Finset (Fin k) → Fin p → ℝ) (Q : A → (Fin p → ℝ) →ₗ[ℝ] ℝ) :
    ScoreBound.{u} (fun a B => Q a (F B)) p := by
  intro U inst f W fin M q
  exact slots_bound _ id (sign_control (F ∘ M) (Q ∘ f) q)

def prices (w : A → Fin k → ℝ) (a : A) : (Fin k → ℝ) →ₗ[ℝ] ℝ where
  toFun g := ∑ i, g i * w a i
  map_add' g h := by simp [add_mul,sum_add_distrib]
  map_smul' u g := by simp [mul_sum,mul_assoc]

def paid (w : A → Fin k → ℝ) (a : A) (S : Finset (Fin k)) :=
  ∑ i ∈ S, w a i

lemma by_price (w : A → Fin k → ℝ) : ScoreBound.{u} (paid w) k := by
  let F (S : Finset (Fin k)) (i : Fin k) := if i ∈ S then (1:ℝ) else 0
  have eq : paid w = fun a S => prices w a (F S) := by
    funext a S
    change ∑ i ∈ S, w a i = ∑ i, F S i * w a i
    simp [F,ite_mul,sum_ite_mem]
  rw [eq]
  exact features F (prices w)

variable {I : Type u} {X : Type*} [Fintype I] [Fintype X]
variable (E : I → Finset X) (x : A → Fin k → X) (w : A → Fin k → ℝ) (q : I → ℝ)
variable {d e j l r h : ℕ}

def shortage (i : I) (a : A) := (∑ b : Fin k with x a b ∈ E i, w a b) < q i

theorem real_quota (vc : primal E ≤ d) (du : dual E ≤ e)
    (hj : 0 < j) (hl : 1 < l) (gap : 2*(j*l*k+1)^d < l^r)
    (fit : 256*(j*l)*(e*k+k+2)+1 ≤ 2^h)
    (good : LocalPass (shortage E x w q) (lengthBound j l h (e*k+k))) :
    ∃ f : Fin j → A, ∀ i, qty (fun p => shortage E x w q i (f p)) < r := by
  have eq : shortage E x w q = failed E x (paid w) q := by
    funext i a
    have z : pattern E x i a = univ.filter (fun b => x a b ∈ E i) := by
      ext b; simp [pattern]
    simp only [shortage,failed,paid,z]
  rw [eq] at good ⊢
  exact criterion E x (paid w) q vc du (by_price w) hj hl gap fit good

end
end ThresholdWitness
end

section
namespace ThresholdWitness
open Finset PairWitness SmallWitness
open scoped Classical
noncomputable section

universe u
variable {I : Type u} {X A L : Type*} [LinearOrder L] {k d e j l r s h extra : ℕ}
variable [Fintype X] [Fintype I] (E : I → Finset X) (x : A → Fin k → X)
variable (score : A → Finset (Fin k) → L) (q : I → L)

theorem criterion_many (vc : primal E ≤ d) (du : dual E ≤ e)
    (cost : ScoreBound.{u} score s) (hr : 0 < r) (hl : 1 < l)
    (gap : 2*(r*l*k+1)^d * Nat.choose (j+extra) r < (extra+1)*l^r)
    (fit : 256*(r*l)*(e*k+s+2)+1 ≤ 2^h)
    (good : LocalPass (failed E x score q) (lengthBound r l h (e*k+s))) :
    Many (failed E x score q) j r := by
  have first := first_bound (j:=r) (l:=l) (r:=r) E x score q vc
  rw [Nat.sub_add_cancel (show 1 ≤ l by omega)] at first
  have space : 256*(r*l)*((e*k+s)*1+2)+1 ≤ 2^h := by simpa
  have endgame := twice_below space
  rw [pow_one] at endgame
  exact robust_many _ hr hl (by unfold SmallWitness.rounds; omega) first gap
    (second_bound E x score q du cost _ _) endgame good

theorem multicover_many (b : I → ℕ) (vc : primal E ≤ d) (du : dual E ≤ e)
    (hr : 0 < r) (hl : 1 < l) (gap : 2*(r*l*k+1)^d * Nat.choose (j+extra) r < (extra+1)*l^r)
    (fit : 256*(r*l)*(e*k+2)+1 ≤ 2^h)
    (good : LocalPass (lack E x b) (lengthBound r l h (e*k))) :
    ∃ f : Fin j → A, ∀ i, qty (fun p => lack E x b i (f p)) < r :=
  criterion_many E x (fun _ => Finset.card) b vc du (fixed Finset.card) hr hl gap fit good

theorem real_quota_many (w : A → Fin k → ℝ) (q : I → ℝ) (vc : primal E ≤ d) (du : dual E ≤ e)
    (hr : 0 < r) (hl : 1 < l) (gap : 2*(r*l*k+1)^d * Nat.choose (j+extra) r < (extra+1)*l^r)
    (fit : 256*(r*l)*(e*k+k+2)+1 ≤ 2^h)
    (good : LocalPass (shortage E x w q) (lengthBound r l h (e*k+k))) :
    ∃ f : Fin j → A, ∀ i, qty (fun p => shortage E x w q i (f p)) < r := by
  have eq : shortage E x w q = failed E x (paid w) q := by
    funext i a
    have z : pattern E x i a = univ.filter (fun b => x a b ∈ E i) := by
      ext b; simp [pattern]
    simp only [shortage,failed,paid,z]
  rw [eq] at good ⊢
  exact criterion_many E x (paid w) q vc du (by_price w) hr hl gap fit good

end
end ThresholdWitness
end

theorem Conjectures.AiFoundations.RepeatedWeightedQuotaPlans :
  (by
  classical
  exact let dim := fun (I X : Type) [Fintype I] [Fintype X] (H : I → X → Prop) =>
      (Finset.univ.image (fun i => Finset.univ.filter (H i))).vcDim
    ∀ (I X A : Type) [Fintype I] [Fintype X] (k d e r l j b h : ℕ)
      (E : I → Finset X) (x : A → Fin k → X) (w : A → Fin k → ℝ) (q : I → ℝ),
      let fails := fun i a => (∑ p : Fin k with x a p ∈ E i, w a p) < q i
      dim I X (fun i x => x ∈ E i) ≤ d → dim X I (fun x i => x ∈ E i) ≤ e →
      0 < r → r ≤ j → 1 < l → 2*(r*l*k+1)^d * Nat.choose (j+b) r < (b+1)*l^r →
      256*(r*l)*(e*k+k+2)+1 ≤ 2^h →
      (∀ S : Finset I, S.card ≤ 32*(r*l)*(4*((e*k+k)*(2*h+2)+2)) → ∃ a, ∀ i ∈ S, ¬fails i a) →
      ∃ f : Fin j → A, ∀ i, (Finset.univ.filter (fun p => fails i (f p))).card < r) := by
  classical
  intro dim I X A _ _ k d e r l j b h E x w q fails vc du hr _ hl g fit good
  exact ThresholdWitness.real_quota_many E x (r:=r) (j:=j) (l:=l) (extra:=b) (d:=d)
    (e:=e) (h:=h) w q vc du hr hl g fit (by
      unfold ThresholdWitness.LocalPass ThresholdWitness.lengthBound SmallWitness.rounds SmallWitness.depth
      rw [Nat.mul_one]
      exact good)
