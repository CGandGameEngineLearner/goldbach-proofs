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
namespace PairWitness.Sparse
open Finset
open scoped Classical
noncomputable section
variable {l w r b z : ℕ}

abbrev Label (l w : ℕ) := Fin l × Fin w
abbrev Address (l w : ℕ) := Fin l → Fin w

def On (p : Label l w) (g : Address l w) := g p.1 = p.2

def Touch (S : Finset (Label l w)) (g : Address l w) :=
  ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ On p g ∧ On q g

lemma touch_bound (hw : 0 < w) (S : Finset (Label l w)) :
    w^2 * qty (Touch S) ≤ S.card^2 * Fintype.card (Address l w) := by
  let : Nonempty (Fin w) := ⟨⟨0,hw⟩⟩
  let Q (a : Label l w × Label l w) (g : Address l w) :=
    a.1 ≠ a.2 ∧ On a.1 g ∧ On a.2 g
  have cov (g : Address l w) (hg : Touch S g) : ∃ a ∈ S ×ˢ S, Q a g := by
    obtain ⟨p,hp,q,hq,ok⟩ := hg
    exact ⟨(p,q),mem_product.mpr ⟨hp,hq⟩,ok⟩
  have each (a : Label l w × Label l w) (_ : a ∈ S ×ˢ S) :
      qty (Q a) ≤ Fintype.card (Address l w)/w^2 := by
    by_cases ne : a.1 = a.2
    · simp [qty_sum,Q,ne]
    have bd := qty_pins (show 2 ≤ ({a.1,a.2} : Finset (Label l w)).card by rw [card_pair ne])
    rw [Fintype.card_fin] at bd
    rw [Nat.le_div_iff_mul_le (Nat.pow_pos hw),mul_comm]
    apply le_trans _ bd
    apply Nat.mul_le_mul_left
    apply qty_mono
    intro g hg p hp
    rcases mem_insert.mp hp with rfl|eq
    · exact hg.2.1
    rw [mem_singleton.mp eq]
    exact hg.2.2
  have bound := qty_union Q cov each
  apply (Nat.mul_le_mul_left _ bound).trans
  rw [card_product,← sq,mul_left_comm]
  exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)

def width (r l : ℕ) := l^(16*r-1)
def total (r l : ℕ) := l^(16*r)
def copies (r l : ℕ) := l^(16*r+2)
def cut (r b z : ℕ) := 8*r*b*z

abbrev Tag (r l : ℕ) := Label l (width r l)
abbrev Code (r l : ℕ) := Address l (width r l)
abbrev Draw (r l : ℕ) := Fin (copies r l) → Code r l

lemma grid_size (hr : 0 < r) (l : ℕ) : Fintype.card (Tag r l) = total r l := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  unfold total width
  rw [mul_comm,← pow_succ,Nat.sub_add_cancel (by omega)]

lemma scale (hr : 0 < r) (le : b ≤ total r l) (hz : b ≤ z^r) :
    b ≤ z*l^(16*(r-1)) := by
  by_cases h : z ≤ l^16
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    rw [pow_succ] at hz
    rw [Nat.succ_sub_one,pow_mul,mul_comm]
    exact hz.trans (Nat.mul_le_mul_right z (Nat.pow_le_pow_left h t))
  · have e : total r l = l^16*l^(16*(r-1)) := by
      unfold total
      rw [← pow_add,show 16+16*(r-1)=16*r by omega]
    rw [e] at le
    exact le.trans (Nat.mul_le_mul_right _ (le_of_not_ge h))

lemma spacing (hr : 0 < r) (le : b ≤ total r l) (hz : b ≤ z^r) :
    l^12*(8*copies r l)*b^2 ≤ cut r b z*(width r l)^2 := by
  have step := scale hr le hz
  have exp : l^12*copies r l*l^(16*(r-1)) = (width r l)^2 := by
    unfold width copies
    rw [← pow_add,← pow_add,← pow_mul]
    congr 1
    omega
  calc
    _ = 8*b*(l^12*copies r l*b) := by ring
    _ ≤ 8*b*(l^12*copies r l*(z*l^(16*(r-1)))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ step)
    _ = 8*b*z*(width r l)^2 := by rw [← exp]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (show 8 ≤ 8*r by omega)))

lemma saves (hl : 1 < l) (hr : 0 < r) (hb : 0 < b) (hz : 0 < z) :
    2*(total r l+1)*(total r l)^b ≤ (l^12)^cut r b z := by
  have n : 0 < total r l := Nat.pow_pos (by omega)
  have a : 2*(total r l+1) ≤ l^2*total r l := by
    have le : 4 ≤ l^2 := Nat.pow_le_pow_left (show 2 ≤ l from hl) 2
    nlinarith only [n,Nat.mul_le_mul_right (total r l) le]
  apply (Nat.mul_le_mul_right _ a).trans
  unfold total
  rw [← pow_add,← pow_mul,← pow_add,← pow_mul]
  apply Nat.pow_le_pow_right (by omega)
  unfold cut
  have x : r ≤ r*b := Nat.le_mul_of_pos_right _ hb
  have y := Nat.le_mul_of_pos_right (r*b) hz
  nlinarith only [hr,x,y]

end
end PairWitness.Sparse
end

section
namespace PairWitness.Sparse
open Finset
open scoped Classical
noncomputable section
variable {r l z : ℕ}

def touched (g : Draw r l) (S : Finset (Tag r l)) :=
  marks (fun i => Touch S (g i))

def Over (S : Finset (Tag r l)) (g : Draw r l) :=
  ∃ z : ℕ, S.card ≤ z^r ∧ 16*r*(S.card-1)*z < (touched g S).card

lemma fixed (hl : 1 < l) (hr : 0 < r) (S : Finset (Tag r l))
    (hb : 0 < S.card) (hz : S.card ≤ z^r) :
    2*(total r l+1)*(total r l)^S.card *
      qty (fun g : Draw r l => cut r S.card z ≤ (touched g S).card) ≤ Fintype.card (Draw r l) := by
  have hw : 0 < width r l := Nat.pow_pos (by omega)
  let : Nonempty (Fin (width r l)) := ⟨⟨0,hw⟩⟩
  have zp : 0 < z := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,zero_pow hr.ne'] at hz
    omega
  have room : l^12*(8*Fintype.card (Fin (copies r l)))*qty (Touch S) ≤
      cut r S.card z*Fintype.card (Code r l) := by
    rw [Fintype.card_fin]
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=2) hw)
    have small := touch_bound hw S
    have le := spacing hr ((card_le_univ S).trans (grid_size hr l).le) hz
    rw [mul_comm ((width r l)^2)] at small
    calc
      _ = l^12*(8*copies r l)*(qty (Touch S)*(width r l)^2) := by rw [mul_assoc]
      _ ≤ l^12*(8*copies r l)*(S.card^2*Fintype.card (Code r l)) :=
        Nat.mul_le_mul_left _ small
      _ = l^12*(8*copies r l)*S.card^2*Fintype.card (Code r l) := by rw [mul_assoc (l^12*_)]
      _ ≤ cut r S.card z*(width r l)^2*Fintype.card (Code r l) := Nat.mul_le_mul_right _ le
      _ = _ := by ring
  have hk : 0 < cut r S.card z := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hr) hb) zp
  exact (Nat.mul_le_mul_right _ (saves hl hr hb zp)).trans (overload _ hk room)

lemma one_set (hl : 1 < l) (hr : 0 < r) (S : Finset (Tag r l)) :
    2*(total r l+1)*(total r l)^S.card * qty (Over S) ≤ Fintype.card (Draw r l) := by
  by_cases z : ∃ x : ℕ, S.card ≤ x^r
  · by_cases big : 1 < S.card
    · apply le_trans _ (fixed hl hr S (by omega) (Nat.find_spec z))
      apply Nat.mul_le_mul_left
      apply qty_mono
      rintro g ⟨x,hx,high⟩
      exact (Nat.mul_le_mul (show 8*r*S.card ≤ 16*r*(S.card-1) from calc
        _ = r*(8*S.card) := by ring
        _ ≤ r*(16*(S.card-1)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring) (Nat.find_min' z hx)).trans high.le
    · have no (g : Draw r l) : ¬Over S g := by
        rintro ⟨x,_,high⟩
        obtain ⟨i,h⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) high)
        obtain ⟨p,hp,q,hq,ne,_⟩ := mem_marks.mp h
        exact big (one_lt_card.mpr ⟨p,hp,q,hq,ne⟩)
      simp [qty_sum,no]
  · have no (g : Draw r l) : ¬Over S g := fun ⟨x,hx,_⟩ => z ⟨x,hx⟩
    simp [qty_sum,no]

lemma size_class (hl : 1 < l) (hr : 0 < r) (b : ℕ) :
    2*(total r l+1)*qty (fun g : Draw r l =>
      ∃ S : Finset (Tag r l), S.card = b ∧ Over S g) ≤ Fintype.card (Draw r l) := by
  let C := powersetCard b (univ : Finset (Tag r l))
  apply events C Over _ (by omega)
  · intro S hS
    have eq : S.card = b := mem_powersetCard_univ.mp hS
    have le : C.card ≤ (total r l)^S.card := by
      rw [eq,card_powersetCard,card_univ,grid_size hr]
      exact Nat.choose_le_pow _ _
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ le)).trans (one_set hl hr S)
  · rintro g ⟨S,e,h⟩
    exact ⟨S,mem_powersetCard_univ.mpr e,h⟩

theorem sparse_code (hl : 1 < l) (hr : 0 < r) :
    ∃ g : Draw r l, ∀ (S : Finset (Tag r l)) (z : ℕ), S.card ≤ z^r →
      (touched g S).card ≤ 16*r*(S.card-1)*z := by
  have hw : 0 < width r l := Nat.pow_pos (by omega)
  let : Nonempty (Fin (width r l)) := ⟨⟨0,hw⟩⟩
  let Q (b : ℕ) (g : Draw r l) := ∃ S : Finset (Tag r l), S.card = b ∧ Over S g
  by_contra! no
  have all (g : Draw r l) (_ : True) : ∃ b ∈ range (total r l+1), Q b g := by
    obtain ⟨S,z,hz,high⟩ := no g
    have le := (card_le_univ S).trans (grid_size hr l).le
    exact ⟨S.card,mem_range.mpr (by omega),S,rfl,z,hz,high⟩
  have h := events _ Q all (show 0 < 2 by decide) (fun b _ => by
    rw [card_range]
    exact size_class hl hr b)
  have full : qty (fun _ : Draw r l => True) = Fintype.card (Draw r l) := by simp [qty_sum]
  rw [full] at h
  have pos : 0 < Fintype.card (Draw r l) := Fintype.card_pos
  omega

end
end PairWitness.Sparse
end

section
namespace PairWitness.Sparse
open Finset
open scoped Classical
noncomputable section

variable {r l c : ℕ} {X U Y : Type*}

def values (T : U → U → Finset X) (A : Finset U) :=
  A.biUnion fun u => A.biUnion (T u)

lemma occurs {T : U → U → Finset X} {A : Finset U} {x : X} :
    x ∈ values T A ↔ ∃ u ∈ A, ∃ v ∈ A, x ∈ T u v := by
  simp only [values,mem_biUnion]

def cheap (T : Y → Y → Finset X) (r c : ℕ) :=
  ∀ (A : Finset Y) (z : ℕ), A.card ≤ z^r → (values T A).card ≤ c*(A.card-1)*z

def rich (T : Y → Y → Finset X) (l : ℕ) (V : Finset X) :=
  ∀ x ∈ V, ∃ f : Fin l → Y, Function.Injective f ∧ ∀ i j, i ≠ j → x ∈ T (f i) (f j)

def carry (g : Draw r l) {V : Finset X} (e : ↥V ↪ Fin (copies r l) × Fin c)
    (p q : Tag r l) :=
  (univ.filter (fun x : ↥V => p ≠ q ∧ On p (g (e x).1) ∧ On q (g (e x).1))).image Subtype.val

lemma carried (g : Draw r l) {V : Finset X} (e : ↥V ↪ Fin (copies r l) × Fin c)
    (A : Finset (Tag r l)) : (values (carry g e) A).card ≤ (touched g A).card*c := by
  let S := values (carry g e) A
  have pick (x : ↥S) : ∃ y : ↥V, y.val = x.val ∧ (e y).1 ∈ touched g A := by
    obtain ⟨p,hp,q,hq,h⟩ := occurs.mp x.property
    obtain ⟨y,hy,eq⟩ := mem_image.mp h
    exact ⟨y,eq,mem_marks.mpr ⟨p,hp,q,hq,(mem_filter.mp hy).2⟩⟩
  choose y eq ok using pick
  let enc : ↥S → ↥(touched g A) × Fin c := fun x => (⟨_,ok x⟩,(e (y x)).2)
  have inj : Function.Injective enc := by
    intro u v he
    have e1 : (e (y u)).1 = (e (y v)).1 := congrArg (fun z => z.1.val) he
    have e2 : (e (y u)).2 = (e (y v)).2 := congrArg (fun z : ↥(touched g A) × Fin c => z.2) he
    apply Subtype.ext
    rw [← eq,← eq,e.injective (Prod.ext e1 e2)]
  have size := Fintype.card_le_of_injective enc inj
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,Fintype.card_fin] at size
  exact size

theorem load (hl : 1 < l) (hr : 0 < r) (V : Finset X) (room : V.card ≤ copies r l*c) :
    ∃ T : Tag r l → Tag r l → Finset X, rich T l V ∧ cheap T r (16*r*c) := by
  obtain ⟨g,small⟩ := sparse_code hl hr
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥V ≤ Fintype.card (Fin (copies r l) × Fin c) by
      simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin] using room)
  refine ⟨carry g e,?_,?_⟩
  · intro x hx
    let a := g (e ⟨x,hx⟩).1
    let f (i : Fin l) : Tag r l := (i,a i)
    have inj : Function.Injective f := fun _ _ h => congrArg Prod.fst h
    refine ⟨f,inj,fun i j ne => ?_⟩
    exact mem_image.mpr ⟨⟨x,hx⟩,mem_filter.mpr ⟨mem_univ _,fun eq => ne (inj eq),rfl,rfl⟩,rfl⟩
  · intro A z le
    apply ((carried g e A).trans (Nat.mul_le_mul_right _ (small A z le))).trans
    exact le_of_eq (by ring)

end
end PairWitness.Sparse
end

section
namespace PairWitness.Sparse
open Finset
open scoped Classical
noncomputable section
variable {r c : ℕ} {X U Y : Type*}

def joinAt (f : U → Y) (T : Y → Y → Finset X) (L : U → U → Finset X)
    (u v : U) := if f u = f v then L u v else T (f u) (f v)

theorem join_cheap {T : Y → Y → Finset X} {L : U → U → Finset X}
    (f : U → Y) (t : cheap T r c) (l : cheap L r c) : cheap (joinAt f T L) r c := by
  intro A z le
  by_cases non : A.Nonempty
  · let S := A.image f
    let part (w : Y) := A.filter fun u => f u = w
    have pos (w : Y) (hw : w ∈ S) : 0 < (part w).card := by
      obtain ⟨u,hu,eq⟩ := mem_image.mp hw
      exact card_pos.mpr ⟨u,mem_filter.mpr ⟨hu,eq⟩⟩
    have mass : ∑ w ∈ S, (part w).card = A.card := by
      have b : ∀ u ∈ A, f u ∈ S := fun u hu => mem_image_of_mem f hu
      simpa only [part,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] using
        sum_fiberwise_of_maps_to b (fun _ => (1:ℕ))
    have sub : values (joinAt f T L) A ⊆
        values T S ∪ S.biUnion (fun w => values L (part w)) := by
      intro x hx
      obtain ⟨u,hu,v,hv,h⟩ := occurs.mp hx
      have fu : f u ∈ S := mem_image_of_mem _ hu
      unfold joinAt at h
      split at h
      · rename_i eq
        exact mem_union_right _ (mem_biUnion.mpr ⟨f u,fu,occurs.mpr
          ⟨u,mem_filter.mpr ⟨hu,rfl⟩,v,mem_filter.mpr ⟨hv,eq.symm⟩,h⟩⟩)
      · exact mem_union_left _ (occurs.mpr ⟨f u,fu,f v,mem_image_of_mem _ hv,h⟩)
    have size : S.card ≤ z^r := card_image_le.trans le
    have base := t S z size
    have step (w : Y) (hw : w ∈ S) :
        (values L (part w)).card + c*z ≤ c*(part w).card*z := by
      have h := l (part w) z ((card_filter_le _ _).trans le)
      apply (Nat.add_le_add_right h _).trans
      rw [← add_mul,← Nat.mul_succ,show ((part w).card-1).succ = (part w).card by have := pos w hw; omega]
    have h := sum_le_sum step
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,← sum_mul,← mul_sum,mass] at h
    have h1 : (values T S).card+c*z ≤ c*S.card*z := by
      apply (Nat.add_le_add_right base _).trans
      rw [← add_mul,← Nat.mul_succ,show (S.card-1).succ = S.card by have h : 0 < S.card := card_pos.mpr (non.image f); omega]
    apply ((card_le_card sub).trans (card_union_le _ _)).trans
    apply (Nat.add_le_add_left card_biUnion_le _).trans
    apply Nat.le_of_add_le_add_right (b:=c*z)
    rw [← add_mul,← Nat.mul_succ,show (A.card-1).succ = A.card by have := card_pos.mpr non; omega]
    rw [show S.card*(c*z)=c*S.card*z by ring] at h
    omega
  · rw [not_nonempty_iff_eq_empty.mp non]
    simp [values]

def sees {a : ℕ} (prev : U → Fin a) (T : U → U → Finset X) (f : U → Y)
    (V : Finset X) :=
  ∀ A : U → Prop, (∀ w, ∃ u, A u ∧ f u = w) → ∀ x ∈ V,
    ∃ u v, A u ∧ A v ∧ prev u = prev v ∧ x ∈ T u v

theorem routes {s a : ℕ} (l : ℕ → ℕ) (f : ∀ j, U → Tag r (l j)) (V : ℕ → Finset X)
    (hr : 0 < r) (large : ∀ j, 1 < l j)
    (room : ∀ j, (V j).card ≤ copies r (l j)*c)
    (rapid : ∀ j, l j*total r (l j) ≤ l (j+s)) (steps j : ℕ)
    (prev : U → Fin a) (short : a < l j) :
    ∃ T : U → U → Finset X, cheap T r (16*r*c) ∧
      ∀ i < steps, sees prev T (f (j+s*i)) (V (j+s*i)) := by
  induction steps generalizing a j with
  | zero =>
    refine ⟨fun _ _ => ∅,fun A _ _ => ?_,fun _ h => by omega⟩
    have empty : values (fun _ _ => (∅ : Finset X)) A = ∅ := by
      ext x
      simp [occurs]
    rw [empty,card_empty]
    exact Nat.zero_le _
  | succ n ih =>
    let H := Fin a × Tag r (l j)
    let enc := Fintype.equivFin H
    let push : U → Fin (Fintype.card H) := fun u => enc (prev u,f j u)
    have short' : Fintype.card H < l (j+s) := by
      rw [Fintype.card_prod,Fintype.card_fin,grid_size hr]
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right short
        (Nat.pow_pos (lt_trans (by decide) (large j)))) (rapid j)
    obtain ⟨tail,small,all⟩ := ih (j+s) push short'
    obtain ⟨head,full,lim⟩ := load (large j) hr (V j) (room j)
    refine ⟨joinAt (f j) head tail,join_cheap _ lim small,?_⟩
    intro i hi
    cases i with
    | zero =>
      rw [mul_zero,add_zero]
      intro A hit x hx
      obtain ⟨g,inj,terms⟩ := full x hx
      choose u ok eq using fun i => hit (g i)
      obtain ⟨i,b,ne,same⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i => prev (u i))
        (by simpa only [Fintype.card_fin] using short)
      refine ⟨u i,u b,ok i,ok b,same,?_⟩
      have diff : g i ≠ g b := fun h => ne (inj h)
      simp only [joinAt,eq,diff,ite_false]
      exact terms i b ne
    | succ i =>
      rw [show j+s*(i+1)=j+s+s*i by ring]
      intro A hit x hx
      obtain ⟨u,v,hu,hv,eq,h⟩ := all i (by omega) A hit x hx
      have both : (prev u,f j u) = (prev v,f j v) := enc.injective eq
      refine ⟨u,v,hu,hv,congrArg Prod.fst both,?_⟩
      rw [joinAt,ite_eq_left (show f j u = f j v from congrArg Prod.snd both)]
      exact h

end
end PairWitness.Sparse
end

section
namespace PairWitness.Sparse
variable {r D : ℕ}

def span (r : ℕ) := 16*r+1
def step (r : ℕ) := 4*span r
def count (r : ℕ) := step r * span r
def height (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => height r i + (height r i+(step r-1))/step r

def side (r i : ℕ) := 2^height r i
def trials (r i : ℕ) := side r i ^ span r
def mix (r D i : ℕ) := 256*D*(span r+1)*(height r i+1)
def budget (r D i : ℕ) := 32*trials r i*mix r D i
def slots (r e : ℕ) := (span r+2)*(e+1)
def capacity (r D : ℕ) := 2^(span r+18)*(span r+1)*D
def bound (r D : ℕ) := capacity r D+1

lemma span_pos (r : ℕ) : 0 < span r := Nat.succ_pos _
lemma step_pos (r : ℕ) : 0 < step r := Nat.mul_pos (by decide) (span_pos _)
lemma count_pos (r : ℕ) : 0 < count r := Nat.mul_pos (step_pos r) (span_pos r)

lemma gain {q h : ℕ} (pos : 0 < q) :
    h ≤ q*((h+(q-1))/q) := by
  have z := Nat.lt_mul_div_succ (h+(q-1)) pos
  rw [Nat.mul_succ] at z
  omega

lemma height_big (r i : ℕ) : i+1 ≤ height r i := by
  induction i with
  | zero => simp [height]
  | succ i ih =>
    have z := gain (h:=height r i) (step_pos r)
    have pos : 0 < (height r i+(step r-1))/step r := by
      by_contra! le
      rw [Nat.eq_zero_of_le_zero le,mul_zero] at z
      omega
    rw [height]
    omega

lemma side_big (r i : ℕ) : 1 < side r i :=
  Nat.one_lt_two_pow (by have := height_big r i; omega)

lemma trials_big (r i : ℕ) : 0 < trials r i :=
  Nat.pow_pos (lt_trans (by decide) (side_big r i))

lemma pace (r j i : ℕ) :
    height r j + i*((height r j+(step r-1))/step r) ≤ height r (j+i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.add_succ j i]
    change _ ≤ height r (j+i) + (height r (j+i)+(step r-1))/step r
    have u : height r j ≤ height r (j+i) := by omega
    rw [Nat.succ_mul i,← add_assoc]
    exact Nat.add_le_add ih (Nat.div_le_div_right (Nat.add_le_add_right u _))

lemma rapid (r j : ℕ) :
    side r j*total r (side r j) ≤ side r (j+count r) := by
  unfold side total
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have z := pace r j (count r)
  have b := Nat.mul_le_mul_left (span r) (gain (h:=height r j) (step_pos r))
  apply le_trans _ z
  unfold count
  unfold span at b ⊢
  nlinarith only [b,Nat.zero_le (height r j)]

lemma zero (r D : ℕ) : budget r D 0 ≤ capacity r D := by
  have a : trials r 0 = 2^span r := rfl
  unfold budget mix capacity
  rw [a,height,pow_add _ (span r)]
  calc
    _ = 2^span r*2^14*(span r+1)*D := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (by decide)))

private lemma log_fee {h q : ℕ} (pos : 0 < q) :
    h+(h+(q-1))/q+1 ≤ 2^(h/2+2) := by
  have le : (h+(q-1))/q ≤ h+1 := by
    have z := Nat.mul_div_le (h+(q-1)) q
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [Nat.mul_succ]
    have := Nat.le_mul_of_pos_left h pos
    omega
  rw [pow_add]
  have := Nat.lt_two_pow_self (n:=h/2)
  omega

lemma next (r D j : ℕ) : budget r D (j+1) ≤ copies r (side r j)*capacity r D := by
  let a := span r
  let h := height r j
  let z := (h+(step r-1))/step r
  have eq : height r (j+1) = h+z := rfl
  have k : 4*a*z ≤ h+(4*a-1) := Nat.mul_div_le _ _
  calc
    _ = 2^13*((2^(h+z))^a)*(height r (j+1)+1)*(span r+1)*D := by
      unfold budget mix trials side
      rw [eq]
      unfold a
      ring
    _ ≤ 2^13*((2^(h+z))^a)*2^(h/2+2)*(span r+1)*D :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (by rw [eq]; exact log_fee (step_pos _))))
    _ = 2^(13+(h+z)*a+(h/2+2))*(span r+1)*D := by
      rw [← pow_mul,← pow_add,← pow_add]
    _ ≤ 2^(h*(a+1)+(a+18))*(span r+1)*D := by
      apply Nat.mul_le_mul_right
      apply Nat.mul_le_mul_right
      apply Nat.pow_le_pow_right (by decide)
      have step' : 4*(a*z) ≤ h+4*a := by rw [← mul_assoc]; omega
      rw [add_mul,mul_add h a,mul_one,mul_comm z a]
      omega
    _ = _ := by
      rw [pow_add 2 (h*(a+1)),pow_mul]
      unfold capacity copies side a h span
      ring

end PairWitness.Sparse
end

section
namespace PairWitness.Sparse

lemma sample_room (r D j : ℕ) (hd : 0 < D) :
    2*(2*budget r D j+D).choose D < 2^(mix r D j/4) := by
  let a := span r
  let h := height r j
  let b := 2^15*(a+1)*(h+1)*(2^h)^a
  have p : 1 ≤ (a+1)*(h+1)*(2^h)^a := Nat.mul_pos
    (Nat.mul_pos (Nat.succ_pos a) (Nat.succ_pos h)) (Nat.pow_pos (Nat.pow_pos (by decide)))
  have pb : 0 < b := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _))
    (Nat.succ_pos _)) (Nat.pow_pos (Nat.pow_pos (by decide)))
  have big : 2*budget r D j+D ≤ b*D := by
    change 2*(32*(2^h)^a*(256*D*(a+1)*(h+1)))+D ≤ _*D
    unfold b
    nlinarith only [Nat.mul_le_mul_right D p]
  have base : 4*b ≤ 2^(17+a+h+h*a) := by
    have z := Nat.mul_le_mul (show a+1 ≤ 2^a from Nat.lt_two_pow_self)
      (show h+1 ≤ 2^h from Nat.lt_two_pow_self)
    calc
      _ = 2^17*((a+1)*(h+1))*(2^h)^a := by unfold b; ring
      _ ≤ 2^17*(2^a*2^h)*(2^h)^a :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ z)
      _ = _ := by simp only [pow_add,pow_mul]; ring
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ ((SignaturePool.ratio_upper pb big).trans
    (Nat.pow_le_pow_left base D)))
  rw [← pow_mul,mul_comm,← pow_succ]
  apply Nat.pow_lt_pow_right (by decide)
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
  change _ ≤ 256*D*(a+1)*(h+1)
  nlinarith only [hd,Nat.zero_le (D*a),Nat.zero_le (D*h),Nat.zero_le (D*h*a)]

lemma load_room (r e j : ℕ) :
    2*(trials r j+1)^e < side r j^slots r e := by
  let l := side r j
  let a := span r
  have hl : 1 < l := side_big _ _
  have pos : 1 ≤ l^a := Nat.pow_pos (show 0 < l by omega)
  have bound : l^a+1 ≤ l^(a+1) := by
    rw [pow_succ]
    exact (show l^a+1 ≤ l^a*2 by omega).trans (Nat.mul_le_mul_left _ hl)
  apply lt_of_le_of_lt (Nat.mul_le_mul (show 2 ≤ l from hl) (Nat.pow_le_pow_left bound e))
  rw [mul_comm,← pow_mul,← pow_succ]
  apply Nat.pow_lt_pow_right hl
  change (a+1)*e+1 < (a+2)*(e+1)
  nlinarith

lemma volume {r : ℕ} (hr : 0 < r) (j : ℕ) :
    Fintype.card (Tag r (side r j)) * side r j = trials r j := by
  rw [grid_size hr]
  unfold trials span total
  rw [pow_succ]

lemma many_blocks (r D j : ℕ) (hd : 0 < D) : 1 < mix r D j :=
  lt_of_lt_of_le (show 1 < 256*1*1*1 by decide)
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 256 hd) (Nat.succ_pos _))
      (Nat.succ_pos _))

end PairWitness.Sparse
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
