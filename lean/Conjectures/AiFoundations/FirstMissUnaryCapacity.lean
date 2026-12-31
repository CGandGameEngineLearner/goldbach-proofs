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

theorem Conjectures.AiFoundations.FirstMissUnaryCapacity :
  (by
  classical
  exact let dim := fun (I X : Type) [Fintype I] [Fintype X] (H : I → X → Prop) =>
      (Finset.univ.image (fun i => Finset.univ.filter (H i))).vcDim
    let ok := fun (I X : Type) [LinearOrder I] (E : I → Finset X)
        (R : Finset X) (F : X → Finset X) =>
      let hit := fun (S T : Finset X) => ∃ x ∈ S, x ∈ T
      ∀ (B : Finset X) i, (∀ j < i, hit B (E j)) → ¬hit B (E i) →
        hit (R ∪ B.biUnion F) (E i)
    (∀ (I X : Type) [Fintype I] [LinearOrder I] [Fintype X] [Nonempty X]
        (E : I → Finset X) (a d : ℕ), (∀ i, (E i).Nonempty) → Fintype.card X + 1 ≤ 2^a →
      dim I X (fun i x => x ∈ E i) ≤ d →
      ∃ (R : Finset X) (F : X → Finset X), R.card ≤ 2*(a*d+1)+1 ∧
        (∀ x, (F x).card ≤ a*(4*(a*d+1)+1+a)) ∧ ok I X E R F) ∧
    ∀ h : ℕ, 0 < h → ∃ n ≤ h*2^(180*h), ∃ E : Fin n → Finset (Fin (2^(128*h))),
      (∀ i, 16*h ≤ (E i).card ∧ (E i).card ≤ 16*h*2^h) ∧
      (∀ i j, i ≠ j → ∀ x ∈ E i, x ∈ E j → ∀ y ∈ E i, y ∈ E j → x = y) ∧
      dim _ _ (fun i x => x ∈ E i) ≤ 2 ∧ dim _ _ (fun x i => x ∈ E i) ≤ 2 ∧
      ∀ (R : Finset (Fin (2^(128*h)))) (F : Fin (2^(128*h)) → Finset (Fin (2^(128*h)))),
        R.card ≤ h^2 → (∀ x, (F x).card ≤ h^2) → ¬ok _ _ E R F) := by
  classical
  intro dim ok
  constructor
  · intro I X _ _ _ _ E a d inh size bound
    exact PairWitness.unary_vc E inh size bound
  · intro h hh
    exact PairWitness.log_squared hh
