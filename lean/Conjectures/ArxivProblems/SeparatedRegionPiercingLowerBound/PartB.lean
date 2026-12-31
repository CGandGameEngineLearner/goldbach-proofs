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
import Conjectures.ArxivProblems.SeparatedRegionPiercingLowerBound.PartA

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

variable {I A : Type*} {p r j w l h d e T : ℕ}

lemma frequent_label [DecidableEq A] (f : Fin j → A) (hr : 0 < r)
    (slots : (r-1)*(p-1) < j) (small : (univ.image f).card < p) :
    ∃ a, r ≤ qty (fun z => f z = a) := by
  by_contra! no
  let U := univ.image f
  have toU : ∀ z ∈ univ, f z ∈ U := fun z hz => mem_image_of_mem f hz
  have total : ∑ a ∈ U, qty (fun z => f z = a) = j := by
    have m := sum_fiberwise_of_maps_to toU (fun _ => (1:ℕ))
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,card_fin] at m
    apply Eq.trans _ m
    apply sum_congr rfl
    intro a _
    unfold qty
    congr 1
    ext z; simp
  have cap := sum_le_sum (s:=U) fun a _ =>
    (show qty (fun z => f z = a) ≤ r-1 by have := no a; omega)
  rw [total,sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm] at cap
  exact slots.not_ge (cap.trans (Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt small)))

def HasPQ (E : A → Finset I) (p r : ℕ) :=
  ∀ U : Finset A, U.card = p → ∃ i, r ≤ (U.filter fun a => i ∈ E a).card

variable (E : A → Finset I)

lemma on_positions (non : ∀ a, (E a).Nonempty) (pq : HasPQ E p r)
    (hr : 0 < r) (slots : (r-1)*(p-1) < j) :
    ¬Many (fun i a => i ∈ E a) j r := by
  rintro ⟨f,ok⟩
  by_cases size : p ≤ (univ.image f).card
  · obtain ⟨U,sub,sz⟩ := exists_subset_card_eq size
    obtain ⟨i,big⟩ := pq U sz
    apply (ok i).not_ge
    apply big.trans
    apply le_trans _ (card_image_le (f:=f) (s:=marks (fun z => i ∈ E (f z))))
    apply card_le_card
    intro a ha
    obtain ⟨h,hit⟩ := mem_filter.mp ha
    obtain ⟨z,_,rfl⟩ := mem_image.mp (sub h)
    exact mem_image_of_mem _ (mem_marks.mpr hit)
  obtain ⟨a,many⟩ := frequent_label f hr slots (Nat.lt_of_not_ge size)
  obtain ⟨i,hit⟩ := non a
  exact (ok i).not_ge (many.trans (qty_mono fun z eq => by rwa [eq]))

variable [Fintype A] [Fintype I]

theorem piercing (vc : primal E ≤ e) (non : ∀ a, (E a).Nonempty) (pq : HasPQ E p r)
    (hr : 0 < r) (slots : (r-1)*(p-1) < j) (hl : 1 < l)
    (few : Forward (fun i a => i ∈ E a) r l r T)
    (gap : 2*T*Nat.choose (j+w) r < (w+1)*l^r)
    (fit : 256*(r*l)*(e+2)+1 ≤ 2^h) :
    Hit E (lengthBound r l h e) := by
  let R (i : I) (a : A) := i ∈ E a
  let u := SmallWitness.rounds h e 1
  let m := 32*(r*l)*u
  have cols : Backward R m (u/4) ((2*m+1)^e) := by
    intro H inst f g
    apply le_trans (basis_le _ _)
    refine le_trans ?_ (show (traces (fun a i => i ∈ E a) g).card ≤ (2*m+1)^e from ?_)
    · apply card_le_card
      intro B hb
      obtain ⟨a,rfl⟩ := mem_traces.mp hb
      exact mem_traces.mpr ⟨f a,rfl⟩
    have lim := slots_bound _ g vc
    rwa [Fintype.card_prod,Fintype.card_fin,Fintype.card_option,Fintype.card_unit,mul_comm m] at lim
  have second := twice_below (k:=1) (e:=e) (j:=r) (l:=l) (s:=h) (by simpa)
  rw [pow_one] at second
  by_contra no
  have good : LocalPass R m := by
    intro S hs
    by_contra! bad
    exact no ⟨S,hs,fun a => by obtain ⟨i,hb,hi⟩ := bad a; exact ⟨i,hb,hi⟩⟩
  exact on_positions E non pq hr slots (robust_many R hr hl (by unfold u SmallWitness.rounds; omega)
    few gap cols second good)

theorem piercing_vc (vc : primal E ≤ e) (du : dual E ≤ d)
    (non : ∀ a, (E a).Nonempty) (pq : HasPQ E p r) (hr : 0 < r)
    (slots : (r-1)*(p-1) < j) (hl : 1 < l)
    (gap : 2*(r*l+1)^d*Nat.choose (j+w) r < (w+1)*l^r)
    (fit : 256*(r*l)*(e+2)+1 ≤ 2^h) :
    Hit E (lengthBound r l h e) := by
  apply piercing E vc non pq hr slots hl _ gap fit
  intro z
  apply le_trans (basis_le _ _)
  have b := slots_bound _ z du
  rwa [Fintype.card_prod,Fintype.card_fin,Fintype.card_option,Fintype.card_fin,
    Nat.sub_add_cancel (show 1 ≤ l by omega)] at b

end
end ThresholdWitness
end

section
namespace MultipleSamples
open Finset PairWitness ThinContainers
open scoped Classical
noncomputable section

open ThresholdWitness SmallWitness

variable {X Y : Type} [Fintype Y] {k n m p q : ℕ}
variable (R : X → Y → Prop) (f : Fin n → Fin k → X)

def family (a : Fin n) := marks fun z : Fin k × Y => mark R z (f a)

def project (U : Finset (Fin n)) (i : Fin k) := U.image (fun a => f a i)

lemma column_le (U : Finset (Fin n)) (z : Fin k × Y) :
    (ThinContainers.count (project f U z.1) R z.2).card ≤
      (U.filter fun a => z ∈ family R f a).card := by
  apply le_trans _ (card_image_le (f:=fun a => f a z.1))
  apply card_le_card
  intro x hx
  obtain ⟨inP,ok⟩ := mem_filter.mp hx
  obtain ⟨a,ha,rfl⟩ := mem_image.mp inP
  exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,mem_marks.mpr ok⟩,rfl⟩

lemma all_columns [Fintype X] {C : Finset (Finset X)}
    (cover : ∀ I ⊆ (univ : Finset X), shallow univ R q I → ∃ U ∈ C, I ⊆ U)
    (light : ∀ t : Fin k → ↥C, qty (fun a => fits t (f a)) < p) :
    HasPQ (family R f) p q := by
  intro U sz
  by_contra! fail
  have cond (i : Fin k) : shallow univ R q (project f U i) := by
    intro y _
    apply lt_of_le_of_lt _ (fail (i,y))
    convert! column_le R f U (i,y) using 3
  choose g hg sub using fun i => cover _ (subset_univ _) (cond i)
  let t : Fin k → ↥C := fun i => ⟨g i,hg i⟩
  have inside : U ⊆ marks (fun a => fits t (f a)) := by
    intro a ha
    exact mem_marks.mpr (fun i => sub i (mem_image_of_mem _ ha))
  exact (light t).not_ge (sz ▸ card_le_card inside : p ≤ _)

lemma cost {h : ℕ}
    (light : ∀ z : Fin k × Y, qty (fun a => mark R z (f a)) < m)
    (hit : Hit (family R f) h) : n ≤ h*(m-1) := by
  obtain ⟨Z,sz,ok⟩ := hit
  have cover : (univ : Finset (Fin n)) ⊆ Z.biUnion (fun z => marks fun a => mark R z (f a)) := by
    intro a _
    obtain ⟨z,hz,ha⟩ := ok a
    exact mem_biUnion.mpr ⟨z,hz,mem_marks.mpr ((mem_marks (p:=fun z => mark R z (f a))).mp ha)⟩
  rw [← card_fin n]
  exact (card_le_card cover).trans ((card_biUnion_le_card_mul _ _ (m-1)
    (fun z _ => Nat.le_sub_one_of_lt (light z))).trans (Nat.mul_le_mul_right _ sz))

lemma live (hk : 0 < k) (non : ∀ x, ∃ y, R x y) (a : Fin n) : (family R f a).Nonempty := by
  let i : Fin k := ⟨0,hk⟩
  obtain ⟨y,hy⟩ := non (f a i)
  exact ⟨(i,y),mem_marks.mpr hy⟩

end
end MultipleSamples
end

section
namespace MultipleSamples
open Finset PairWitness ThinContainers
open scoped Classical
noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] {ρ : ℝ} {M W L b D j r : ℕ}
variable {R : X → Y → Prop}

def copies (j r L b : ℕ) := ((4*(L+1))^b)^((j+1)*r)

lemma record_bound (lo : ρ * Fintype.card X ≤ b) (hi : Fintype.card X ≤ L*b) :
    (records (univ : Finset X) ρ).card ≤ (4*(L+1))^b := by
  apply le_trans _ (SignaturePool.ratio_upper (Nat.succ_pos L)
    (show Fintype.card X + b ≤ (L+1)*b by rw [Nat.succ_mul]; omega))
  apply count_padded
  intro S h
  have sz := (mem_filter.mp h).2
  rw [card_univ] at sz
  exact_mod_cast (sz.trans lo)

structure Design (R : X → Y → Prop) (M W D j : ℕ) (ρ : ℝ) : Prop where
  sz : Fintype.card X = M*W
  depth : ∀ y, qty (fun x => R x y) ≤ W
  pos : 0 < D
  law : regular univ R univ D M (tolerance j (level j) ρ)

lemma Design.live (plan : Design R M W D j ρ) (x : X) : ∃ y, R x y := by
  have eq := plan.law.rows x (mem_univ _)
  obtain ⟨y,hy⟩ := card_pos.mp (eq.symm ▸ plan.pos : 0 < (seen univ R x).card)
  exact ⟨y,(mem_filter.mp hy).2⟩

structure Budget (M W j r L b : ℕ) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  tiny : ρ ≤ 1/2
  lo : ρ * ((M*W:ℕ):ℝ) ≤ b
  hi : M*W ≤ L*b
  enough : (1-reduction j (level j))^r * ((M*W:ℕ):ℝ) ≤ ((2*(j+1)*M:ℕ) : ℝ)

theorem covered (plan : Design R M W D j ρ) (ok : Budget M W j r L b ρ) :
    ∃ C : Finset (Finset X), C.card ≤ copies j r L b ∧
      (∀ U ∈ C, U.card ≤ 2*(j+1)*M) ∧
      ∀ I ⊆ (univ : Finset X), shallow univ R (j+1) I → ∃ U ∈ C, I ⊆ U := by
  obtain ⟨C,sz,cap,cover⟩ :=
    integer_cover (r:=r) ok.pos ok.tiny plan.pos plan.law (by rw [card_univ,plan.sz]; exact ok.enough)
  have le := record_bound (X:=X) (ρ:=ρ) (b:=b) (L:=L) (by rw [plan.sz]; exact ok.lo)
    (by rw [plan.sz]; exact ok.hi)
  exact ⟨C,sz.trans (Nat.pow_le_pow_left le _),fun U hU => (cap _ hU).2,cover⟩

end
end MultipleSamples
end

section
namespace MultipleSamples
open Finset PairWitness ThinContainers
open scoped Classical
noncomputable section

open ThresholdWitness SmallWitness

variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X]
variable {k n m p u v M W D j r L b : ℕ} {ρ : ℝ} {R : X → Y → Prop}

structure Bounds (M W Y k n m p u v j r L b : ℕ) : Prop where
  places : 0 < k
  depth : 0 < m
  indices : 0 < p
  cost : u*(8*n) ≤ m*M
  room : v*(8*n)*(2*(j+1))^k ≤ p*W^k
  small : 3*(k*Y) ≤ u^m
  few : 3*(copies j r L b)^k ≤ v^p

theorem product (plan : Design R M W D j ρ) (ok : Budget M W j r L b ρ)
    (fit : Bounds M W (Fintype.card Y) k n m p u v j r L b) :
    ∃ f : Fin n → Fin k → X,
      (∀ a, (family R f a).Nonempty) ∧ HasPQ (family R f) p (j+1) ∧
      (∀ z, qty (fun a => z ∈ family R f a) < m) ∧
      ∀ h, Hit (family R f) h → n ≤ h*(m-1) := by
  obtain ⟨C,sz,cap,cov⟩ := covered plan ok
  obtain ⟨f,light,all⟩ := simultaneous R plan.sz plan.depth sz cap fit.depth fit.indices
    fit.cost fit.room fit.small fit.few
  refine ⟨f,live R f fit.places plan.live,all_columns R f cov all,fun z => ?_,fun _ => cost R f light⟩
  simpa only [family,mem_marks] using light z

end
end MultipleSamples
end

section
namespace MultipleSamples
open Finset PairWitness ThinContainers
open scoped Classical
noncomputable section

variable {C S B : Type} {t : ℕ}

abbrev Entry (cols : S → Finset C) (B : Type) := Σ s, ↥(cols s) → B

variable (cols : S → Finset C)

def read (x : Entry cols B) (y : C → B) := ∀ a : ↥(cols x.1), y a.val = x.2 a

def encode (y : C → B) (s : S) : Entry cols B := ⟨s,fun a => y a.val⟩

lemma equal_code (x : Entry cols B) (y : C → B) (ok : read cols x y) :
    x = encode cols y x.1 := by
  rcases x with ⟨s,g⟩
  have eq : g = fun a => y a.val := funext fun a => (ok a).symm
  subst g
  rfl

variable [Fintype S] [Fintype B] [DecidableEq C]

theorem options (y : C → B) : qty (fun x => read cols x y) = Fintype.card S := by
  have same : marks (fun x => read cols x y) = univ.image (encode cols y) := by
    ext x
    rw [mem_marks]
    constructor
    · exact fun h => mem_image.mpr ⟨_,mem_univ _,(equal_code cols x y h).symm⟩
    rintro h
    obtain ⟨s,_,rfl⟩ := mem_image.mp h
    exact fun _ => rfl
  have inj : Function.Injective (encode cols y) := fun _ _ h => congrArg Sigma.fst h
  rw [qty,same,card_image_of_injective _ inj,card_univ]

theorem entries (B : Type) [Fintype B] (size : ∀ s, (cols s).card = t) :
    Fintype.card (Entry cols B) = Fintype.card B^t * Fintype.card S := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fun,Fintype.card_coe,size,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,mul_comm]

variable [Fintype C]

omit [Fintype S] in
theorem fiber_size (x : Entry cols B) :
    (seen univ (read cols) x).card = Fintype.card B^(Fintype.card C-(cols x.1).card) := by
  let Z := seen univ (read cols) x
  let T := cols x.1
  let g : ↥Z → ({a : C // a ∉ T} → B) := fun y a => y.val a.val
  have ok (y : ↥Z) : read cols x y.val := (mem_filter.mp y.property).2
  have inj : Function.Injective g := by
    intro y z h
    apply Subtype.ext
    funext a
    by_cases ha : a ∈ T
    · exact (ok y ⟨a,ha⟩).trans (ok z ⟨a,ha⟩).symm
    exact congrFun h ⟨a,ha⟩
  have onto : Function.Surjective g := by
    intro f
    let y (a : C) := if h : a ∈ T then x.2 ⟨a,h⟩ else f ⟨a,h⟩
    have good : read cols x y := fun a => by simp only [y,dite_eq_left (show a.val ∈ T from a.property)]
    refine ⟨⟨y,mem_filter.mpr ⟨mem_univ _,good⟩⟩,?_⟩
    funext a
    simp [g,y,a.property]
  have size := Fintype.card_congr (Equiv.ofBijective _ ⟨inj,onto⟩)
  rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_subtype_compl (fun a => a ∈ T),
    Fintype.card_coe] at size
  exact size

end
end MultipleSamples
end

section
namespace MultipleSamples
open Finset PairWitness ThinContainers
open scoped Classical
noncomputable section

variable {C S B : Type} [Fintype B] [Fintype C] [DecidableEq C] {t w j : ℕ} {ρ : ℝ}
variable (cols : S → Finset C)

lemma common_size (x z : Entry cols B) :
    (twice univ (read cols) x z).card ≤
      Fintype.card B^(Fintype.card C-(cols x.1 ∪ cols z.1).card) := by
  rcases eq_empty_or_nonempty (twice univ (read cols) x z) with h|⟨g,hg⟩
  · simp [h]
  let mask := fun _ : Unit => cols x.1 ∪ cols z.1
  let u := encode mask g ()
  apply le_trans _ (fiber_size mask u).le
  obtain ⟨_,gx,gz⟩ := mem_filter.mp hg
  apply card_le_card
  intro y hy
  obtain ⟨_,yx,yz⟩ := mem_filter.mp hy
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro a
  rcases mem_union.mp a.property with hx|hz
  · exact (yx ⟨a,hx⟩).trans (gx ⟨a,hx⟩).symm
  exact (yz ⟨a,hz⟩).trans (gz ⟨a,hz⟩).symm

def separated (t w : ℕ) := ∀ i h : S, i ≠ h → t+w ≤ (cols i ∪ cols h).card

omit [Fintype C] in
lemma distinct (size : ∀ s, (cols s).card = t) (inj : Function.Injective cols) :
    separated cols t 1 := by
  intro i h ne
  have sub : cols i ⊂ cols i ∪ cols h := by
    refine ⟨subset_union_left,fun rev => ne (inj (Eq.symm ?_))⟩
    exact eq_of_subset_of_card_le (subset_union_right.trans rev) (by rw [size,size])
  have lt := card_lt_card sub
  rwa [size] at lt

theorem common_bound [Nonempty B] (x z : Entry cols B) (ne : x ≠ z)
    (gap : separated cols t w) :
    (twice univ (read cols) x z).card * Fintype.card B^w ≤
      Fintype.card B^(Fintype.card C-t) := by
  rcases eq_empty_or_nonempty (twice univ (read cols) x z) with h|⟨g,hg⟩
  · simp [h]
  have diff : x.1 ≠ z.1 := by
    intro eq
    obtain ⟨_,gx,gz⟩ := mem_filter.mp hg
    exact ne ((equal_code _ _ g gx).trans ((congrArg (encode _ g) eq).trans (equal_code _ _ g gz).symm))
  have lo := gap _ _ diff
  have hi := card_le_univ (cols x.1 ∪ cols z.1)
  apply (Nat.mul_le_mul_right _ (common_size cols x z)).trans
  rw [← pow_add]
  apply Nat.pow_le_pow_right Fintype.card_pos
  omega

theorem coordinate_design [Fintype S] (B : Type) [Fintype B] [Nonempty B]
    (room : t ≤ Fintype.card C) (size : ∀ s, (cols s).card = t) (gap : separated cols t w)
    (fine : 1 ≤ tolerance j (level j) ρ * ((Fintype.card B^w:ℕ):ℝ)) :
    Design (read (B:=B) cols) (Fintype.card B^t) (Fintype.card S)
      (Fintype.card B^(Fintype.card C-t)) j ρ := by
  refine ⟨entries cols B size,fun y => (options cols y).le,pow_pos Fintype.card_pos _,?_,?_,?_⟩
  · rw [card_univ,Fintype.card_fun,← pow_add,Nat.add_sub_of_le room]
  · intro x _
    rw [fiber_size,size]
  intro x _ z _ ne
  have le := common_bound cols x z ne gap
  let D := Fintype.card B^(Fintype.card C-t)
  let b := Fintype.card B^w
  have hb : 0 < b := Nat.pow_pos Fintype.card_pos
  apply le_of_mul_le_mul_right _ (by exact_mod_cast hb : 0 < (b:ℝ))
  rw [mul_right_comm _ (D:ℝ)]
  apply le_trans _ (le_mul_of_one_le_left (by positivity : 0 ≤ (D:ℝ)) fine)
  exact_mod_cast le

end
end MultipleSamples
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
namespace WordBoxes
open Finset PairWitness SmallWitness
open scoped Classical
noncomputable section

open ThresholdWitness
variable {d s p m : ℕ} {B : Type*} [Fintype B] [Nonempty B] {c : Color d s}

def boxes (c : Color d s) (x : Word d s B) := marks fun y => ∃ v, wordAt c y v = x

lemma covers (hd : 0 < d) (good : faithful c) (x : Word d s B) :
    (boxes c x).Nonempty := by
  let y (z : Grid d s) := x (c z)
  exact ⟨y,mem_marks.mpr ⟨.inr ⟨0,hd⟩,(cell good y _ _).mpr (fun _ _ => rfl)⟩⟩

theorem intersect (hd : 0 < d) (hs : 0 < s) (good : faithful c)
    (enough : threshold d s (Fintype.card B) < p) :
    HasPQ (boxes (B:=B) c) p (d+s) := by
  intro U sz
  obtain ⟨f,y,inj,inU,pick⟩ := inject_roles hd hs good id U (enough.trans_eq sz.symm)
  have sub : univ.image f ⊆ U.filter (fun x => y ∈ boxes c x) := by
    intro x hx
    obtain ⟨v,_,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨inU _,mem_marks.mpr ⟨v,pick v⟩⟩
  have count := card_le_card sub
  rw [card_image_of_injective _ inj,card_univ,role_count] at count
  refine ⟨y,?_⟩
  convert! count using 2
  congr 1

lemma at_most (y : Point d s B) :
    qty (fun x => y ∈ boxes c x) ≤ d+s := by
  have same : marks (fun x => y ∈ boxes c x) = univ.image (wordAt c y) := by
    ext x; simp [boxes]
  rw [qty,same]
  exact card_image_le.trans_eq (by rw [card_univ,role_count])

theorem cost (hit : Hit (boxes (B:=B) c) m) :
    Fintype.card B^len d s ≤ m*(d+s) := by
  obtain ⟨W,sz,all⟩ := hit
  let f (y : Point d s B) (x) := y ∈ boxes c x
  have h := qty_union (P:=fun _ : Word d s B => True) (T:=W) f
    (fun x _ => all x) (fun y _ => at_most y)
  simp only [qty,marks,filter_true,card_univ,Fintype.card_fun,Fintype.card_fin] at h
  exact h.trans (Nat.mul_le_mul_right _ sz)

theorem example_family (hd : 0 < d) (hs : 0 < s)
    (enough : threshold d s (Fintype.card B) < p) :
    ∃ c : Color d s, faithful c ∧
      (∀ x : Word d s B, (boxes c x).Nonempty) ∧
      HasPQ (boxes (B:=B) c) p (d+s) ∧
      (∀ y : Point d s B, qty (fun x => y ∈ boxes c x) ≤ d+s) ∧
      ∀ m, Hit (boxes (B:=B) c) m → Fintype.card B^len d s ≤ m*(d+s) := by
  obtain ⟨c,ok⟩ := colors hd hs
  exact ⟨c,ok,covers hd ok,intersect hd hs ok enough,at_most,fun _ => cost⟩

end
end WordBoxes
end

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
