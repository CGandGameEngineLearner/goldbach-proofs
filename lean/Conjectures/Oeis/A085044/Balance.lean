import Mathlib
import Conjectures.Oeis.A085044.Layers
import Conjectures.Oeis.A085044.Weights

/- SPDX-License-Identifier: Apache-2.0 -/

/- CalibAssign -/

namespace Winter.Calib
open Finset Concrete FiveBox Simultaneous
variable {n : ℕ}

lemma union_mem {G : Type} [Fintype G] (R : G → Finset ℕ) (p : ℕ) :
    p ∈ univ.biUnion R ↔ ∃ g, p ∈ R g := by
  simp only [mem_biUnion,mem_univ,true_and]

lemma pool_mem (F : Frame n) {p : ℕ} : p ∈ pool F ↔ ∃ g, p ∈ F.R g :=
  union_mem F.R p

theorem profiles (F : Frame n) (S : Finset ℕ)
    (mem : ∀ p, p ∈ S ↔ ∃ g, p ∈ F.R g) (t : Word → ℕ → Layer → ℕ)
    (single : ∀ g, ∀ p ∈ F.R g, ∀ i j, i ≠ j → t g p i = 0 ∨ t g p j = 0)
    (divs : ∀ g, ∀ p ∈ F.R g, ∀ i, fac i (1+t g p i) ∣ bank i) :
    ∃ E : ℕ → Node → ℕ,
      (∀ p ∈ S, ∃ a : ℕ, ∀ v, Exact p (E p v) (a+F.shift v)) ∧
      (∀ g, ∀ p ∈ F.R g, ∀ i, E p (node g i) = 1+t g p i) ∧
      ∀ p ∈ S, ∀ v, fac v.1 (E p v) ∣ bank v.1 := by
  classical
  have one (p : ℕ) : ∃ e : Node → ℕ, p ∈ S →
      (∃ a : ℕ, ∀ v, Exact p (e v) (a+F.shift v)) ∧
      (∀ h, p ∈ F.R h → ∀ i, e (node h i) = 1+t h p i) ∧
      ∀ v, fac v.1 (e v) ∣ bank v.1 := by
    by_cases hp : p ∈ S
    · obtain ⟨g,hg⟩ := (mem p).mp hp
      obtain ⟨e,a,ha,ht,hd⟩ := high_profile F g p hg (t g p) (single g p hg) (divs g p hg)
      refine ⟨e,fun _ => ⟨⟨a,ha⟩,?_,hd⟩⟩
      intro h hh
      have eq : g = h := by
        by_contra ne
        exact disjoint_left.mp (F.alone g h ne) hg hh
      rw [← eq]
      exact ht
    · exact ⟨fun _ => 0,fun h => False.elim (hp h)⟩
  choose E hE using one
  refine ⟨E,fun p hp => (hE p hp).1,?_,fun p hp => (hE p hp).2.2⟩
  intro g p hp
  exact (hE p ((mem p).mpr ⟨g,hp⟩)).2.1 g hp

end Winter.Calib

/- CalibDebit -/

namespace Winter.Calib
open Finset Concrete FiveBox Simultaneous

lemma net_product (S T : Finset ℕ) (e t : ℕ → ℕ) (i : Layer)
    (sub : T ⊆ S) (et : ∀ p ∈ T, e p = 1+t p) :
    (∏ p ∈ S, (fac i (e p - (if p ∈ T then 1 else 0)) : ℚ)) =
      (∏ p ∈ S, (fac i (e p):ℚ)) * ∏ p ∈ T, ratio i (t p) := by
  have expand : (∏ p ∈ T, ratio i (t p)) =
      ∏ p ∈ S, if p ∈ T then ratio i (t p) else 1 := by
    calc
      _ = ∏ p ∈ T, if p ∈ T then ratio i (t p) else 1 :=
        prod_congr rfl (fun p hp => (ite_eq_left hp).symm)
      _ = _ := prod_subset sub (fun p _ np => ite_eq_right np)
  rw [expand,←prod_mul_distrib]
  apply prod_congr rfl
  intro p _
  by_cases hp : p ∈ T
  · have hn : (fac i (1+t p):ℚ) ≠ 0 := by
      unfold fac
      split <;> positivity
    rw [ite_eq_left hp,ite_eq_left hp,et p hp,Nat.add_sub_cancel_left,ratio,
      mul_comm,div_mul_cancel₀ _ hn]
  · rw [ite_eq_right hp,ite_eq_right hp,Nat.sub_zero,mul_one]

end Winter.Calib

/- CalibRaise -/

namespace Winter.Calib
open Finset Concrete FiveBox Simultaneous
variable {n : ℕ}

def target (H x y : ℕ) (i : Layer) :=
  if i = 0 then (3*11*29*31)^H*x else (2*5*7*17)^H * (if i = 1 ∨ i = 3 then y else 1)

lemma target_close (H x y m : ℕ) (i : Layer) (hm : 3*m ≤ H) :
    bank i ^ m ∣ target H x y i := by
  unfold bank target
  by_cases h : i = 0
  · rw [ite_eq_left h,ite_eq_left h]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega : m ≤ H)) _
  · rw [ite_eq_right h,ite_eq_right h,←pow_mul]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ hm) _

lemma target_pos (H x y : ℕ) (i : Layer) (hx : 0 < x) (hy : 0 < y) :
    0 < target H x y i := by
  unfold target
  split
  · positivity
  · split <;> positivity

theorem lift_factor (H x y b : ℕ) (i : Layer) (hx : 0 < x) (hy : 0 < y)
    (xo : Odd x) (dvd : b ∣ target H x y i) :
    ∃ f : ℕ, b * fac i f = target H x y i := by
  obtain ⟨q,hq⟩ := dvd
  by_cases h : i = 0
  · have odd : Odd (target H x y i) := by
      rw [target,ite_eq_left h]
      exact (Odd.pow (by decide : Odd (3*11*29*31:ℕ))).mul xo
    rw [hq] at odd
    obtain ⟨k,hk⟩ := (Nat.odd_mul.mp odd).2
    refine ⟨k,?_⟩
    rw [fac,ite_eq_left h,hq,hk]
  · have pos := target_pos H x y i hx hy
    rw [hq] at pos
    have qp : 0 < q := Nat.pos_of_mul_pos_left pos
    refine ⟨q-1,?_⟩
    rw [fac,ite_eq_right h,Nat.sub_add_cancel qp,hq]

theorem raise_all (S : Finset ℕ) (H x y : ℕ) (E : ℕ → Node → ℕ)
    (hm : 3*(S).card ≤ H) (hx : 0 < x) (hy : 0 < y) (xo : Odd x)
    (dv : ∀ p ∈ S, ∀ v, fac v.1 (E p v) ∣ bank v.1) :
    ∃ f : Node → ℕ, ∀ v : Node,
      (∏ p ∈ S, fac v.1 (E p v)) * fac v.1 (f v) = target H x y v.1 := by
  have per (v : Node) : ∃ k : ℕ,
      (∏ p ∈ S, fac v.1 (E p v)) * fac v.1 k = target H x y v.1 := by
    apply lift_factor H x y _ _ hx hy xo
    apply dvd_trans _ (target_close H x y _ v.1 hm)
    rw [←prod_const]
    exact prod_dvd_prod_of_dvd _ _ (fun p hp => dv p hp v)
  choose f hf using per
  exact ⟨f,hf⟩

end Winter.Calib

/- CalibNet -/

namespace Winter.Calib
open Finset Concrete FiveBox Simultaneous
variable {n : ℕ}

lemma net (S T : Finset ℕ) (e t : ℕ → ℕ) (i : Layer) (c k : ℕ)
    (sub : T ⊆ S) (et : ∀ p ∈ T, e p = 1+t p)
    (total : (∏ p ∈ S, fac i (e p))*c = k) :
    (((∏ p ∈ S, fac i (e p - (if p ∈ T then 1 else 0)))*c : ℕ):ℚ) =
      (k:ℚ) * ∏ p ∈ T, ratio i (t p) := by
  rw [←total,Nat.cast_mul,Nat.cast_mul,Nat.cast_prod,Nat.cast_prod,
    net_product S T e t i sub et,mul_right_comm]

theorem values (F : Frame n) (S : Finset ℕ) (eq : pool F = S)
    (mem : ∀ p, p ∈ S ↔ ∃ g, p ∈ F.R g)
    (t : Word → ℕ → Layer → ℕ) (E : ℕ → Node → ℕ) (f : Node → ℕ)
    (H x y : ℕ)
    (matchE : ∀ g, ∀ p ∈ F.R g, ∀ i, E p (node g i) = 1+t g p i)
    (raw : ∀ v : Node, (∏ p ∈ S, fac v.1 (E p v)) * fac v.1 (f v) = target H x y v.1)
    (g : Word) (i : Layer) :
    (funded F E f g i:ℚ) = (target H x y i:ℚ) * ∏ p ∈ F.R g, ratio i (t g p i) := by
  rw [funded,eq]
  exact net S (F.R g) (fun p => E p (node g i)) (fun p => t g p i) i _ _
    (fun p hp => (mem p).mpr ⟨g,hp⟩) (fun p hp => matchE g p hp i) (raw (node g i))

end Winter.Calib

/- CalibTotals -/

namespace Winter.Calib
open Finset Concrete FiveBox Simultaneous FiveBridge

variable {n : ℕ}
theorem middle (F : Frame n) (H x y : ℕ) (label : Word → Triplet)
    (E : ℕ → Node → ℕ) (f : Node → ℕ) (t : Word → ℕ → Layer → ℕ)
    (hh : 113072+512 < H) (g : Word)
    (k : (∏ p ∈ F.R g, ratio 0 (t g p 0)) * 3^(113072+cnt (F.z g)) =
        (27/11:ℚ)^12336 * 3^(2*(label g).1.val))
    (val : ∀ i, (funded F E f g i:ℚ) =
        (target H x y i:ℚ) * ∏ p ∈ F.R g, ratio i (t g p i))
    (d : Bool) :
    (3^F.B.card * 3^(eps d) * funded F E f g 0) * 3^(12336+cnt (F.z g)) =
      (u0 F.B.card H 113072 12336 * x) * 3^(eps d+2*(label g).1.val) := by
  have id : ((3^F.B.card * 3^(eps d) * funded F E f g 0 : ℕ):ℚ) =
      ((1:ℕ):ℚ)*3^F.B.card*3^(eps d)*((3*11*29*31:ℚ)^H*x)*
        ∏ p ∈ F.R g, ratio 0 (t g p 0) := by
    have eq : target H x y 0 = (3*11*29*31)^H*x := rfl
    rw [Nat.cast_mul,val 0,eq]
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,one_mul,mul_assoc]
  have h := fold_middle F.B.card H (cnt (F.z g)) (label g).1.val (eps d) x 1 _ _ hh k id
  rw [one_mul] at h
  exact h

lemma target_pair (H x y : ℕ) (d : Bool) :
    (target H x y (left d):ℚ) * target H x y (right d) = (2*5*7*17:ℚ)^(2*H)*y := by
  have a : target H x y (left d) = (2*5*7*17)^H*y := by cases d <;> rfl
  have b : target H x y (right d) = (2*5*7*17)^H*1 := by cases d <;> rfl
  rw [a,b,mul_one,two_mul H,pow_add]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [mul_right_comm]

theorem sides (F : Frame n) (H x y : ℕ) (label : Word → Triplet)
    (E : ℕ → Node → ℕ) (f : Node → ℕ) (t : Word → ℕ → Layer → ℕ)
    (hh : 113072+512 < H) (g : Word) (d : Bool)
    (k : (∏ p ∈ F.R g, ratio (left d) (t g p (left d)) * ratio (right d) (t g p (right d))) *
        2^(2*(113072+cnt (F.z g))) * (∏ b : Blocks, (qb g b d : ℚ)) =
        (8/5:ℚ)^12336 * (7/4:ℚ)^512 * 2^(gap g d+2*atEnd (label g) d))
    (val : ∀ i, (funded F E f g i:ℚ) =
        (target H x y i:ℚ) * ∏ p ∈ F.R g, ratio i (t g p i)) :
    (funded F E f g (left d) * funded F E f g (right d) *
      (∏ b : Blocks, qb g b d)) * 2^(12336+2*cnt (F.z g)) =
      w0 H 113072 12336 512 * y * 2^(gap g d + 2*atEnd (label g) d) := by
  refine fold_sides H (cnt (F.z g)) (atEnd (label g) d) (gap g d) y _ _ _ hh k ?_
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_prod,val (left d),val (right d),
      mul_mul_mul_comm (target H x y (left d):ℚ),target_pair,prod_mul_distrib]

end Winter.Calib

/- Calibration -/

namespace Winter
open Finset Concrete FiveBox Simultaneous FiveBridge
variable {n : ℕ}

theorem Calib.construct (F : Frame n) (S : Finset ℕ) (eq : pool F = S)
    (mem : ∀ p, p ∈ S ↔ ∃ g, p ∈ F.R g)
    (H : ℕ) (hh : 113072+512 < H) (hm : 3*S.card ≤ H)
    (label : Word → Triplet) (x y : ℕ) (hx : 0 < x) (hy : 0 < y) (xo : Odd x) :
    Nonempty (Budget F H x y label) := by
  classical
  choose t ht using fun g => knobs_all g (label g) (F.R g) (cnt (F.z g)) (F.size g)
  obtain ⟨E,high,matchE,divs⟩ := Calib.profiles F S mem t
    (fun g => (ht g).1) (fun g => (ht g).2.1)
  obtain ⟨f,hf⟩ := Calib.raise_all S H x y E hm hx hy xo divs
  have value := Calib.values F S eq mem t E f H x y matchE hf
  refine ⟨⟨E,f,?_,?_,?_,?_⟩⟩
  · rw [eq]
    exact high
  · intro g p hp i
    rw [matchE g p hp i]
    exact Nat.le_add_right _ _
  · intro g
    exact Calib.middle F H x y label E f t hh g (ht g).2.2.1 (value g)
  · intro g d
    exact Calib.sides F H x y label E f t hh g d ((ht g).2.2.2 d) (value g)

theorem Calib.fund (F : Frame n) (S : Finset ℕ) (eq : pool F = S)
    (mem : ∀ p, p ∈ S ↔ ∃ g, p ∈ F.R g) :
    ∃ H : ℕ, 113072+512 < H ∧ ∀ (label : Word → Triplet) (x y : ℕ),
      0 < x → 0 < y → Odd x → Nonempty (Budget F H x y label) := by
  let H := 3*S.card + 113585
  have hh : 113072+512 < H := by unfold H; omega
  exact ⟨H,hh,Calib.construct F S eq mem H hh (Nat.le_add_right _ _)⟩

theorem fund_frame {n : ℕ} (F : Frame n) :
    ∃ H : ℕ, 113072+512 < H ∧ ∀ (label : Word → Triplet) (x y : ℕ),
      0 < x → 0 < y → Odd x → Nonempty (Budget F H x y label) :=
  Calib.fund F (pool F) rfl (fun _ => Calib.pool_mem F)

end Winter
