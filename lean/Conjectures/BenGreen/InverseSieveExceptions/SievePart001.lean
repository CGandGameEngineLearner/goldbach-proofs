import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticSieveProof
import Conjectures.Erdos.P145.AbcAP
import Conjectures.Goldbach.KcTargetThm113Powers.PowersSharp.TwistedPrimes
import Conjectures.JoshiAbc.OpenaiClassicalAbc

-- SPDX-License-Identifier: Apache-2.0
/-
The inverse large sieve, after Severin Everglaise, On the inverse large sieve
(18 December 2026), https://hexagonmath.org/abs/2612.04483v1.
Formalization for the Ben Green desk. We use the registered Ostmann
quadratic sieve, character sum and abc libraries.
-/

-- FewShifts
/-!
Quantitative bound for shifts with large intersection, following Green and Harper, Inverse questions for the large sieve, Proposition 3.5.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section

open scoped Pointwise
variable {p : ℕ}

def overlap {G : Type*} [Add G] (A : Finset G) (t : G) := A.filter (fun x => x+t ∈ A)

def lost {G : Type*} [Add G] (A : Finset G) (t : G) := A.filter (fun x => x+t ∉ A)

lemma overlap_add {G : Type*} [Add G] (A : Finset G) (t : G) :
    (overlap A t).card + (lost A t).card = A.card :=
  card_filter_add_card_filter_not ..

lemma loss_subadd {G : Type*} [AddGroup G] (A : Finset G) (s t : G) :
    (lost A (s+t)).card ≤ (lost A s).card + (lost A t).card := by
  have h : lost A (s+t) ⊆ lost A s ∪ (lost A t).image (fun x => x-s) := by
    intro x hx
    obtain ⟨ha,hx'⟩ := mem_filter.mp hx
    by_cases hb : x+s ∈ A
    · exact mem_union_right _ (mem_image.mpr ⟨x+s,mem_filter.mpr
        ⟨hb,by simpa only [add_assoc] using hx'⟩,add_sub_cancel_right ..⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨ha,hb⟩)
  exact (card_le_card h).trans ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))

lemma sum_overlaps {G : Type*} [AddGroup G] [Fintype G] (A : Finset G) :
    ∑ t : G, (overlap A t).card = A.card * A.card := by
  simp only [overlap,card_filter]
  rw [sum_comm]
  have hh (x : G) : (∑ t : G, if x+t ∈ A then (1:ℕ) else 0) = A.card := by
    rw [←card_filter]
    have he : univ.filter (fun t : G => x+t ∈ A) = A.image (fun y => -x+y) := by
      ext t
      simp only [mem_filter,mem_univ,true_and,mem_image]
      constructor
      · intro h
        exact ⟨x+t,h,neg_add_cancel_left ..⟩
      · rintro ⟨y,hy,rfl⟩
        simpa using hy
    rw [he,card_image_of_injective _ (add_right_injective _)]
  simp only [hh,sum_const,smul_eq_mul]

variable [NeZero p]
def nearShift (A : Finset (ZMod p)) (n : ℕ) : Finset (ZMod p) :=
  univ.filter fun t => 200*(lost A t).card ≤ n*p

lemma nearShift_mem {A : Finset (ZMod p)} {n : ℕ} {t : ZMod p} :
    t ∈ nearShift A n ↔ 200*(lost A t).card ≤ n*p := by simp [nearShift]

lemma nearShift_ne (A : Finset (ZMod p)) (n : ℕ) : (nearShift A n).Nonempty := by
  refine ⟨0,nearShift_mem.mpr ?_⟩
  have h : lost A 0 = ∅ := by ext x; simp [lost]
  simp [h]

lemma nearShift_add (A : Finset (ZMod p)) (n : ℕ) :
    nearShift A n + nearShift A 1 ⊆ nearShift A (n+1) := by
  intro t ht
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp ht
  simp only [nearShift_mem,one_mul,add_mul] at ha hb ⊢
  have := loss_subadd A a b
  omega

lemma nearShift_lower (hp : p.Prime) (A : Finset (ZMod p)) (n : ℕ) :
    min p (n*((nearShift A 1).card - 1)) ≤ (nearShift A n).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hd := ZMod.cauchy_davenport hp (nearShift_ne A n) (nearShift_ne A 1)
    refine le_trans ?_ (hd.trans (card_le_card (nearShift_add A n)))
    have hs := (nearShift_ne A 1).card_pos
    rw [Nat.succ_mul]
    omega

lemma nearShift_bound (hp : p.Prime) (hp' : 10000 ≤ p) (A : Finset (ZMod p))
    (ha : 2*A.card ≤ p+1) (hb : 10*A.card ≥ 49*(p/10)) :
    32*(nearShift A 1).card ≤ p := by
  have hn : (nearShift A 40).card < p := by
    by_contra! h
    have htop : nearShift A 40 = univ :=
      eq_univ_of_card _ (by rw [ZMod.card]; exact le_antisymm (by simpa using card_le_univ (nearShift A 40)) h)
    have hv (t : ZMod p) : 28*p ≤ 100*(overlap A t).card := by
      have h₁ := nearShift_mem.mp (show t ∈ nearShift A 40 by rw [htop];simp)
      have h₂ := overlap_add A t
      omega
    have hi := sum_le_sum (s := univ) fun t _ => hv t
    rw [sum_const,card_univ,ZMod.card,smul_eq_mul,←mul_sum,sum_overlaps] at hi
    have hj : 100*A.card ≤ 51*p := by omega
    have hj' := Nat.mul_le_mul hj hj
    nlinarith only [hi,hj',pow_pos hp.pos 2]
  have h := nearShift_lower hp A 40
  omega

def richShift (A : Finset (ZMod p)) : Finset (ZMod p) :=
  univ.filter fun t => 500*(overlap A t).card ≥ 248*p

lemma richShift_bound (hp : p.Prime) (hp' : 10000 ≤ p) (A : Finset (ZMod p))
    (ha : 2*A.card ≤ p+1) : 32*(richShift A).card ≤ p := by
  by_cases h : (richShift A).Nonempty
  · obtain ⟨t,ht⟩ := h
    have ht' := (mem_filter.mp ht).2
    have := overlap_add A t
    refine le_trans ?_ (nearShift_bound hp hp' A ha (by omega))
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro s hs
    have hs' := (mem_filter.mp hs).2
    have hh := overlap_add A s
    exact nearShift_mem.mpr (by omega)
  · simp [not_nonempty_iff_eq_empty.mp h]

end
end Inverse47

-- RootSpacing
/-!
Extracting a dense congruence class of square roots without factoring the modulus. Twice the difference in each class is divisible by the whole modulus.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


lemma divisorCount (m : ℕ) (hm : 0 < m) : m.divisors.card ≤ 2 * m.sqrt := by
  let s := Icc 1 m.sqrt
  have hs : s.card = m.sqrt := by simp [s,Nat.card_Icc]
  have hsub : m.divisors ⊆ s ∪ s.image (fun i => m/i) := by
    intro i hi
    have hd := (Nat.mem_divisors.mp hi).1
    have hi' := Nat.pos_of_dvd_of_pos hd hm
    by_cases h : i ≤ m.sqrt
    · exact mem_union_left _ (mem_Icc.mpr ⟨hi',h⟩)
    have hi2 : m < i*i := lt_of_not_ge fun h1 => h (Nat.le_sqrt.mpr h1)
    have h1 : 0 < m/i := Nat.div_pos (Nat.le_of_dvd hm hd) hi'
    have h2 : m/i ≤ m.sqrt := Nat.le_sqrt.mpr
      ((Nat.mul_le_mul_right _ ((Nat.div_lt_iff_lt_mul hi').mpr hi2).le).trans
        (Nat.mul_div_le m i))
    exact mem_union_right _ (mem_image.mpr ⟨m/i,mem_Icc.mpr ⟨h1,h2⟩,Nat.div_div_self hd hm.ne'⟩)
  rw [two_mul, ← hs]
  exact (card_le_card hsub).trans ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))

def RootCell (m a y d : ℕ) : Prop :=
  (d:ℤ) ∣ (y:ℤ)-a ∧ ((m/d:ℕ):ℤ) ∣ (y:ℤ)+a

lemma chooseRootCell {m a y : ℕ} (hm : 0 < m)
    (h : (m:ℤ) ∣ (y:ℤ)^2 - (a:ℤ)^2) : ∃ d ∈ m.divisors, RootCell m a y d := by
  rw [sq_sub_sq] at h
  obtain ⟨r,s,hr,hs,he⟩ := Int.dvd_mul.mp h
  have he' := congrArg Int.natAbs he
  rw [Int.natAbs_mul,Int.natAbs_natCast] at he'
  have hp : 0 < s.natAbs := Nat.pos_of_mul_pos_left (he'.symm ▸ hm)
  have hq : m / s.natAbs = r.natAbs := by
    rw [← he', Nat.mul_div_cancel _ hp]
  refine ⟨s.natAbs,Nat.mem_divisors.mpr ⟨⟨r.natAbs,by rw [mul_comm,he']⟩,hm.ne'⟩,
    Int.natAbs_dvd.mpr hs,?_⟩
  rw [hq]
  exact Int.natAbs_dvd.mpr hr

lemma cellSpacing {m a y z d : ℕ} (hd : d ∈ m.divisors)
    (ha : m.Coprime a) (hy : RootCell m a y d) (hz : RootCell m a z d) :
    (m:ℤ) ∣ 2*((y:ℤ)-z) := by
  have h1 : (d:ℤ) ∣ (y:ℤ)-z := by convert dvd_sub hy.1 hz.1 using 1; ring
  have h2 : ((m/d:ℕ):ℤ) ∣ (y:ℤ)-z := by convert dvd_sub hy.2 hz.2 using 1; ring
  have hd' : (d:ℤ)*((m/d:ℕ):ℤ) = (m:ℤ) := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
  have h := dvd_sub (mul_dvd_mul h1 hy.2) (mul_dvd_mul hy.1 h2)
  rw [hd',show ((y:ℤ)-z)*(y+a)-(y-a)*(y-z)=2*(y-z)*a by ring] at h
  exact Int.dvd_of_dvd_mul_left_of_gcd_one h (by simpa [Int.gcd_eq_natAbs] using ha.gcd_eq_one)

end
end Inverse47

-- RootLength
/-!
Primitive quadratic congruences and the spacing of roots inside a finite window.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


def Sol (m : ℕ) (J D : ℤ) (x y : ℕ) : Prop :=
  D * (y:ℤ)^2 = (m:ℤ)*x + J

def rootLen (X m : ℕ) : ℕ := Nat.sqrt (4*X/m) + 1

variable {X m x z y a : ℕ} {J D : ℤ}

lemma Sol.coprime (h : Sol m J D x y) (hj : m.Coprime J.natAbs) :
    m.Coprime y ∧ m.Coprime D.natAbs := by
  have h1 : (m:ℤ).gcd (D*(y:ℤ)^2) = 1 := by
    rw [h, add_comm, Int.gcd_add_mul_left_right, Int.gcd_eq_natAbs,Int.natAbs_natCast]
    exact hj.gcd_eq_one
  rw [Int.gcd_eq_natAbs, Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at h1
  have h2 : m.Coprime (D.natAbs * y^2) := h1
  exact ⟨h2.of_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _),
    h2.of_dvd_right (dvd_mul_right ..)⟩

lemma Sol.difference (hx : Sol m J D x y) (hz : Sol m J D z a) :
    D * ((y:ℤ)^2-(a:ℤ)^2) = m * ((x:ℤ)-z) := by
  rw [mul_sub,hx,hz]
  ring

lemma Sol.reduced (hx : Sol m J D x y) (hz : Sol m J D z a)
    (hj : m.Coprime J.natAbs) : (m:ℤ) ∣ (y:ℤ)^2-(a:ℤ)^2 := by
  apply Int.dvd_of_dvd_mul_right_of_gcd_one (b:=D)
  · exact ⟨(x:ℤ)-z,hx.difference hz⟩
  rw [Int.gcd_eq_natAbs, Int.natAbs_natCast]
  exact (hx.coprime hj).2

lemma Sol.distance (hx : Sol m J D x y) (hz : Sol m J D z a)
    (hd : D ≠ 0) (h1 : x ≤ X) (h2 : z ≤ X) :
    ((y:ℤ) - a).natAbs ^ 2 ≤ m * X := by
  have h := congrArg Int.natAbs (hx.difference hz)
  rw [sq_sub_sq, Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast] at h
  calc
    _ ≤ ((y:ℤ) + a).natAbs * ((y:ℤ)-a).natAbs := by
      rw [sq]
      exact Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := (Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr hd)).trans
      (h.le.trans (Nat.mul_le_mul_left _ (by omega)))

lemma Sol.parameter (hx : Sol m J D x y) (hz : Sol m J D z a)
    (hm : 0 < m) (hd : D ≠ 0) (h1 : x ≤ X) (h2 : z ≤ X)
    (hay : a ≤ y) (hs : (m:ℤ) ∣ 2*((y:ℤ)-a)) :
    ∃ i : Fin (rootLen X m), 2*y = 2*a + m*i.val := by
  obtain ⟨u,hu⟩ := hs
  have e := congrArg Int.natAbs hu
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, show (2:ℤ).natAbs = 2 by rfl] at e
  have h3 := hx.distance hz hd h1 h2
  have h4 : u.natAbs < rootLen X m := by
    apply Nat.lt_succ_iff.mpr
    rw [Nat.le_sqrt,Nat.le_div_iff_mul_le hm]
    apply Nat.le_of_mul_le_mul_left _ hm
    calc
      _ = (m*u.natAbs)^2 := by ring
      _ = 4*((y:ℤ)-a).natAbs^2 := by rw [← e];ring
      _ ≤ 4*(m*X) := Nat.mul_le_mul_left _ h3
      _ = _ := by ring
  refine ⟨⟨u.natAbs,h4⟩,?_⟩
  change 2*y = 2*a+m*u.natAbs
  rw [← e]; omega

lemma rootLen_ge {Q : ℕ} (hm : 0 < m) (hQ : Q^4*m ≤ X) : Q^2 ≤ rootLen X m := by
  have h : Q^2 ≤ Nat.sqrt (4*X/m) := by
    rw [Nat.le_sqrt,Nat.le_div_iff_mul_le hm,←pow_add]
    exact hQ.trans (by omega)
  exact h.trans (Nat.le_succ _)

lemma rootLen_cost (h : m ≤ X) :
    (rootLen X m:ℝ) * (m.sqrt:ℝ) ≤ 3 * Real.sqrt X := by
  let d := Nat.sqrt (4*X/m)
  have h1 : ((d:ℝ)*m.sqrt)^2 ≤ 4 * X := by
    rw [mul_pow]
    have hh : d^2 * m.sqrt^2 ≤ 4*X :=
      (Nat.mul_le_mul (Nat.sqrt_le' _) (Nat.sqrt_le' _)).trans (Nat.div_mul_le_self _ _)
    exact_mod_cast hh
  have h2 := Real.le_sqrt_of_sq_le h1
  rw [Real.sqrt_mul (by norm_num),show Real.sqrt 4 = 2 by norm_num] at h2
  have h3 := Real.nat_sqrt_le_real_sqrt.trans (Real.sqrt_le_sqrt (show (m:ℝ) ≤ X by exact_mod_cast h))
  change (((d+1:ℕ):ℝ))*_ ≤ _
  push_cast
  linarith

end
end Inverse47

-- RootProgression
/-!
Passing to a single progression of roots costs a constant factor in the density relative to the shortened interval.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


variable {X m : ℕ} {J D : ℤ} {Y : Finset ℕ}

lemma selectCell (hm : 0 < m) (hj : m.Coprime J.natAbs)
    (hY : Y.Nonempty) (y : ℕ → ℕ) (h : ∀ x ∈ Y, Sol m J D x (y x)) :
    ∃ T ⊆ Y, T.Nonempty ∧ Y.card ≤ 2*m.sqrt*T.card ∧
      ∀ x ∈ T, ∀ z ∈ T, (m:ℤ) ∣ 2*((y x:ℤ)-y z) := by
  obtain ⟨x₀,hx₀⟩ := hY
  have h₀ := h x₀ hx₀
  have hc : ∀ x ∈ Y, ∃ d ∈ m.divisors, RootCell m (y x₀) (y x) d :=
    fun x hx => chooseRootCell hm ((h x hx).reduced h₀ hj)
  choose! f hf hc' using hc
  obtain ⟨d,_,hd⟩ := m.divisors.exists_max_image
    (fun i => (Y.filter (fun x => f x = i)).card) ⟨_,hf x₀ hx₀⟩
  let T := Y.filter (fun x => f x = d)
  have he : Y.card ≤ 2*m.sqrt*T.card := by
    apply (card_le_mul_card_image_of_maps_to hf T.card hd).trans
    rw [mul_comm]
    exact Nat.mul_le_mul_right _ (divisorCount _ hm)
  have hT : T.Nonempty := by
    rw [← card_pos]
    exact Nat.pos_of_mul_pos_left ((card_pos.mpr ⟨_,hx₀⟩).trans_le he)
  refine ⟨T,filter_subset _ _,hT,he,?_⟩
  intro x hx z hz
  obtain ⟨h1,h2⟩ := mem_filter.mp hx
  obtain ⟨h3,h4⟩ := mem_filter.mp hz
  apply cellSpacing (hf x h1) (h₀.coprime hj).1 (hc' x h1)
  rw [h2, ← h4]
  exact hc' z h3

def OnProgression (m : ℕ) (J D : ℤ) (b x i : ℕ) : Prop :=
  D * (2*(b:ℤ)+m*i)^2 = 4*((m:ℤ)*x+J)

lemma progression {T : Finset ℕ} {y : ℕ → ℕ}
    (hm : 0 < m) (hd : D ≠ 0) (hT : T.Nonempty)
    (ht : ∀ x ∈ T, x ≤ X) (h : ∀ x ∈ T, Sol m J D x (y x))
    (hg : ∀ x ∈ T, ∀ z ∈ T, (m:ℤ) ∣ 2*((y x:ℤ)-y z)) :
    ∃ (b : ℕ) (R : Finset (Fin (rootLen X m))), R.card = T.card ∧
      ∀ i ∈ R, ∃ x ∈ T, OnProgression m J D b x i.val := by
  obtain ⟨z,hz,hz'⟩ := T.exists_min_image y hT
  have hi : ∀ x ∈ T, ∃ i : Fin (rootLen X m), 2*y x = 2*y z + m*i.val :=
    fun x hx => (h x hx).parameter (h z hz) hm hd (ht _ hx) (ht _ hz) (hz' x hx) (hg x hx z hz)
  have : Nonempty (Fin (rootLen X m)) := ⟨⟨0,Nat.zero_lt_succ _⟩⟩
  choose! f hf using hi
  have he : ∀ x ∈ T, OnProgression m J D (y z) x (f x).val := by
    intro x hx
    have hk : 2*(y x:ℤ) = 2*(y z:ℤ)+m*(f x).val := by exact_mod_cast hf x hx
    unfold OnProgression
    rw [← hk, ← h x hx]
    ring
  refine ⟨y z,T.image f,card_image_iff.mpr ?_,?_⟩
  · intro x hx w hw hfw
    have h1 := he x hx
    rw [hfw] at h1
    have h2 := Eq.trans h1.symm (he w hw)
    have h3 := add_right_cancel (mul_left_cancel₀ (by decide : (4:ℤ) ≠ 0) h2)
    exact_mod_cast mul_left_cancel₀ (by positivity : (m:ℤ) ≠ 0) h3
  intro i hi
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  exact ⟨x,hx,he x hx⟩

theorem extractRoots (hm : 0 < m) (hX : m ≤ X) (hj : m.Coprime J.natAbs)
    (hd : D ≠ 0) (hY : Y.Nonempty) (ht : ∀ x ∈ Y, x ≤ X)
    (h : ∀ x ∈ Y, ∃ y, Sol m J D x y) :
    ∃ (b : ℕ) (R : Finset (Fin (rootLen X m))), R.Nonempty ∧
      (rootLen X m:ℝ)*Y.card ≤ 6*Real.sqrt X*R.card ∧
      ∀ i ∈ R, ∃ x ∈ Y, OnProgression m J D b x i.val := by
  choose! y hy using h
  obtain ⟨T,hT,hne,hcard,hg⟩ := selectCell hm hj hY y hy
  obtain ⟨b,R,he,hR⟩ := progression hm hd hne (fun _ hx => ht _ (hT hx))
    (fun _ hx => hy _ (hT hx)) hg
  refine ⟨b,R,card_pos.mp (he.symm ▸ card_pos.mpr hne),?_,?_⟩
  · rw [he]
    calc
      _ ≤ (rootLen X m:ℝ)*(2*m.sqrt*T.card) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (by positivity)
      _ = 2*((rootLen X m:ℝ)*m.sqrt)*T.card := by ring
      _ ≤ 2*(3*Real.sqrt X)*T.card := 
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (rootLen_cost hX)
          (by norm_num : (0:ℝ) ≤ 2)) (Nat.cast_nonneg T.card)
      _ = _ := by ring
  intro i hi
  obtain ⟨x,hx,hx'⟩ := hR i hi
  exact ⟨x,hT hx,hx'⟩

end
end Inverse47

-- Missing
/-!
Counting absent residue classes in the linear progression by the nonsquares among the marked points.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


def value (m : ℕ) (J D : ℤ) (x : ℕ) : ℤ := D * (m * (x:ℤ) + J)

def negativeSet (m : ℕ) (J D : ℤ) (E : Finset ℕ) (p : ℕ) : Finset ℕ :=
  E.filter fun x => jacobiSym (value m J D x) p = -1

def rootImage {M : ℕ} (R : Finset (Fin M)) (p : ℕ) : Finset (ZMod p) :=
  R.image fun i => (i.val:ZMod p)

variable {p M m : ℕ} {J D : ℤ}

lemma squareFibers [Fact p.Prime] (T : Finset (ZMod p)) :
    T.card ≤ 2*(T.image (fun i => i^2)).card := by
  apply card_le_mul_card_image_of_maps_to (f:=fun i => i^2) (fun i hi => mem_image_of_mem _ hi)
  intro j hj
  obtain ⟨i,_,rfl⟩ := mem_image.mp hj
  apply le_trans _ (Finset.card_le_two (a:=i) (b:=-i))
  apply card_le_card
  intro k hk
  exact mem_insert.mpr ((sq_eq_sq_iff_eq_or_eq_neg.mp (mem_filter.mp hk).2).imp_right
    mem_singleton.mpr)

lemma absentCount [Fact p.Prime] (T S U : Finset (ZMod p))
    (hu : U ⊆ S) (ht : ∀ i ∈ T, i^2 ∈ S)
    (h : ∀ j ∈ U, ¬ IsSquare j) : T.card + 2*U.card ≤ 2*S.card := by
  have hsub : T.image (fun i => i^2) ⊆ S \ U := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact mem_sdiff.mpr ⟨ht _ hi,fun hk => h _ hk ⟨i,sq _⟩⟩
  have h1 := card_le_card hsub
  have h2 := card_sdiff_add_card_eq_card hu
  have h3 := squareFibers T
  omega

def quadVal (m : ℕ) (J D : ℤ) (p : ℕ) (x : ZMod p) : ZMod p :=
  4 * (D:ZMod p) * (m*x+J)

def linVal (m : ℕ) (D : ℤ) (b p : ℕ) (u : ZMod p) : ZMod p :=
  (D:ZMod p)*(2*b+m*u)

lemma quadVal_inj [Fact p.Prime] (J : ℤ) (h2 : (2:ZMod p) ≠ 0)
    (hm : (m:ZMod p) ≠ 0) (hd : (D:ZMod p) ≠ 0) : Function.Injective (quadVal m J D p) := by
  have h4 : (4:ZMod p) ≠ 0 := by
    rw [show (4:ZMod p) = 2*2 by norm_num]
    exact mul_ne_zero h2 h2
  intro x y h
  exact mul_left_cancel₀ hm (add_right_cancel (mul_left_cancel₀ (mul_ne_zero h4 hd) h))

lemma linVal_inj [Fact p.Prime] (b : ℕ)
    (hm : (m:ZMod p) ≠ 0) (hd : (D:ZMod p) ≠ 0) : Function.Injective (linVal m D b p) := by
  intro x y h
  exact mul_left_cancel₀ hm (add_left_cancel (mul_left_cancel₀ hd h))

lemma quadVal_bad [Fact p.Prime] {x : ℕ} (h2 : (2:ZMod p) ≠ 0)
    (h : jacobiSym (value m J D x) p = -1) : ¬ IsSquare (quadVal m J D p (x:ZMod p)) := by
  rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_neg_one_iff] at h
  have e : quadVal m J D p (x:ZMod p) = (2:ZMod p)^2 * (value m J D x : ZMod p) := by
    unfold quadVal value
    push_cast
    ring
  rw [e]
  intro hs
  have h' := hs.div (show IsSquare ((2:ZMod p)^2) from ⟨2,sq _⟩)
  rw [mul_div_cancel_left₀ _ (pow_ne_zero _ h2)] at h'
  exact h h'

lemma linVal_sq {b x i : ℕ} (h : OnProgression m J D b x i) (p : ℕ) :
    (linVal m D b p (i:ZMod p))^2 = quadVal m J D p (x:ZMod p) := by
  have e := congrArg (fun z : ℤ => (z:ZMod p)) (show D * (2*(b:ℤ)+m*i)^2 =
    4*((m:ℤ)*x+J) from h)
  push_cast at e
  unfold linVal quadVal
  rw [mul_pow, sq (D:ZMod p), mul_assoc, e]
  ring

end
end Inverse47

-- Loss
/-!
Local loss for one prime and a progression of roots. The exceptional set is only assumed to be a subset of the original set.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


def Usable (m : ℕ) (D : ℤ) (E : Finset ℕ) (p : ℕ) : Prop :=
  (2:ZMod p) ≠ 0 ∧ (m:ZMod p) ≠ 0 ∧ (D:ZMod p) ≠ 0 ∧
    Set.InjOn (fun x : ℕ => (x:ZMod p)) E

def HalfAt (S : Finset ℕ) (p : ℕ) : Prop :=
  (S.image (fun x : ℕ => (x:ZMod p))).card ≤ (p+1)/2

def RootSet {M : ℕ} (S : Finset ℕ) (m : ℕ) (J D : ℤ) (R : Finset (Fin M)) : Prop :=
  ∃ b : ℕ, ∀ i ∈ R, ∃ x ∈ S, OnProgression m J D b x i.val

variable {p M m : ℕ} {S E : Finset ℕ} {R : Finset (Fin M)} {J D : ℤ}

lemma rootImage_nonempty (hR : R.Nonempty) (p : ℕ) : (rootImage R p).Nonempty :=
  hR.image _

lemma rootImage_le (R : Finset (Fin M)) (hp : p.Prime) : (rootImage R p).card ≤ p := by
  have : Fact p.Prime := ⟨hp⟩
  exact (card_le_univ _).trans_eq (ZMod.card p)

theorem residue_loss (hp : p.Prime) (he : E ⊆ S) (hs : HalfAt S p)
    (h : Usable m D E p) (hr : RootSet S m J D R) :
    (rootImage R p).card + 2 * (negativeSet m J D E p).card ≤ p+1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨h2,hm,hd,hi⟩ := h
  obtain ⟨b,hR⟩ := hr
  let T := (rootImage R p).image (linVal m D b p)
  let W := (S.image (fun x : ℕ => (x:ZMod p))).image (quadVal m J D p)
  let U := (negativeSet m J D E p).image (fun x : ℕ => quadVal m J D p (x:ZMod p))
  have hh : U ⊆ W := by
    intro i h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact mem_image_of_mem (quadVal m J D p) (mem_image_of_mem (fun x : ℕ => (x:ZMod p)) (he (mem_filter.mp hx).1))
  have ht : ∀ i ∈ T, i^2 ∈ W := by
    intro i h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hj
    obtain ⟨x,hx,hxu⟩ := hR u hu
    rw [linVal_sq hxu]
    exact mem_image_of_mem (quadVal m J D p) (mem_image_of_mem (fun x : ℕ => (x:ZMod p)) hx)
  have hu : ∀ j ∈ U, ¬ IsSquare j := by
    intro j h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact quadVal_bad (x:=x) h2 (mem_filter.mp hx).2
  have he' : U.card = (negativeSet m J D E p).card := by
    apply card_image_iff.mpr
    intro x hx y hy e
    exact hi (mem_filter.mp hx).1 (mem_filter.mp hy).1 (quadVal_inj J h2 hm hd e)
  have hbound := absentCount T W U hh ht hu
  rw [he', show T.card = (rootImage R p).card from
    card_image_of_injective _ (linVal_inj b hm hd)] at hbound
  have hw : W.card ≤ (p+1)/2 := card_image_le.trans hs
  omega

end
end Inverse47

-- FiberEnergy
/-!
Uniform collision probabilities and the restriction to an arbitrary collection of residue classes.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section

open OAI.Ostmann

def weightOn (S : Finset ℕ) (_ : ℕ) := (1:ℝ) / S.card
def collisions (S : Finset ℕ) (p : ℕ) :=
  ∑ r ∈ range p, residueMass S (weightOn S) p r ^ 2

def classesAt (S : Finset ℕ) (p : ℕ) := S.image (fun x : ℕ => (x:ZMod p))
def empirical (S : Finset ℕ) (p : ℕ) : ZMod p → ℝ :=
  fiberMass S (weightOn S) (fun n : ℕ => (n:ZMod p))

lemma weightOn_total {S : Finset ℕ} (hS : S.Nonempty) : ∑ x ∈ S, weightOn S x = 1 := by
  simp [weightOn,ne_of_gt hS.card_pos]

lemma collisions_nonneg (S : Finset ℕ) (p : ℕ) : 0 ≤ collisions S p := by
  unfold collisions
  exact sum_nonneg (fun _ _ => sq_nonneg _)

variable {S P : Finset ℕ} {p X : ℕ}

lemma collisionsBound (hX : 1 ≤ X) (hP : ∀ p ∈ P, p.Prime)
    (hS : S.Nonempty) (hs : ∀ n ∈ S, n ≤ X) :
    (∑ p ∈ P, Real.log (p:ℝ) * collisions S p) ≤
      Real.log (X:ℝ) + (1:ℝ) / S.card * ∑ p ∈ P, Real.log (p:ℝ) :=
  residue_collision_bound P S (weightOn S) X _ hX hP hs
    (fun _ _ => by unfold weightOn; positivity) (weightOn_total hS) (fun _ _ => le_rfl)

lemma empirical_total (hS : S.Nonempty) (A : Finset (ZMod p)) (ha : classesAt S p ⊆ A) :
    ∑ a ∈ A, empirical S p a = 1 :=
  (sum_fiberMass S A (weightOn S) (fun n : ℕ => (n:ZMod p))
    (fun _x hx => ha (mem_image_of_mem _ hx))).trans (weightOn_total hS)

lemma empirical_energy (hp : 0 < p) (A : Finset (ZMod p)) (ha : classesAt S p ⊆ A) :
    ∑ a ∈ A, empirical S p a ^ 2 = collisions S p := by
  rw [empirical,sum_fiberMass_sq S A (weightOn S) (fun n : ℕ => (n:ZMod p)) (fun _x hx => ha (mem_image_of_mem _ hx)),
    collisions,residueMass_sq _ _ hp]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [ZMod.natCast_eq_natCast_iff]

lemma collisions_lower (hS : S.Nonempty) (hp : 0 < p) (A : Finset (ZMod p))
    (ha : classesAt S p ⊆ A) : 1 ≤ A.card * collisions S p := by
  have h := sq_sum_le_card_mul_sum_sq (s := A) (f := empirical S p)
  rwa [empirical_total hS A ha,one_pow,empirical_energy hp A ha] at h

lemma empirical_subset (A : Finset (ZMod p)) :
    ∑ a ∈ A, empirical S p a = ((S.filter fun h : ℕ => (h:ZMod p) ∈ A).card : ℝ) / S.card := by
  let T := S.filter fun h : ℕ => (h:ZMod p) ∈ A
  have e : ∑ a ∈ A, empirical S p a = ∑ n ∈ T, weightOn S n := by
    rw [←sum_fiberMass T A (weightOn S) (fun n : ℕ => (n:ZMod p)) (fun n hn => (mem_filter.mp hn).2)]
    refine sum_congr rfl fun a ha => ?_
    have he : S.filter (fun n : ℕ => (n:ZMod p) = a) = T.filter (fun n : ℕ => (n:ZMod p) = a) := by
      ext n
      simp only [T,mem_filter]
      constructor
      · rintro ⟨hn,h⟩
        exact ⟨⟨hn,h ▸ ha⟩,h⟩
      · exact fun h => ⟨h.1.1,h.2⟩
    rw [empirical,fiberMass,fiberMass,he]
  rw [e]
  simp [T,weightOn,div_eq_mul_inv]

lemma empirical_partial_bound [NeZero p] (A : Finset (ZMod p)) :
    (((S.filter fun h : ℕ => (h:ZMod p) ∈ A).card : ℝ) / S.card)^2 ≤ A.card * collisions S p := by
  rw [←empirical_subset]
  apply (sq_sum_le_card_mul_sum_sq (s := A) (f := empirical S p)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [←empirical_energy (NeZero.pos p) univ (subset_univ _)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

end
end Inverse47

-- DifferenceBudget
/-!
A joint larger-sieve inequality for a set of differences H and the translates which realize them. Completing a square avoids selecting a new prime subset for H.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section

def row (S : Finset ℕ) (h : ℕ) := S.filter fun x => x+h ∈ S

variable {S H : Finset ℕ} {p h : ℕ}

lemma overlap_mem {G : Type*} [Add G] {A : Finset G} {x t : G} :
    x ∈ overlap A t ↔ x ∈ A ∧ x+t ∈ A := mem_filter

lemma overlap_le {G : Type*} [Add G] (A : Finset G) (t : G) :
    (overlap A t).card ≤ A.card := card_filter_le ..

lemma row_sub (S : Finset ℕ) (h : ℕ) : row S h ⊆ S := filter_subset ..

lemma row_residue (S : Finset ℕ) (p h : ℕ) :
    classesAt (row S h) p ⊆ overlap (classesAt S p) (h:ZMod p) := by
  intro r hr
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hr
  obtain ⟨ha,hb⟩ := mem_filter.mp hn
  refine overlap_mem.mpr ⟨mem_image_of_mem _ ha,?_⟩
  rw [←Nat.cast_add]
  exact mem_image_of_mem _ hb

lemma halfClasses (ha : HalfAt S p) : 2 * (classesAt S p).card ≤ p+1 := by
  change (classesAt S p).card ≤ (p+1)/2 at ha
  omega

lemma row_cost [NeZero p] (hp' : 10000 ≤ p) (ha : HalfAt S p)
    (hne : (row S h).Nonempty) :
    2015 ≤ 1000*p*collisions (row S h) p +
      (if (h:ZMod p) ∈ richShift (classesAt S p) then (16:ℝ) else 0) := by
  let A := classesAt S p
  let B := overlap A (h:ZMod p)
  have h₁ := collisions_lower hne (NeZero.pos p) _ (row_residue S p h)
  change (1:ℝ) ≤ B.card * collisions (row S h) p at h₁
  have hc := collisions_nonneg (row S h) p
  split
  next h =>
    have h₂ := halfClasses ha
    have h₃ : B.card ≤ A.card := overlap_le A _
    have h₄ : 1999*(B.card:ℝ) ≤ 1000*p := by
      change 2*A.card ≤ p+1 at h₂
      exact_mod_cast (show 1999*B.card ≤ 1000*p by omega)
    linarith only [h₁,mul_le_mul_of_nonneg_right h₄ hc]
  next h =>
    have h₂ : 500*B.card < 248*p := lt_of_not_ge
      (fun hg => h (mem_filter.mpr ⟨mem_univ _,hg⟩))
    have h₃ : 2015*(B.card:ℝ) ≤ 1000*p := by
      exact_mod_cast (show 2015*B.card ≤ 1000*p by omega)
    linarith only [h₁,mul_le_mul_of_nonneg_right h₃ hc]

lemma gain_cost [NeZero p] (hH : H.Nonempty) (A : Finset (ZMod p))
    (ha : 32*A.card ≤ p) :
    (∑ h ∈ H, if (h:ZMod p) ∈ A then (16:ℝ) else 0) ≤
      H.card * (2 + p*collisions H p) := by
  have hs := empirical_partial_bound (S := H) A
  have hc := collisions_nonneg H p
  have he : (32:ℝ) * A.card ≤ p := by exact_mod_cast ha
  let k : ℝ := (H.filter fun h : ℕ => (h:ZMod p) ∈ A).card
  let a := k/(H.card:ℝ)
  have hq : 16*a ≤ 2 + p*collisions H p := by
    change a^2 ≤ A.card * collisions H p at hs
    nlinarith only [hs,mul_le_mul_of_nonneg_right he hc,sq_nonneg (4*a-1)]
  have h₀ : 0 < (H.card:ℝ) := by exact_mod_cast hH.card_pos
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  change k*16 ≤ _
  have hk : k*16 = H.card*(16*a) := by dsimp [a];field_simp
  rw [hk]
  exact mul_le_mul_of_nonneg_left hq h₀.le

lemma local_cost (hp : p.Prime) (hp' : 10000 ≤ p) (ha : HalfAt S p)
    (hH : H.Nonempty) (hr : ∀ h ∈ H, (row S h).Nonempty) :
    (2013:ℝ)*H.card ≤ p * (H.card * collisions H p + 1000 * ∑ h ∈ H, collisions (row S h) p) := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hi := sum_le_sum (s := H) fun h hh => row_cost hp' ha (hr h hh)
  have hk := gain_cost hH _ (richShift_bound hp hp' _ (halfClasses ha))
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,←mul_sum] at hi
  linarith only [hi,hk]

lemma combined_cost (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime ∧ 10000 ≤ p)
    (ha : ∀ p : ℕ, p.Prime → HalfAt S p)
    (hH : H.Nonempty) (hr : ∀ h ∈ H, (row S h).Nonempty) :
    (2013:ℝ)*H.card * (∑ p ∈ P, Real.log (p:ℝ)/p) ≤
      H.card * (∑ p ∈ P, Real.log p * collisions H p) +
        1000 * ∑ h ∈ H, ∑ p ∈ P, Real.log p * collisions (row S h) p := by
  rw [sum_comm (s := H),mul_sum,mul_sum,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun p h => ?_
  have hpos := (hp p h).1.pos
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpos)
  have hb := local_cost (hp p h).1 (hp p h).2 (ha p (hp p h).1) hH hr
  rw [←mul_sum,←mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hb hlog]

end
end Inverse47

-- HarmonicAbel
/-!
A finite summation-by-parts bound with an explicit reciprocal weight.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


lemma sqrtStep {x y : ℝ} (hx : 0 < x) (h : x ≤ y) :
    Real.sqrt x * (x⁻¹-y⁻¹) ≤ 2 * ((Real.sqrt x)⁻¹ - (Real.sqrt y)⁻¹) := by
  have hx' := Real.sqrt_pos.mpr hx
  have hy := hx.trans_le h
  have hy' := Real.sqrt_pos.mpr hy
  generalize ha : Real.sqrt x = a
  generalize hb : Real.sqrt y = b
  have h1 : a^2 = x := by rw [← ha,Real.sq_sqrt hx.le]
  have h2 : b^2 = y := by rw [← hb,Real.sq_sqrt hy.le]
  rw [← h1, ← h2]
  rw [ha] at hx'
  rw [hb] at hy'
  field_simp
  nlinarith [sq_nonneg (a-b)]

lemma harmonicAbel (f : ℕ → ℝ) {a b : ℕ} {H : ℝ}
    (hab : a ≤ b) (ha : 0 < a) (hH : 0 ≤ H)
    (h : ∀ n : ℕ, a ≤ n → n ≤ b → ∑ i ∈ Icc a n, f i ≤ H * Real.sqrt n) :
    ∑ i ∈ Icc a b, f i / i ≤ 2*H/Real.sqrt a := by
  have aux : ∀ n : ℕ, a ≤ n → n ≤ b →
      (∑ i ∈ Icc a n, f i / i) - (∑ i ∈ Icc a n, f i)/(n:ℝ) ≤
        2*H*((Real.sqrt a)⁻¹ - (Real.sqrt n)⁻¹) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      intro hb
      have hn' := hn.trans (Nat.le_succ n)
      have hpos : (0:ℝ) < n := Nat.cast_pos.mpr (ha.trans_le hn)
      have hle : (n:ℝ) ≤ (↑(n+1:ℕ):ℝ) := Nat.cast_le.mpr (Nat.le_succ n)
      have h1 := mul_le_mul_of_nonneg_right (h n hn (by omega))
        (sub_nonneg.mpr (one_div_le_one_div_of_le hpos hle))
      have h2 := mul_le_mul_of_nonneg_left (sqrtStep hpos hle) hH
      rw [sum_Icc_succ_top hn',sum_Icc_succ_top hn']
      simp only [div_eq_mul_inv,one_mul] at h1 ⊢
      have e := ih (by omega)
      simp only [div_eq_mul_inv] at e
      linarith only [e,h1,h2]
  have hpos : (0:ℝ) < b := Nat.cast_pos.mpr (ha.trans_le hab)
  have hb : (∑ i ∈ Icc a b, f i)/(b:ℝ) ≤ H*(Real.sqrt b)⁻¹ := by
    apply (div_le_iff₀ hpos).mpr
    have hh := Real.sqrt_pos.mpr hpos
    convert h b hab le_rfl using 1
    field_simp
    rw [Real.sq_sqrt hpos.le]
  rw [div_eq_mul_inv]
  linarith only [aux b hab le_rfl,hb,
    show 0 ≤ H * (Real.sqrt b)⁻¹ by positivity]

end
end Inverse47

-- Nonsquare
/-!
Reduction of a nonsquare integer to a nontrivial real character of controlled modulus. The agreement is needed only off primes dividing the given integer.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann

lemma characterFor {z : ℤ} (h : ¬ IsSquare z) :
    ∃ χ : PrimitiveRealCharacter, χ.modulus ≤ 4*z.natAbs ∧
      ∀ p : ℕ, p.Prime → p ≠ 2 → (z:ZMod p) ≠ 0 →
        χ.character p = (jacobiSym z p:ℝ) ∧
        (jacobiSym z p = 1 ∨ jacobiSym z p = -1) := by
  have hz : z ≠ 0 := fun e => h ⟨0,by simp [e]⟩
  obtain ⟨d,t,hd,ht,hs,he⟩ := exists_signed_squarefree_decomposition z hz
  have hd1 : d ≠ 1 := by
    intro h'
    rw [h',one_mul] at he
    exact h ⟨t,by rw [← he, sq]⟩
  obtain ⟨χ,_,_,_,_,_,hq,_,hc⟩ := exists_nonprincipal_kernel_character d hs hd hd1
  have hd' : d.natAbs ∣ z.natAbs := Int.natAbs_dvd_natAbs.mpr ⟨_,he.symm⟩
  refine ⟨χ, hq.trans (Nat.mul_le_mul_left _ (Nat.le_of_dvd
    (Int.natAbs_pos.mpr hz) hd')), fun p hp h2 hz' => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  have hs' : jacobiSym z p = 1 ∨ jacobiSym z p = -1 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym]
    exact legendreSym.eq_one_or_neg_one p hz'
  refine ⟨?_, hs'⟩
  rw [hc p hp h2]
  have he' : jacobiSym z p = jacobiSym d p := by
    have hn : jacobiSym z p ≠ 0 := by omega
    rw [← he,mul_comm,jacobi_square_mul t d hp.ne_zero] at hn ⊢
    split
    · rfl
    · next hq' => rw [ite_eq_right hq'] at hn; contradiction
  rw [he']

end
end Inverse47

-- CharacterTail
/-!
Uniform reciprocal-prime bound for real characters of polynomially bounded conductor, using the registered twisted prime sum and its GRH baseline.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann GoldbachPowers113.Twist

def primeBand (a b : ℕ) := (Icc a b).filter Nat.Prime
def charAt (χ : PrimitiveRealCharacter) (n : ℕ) : ℝ := χ.character n
def atPrime (χ : PrimitiveRealCharacter) (n : ℕ) : ℝ :=
  if n.Prime then charAt χ n else 0

lemma primeBand_mem {a b p : ℕ} :
    p ∈ primeBand a b ↔ a ≤ p ∧ p ≤ b ∧ p.Prime := by
  simp only [primeBand,mem_filter,mem_Icc,and_assoc]

lemma characterPrefix : ∃ C : ℝ, 0 < C ∧ ∀ (χ : PrimitiveRealCharacter) (a b : ℕ),
    3 ≤ a → a ≤ b → 1 ≤ Real.log a →
    ∑ n ∈ Icc a b, atPrime χ n ≤
    (2+(Real.log b-Real.log a))*
      (C*Real.sqrt b*(Real.log (2*(χ.modulus:ℝ)*b))^2) := by
  obtain ⟨C,hC,h⟩ := prime_twist_interval
  refine ⟨C,hC,fun χ a b ha hab hl => ?_⟩
  have : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  have h' := h χ.complexCharacter 0 a b χ.asComplex.nontrivial ha hab hl
  simp only [Complex.ofReal_zero,mul_zero,Complex.cpow_zero,mul_one,abs_zero,zero_add,one_mul] at h'
  have e : ((∑ n ∈ Icc a b, atPrime χ n : ℝ):ℂ) =
      ∑ n ∈ (Icc a b).filter Nat.Prime, χ.complexCharacter (n:ZMod χ.modulus) := by
    unfold atPrime
    rw [← sum_filter,Complex.ofReal_sum]
    rfl
  rw [← e, Complex.norm_real, Real.norm_eq_abs] at h'
  exact (le_abs_self _).trans h'

lemma log_modulus {q X n : ℕ} (hq : q ≤ 4*X^5) (hq0 : 0 < q)
    (hn : 0 < n) (h : n ≤ X) (hX : 2 ≤ X) :
    0 ≤ Real.log (2*(q:ℝ)*n) ∧ Real.log (2*(q:ℝ)*n) ≤ 9*Real.log X := by
  have hu : 2*q*n ≤ X^9 := calc
    _ ≤ 2*(4*X^5)*X := Nat.mul_le_mul (Nat.mul_le_mul_left _ hq) h
    _ = 2^3 * X^6 := by ring
    _ ≤ X^3 * X^6 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hX _)
    _ = _ := by rw [← pow_add]
  have h1 : 1 ≤ 2*(q:ℝ)*n := by exact_mod_cast (show 1 ≤ 2*q*n from Nat.succ_le_of_lt (by positivity))
  have h2 := Real.log_le_log (by positivity : 0 < 2*(q:ℝ)*n)
    (show 2*(q:ℝ)*n ≤ (X:ℝ)^9 by exact_mod_cast hu)
  rw [Real.log_pow] at h2
  exact ⟨Real.log_nonneg h1,by simpa using h2⟩

lemma positive_prefix (χ : PrimitiveRealCharacter) {C : ℝ} {a n X : ℕ}
    (hc : 0 < C) (ha : 3 ≤ a) (han : a ≤ n) (hl : 1 ≤ Real.log a)
    (hn : n ≤ X) (hq : χ.modulus ≤ 4*X^5)
    (h : ∑ i ∈ Icc a n, atPrime χ i ≤
      (2+(Real.log n-Real.log a))*(C*Real.sqrt n*(Real.log (2*(χ.modulus:ℝ)*n))^2)) :
    ∑ i ∈ Icc a n, atPrime χ i ≤ (243*C*(Real.log X)^3)*Real.sqrt n := by
  have h0 : 0 < (a:ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hn1 := Real.log_le_log h0 (show (a:ℝ) ≤ n by exact_mod_cast han)
  have hn2 := Real.log_le_log (h0.trans_le (Nat.cast_le.mpr han)) (Nat.cast_le.mpr hn)
  have hr := log_modulus hq χ.positive (by omega) hn (by omega)
  have hu : 0 < Real.log X := by linarith
  calc
    _ ≤ _ := h
    _ ≤ (3*Real.log X)*(C*Real.sqrt n*(9*Real.log X)^2) :=
      mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hr.1 hr.2 2) (by positivity)) (by positivity) (by positivity)
    _ = _ := by ring

theorem harmonicCharacter : ∃ C : ℝ, 0 < C ∧ ∀ (χ : PrimitiveRealCharacter) (a b X : ℕ),
    3 ≤ a → a ≤ b → 1 ≤ Real.log a → b ≤ X → χ.modulus ≤ 4*X^5 →
      ∑ p ∈ primeBand a b, charAt χ p / (p:ℝ) ≤ C*(Real.log X)^3 / Real.sqrt a := by
  obtain ⟨C,hC,h⟩ := characterPrefix
  refine ⟨486*C, by positivity, fun χ a b X ha hab hl hb hq => ?_⟩
  have hX := Real.log_pos (show 1 < (X:ℝ) by exact_mod_cast (show 1 < X by omega))
  have h' := harmonicAbel (atPrime χ) hab (by omega)
    (show 0 ≤ 243*C*(Real.log X)^3 by positivity)
    (fun n hn hk => positive_prefix χ hC ha hn hl (hk.trans hb) hq (h χ a n ha hn hl))
  rw [show 2*(243*C*(Real.log X)^3) = 486*C*(Real.log X)^3 by ring] at h'
  rw [primeBand,sum_filter]
  simpa only [atPrime,ite_div,zero_div] using h'

end
end Inverse47

-- RootSieve
/-!
Large sieve on the shortened progression. Both single primes and products of primes can be used to bound the original population.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
variable {p M m Q X : ℕ} {S E P : Finset ℕ} {R : Finset (Fin M)} {J D : ℤ}

def sieveWeight (R : Finset (Fin M)) (p : ℕ) : ℝ :=
  (p:ℝ) / (rootImage R p).card - 1

def mass (R : Finset (Fin M)) (P : Finset ℕ) (Q : ℕ) : ℝ :=
  ∑ U ∈ boundedSieveSubsets P Q, ∏ p ∈ U, sieveWeight R p

lemma weight_bound (_hp : p.Prime) (hr : R.Nonempty) {j : ℕ}
    (h : (rootImage R p).card + j ≤ p) :
    (j:ℝ) / ((p:ℝ) - j) ≤ sieveWeight R p := by
  have ha : (0:ℝ) < (rootImage R p).card :=
    Nat.cast_pos.mpr (card_pos.mpr (rootImage_nonempty hr p))
  have h1 : ((rootImage R p).card:ℝ) + j ≤ p := by exact_mod_cast h
  have h2 : 0 < (p:ℝ) - j := by linarith
  unfold sieveWeight
  calc
    _ = (p:ℝ)/((p:ℝ)-j) - 1 := by field_simp; ring
    _ ≤ _ := sub_le_sub (div_le_div_of_nonneg_left (by positivity) ha (by linarith)) le_rfl

lemma weight_nonneg (hp : p.Prime) (hr : R.Nonempty) : 0 ≤ sieveWeight R p := by
  have h := weight_bound (j:=0) hp hr (by simpa using rootImage_le R hp)
  simpa using h

lemma total_bound (hQ : 1 ≤ Q) (hM : Q^2 ≤ M) (hr : R.Nonempty)
    (hP : ∀ p ∈ P, p.Prime) {n : ℕ} (hn : (M:ℝ)*n ≤ 6*Real.sqrt X*R.card) :
    mass R P Q * n ≤ 12*Real.sqrt X := by
  have hM' : 1 ≤ M := (one_le_pow₀ hQ).trans hM
  have h := prime_set_support_sieve P hP (rootImage R) (fun p _ => rootImage_nonempty hr p)
    hQ hM' R hr 0 (by
      intro i hi p _
      simpa only [zero_add,Int.cast_natCast] using
        (show (i.val:ZMod p) ∈ rootImage R p from mem_image_of_mem _ hi))
  have he : mass R P Q * R.card ≤ (M:ℝ) + Q^2 :=
    (le_div_iff₀ (Nat.cast_pos.mpr (card_pos.mpr hr))).mp h
  have h2 : (Q:ℝ)^2 ≤ M := by exact_mod_cast hM
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr (card_pos.mpr hr) : (0:ℝ) < R.card)
  calc
    _ = mass R P Q * R.card * n := by ring
    _ ≤ (2*M:ℝ) * n := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ _ := by linarith

lemma singletons (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ p ∈ P, p ≤ Q) (hr : R.Nonempty) :
    ∑ p ∈ P, sieveWeight R p ≤ mass R P Q := by
  let f := fun p : ℕ => ({p}:Finset ℕ)
  have hf : Function.Injective f := by intro i j h; simpa [f] using h
  have hs : P.image f ⊆ boundedSieveSubsets P Q := by
    intro U hu
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
    simp [f,boundedSieveSubsets,hp,hQ p hp]
  have h := sum_le_sum_of_subset_of_nonneg (f:=fun U => ∏ p ∈ U, sieveWeight R p)
    hs (fun U hU _ => prod_nonneg fun p hp => weight_nonneg
      (hP p (mem_powerset.mp (mem_filter.mp hU).1 hp)) hr)
  rw [sum_image hf.injOn] at h
  simpa only [mass,f,prod_singleton] using h

lemma weight_negative (hp : p.Prime) (he : E ⊆ S) (hs : HalfAt S p)
    (h : Usable m D E p) (hr : R.Nonempty) (hR : RootSet S m J D R) :
    ((negativeSet m J D E p).card:ℝ)/p ≤ sieveWeight R p := by
  have h1 := residue_loss hp he hs h hR
  have h2 := rootImage_le R hp
  have h3 := card_pos.mpr (rootImage_nonempty hr p)
  apply le_trans _ (weight_bound (j := (negativeSet m J D E p).card) hp hr (by omega))
  have h4 : ((negativeSet m J D E p).card:ℝ) < p :=
    Nat.cast_lt.mpr (by omega)
  exact div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr h4) (by simp)

end
end Inverse47

-- ProductSieve
/-!
A lower bound for the sieve sum in terms of a common number of missing classes. No squarefree divisor cutoff is lost in the Euler product except for a factor two.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann

def harmonic (P : Finset ℕ) : ℝ := ∑ p ∈ P, (p:ℝ)⁻¹
def weighted (P : Finset ℕ) : ℝ := ∑ p ∈ P, Real.log (p:ℝ) / p

variable {M j Q m : ℕ} {R : Finset (Fin M)} {S E P : Finset ℕ} {J D : ℤ}

lemma harmonic_pos (P : Finset ℕ) : 0 ≤ harmonic P := sum_nonneg fun p _ => by positivity

lemma harmonic_mono {P T : Finset ℕ} (h : P ⊆ T) : harmonic P ≤ harmonic T :=
  sum_le_sum_of_subset_of_nonneg h fun p _ _ => by positivity

lemma weighted_mono {P T : Finset ℕ} (h : P ⊆ T) (ht : ∀ p ∈ T, 1 ≤ p) :
    weighted P ≤ weighted T :=
  sum_le_sum_of_subset_of_nonneg h fun p hp _ =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast ht p hp)) (by positivity)

lemma eulerLower (h : ∀ p ∈ P, j < p) :
    Real.exp (j * harmonic P) ≤ ∏ p ∈ P, (p:ℝ) / ((p:ℝ)-j) := by
  unfold harmonic
  rw [mul_sum,Real.exp_sum]
  apply prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
  intro p hp
  have h1 : (j:ℝ) < p := by exact_mod_cast h p hp
  have h2 : 0 < (p:ℝ) := (Nat.cast_nonneg _).trans_lt h1
  have h3 := div_pos h2 (sub_pos.mpr h1)
  apply (Real.le_log_iff_exp_le h3).mp
  apply le_trans _ (Real.one_sub_inv_le_log_of_pos h3)
  rw [inv_div]
  field_simp
  linarith

lemma products (hP : ∀ p ∈ P, p.Prime) (hQ : 2 ≤ Q) (hr : R.Nonempty)
    (hl : ∀ p ∈ P, (rootImage R p).card + j ≤ p)
    (hw : (j:ℝ) * weighted P ≤ Real.log Q / 2) :
    Real.exp (j * harmonic P) / 2 ≤ mass R P Q := by
  have hp : ∀ p ∈ P, j < p := by
    intro p hp
    have := card_pos.mpr (rootImage_nonempty hr p)
    exact lt_of_lt_of_le (Nat.lt_add_of_pos_left this) (hl p hp)
  apply le_trans (div_le_div_of_nonneg_right (eulerLower hp) (by norm_num))
  apply (fixed_shift_bounded_weight P j Q (Nat.cast_nonneg _) hQ
    (fun p hp' => by exact_mod_cast hp p hp') hw).trans
  apply sum_le_sum
  intro U hU
  have hu : U ⊆ P := mem_powerset.mp (mem_filter.mp hU).1
  apply prod_le_prod₀
  · intro p h
    exact div_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast (hp p (hu h)).le))
  · exact fun p h => weight_bound (hP p (hu h)) hr (hl p (hu h))

def countMass (E : Finset ℕ) (m : ℕ) (J D : ℤ) (P : Finset ℕ) : ℝ :=
  ∑ p ∈ P, ((negativeSet m J D E p).card:ℝ) / p

lemma counts_single (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ p ∈ P, p ≤ Q) (hr : R.Nonempty)
    (he : E ⊆ S) (hs : ∀ p ∈ P, HalfAt S p)
    (h : ∀ p ∈ P, Usable m D E p) (hR : RootSet S m J D R) :
    countMass E m J D P ≤ mass R P Q :=
  (sum_le_sum fun p hp => weight_negative (hP p hp) he (hs p hp) (h p hp) hr hR).trans
    (singletons hP hQ hr)

lemma goodProduct (hP : ∀ p ∈ P, p.Prime) (hQ : 2 ≤ Q) (hr : R.Nonempty)
    (he : E ⊆ S) (hs : ∀ p ∈ P, HalfAt S p)
    (h : ∀ p ∈ P, Usable m D E p) (hR : RootSet S m J D R)
    (hw : (j:ℝ) * weighted P ≤ Real.log Q / 2)
    (hj : ∀ p ∈ P, j ≤ (negativeSet m J D E p).card) :
    Real.exp (j * harmonic P) / 2 ≤ mass R P Q := by
  apply products hP hQ hr _ hw
  intro p hp
  have := residue_loss (hP p hp) he (hs p hp) (h p hp) hR
  have := hj p hp
  have := rootImage_le R (hP p hp)
  omega

end
end Inverse47

-- Excluded
/-!
Cost of discarding primes that divide coefficients or marked values, or identify two marked points.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


def marked (E : Finset ℕ) (m : ℕ) (J D : ℤ) : Finset ℤ :=
  insert (m:ℤ) (insert D (E.image (value m J D) ∪
    (E ×ˢ E).image (fun u => (u.1:ℤ)-u.2)))

def holes (T : Finset ℤ) : Finset ℕ := T.biUnion fun z => z.natAbs.primeFactors

variable {X m p : ℕ} {E : Finset ℕ} {J D z : ℤ}

lemma marked_card (E : Finset ℕ) (m : ℕ) (J D : ℤ) :
    (marked E m J D).card ≤ 2*(E.card+1)^2 := by
  unfold marked
  apply (card_insert_le ..).trans
  apply (Nat.add_le_add_right (card_insert_le ..) _).trans
  have h : (E.image (value m J D) ∪
      (E ×ˢ E).image (fun u => (u.1:ℤ)-u.2)).card ≤ E.card + E.card*E.card := by
    rw [← card_product]
    exact (card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le)
  nlinarith

lemma marked_height (hX : 0 < X) (hm : m ≤ X) (hd : D.natAbs ≤ X^5)
    (he : ∀ x ∈ E, x ≤ X) (hv : ∀ x ∈ E, (value m J D x).natAbs ≤ X^5)
    (hz : z ∈ marked E m J D) : z.natAbs ≤ X^5 := by
  have hle : X ≤ X^5 := le_self_pow₀ hX (by decide)
  rcases mem_insert.mp hz with e | h
  · rw [e,Int.natAbs_natCast]; exact hm.trans hle
  rcases mem_insert.mp h with e | h
  · rwa [e]
  rcases mem_union.mp h with h | h
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact hv x hx
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp h
  have hx := he x (mem_product.mp hxy).1
  have hy := he y (mem_product.mp hxy).2
  dsimp
  omega

lemma factor_cost {n : ℕ} (hX : 0 < X) (hn : n ≤ X^5) :
    (n.primeFactors.card:ℝ) ≤ 10*Real.log X := by
  have hlog := Real.log_nonneg (show 1 ≤ (X:ℝ) by exact_mod_cast hX)
  by_cases h : n = 0
  · simp only [h, Nat.primeFactors_zero,card_empty,Nat.cast_zero]
    positivity
  have h' : 2 ^ n.primeFactors.card ≤ n := by
    apply le_trans _ (Nat.le_of_dvd (Nat.pos_of_ne_zero h) (Nat.prod_primeFactors_dvd n))
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun k hk => (Nat.mem_primeFactors.mp hk).1.two_le)
  have h1 := Real.log_le_log (show (0:ℝ) < 2 ^ n.primeFactors.card by positivity)
    (show (2:ℝ) ^ n.primeFactors.card ≤ (X:ℝ)^5 by exact_mod_cast h'.trans hn)
  rw [Real.log_pow,Real.log_pow] at h1
  have h2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  norm_num at h1 h2
  nlinarith [Nat.cast_nonneg (α:=ℝ) n.primeFactors.card]

lemma holes_cost (hX : 0 < X) {T : Finset ℤ} (hT : ∀ z ∈ T, z.natAbs ≤ X^5) :
    ((holes T).card:ℝ) ≤ T.card * (10*Real.log X) := by
  calc
    _ ≤ ((∑ z ∈ T, z.natAbs.primeFactors.card:ℕ):ℝ) := by
      exact_mod_cast (card_biUnion_le (s:=T) (t:=fun z => z.natAbs.primeFactors))
    _ = ∑ z ∈ T, (z.natAbs.primeFactors.card:ℝ) := Nat.cast_sum _ _
    _ ≤ ∑ _z ∈ T, 10*Real.log X := sum_le_sum fun z hz => factor_cost hX (hT z hz)
    _ = _ := by rw [sum_const,nsmul_eq_mul]

lemma off_holes {T : Finset ℤ} (hp : p.Prime) (h : p ∉ holes T)
    (hz : z ∈ T) (hn : z ≠ 0) : (z:ZMod p) ≠ 0 := by
  intro e
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e
  have hd' := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_natCast] at hd'
  exact h (mem_biUnion.mpr ⟨z,hz,Nat.mem_primeFactors.mpr ⟨hp,hd',Int.natAbs_ne_zero.mpr hn⟩⟩)

lemma marked_usable (hp : p.Prime) (hp2 : 3 ≤ p) (hm : 0 < m) (hd : D ≠ 0)
    (h : p ∉ holes (marked E m J D)) : Usable m D E p := by
  have h2 := mt (ZMod.natCast_eq_zero_iff 2 p).mp (Nat.not_dvd_of_pos_of_lt (by decide) hp2)
  have h1 := off_holes hp h (mem_insert_self ..) (by positivity)
  refine ⟨by simpa using h2, by simpa using h1,
    off_holes hp h (mem_insert_of_mem (mem_insert_self ..)) hd, ?_⟩
  intro x hx y hy e
  by_contra hn
  have hz : (x:ℤ)-y ∈ marked E m J D :=
    mem_insert_of_mem (mem_insert_of_mem (mem_union_right _
      (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩)))
  apply off_holes hp h hz (sub_ne_zero.mpr (by exact_mod_cast hn))
  push_cast
  exact sub_eq_zero.mpr e

lemma marked_value (hp : p.Prime) (h : p ∉ holes (marked E m J D))
    {x : ℕ} (hx : x ∈ E) (hv : ¬ IsSquare (value m J D x)) :
    (value m J D x:ZMod p) ≠ 0 := by
  apply off_holes hp h
  · exact mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ hx)))
  exact fun e => hv ⟨0,by simp [e]⟩

end
end Inverse47

-- NegativeMass
/-!
For every marked nonsquare integer, a positive proportion in reciprocal mass remains nonsquare after deletion of a small set of primes.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann

def negWeight (z : ℤ) (p : ℕ) : ℝ :=
  if jacobiSym z p = -1 then (p:ℝ)⁻¹ else 0

def cost (X k : ℕ) : ℝ := 20*((k:ℝ)+1)^2*Real.log X

def cleanBand (a b : ℕ) (T : Finset ℤ) : Finset ℕ := primeBand a b \ holes T

variable {a b X k m : ℕ} {P U E : Finset ℕ} {J D z : ℤ}

lemma cost_bound (hX : 0 < X) (hm : m ≤ X) (hd : D.natAbs ≤ X^5)
    (he : ∀ x ∈ E, x ≤ X) (hv : ∀ x ∈ E, (value m J D x).natAbs ≤ X^5) :
    ((holes (marked E m J D)).card:ℝ) ≤ cost X E.card := by
  apply (holes_cost hX (fun _ hz => marked_height hX hm hd he hv hz)).trans
  have hl := Real.log_nonneg (show 1 ≤ (X:ℝ) by exact_mod_cast hX)
  calc
    _ ≤ 2*((E.card:ℝ)+1)^2*(10*Real.log X) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast marked_card E m J D) (by positivity)
    _ = _ := by unfold cost; ring

lemma deficitBound (χ : PrimitiveRealCharacter) (ha : 0 < a) {T : Finset ℤ} :
    ∑ p ∈ primeBand a b \ cleanBand a b T, (1-charAt χ p) / (p:ℝ) ≤
      2*(holes T).card / (a:ℝ) := by
  have hsub : primeBand a b \ cleanBand a b T ⊆ holes T := by
    intro p hp
    obtain ⟨hp,hnot⟩ := mem_sdiff.mp hp
    exact by_contra fun hn => hnot (mem_sdiff.mpr ⟨hp,hn⟩)
  have hh := card_le_card hsub
  calc
    _ ≤ ∑ _p ∈ primeBand a b \ cleanBand a b T, 2/(a:ℝ) := by
      refine sum_le_sum fun p hp => ?_
      have hp' := (primeBand_mem.mp (mem_sdiff.mp hp).1).1
      have h := χ.character.norm_le_one p
      rw [Real.norm_eq_abs] at h
      exact div_le_div₀ (by norm_num) (by unfold charAt; linarith [(abs_le.mp h).1])
        (by positivity) (by exact_mod_cast hp')
    _ = ((primeBand a b \ cleanBand a b T).card:ℝ)*(2/a) := by
      rw [sum_const,nsmul_eq_mul]
    _ ≤ ((holes T).card:ℝ)*(2/a) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (by positivity)
    _ = _ := by ring

lemma negMass (ha : 3 ≤ a) (h : ¬ IsSquare z)
    {T : Finset ℤ} (hz : z ∈ T) (hsize : z.natAbs ≤ X^5)
    (he : ∀ χ : PrimitiveRealCharacter, χ.modulus ≤ 4*X^5 →
      (∑ p ∈ primeBand a b, charAt χ p / (p:ℝ)) + 2*(holes T).card / (a:ℝ)
        ≤ harmonic (primeBand a b) / 2) :
    harmonic (primeBand a b) / 4 ≤ ∑ p ∈ cleanBand a b T, negWeight z p := by
  obtain ⟨χ,hχ,hv⟩ := characterFor h
  specialize he χ (hχ.trans (Nat.mul_le_mul_left _ hsize))
  let f := fun p : ℕ => (1-charAt χ p)/(p:ℝ)
  have e : (∑ p ∈ primeBand a b, f p) = harmonic (primeBand a b) -
      (∑ p ∈ primeBand a b, charAt χ p / (p:ℝ)) := by
    simp only [f,sub_div,one_div,harmonic,sum_sub_distrib]
  have h1 : (∑ p ∈ cleanBand a b T, f p) =
      2 * ∑ p ∈ cleanBand a b T, negWeight z p := by
    rw [mul_sum]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨hp,hp'⟩ := mem_sdiff.mp hp
    obtain ⟨hpa,_,hpp⟩ := primeBand_mem.mp hp
    have hn : z ≠ 0 := fun e => h ⟨0,by simp [e]⟩
    obtain ⟨hx,hj⟩ := hv p hpp (by omega) (off_holes hpp hp' hz hn)
    unfold f charAt negWeight
    rw [hx]
    rcases hj with h|h <;> rw [h] <;> norm_num
    ring
  have h2 := sum_sdiff (f:=f) (sdiff_subset (s:=primeBand a b) (t:=holes T))
  change (∑ p ∈ primeBand a b \ cleanBand a b T, f p) +
    (∑ p ∈ cleanBand a b T, f p) = _ at h2
  rw [h1,e] at h2
  have h3 : (∑ p ∈ primeBand a b \ cleanBand a b T, f p) ≤ 2*(holes T).card/(a:ℝ) :=
    deficitBound χ (by omega)
  linarith

lemma count_eq (E : Finset ℕ) (m : ℕ) (J D : ℤ) (P : Finset ℕ) :
    countMass E m J D P = ∑ x ∈ E, ∑ p ∈ P, negWeight (value m J D x) p := by
  rw [sum_comm]
  unfold countMass
  refine sum_congr rfl fun p _ => ?_
  unfold negativeSet
  rw [card_filter, Nat.cast_sum,sum_div]
  simp only [negWeight, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_div, one_div, zero_div]

end
end Inverse47

-- MertensWindows
/-!
Logarithmic mass of the two prime ranges, obtained from the registered Mertens estimates.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
variable {a b : ℕ} {C : ℝ}

theorem primeEstimates : ∃ C H : ℝ, MertensEstimate C ∧ MertensHarmonicEstimate H :=
  ⟨_,_,actualProgressionInput.mertens,actualProgressionInput.mertens.harmonic⟩

lemma primeDiff_le (a b : ℕ) : Nat.primesLE b \ Nat.primesLE a ⊆ primeBand a b := by
  intro p h
  obtain ⟨hb,ha⟩ := mem_sdiff.mp h
  obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp hb
  exact primeBand_mem.mpr ⟨(lt_of_not_ge fun h => ha (Nat.mem_primesLE.mpr ⟨h,hp⟩)).le,
    hle,hp⟩

lemma primeBand_le (a b : ℕ) : primeBand a b ⊆ Nat.primesLE b := by
  intro p h
  exact Nat.mem_primesLE.mpr (primeBand_mem.mp h).2

lemma band_upper (hM : MertensEstimate C) (hb : 1 ≤ b) (a : ℕ) :
    weighted (primeBand a b) ≤ Real.log b + C :=
  (weighted_mono (primeBand_le a b) (fun _ h => (Nat.mem_primesLE.mp h).2.pos)).trans
    (hM.upper b hb)

lemma band_weighted (hM : MertensEstimate C) (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.log b - Real.log a - 2*C ≤ weighted (primeBand a b) := by
  apply le_trans _ (weighted_mono (primeDiff_le a b) (fun _ h => (primeBand_mem.mp h).2.2.pos))
  rw [weighted,sum_sdiff_eq_sub (Nat.primesLE_mono hab)]
  linarith only [(abs_le.mp (hM b (ha.trans hab))).1, hM.upper a ha]

lemma band_short (hM : MertensEstimate C) (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.log b - Real.log a - 2*C ≤ Real.log b * harmonic (primeBand a b) := by
  apply (band_weighted hM ha hab).trans
  rw [harmonic, mul_sum]
  refine sum_le_sum fun p hp => ?_
  have h := (primeBand_mem.mp hp).2
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right
    (Real.log_le_log (Nat.cast_pos.mpr h.2.pos) (Nat.cast_le.mpr h.1)) (by positivity)

lemma band_long (hM : MertensHarmonicEstimate C) (ha : 2 ≤ a) (hab : a ≤ b) :
    Real.log (Real.log b) - Real.log (Real.log a) - 2*C ≤ harmonic (primeBand a b) := by
  apply le_trans _ (harmonic_mono (primeDiff_le a b))
  rw [harmonic,sum_sdiff_eq_sub (Nat.primesLE_mono hab)]
  linarith only [(abs_le.mp (hM b (ha.trans hab))).1,(abs_le.mp (hM a ha)).2]

end
end Inverse47

-- AbcInts
/-!
An integer abc estimate with common divisor retained. The registered theorem is applied only to positive coprime summands.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section

variable {X M N p q a b k : ℕ} {U D : ℝ} {f g : ℕ → ℂ}

open Erdos145

lemma abcAdd {ε K : ℝ} (he : 0 < ε) (hK : 0 < K)
    (H : ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ K * (rad (a * b * c) : ℝ) ^ (1 + ε))
    {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : x + y = z) :
    (z : ℝ) ≤ Nat.gcd x y * K * (rad (x * y * z) : ℝ) ^ (1 + ε) := by
  subst z
  have hg : 0 < Nat.gcd x y := Nat.gcd_pos_of_pos_left _ hx
  have hcop := Nat.coprime_div_gcd_div_gcd hg
  have h1 := (Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)).symm
  have h2 := (Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)).symm
  generalize x / Nat.gcd x y = s at hcop h1
  generalize y / Nat.gcd x y = t at hcop h2
  generalize Nat.gcd x y = g at hg h1 h2 ⊢
  subst x y
  have hs : 0 < s := Nat.pos_of_mul_pos_left hx
  have ht : 0 < t := Nat.pos_of_mul_pos_left hy
  have hh := H s t (s+t) hs ht (by omega) rfl hcop
  have hrad : rad (s * t * (s+t)) ≤ rad (g*s * (g*t) * (g*s+g*t)) :=
    rad_mono (by positivity) ⟨g ^ 3, by ring⟩
  rw [show ((g*s+g*t:ℕ):ℝ) = (g:ℝ) * ((s+t:ℕ):ℝ) by push_cast; ring, mul_assoc (g:ℝ)]
  exact mul_le_mul_of_nonneg_left
    (hh.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hrad) (by positivity)) hK.le))
    (by positivity)

lemma abcInts (ε : ℝ) (he : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ A B : ℤ, A ≠ 0 → B ≠ 0 → A - B ≠ 0 →
      (B.natAbs : ℝ) ≤ A.gcd B * K *
        (rad (A.natAbs * B.natAbs * (A-B).natAbs) : ℝ) ^ (1 + ε) := by
  obtain ⟨K, hk, h⟩ := Conjectures.JoshiAbc.OpenaiClassicalAbc ε he
  refine ⟨K, hk, fun A B ha hb hc => ?_⟩
  have h₁ := Int.natAbs_pos.mpr ha
  have h₂ := Int.natAbs_pos.mpr hb
  have h₃ := Int.natAbs_pos.mpr hc
  have split : A.natAbs + B.natAbs = (A-B).natAbs ∨
      B.natAbs + (A-B).natAbs = A.natAbs ∨
      (A-B).natAbs + A.natAbs = B.natAbs := by omega
  rw [Int.gcd_eq_natAbs]
  rcases split with e|e|e
  · exact le_trans (Nat.cast_le.mpr (by omega : B.natAbs ≤ (A-B).natAbs))
      (abcAdd he hk h h₁ h₂ e)
  · have ha' := abcAdd he hk h h₂ h₃ e
    rw [show B.natAbs.gcd (A-B).natAbs = A.natAbs.gcd B.natAbs by
      rw [← e, Nat.gcd_comm (_+_), Nat.gcd_self_add_right], 
      show B.natAbs * (A-B).natAbs * A.natAbs = A.natAbs * B.natAbs * (A-B).natAbs by ring] at ha'
    exact le_trans (Nat.cast_le.mpr (by omega : B.natAbs ≤ A.natAbs)) ha'
  · have ha' := abcAdd he hk h h₃ h₁ e
    rw [show (A-B).natAbs.gcd A.natAbs = A.natAbs.gcd B.natAbs by
      rw [← e, Nat.gcd_add_self_right, Nat.gcd_comm],
      show (A-B).natAbs * A.natAbs * B.natAbs = A.natAbs * B.natAbs * (A-B).natAbs by ring] at ha'
    exact ha'

end
end Inverse47

-- Radical
/-!
Elementary divisor bounds used for the homogeneous Belyi substitution. The contribution of each base occurs only once.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open Erdos145

lemma gcdScale {a c v g : ℕ} (d : ℕ) (hg : Nat.gcd a v ∣ g) :
    Nat.gcd a (c * v^d) ∣ c * g^d := by
  have h : Nat.gcd a (v^d) ∣ (Nat.gcd a v)^d := gcd_pow_right_dvd_pow_gcd
  have k : Nat.gcd a (c * v^d) ∣ Nat.gcd a c * Nat.gcd a (v^d) :=
    gcd_mul_dvd_mul_gcd a c (v^d)
  exact k.trans (mul_dvd_mul (Nat.gcd_dvd_right a c) (h.trans (pow_dvd_pow_of_dvd hg _)))

lemma radPow (a n : ℕ) : rad (a^n) ≤ rad a := by
  rcases eq_or_ne n 0 with rfl|hn
  · have h := rad_pos a
    rw [pow_zero, show rad 1 = 1 by simp [rad]]
    exact h
  · simp [rad, Nat.primeFactors_pow a hn]

lemma radDiv {A B c g v y z : ℕ} {k d r : ℕ}
    (hc : c ≠ 0) (hg : g ≠ 0) (hv : v ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (ha : A ∣ (c^2*g) * v^k * (y^2*z)^r) (hb : B = c * v^d) :
    rad (A*B) ≤ (c^2*g*c) * v * y * z := by
  have h : A * B ∣ (c^2*g*c) * v^(k+d) * (y^2*z)^r := by
    rw [hb]
    convert mul_dvd_mul ha (dvd_refl (c * v ^ d)) using 1
    rw [pow_add]; ring
  have h1 := rad_mono (by positivity) h
  calc
    rad (A * B) ≤ rad (c^2*g*c * v^(k+d)) * rad ((y^2*z)^r) :=
      h1.trans (rad_mul_le ..)
    _ ≤ (rad (c^2*g*c) * rad (v^(k+d))) * rad (y^2*z) :=
      Nat.mul_le_mul (rad_mul_le ..) (radPow ..)
    _ ≤ ((c^2*g*c) * v) * (y*z) := by
      exact Nat.mul_le_mul
        (Nat.mul_le_mul (rad_le_self (by positivity)) ((radPow ..).trans (rad_le_self hv)))
        ((rad_mul_le ..).trans (Nat.mul_le_mul ((radPow ..).trans (rad_le_self hy))
          (rad_le_self hz)))
    _ = _ := by ring

lemma radABC {A B y z : ℤ} {c g v : ℕ} {k d r : ℕ}
    (hc : 0 < c) (hg : 0 < g) (hv : 0 < v) (hy : y ≠ 0) (hz : z ≠ 0)
    (ha : A*(A-B) ∣ ((c:ℤ)^2*g) * (v:ℤ)^k * (y^2*z)^r) (hb : B = (c:ℤ) * v^d) :
    rad (A.natAbs * B.natAbs * (A-B).natAbs) ≤ (c^2*g*c) * v * y.natAbs * z.natAbs := by
  rw [mul_right_comm]
  apply radDiv (k:=k) (d:=d) (r:=r) hc.ne' hg.ne' hv.ne' (Int.natAbs_ne_zero.mpr hy)
    (Int.natAbs_ne_zero.mpr hz)
  · simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using
      (Int.natAbs_dvd_natAbs.mpr ha)
  · simp [hb, Int.natAbs_mul, Int.natAbs_pow]

end
end Inverse47

-- Gap
/-!
A one-power gap in the radical implies bounded primitive denominator. Constants depend only on the chosen degrees and initial polynomials.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open Erdos145

lemma powerGap {d : ℕ} (hd : 0 < d) {v M : ℝ} (hv : 0 < v)
    (h : v^(d+1) ≤ M * (v^d)^(1 + 1 / (2*(d:ℝ)) : ℝ)) :
    v ≤ M^2 := by
  have h2 := pow_le_pow_left₀ (by positivity) h 2
  have hreal : (((v ^ d) ^ (1 + 1 / (2*(d:ℝ)) : ℝ))^2) = v ^ (d*2+1) := by
    rw [← Real.rpow_natCast_mul hv.le, ← Real.rpow_mul_natCast hv.le, ← Real.rpow_natCast]
    congr 1
    push_cast
    have : (d:ℝ) ≠ 0 := by positivity
    field_simp
  rw [mul_pow, hreal, ← pow_mul, show (d+1)*2 = d*2+1+1 by omega, pow_succ] at h2
  exact le_of_mul_le_mul_left (h2.trans_eq (mul_comm ..)) (by positivity)

lemma abcBound (d G C : ℕ) (hd : 0 < d) :
    ∃ N : ℕ, ∀ v : ℕ, 0 < v → ∀ A B : ℤ, A ≠ 0 → B ≠ 0 → A-B ≠ 0 →
      v^(d+1) ≤ B.natAbs → A.gcd B ≤ G →
      rad (A.natAbs * B.natAbs * (A-B).natAbs) ≤ C * v^d → v ≤ N := by
  let ε : ℝ := 1 / (2 * (d:ℝ))
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨K, hK, H⟩ := abcInts ε he
  obtain ⟨N,hN⟩ := exists_nat_gt ((G * K * (C:ℝ) ^ (1+ε))^2)
  refine ⟨N, fun v hv A B ha hb hc hlow hg hr => ?_⟩
  have h : (v:ℝ)^(d+1) ≤ (G*K*(C:ℝ)^(1+ε)) * ((v:ℝ)^d)^(1+ε) := by
    calc
      _ ≤ (B.natAbs:ℝ) := by exact_mod_cast hlow
      _ ≤ _ := H A B ha hb hc
      _ ≤ (G:ℝ) * K * ((C:ℝ) * (v:ℝ)^d)^(1+ε) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast hg) hK.le)
          (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hr) (by positivity))
          (by positivity) (by positivity)
      _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity)]; ring
  have hv' := (powerGap hd (by positivity) h).trans hN.le
  exact_mod_cast hv'

end
end Inverse47

-- Homogeneous
/-!
Uniform denominator and common divisor estimates for a homogeneous integral polynomial in a primitive pair.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section

variable {X M N p q a b k : ℕ} {U D : ℝ} {f g : ℕ → ℂ}

open Polynomial

def homVal (w : ℕ → ℤ) (d : ℕ) (t : ℚ) : ℤ :=
  ∑ i ∈ range (d+1), w i * t.num ^ i * (t.den : ℤ) ^ (d-i)

lemma homVal_bound (w : ℕ → ℤ) (d : ℕ) (t : ℚ) (ht : t.num.natAbs ≤ t.den) :
    (homVal w d t).natAbs ≤ (∑ i ∈ range (d+1), (w i).natAbs) * t.den ^ d := by
  rw [sum_mul]
  apply (Int.natAbs_sum_le _ _).trans
  refine sum_le_sum fun i hi => ?_
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  convert Nat.mul_le_mul_right (t.den ^ (d-i)) (Nat.pow_le_pow_left ht i) using 1
  rw [← pow_add, Nat.add_sub_of_le hi']

lemma homVal_gcd (w : ℕ → ℤ) (d : ℕ) (t : ℚ) :
    (homVal w d t).natAbs.gcd t.den ∣ (w d).natAbs := by
  have h : (t.den : ℤ) ∣ ∑ i ∈ range d, w i * t.num ^ i * (t.den : ℤ) ^ (d-i) := by
    refine dvd_sum fun i hi => dvd_mul_of_dvd_right (dvd_pow_self _ ?_) _
    exact Nat.sub_ne_zero_of_lt (mem_range.mp hi)
  obtain ⟨k,hk⟩ := h
  have h' : (homVal w d t).natAbs.gcd t.den = (w d * t.num ^ d).natAbs.gcd t.den := by
    have hdiv := Int.gcd_add_mul_left_right (t.den : ℤ) (w d * t.num ^ d) k
    rw [Int.gcd_eq_natAbs, Int.gcd_eq_natAbs, Int.natAbs_natCast] at hdiv
    rw [homVal, sum_range_succ, hk, Nat.sub_self, pow_zero, mul_one, add_comm,
      Nat.gcd_comm, hdiv, Nat.gcd_comm]
  rw [h', Int.natAbs_mul, Int.natAbs_pow, (t.reduced.pow_left d).gcd_mul_right_cancel]
  exact Nat.gcd_dvd_left ..

lemma scaledCoeff (P : ℚ[X]) :
    ∃ c : ℕ, 0 < c ∧ ∃ w : ℕ → ℤ, ∀ i ≤ P.natDegree,
      (w i : ℚ) = c * P.coeff i := by
  let s := range (P.natDegree+1)
  let c := ∏ i ∈ s, (P.coeff i).den
  refine ⟨c, prod_pos fun i _ => Rat.den_pos _, ?_⟩
  let w (i : ℕ) := ((c / (P.coeff i).den : ℕ) : ℤ) * (P.coeff i).num
  refine ⟨w, fun i hi => ?_⟩
  have hd : (P.coeff i).den ∣ c := dvd_prod_of_mem (fun j => (P.coeff j).den)
    (show i ∈ s from mem_range.mpr (Nat.lt_succ_of_le hi))
  simp only [w, Int.cast_mul, Int.cast_natCast]
  rw [← Rat.den_mul_eq_num, ← mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel hd]

lemma homVal_eval (P : ℚ[X]) {c : ℕ} {w : ℕ → ℤ}
    (hw : ∀ i ≤ P.natDegree, (w i : ℚ) = c * P.coeff i) (t : ℚ) :
    (homVal w P.natDegree t : ℚ) = c * (t.den : ℚ) ^ P.natDegree * P.eval t := by
  rw [homVal, Int.cast_sum, eval_eq_sum_range, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  push_cast
  rw [hw _ hi', ← Rat.den_mul_eq_num, mul_pow, mul_assoc, mul_right_comm _ (t ^ i),
    ← pow_add, Nat.add_sub_of_le hi']
  ring

lemma scale (P : ℚ[X]) (h : P ≠ 0) :
    ∃ c C G : ℕ, 0 < c ∧ 0 < G ∧ ∀ t : ℚ, ∃ z : ℤ,
      (z : ℚ) = c * (t.den : ℚ) ^ P.natDegree * P.eval t ∧
      z.natAbs.gcd t.den ∣ G ∧
      (t.num.natAbs ≤ t.den → z.natAbs ≤ C * t.den ^ P.natDegree) := by
  obtain ⟨c,hc,w,hw⟩ := scaledCoeff P
  have ww := hw P.natDegree le_rfl
  have hlead : (w P.natDegree : ℚ) ≠ 0 := by
    rw [ww]
    exact mul_ne_zero (by positivity) (leadingCoeff_ne_zero.mpr h)
  refine ⟨c, _, (w P.natDegree).natAbs, hc, Int.natAbs_pos.mpr (by exact_mod_cast hlead),
    fun t => ⟨homVal w _ t, homVal_eval P hw t, homVal_gcd w _ t, homVal_bound w _ t⟩⟩

end
end Inverse47

-- Sextic
/-!
Mark six distinct rational roots in a Belyi polynomial. Bound the square root of a primitive sextic value over a bounded interval.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open Polynomial Erdos145

def splitForm (s : Finset ℚ) (c : ℚ) : ℚ[X] :=
  C c * ∏ a ∈ s, (X - C a)

lemma splitForm_eval (s : Finset ℚ) (c x : ℚ) :
    (splitForm s c).eval x = c * ∏ a ∈ s, (x-a) := by
  simp [splitForm, eval_prod]

lemma splitForm_degree (s : Finset ℚ) {c : ℚ} (hc : c ≠ 0) :
    (splitForm s c).natDegree = s.card := by
  rw [splitForm, natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr hc),
    natDegree_prod_of_monic _ _ (fun a _ => monic_X_sub_C a)]
  simp

lemma belyiMarked {s : Finset ℚ} (hs : s.card = 6) {c : ℚ} (hc : c ≠ 0) :
    ∃ R F G : ℚ[X], 0 < R.natDegree ∧ F ≠ 0 ∧ G ≠ 0 ∧
      F.natDegree + 5 = R.natDegree ∧
      (splitForm s c * F) ^ (R * (R-1)).natDegree = R * (R-1) * G := by
  let ι := algebraMap ℚ (AlgebraicClosure ℚ)
  obtain ⟨R,E,hR,hE,_,⟨G,hG⟩,hm⟩ := exists_belyi (s.image ι)
  have he : E ≠ 0 := ne_zero_of_natDegree_gt (show 0 < E.natDegree by omega)
  have hG' : G ≠ 0 := fun e => (pow_ne_zero _ he) (by rw [hG,e,mul_zero])
  have hD : splitForm s c ∣ E := by
    rw [splitForm]
    have hh : C c ∣ (1 : ℚ[X]) := ((isUnit_iff_ne_zero.mpr hc).map C).dvd
    nth_rw 1 [← one_mul E]
    apply mul_dvd_mul hh
    apply Finset.prod_dvd_of_coprime
    · intro a _ b _ hab
      exact isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))
    intro a ha
    rw [dvd_iff_isRoot]
    have h := hm _ (mem_image_of_mem ι ha)
    rw [aeval_def, eval₂_at_apply] at h
    exact (map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective ℚ (AlgebraicClosure ℚ))).mp h
  obtain ⟨F, rfl⟩ := hD
  have hF : F ≠ 0 := right_ne_zero_of_mul he
  refine ⟨R,F,G,hR,hF,hG',?_,hG⟩
  rw [natDegree_mul (left_ne_zero_of_mul he) hF, splitForm_degree _ hc, hs] at hE
  omega

lemma integer_sqrt {z : ℤ} {x : ℚ} (h : (z:ℚ) = x^2) :
    ∃ y : ℤ, (y:ℚ) = x := by
  have e := congrArg Rat.den h
  rw [Rat.den_intCast, Rat.den_pow] at e
  exact ⟨x.num, (Rat.den_eq_one_iff _).mp
    ((pow_eq_one_iff_of_nonneg (Nat.zero_le _) (by decide : 2 ≠ 0)).mp e.symm)⟩

lemma sexticSqrt {P : ℚ[X]} (hp : P.natDegree = 6) :
    ∃ c C : ℕ, 0 < c ∧ ∀ t : ℚ, t.num.natAbs ≤ t.den →
      IsSquare (P.eval t) → ∃ y : ℤ, ((y:ℚ) ^ 2) = c * (t.den : ℚ)^6 * P.eval t ∧
        y.natAbs ≤ C * t.den ^ 3 := by
  have hP : P ≠ 0 := ne_zero_of_natDegree_gt (show 0 < P.natDegree by omega)
  obtain ⟨a,b,_,ha,_,hw⟩ := scale P hP
  refine ⟨a^2,a*b+1,by positivity,fun t ht h => ?_⟩
  obtain ⟨z,hz,_,hb⟩ := hw t
  specialize hb ht
  rw [hp] at hb hz
  obtain ⟨x,hx⟩ := h
  have hh : (((a:ℤ)*z:ℤ):ℚ) = ((a:ℚ)*t.den^3*x)^2 := by
    push_cast
    rw [hz,hx]
    ring
  obtain ⟨y,hy⟩ := integer_sqrt hh
  refine ⟨y, ?_, ?_⟩
  · rw [hy,hx]
    push_cast
    ring
  · have he : y^2 = (a:ℤ)*z := by
      rw [← hy] at hh
      exact_mod_cast hh.symm
    have he' := congrArg Int.natAbs he
    rw [Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_natCast] at he'
    apply le_of_pow_le_pow_left₀ (by omega : 2 ≠ 0) (Nat.zero_le _)
    rw [he', mul_pow, ← pow_mul]
    exact le_trans (Nat.mul_le_mul_left a hb)
      (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by nlinarith [Nat.zero_le (a*b)]))

end
end Inverse47

-- Cleared
/-!
Divisibility after clearing all the denominators of a marked Belyi identity.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


lemma clearedDiv {R P F G : ℚ} {a b f g v d k l r : ℕ} {A B y z w : ℤ}
    (he : (P*F)^r = R * (R-1) * G)
    (ha : (A:ℚ) = a * (v:ℚ)^d * R) (hb : B = (a:ℤ) * v^d)
    (hy : (y:ℚ)^2 = b * (v:ℚ)^6 * P) (hz : (z:ℚ) = f * (v:ℚ)^k * F)
    (hw : (w:ℚ) = g * (v:ℚ)^l * G) :
    A*(A-B) ∣ ((a:ℤ)^2*g) * (v:ℤ)^(d*2+l) * (y^2*z)^r := by
  refine ⟨(((b:ℤ) * v^6) * (f * v^k))^r * w, ?_⟩
  apply Int.cast_injective (α := ℚ)
  push_cast
  have hz' : (y:ℚ)^2*z = (((b:ℚ) * v^6) * (f * v^k)) * (P*F) := by rw [hy,hz]; ring
  rw [hz', mul_pow _ (P*F), he, ha, hb, hw]
  push_cast
  rw [pow_add, pow_mul]
  ring

open Polynomial
lemma evaluatedDiv {R P F G : ℚ[X]} {a b f g r : ℕ} {A B y z w : ℤ} {t : ℚ}
    (he : (P*F)^r = R * (R-1) * G)
    (ha : (A:ℚ) = a * (t.den:ℚ)^R.natDegree * R.eval t)
    (hb : B = (a:ℤ) * t.den^R.natDegree)
    (hy : (y:ℚ)^2 = b * (t.den:ℚ)^6 * P.eval t)
    (hz : (z:ℚ) = f * (t.den:ℚ)^F.natDegree * F.eval t)
    (hw : (w:ℚ) = g * (t.den:ℚ)^G.natDegree * G.eval t) :
    A*(A-B) ∣ ((a:ℤ)^2*g) * (t.den:ℤ)^(R.natDegree*2+G.natDegree) * (y^2*z)^r := by
  apply clearedDiv (P := P.eval t) (F := F.eval t) (G := G.eval t)
    (R := R.eval t) _ ha hb hy hz hw
  simpa only [eval_pow,eval_mul,eval_sub,eval_one] using congrArg (eval t) he

end
end Inverse47

-- Box
/-!
Bounding rational points of a split squarefree sextic on the unit interval using the registered abc estimate.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open Polynomial Erdos145

lemma powerRad {a b c y z v k : ℕ} (h1 : y ≤ a*v^3) (h2 : z ≤ b*v^k) :
    c*v*y*z ≤ (c*a*b)*v^(k+4) := by
  calc
    _ ≤ c*v*(a*v^3)*(b*v^k) := Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
    _ = _ := by rw [pow_add]; ring

lemma numNe {A B : ℤ} {a v d : ℕ} {R : ℚ}
    (ha : 0 < a) (hv : 0 < v)
    (hA : (A:ℚ) = a * (v:ℚ)^d * R) (hB : B = (a:ℤ)*v^d)
    (h : R*(R-1) ≠ 0) : A ≠ 0 ∧ A-B ≠ 0 := by
  have e : (A:ℚ) * ((A:ℚ) - B) ≠ 0 := by
    rw [hA,hB]
    push_cast
    convert mul_ne_zero (by positivity : ((a:ℚ)*(v:ℚ)^d)^2 ≠ 0) h using 1
    ring
  exact ⟨by exact_mod_cast left_ne_zero_of_mul e, by exact_mod_cast right_ne_zero_of_mul e⟩

lemma smallDen {P R F G : ℚ[X]} {r : ℕ} (hp : P.natDegree = 6)
    (hR : 0 < R.natDegree) (hf : F ≠ 0) (hg : G ≠ 0)
    (hdeg : F.natDegree + 5 = R.natDegree)
    (he : (P*F)^r = R * (R-1) * G) :
    ∃ N : ℕ, ∀ t : ℚ, t.num.natAbs ≤ t.den → IsSquare (P.eval t) →
      (P*F).eval t ≠ 0 → t.den ≤ N := by
  obtain ⟨a,_,g,ha,hg',hA⟩ := scale R (ne_zero_of_natDegree_gt hR)
  obtain ⟨b,C,hb,hy⟩ := sexticSqrt hp
  obtain ⟨f,D,_,hf',_,hz⟩ := scale F hf
  obtain ⟨e,_,_,he',_,hw⟩ := scale G hg
  obtain ⟨N,hN⟩ := abcBound (F.natDegree+4) (a*g^R.natDegree) (a^2*e*a*C*D) (by omega)
  refine ⟨N,fun t ht hx hne => ?_⟩
  have hv := t.den_pos
  obtain ⟨A,h₁,h₂,_⟩ := hA t
  obtain ⟨y,h₃,h₄⟩ := hy t ht hx
  obtain ⟨z,h₅,_,h₆⟩ := hz t
  obtain ⟨w,h₇,_⟩ := hw t
  let B := (a:ℤ) * (t.den:ℤ)^R.natDegree
  have h₈ : R.eval t * (R.eval t-1) ≠ 0 := by
    have h : eval t ((P*F)^r) ≠ 0 := by rw [eval_pow]; exact pow_ne_zero _ hne
    rw [he, eval_mul, eval_mul, eval_sub, eval_one] at h
    exact left_ne_zero_of_mul h
  obtain ⟨hA',hB'⟩ := numNe ha hv h₁ (rfl : B = _) h₈
  apply hN _ hv A B hA' (by unfold B; positivity) hB'
  · rw [show F.natDegree + 4 + 1 = R.natDegree by omega]
    simp only [B,Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow]
    exact Nat.le_mul_of_pos_left _ ha
  · rw [Int.gcd_eq_natAbs]
    simp only [B,Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow]
    exact Nat.le_of_dvd (by positivity) (gcdScale _ h₂)
  · rw [eval_mul] at hne
    have hY : y ≠ 0 := by
      have h : (y:ℚ)^2 ≠ 0 := by
        rw [h₃]
        exact mul_ne_zero (by positivity) (left_ne_zero_of_mul hne)
      exact fun e => h (by simp [e])
    have hZ : z ≠ 0 := by
      have h : (z:ℚ) ≠ 0 := by
        rw [h₅]
        exact mul_ne_zero (by positivity) (right_ne_zero_of_mul hne)
      exact_mod_cast h
    exact (radABC ha he' hv hY hZ (evaluatedDiv he h₁ rfl h₃ h₅ h₇) rfl).trans
      (powerRad h₄ (h₆ ht))

lemma finiteBox (N : ℕ) : {t : ℚ | t.num.natAbs ≤ t.den ∧ t.den ≤ N}.Finite := by
  let S := (Set.Icc (-(N:ℤ)) (N:ℤ)) ×ˢ (Set.Iic N)
  have hS : S.Finite := (Set.finite_Icc _ _).prod (Set.finite_Iic _)
  refine (hS.image (fun p => (p.1:ℚ) / (p.2:ℚ))).subset ?_
  rintro t ⟨h,k⟩
  exact ⟨(t.num,t.den), ⟨⟨by dsimp; omega, by dsimp; omega⟩,k⟩, Rat.num_div_den t⟩

theorem finiteSexticBox {s : Finset ℚ} (hs : s.card = 6) {c : ℚ} (hc : c ≠ 0) :
    {t : ℚ | t.num.natAbs ≤ t.den ∧ IsSquare (c * ∏ a ∈ s, (t-a))}.Finite := by
  obtain ⟨R,F,G,hR,hf,hg,hdeg,he⟩ := belyiMarked hs hc
  have hp := (splitForm_degree s hc).trans hs
  obtain ⟨N,hN⟩ := smallDen hp hR hf hg hdeg he
  have hP : splitForm s c ≠ 0 := ne_zero_of_natDegree_gt
    (show 0 < (splitForm s c).natDegree by omega)
  apply ((finiteBox N).union (finite_setOfPred_isRoot (mul_ne_zero hP hf))).subset
  rintro t ⟨ht,h⟩
  rw [← splitForm_eval] at h
  exact or_iff_not_imp_right.mpr fun e => ⟨ht,hN t ht h e⟩

end
end Inverse47

-- SixPoints
/-!
Finiteness of the shifts for six distinct positive marked values. The reciprocal chart accounts for unbounded shifts.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


lemma invertSquare {s : Finset ℚ} (hs : s.card = 6) (hn : ∀ a ∈ s, a ≠ 0)
    {t c : ℚ} (ht : t ≠ 0) (h : IsSquare (c * ∏ a ∈ s, (t-a))) :
    IsSquare ((c * ∏ a ∈ s, a) * ∏ a ∈ s.image Inv.inv, (t⁻¹-a)) := by
  have e : ∏ a ∈ s, a * (t⁻¹-a⁻¹) = ∏ a ∈ s, -(t-a)/t := by
    refine prod_congr rfl fun a ha => ?_
    have := hn a ha
    field_simp
    ring
  rw [prod_image inv_injective.injOn, mul_assoc, ← prod_mul_distrib, e,
    prod_div_distrib, prod_neg, prod_const, hs]
  norm_num
  rw [← mul_div_assoc]
  exact h.div ((by decide : Even 6).isSquare_pow t)

theorem finiteSextic {s : Finset ℚ} (hs : s.card = 6) (hn : ∀ a ∈ s, a ≠ 0)
    {c : ℚ} (hc : c ≠ 0) : {t : ℚ | IsSquare (c * ∏ a ∈ s, (t-a))}.Finite := by
  have hi : (s.image Inv.inv).card = 6 := (card_image_of_injective _ inv_injective).trans hs
  have hj := finiteSexticBox hi (mul_ne_zero hc (prod_ne_zero_iff.mpr hn))
  refine ((finiteSexticBox hs hc).union (hj.image Inv.inv)).subset ?_
  intro t h
  by_cases ht : t.num.natAbs ≤ t.den
  · exact Or.inl ⟨ht,h⟩
  have hn' : t.num ≠ 0 := by omega
  refine Or.inr ⟨t⁻¹,⟨?_, invertSquare hs hn (Rat.num_ne_zero.mp hn') h⟩, inv_inv _⟩
  rw [Rat.num_inv, Int.natAbs_mul, Int.natAbs_natCast,
    Int.natAbs_sign_of_ne_zero hn', one_mul, Rat.den_inv, ite_eq_right hn']
  omega

theorem finiteShifts {s : Finset ℕ} (hs : s.card = 6) (hn : ∀ a ∈ s, 0 < a) :
    {t : ℚ | IsSquare (∏ a ∈ s, (t+(a:ℚ)))}.Finite := by
  let f := fun n : ℕ => -(n:ℚ)
  have hf : Function.Injective f := by intro a b e; simpa [f] using e
  have hi : (s.image f).card = 6 := (card_image_of_injective _ hf).trans hs
  have hj : ∀ a ∈ s.image f, a ≠ 0 := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    exact neg_ne_zero.mpr (by exact_mod_cast (hn b hb).ne')
  apply (finiteSextic hi hj (one_ne_zero : (1:ℚ) ≠ 0)).subset
  intro t h
  rw [Set.mem_ofPred_eq, one_mul, prod_image hf.injOn]
  simpa only [f,sub_neg_eq_add,Set.mem_ofPred_eq] using h

end
end Inverse47

-- Cover
/-!
For each admissible shift, one covered point gives an integral-variable quadratic containing the entire square class.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open Polynomial

def Covers (t c : ℚ) (x : ℕ) : Prop := IsSquare (c * (t+x))
def Hits (P : ℚ[X]) (x : ℕ) : Prop := ∃ z : ℤ, (x:ℚ) = P.eval (z:ℚ)

lemma pair_square {t c : ℚ} {x a : ℕ} (hc : c ≠ 0)
    (hx : Covers t c x) (ha : Covers t c a) : IsSquare ((t+x)*(t+a)) := by
  unfold Covers at ha hx
  have h := (hx.mul ha).div (show IsSquare (c*c) from ⟨c,rfl⟩)
  rw [show c*(t+x)*(c*(t+a))/(c*c) = (t+x)*(t+a) by field_simp] at h
  exact h

lemma shifts_square {s : Finset ℕ} (hs : s.card = 6) {t c : ℚ} (hc : c ≠ 0)
    (h : ∀ x ∈ s, Covers t c x) : IsSquare (∏ a ∈ s, (t+(a:ℚ))) := by
  have h₁ := Finset.isSquare_prod (s:=s) (fun x : ℕ => c * (t+x)) h
  rw [prod_mul_distrib, prod_const, hs] at h₁
  have h₂ := h₁.div ((by decide : Even 6).isSquare_pow c)
  rwa [mul_div_cancel_left₀ _ (pow_ne_zero 6 hc)] at h₂

lemma pick_base {s : Finset ℕ} (hs : s.card = 6) (t : ℚ) : ∃ a ∈ s, t+a ≠ 0 := by
  by_contra! h
  have : s.card ≤ 1 := card_le_one.mpr (by
    intro a ha b hb
    exact_mod_cast add_left_cancel ((h a ha).trans (h b hb).symm))
  omega

def model (t : ℚ) (a : ℕ) : ℚ[X] :=
  C (((t.den:ℚ)^2 * (t+a))⁻¹) * X^2 - C t

lemma model_degree {t : ℚ} {a : ℕ} (h : t+a ≠ 0) : (model t a).degree = 2 := by
  have h' : ((t.den:ℚ)^2 * (t+a))⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero (pow_ne_zero _ (by exact_mod_cast t.den_ne_zero)) h)
  unfold model
  rw [degree_sub_eq_left_of_degree_lt,degree_C_mul_X_pow _ h']
  · norm_num
  rw [degree_C_mul_X_pow _ h']
  exact degree_C_le.trans_lt (by norm_num)

lemma model_hits {t : ℚ} {x a : ℕ} (h : t+a ≠ 0)
    (hs : IsSquare ((t+x)*(t+a))) : Hits (model t a) x := by
  obtain ⟨u,hu⟩ := hs
  have he : ((((t.num + (t.den:ℤ)*x) * (t.num + (t.den:ℤ)*a) : ℤ)):ℚ) =
      ((t.den:ℚ)*u)^2 := by
    push_cast
    rw [← Rat.den_mul_eq_num, mul_pow, pow_two u, ← hu]
    ring
  obtain ⟨z,hz⟩ := integer_sqrt he
  refine ⟨z,?_⟩
  simp only [model,eval_sub,eval_mul,eval_pow,eval_X,eval_C,hz]
  rw [mul_pow, pow_two u, ← hu]
  have hd := t.den_ne_zero
  field_simp
  ring

end
end Inverse47

