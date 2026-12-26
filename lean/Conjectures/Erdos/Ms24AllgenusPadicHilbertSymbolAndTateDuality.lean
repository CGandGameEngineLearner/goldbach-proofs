import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Real.Sqrt

namespace E7
open scoped Classical
noncomputable section
def Gen (S : Finset ℕ) (x : ℚ) := x = -1 ∨ x = 2 ∨ ∃ p ∈ S, x = p
def Support (S : Finset ℕ) (x : ℚ) :=
  ∀ p : ℕ, Nat.Prime p → p ≠ 2 → (p ∣ x.num.natAbs ∨ p ∣ x.den) → p ∈ S
def iso {K : Type} [Field K] (a b : K) :=
  ∃ x y z : K, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ a * x ^ 2 + b * y ^ 2 = z ^ 2
def arch (a b : ℚ) : ZMod 2 := if iso (a:ℝ) (b:ℝ) then 0 else 1
def hsym (p : ℕ) [Fact p.Prime] (a b : ℚ) : ZMod 2 :=
  if iso (a:Padic p) (b:Padic p) then 0 else 1
def ub (p : ℕ) [Fact p.Prime] (a : Padic p) : ZMod 2 :=
  if IsSquare (a * (p : Padic p) ^ (-Padic.valuation a)) then 0 else 1
def vb (p : ℕ) [Fact p.Prime] (a : Padic p) : ZMod 2 := (Padic.valuation a : ZMod 2)
def normal (a : Padic 2) := a * (2 : Padic 2) ^ (-Padic.valuation a)
def a2 (a : Padic 2) : ZMod 2 :=
  if IsSquare (normal a) ∨ IsSquare ((5 : Padic 2) * normal a) then 0 else 1
def b2 (a : Padic 2) : ZMod 2 :=
  if IsSquare (normal a) ∨ IsSquare (-(normal a)) then 0 else 1
def c2 (a : Padic 2) : ZMod 2 := (Padic.valuation a : ZMod 2)
def eps (p : ℕ) : ZMod 2 := (((p-1)/2 : ℕ) : ZMod 2)
def delt (p : ℕ) : ZMod 2 := if p % 8 = 3 ∨ p % 8 = 5 then 1 else 0
def chi (p : ℕ) [Fact p.Prime] (n : ℤ) : ZMod 2 :=
  if legendreSym p n = -1 then 1 else 0
end
end E7

namespace E7
open scoped Classical
open Polynomial

variable {p : ℕ} [Fact p.Prime]

lemma red_zero_iff (z : PadicInt p) : PadicInt.toZMod z = 0 ↔ ‖z‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton, PadicInt.norm_lt_one_iff_dvd]

lemma red_ne_iff (z : PadicInt p) : PadicInt.toZMod z ≠ 0 ↔ ‖z‖ = 1 := by
  rw [ne_eq, red_zero_iff, not_lt]
  exact ⟨fun h => le_antisymm (PadicInt.norm_le_one z) h, fun h => h.ge⟩

lemma two_red_ne (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  have h : 2 < p := lt_of_le_of_ne (Fact.out : p.Prime).two_le (Ne.symm hp)
  intro he
  have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using he)
  exact (not_le_of_gt h) (Nat.le_of_dvd (by decide) hd)

lemma lift_square (hp : p ≠ 2) (u : PadicInt p) (hu : PadicInt.toZMod u ≠ 0)
    (hs : IsSquare (PadicInt.toZMod u)) : IsSquare u := by
  obtain ⟨a, ha⟩ := hs
  have hn : a ≠ 0 := fun h => hu (by rw [ha,h,zero_mul])
  let r : PadicInt p := a.val
  have hr : PadicInt.toZMod r = a := by simp [r]
  let F : Polynomial (PadicInt p) := X^2 - C u
  have hf : ‖F.aeval r‖ < 1 := by
    apply (red_zero_iff _).mp
    simp [F,hr,ha,sq]
  have hd : ‖F.derivative.aeval r‖ = 1 := by
    apply (red_ne_iff _).mp
    simp [F, Polynomial.derivative_pow, hr, map_ofNat, two_red_ne hp, hn]
  obtain ⟨z, hz, _⟩ := hensels_lemma (F:=F) (a:=r) (by rw [hd,one_pow]; exact hf)
  exact ⟨z, by simpa [F,sub_eq_zero,sq,eq_comm] using hz⟩

theorem near_one (hp : p ≠ 2) (u : PadicInt p) (h : (p : PadicInt p) ∣ (u - 1)) :
    IsSquare u := by
  have h0 := (red_zero_iff (u-1)).mpr ((PadicInt.norm_lt_one_iff_dvd _).mpr h)
  rw [map_sub,map_one,sub_eq_zero] at h0
  exact lift_square hp u (h0.symm ▸ one_ne_zero) (by rw [h0]; exact IsSquare.one)

lemma square_coe (u : PadicInt p) : IsSquare (u : Padic p) ↔ IsSquare u := by
  constructor
  · rintro ⟨x,hx⟩
    have hu : ‖(u : Padic p)‖ ≤ 1 := u.2
    rw [hx,norm_mul] at hu
    have hn : ‖x‖ ≤ 1 := by
      by_contra! h
      exact (not_lt.mpr hu) (one_lt_mul_of_lt_of_le h h.le)
    exact ⟨⟨x,hn⟩, PadicInt.coe_inj.mp hx⟩
  · rintro ⟨x,hx⟩
    exact ⟨x, by rw [hx,PadicInt.coe_mul]⟩

theorem unit_square (hp : p ≠ 2) (u : (PadicInt p)ˣ) :
    IsSquare (u.val : Padic p) ↔ IsSquare (PadicInt.toZMod u.val) := by
  rw [square_coe]
  exact ⟨fun h => h.map (PadicInt.toZMod), lift_square hp _ ((red_ne_iff _).mpr (PadicInt.norm_units u))⟩

end E7

namespace E7
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

lemma valuation_eq_of_norm_eq {a b : Padic p} (ha : a ≠ 0) (hb : b ≠ 0) (h : ‖a‖ = ‖b‖) :
    a.valuation = b.valuation := by
  rw [Padic.norm_eq_zpow_neg_valuation ha, Padic.norm_eq_zpow_neg_valuation hb] at h
  exact neg_injective ((zpow_right_strictMono₀
      (show (1:ℝ) < p by exact_mod_cast (Fact.out : p.Prime).one_lt)).injective h)

lemma val_zero_of_norm_one {a : Padic p} (h : ‖a‖ = 1) : a.valuation = 0 := by
  have ha : a ≠ 0 := norm_ne_zero_iff.mp (h.symm ▸ one_ne_zero)
  exact (valuation_eq_of_norm_eq ha one_ne_zero (h.trans norm_one.symm)).trans Padic.valuation_one

lemma red_square (hp : p ≠ 2) (u : PadicInt p) (hu : PadicInt.toZMod u ≠ 0) :
    IsSquare (u : Padic p) ↔ IsSquare (PadicInt.toZMod u) := by
  rw [square_coe]
  exact ⟨fun h => h.map PadicInt.toZMod, lift_square hp u hu⟩

theorem atPrime (p : ℕ) [Fact p.Prime] (_hp : p ≠ 2) :
    (ub p p, vb p p) = (0,1) := by
  have h : (p : Padic p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  simp only [ub,vb,Padic.valuation_p,zpow_neg,zpow_one,mul_inv_cancel₀ h,
    IsSquare.one,if_true,Int.cast_one]

theorem atInt (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (n : ℤ)
    (hn : (n:ZMod p) ≠ 0) : (ub p n,vb p n) = (chi p n,0) := by
  have hr : PadicInt.toZMod (n:PadicInt p) ≠ 0 := by rw [map_intCast]; exact hn
  have hu := (red_ne_iff _).mp hr
  rw [← PadicInt.norm_coe,PadicInt.coe_intCast] at hu
  have hv := val_zero_of_norm_one hu
  have hs := red_square hp _ hr
  rw [PadicInt.coe_intCast, map_intCast] at hs
  simp only [ub,vb,chi,hv,neg_zero,zpow_zero,mul_one,Int.cast_zero,hs,
    legendreSym.eq_neg_one_iff,ite_not]

end E7

namespace E7
open scoped Classical
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def oddUnit (a : Padic p) := a * (p : Padic p) ^ (-Padic.valuation a)

lemma pp_ne : (p : Padic p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero

lemma oddUnit_ne {a : Padic p} (ha : a ≠ 0) : oddUnit a ≠ 0 :=
  mul_ne_zero ha (zpow_ne_zero _ pp_ne)

lemma oddUnit_norm {a : Padic p} (ha : a ≠ 0) : ‖oddUnit a‖ = 1 := by
  rw [Padic.norm_eq_zpow_neg_valuation (oddUnit_ne ha)]
  rw [oddUnit,Padic.valuation_mul ha (zpow_ne_zero _ pp_ne),Padic.valuation_zpow,
    Padic.valuation_p,mul_one,add_neg_cancel,neg_zero,zpow_zero]

lemma oddUnit_mul {a b : Padic p} (ha : a ≠ 0) (hb : b ≠ 0) :
    oddUnit (a*b) = oddUnit a * oddUnit b := by
  simp only [oddUnit, Padic.valuation_mul ha hb, neg_add, zpow_add₀ pp_ne]
  ring

lemma ub_zero (a : Padic p) : ub p a = 0 ↔ IsSquare (oddUnit a) := by
  simp [ub,oddUnit]

lemma vb_zero (a : Padic p) : vb p a = 0 ↔ Even a.valuation :=
  ZMod.intCast_eq_zero_iff_even

lemma vb_mul {a b : Padic p} (ha : a ≠ 0) (hb : b ≠ 0) :
    vb p (a*b) = vb p a + vb p b := by
  simp only [vb,Padic.valuation_mul ha hb,Int.cast_add]

lemma lift_bit (hp : p ≠ 2) (u : PadicInt p) (hu : PadicInt.toZMod u ≠ 0) :
    (if IsSquare (u : Padic p) then (0 : ZMod 2) else 1) =
    if quadraticChar (ZMod p) (PadicInt.toZMod u) = 1 then 0 else 1 := by
  simp only [red_square hp _ hu,quadraticChar_one_iff_isSquare hu]

lemma unit_bit_mul (hp : p ≠ 2) (u v : (PadicInt p)ˣ) :
    (if IsSquare ((u.val : Padic p) * v.val) then (0:ZMod 2) else 1) =
    (if IsSquare (u.val : Padic p) then (0:ZMod 2) else 1) +
    (if IsSquare (v.val : Padic p) then (0:ZMod 2) else 1) := by
  have hu := (red_ne_iff _).mpr (PadicInt.norm_units u)
  have hv := (red_ne_iff _).mpr (PadicInt.norm_units v)
  have huv : PadicInt.toZMod (u.val * v.val) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hu hv
  rw [← PadicInt.coe_mul,lift_bit hp _ huv,lift_bit hp _ hu,lift_bit hp _ hv,map_mul,map_mul]
  rcases quadraticChar_dichotomy hu with h|h <;>
    rcases quadraticChar_dichotomy hv with k|k <;> rw [h,k] <;> decide

theorem ub_mul (hp : p ≠ 2) {a b : Padic p} (ha : a ≠ 0) (hb : b ≠ 0) :
    ub p (a*b) = ub p a + ub p b := by
  change (if IsSquare (oddUnit (a*b)) then 0 else 1) = _
  rw [oddUnit_mul ha hb]
  exact unit_bit_mul hp (PadicInt.mkUnits (oddUnit_norm ha))
    (PadicInt.mkUnits (oddUnit_norm hb))

lemma pp_square {a : Padic p} (h : vb p a = 0) :
    IsSquare ((p : Padic p)^a.valuation) := by
  obtain ⟨t,ht⟩ := (vb_zero a).mp h
  exact ⟨(p : Padic p)^t, by rw [ht,zpow_add₀ pp_ne]⟩

lemma oddUnit_spec (a : Padic p) : oddUnit a * (p : Padic p)^a.valuation = a := by
  rw [oddUnit,mul_assoc,← zpow_add₀ pp_ne, neg_add_cancel,zpow_zero,mul_one]

theorem odd_iff_square (a : Padic p) :
    IsSquare a ↔ ub p a = 0 ∧ vb p a = 0 := by
  constructor
  · intro ha
    have hv : vb p a = 0 := by
      obtain ⟨x,hx⟩ := ha
      rw [vb_zero,hx,← pow_two,Padic.valuation_pow]
      simp
    refine ⟨(ub_zero _).mpr ?_,hv⟩
    rw [oddUnit,zpow_neg]
    exact ha.mul (pp_square hv).inv
  · rintro ⟨hu,hv⟩
    exact (oddUnit_spec a) ▸ ((ub_zero a).mp hu).mul (pp_square hv)

end
end E7

namespace E7
open scoped Classical
variable {p : ℕ} [Fact p.Prime]

lemma oddBitCases : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
lemma oddBitTwice : ∀ z : ZMod 2, z + z = 0 := by decide

lemma oddMinus (hp : p ≠ 2) :
    (ub p (-1), vb p (-1)) = (eps p, 0) := by
  have h := atInt p hp (-1) (by simp)
  rw [Int.cast_neg,Int.cast_one] at h
  rw [h]
  simp only [chi,legendreSym.eq_neg_one_iff,Int.cast_neg,Int.cast_one,
    ZMod.exists_sq_eq_neg_one_iff,ne_eq,not_not]
  have he : eps p = 0 ↔ p % 4 ≠ 3 := by
    rw [eps,ZMod.natCast_eq_zero_iff_even,Nat.even_iff]
    have hodd := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp
    omega
  by_cases h3 : p % 4 = 3
  · rw [ite_eq_left h3,(oddBitCases (eps p)).resolve_left (mt he.mp (not_not.mpr h3))]
  · rw [ite_eq_right h3,he.mpr h3]

lemma odd_nonsquare (hp : p ≠ 2) : ∃ a : Padic p, a ≠ 0 ∧ ub p a = 1 ∧ vb p a = 0 := by
  obtain ⟨x,hx⟩ := FiniteField.exists_nonsquare
    (show ringChar (ZMod p) ≠ 2 by rwa [ZMod.ringChar_zmod_n])
  have xn : x ≠ 0 := fun h => hx (h.symm ▸ IsSquare.zero)
  let n : ℤ := x.val
  have he : (n:ZMod p) = x := by simp [n]
  have hn : (n:ZMod p) ≠ 0 := he.symm ▸ xn
  have h := atInt p hp n hn
  have hc : chi p n = 1 := ite_eq_left ((legendreSym.eq_neg_one_iff p).mpr (by rw [he]; exact hx))
  rw [hc,Prod.mk.injEq] at h
  have nz : n ≠ 0 := fun e => hn (by rw [e,Int.cast_zero])
  exact ⟨n, Int.cast_ne_zero.mpr nz, h⟩

theorem odd_onto (hp : p ≠ 2) (x : ZMod 2 × ZMod 2) :
    ∃ a : Padic p, a ≠ 0 ∧ (ub p a, vb p a) = x := by
  obtain ⟨r,hr,hru,hrv⟩ := odd_nonsquare hp
  obtain ⟨z,w⟩ := x
  have h : ∃ a : Padic p, a ≠ 0 ∧ ub p a = z ∧ vb p a = 0 := by
    rcases oddBitCases z with rfl|rfl
    · exact ⟨1,one_ne_zero,(odd_iff_square _).mp IsSquare.one⟩
    · exact ⟨r,hr,hru,hrv⟩
  obtain ⟨a,ha,hu,hv⟩ := h
  rcases oddBitCases w with rfl|rfl
  · exact ⟨a,ha, by rw [hu,hv]⟩
  · obtain ⟨hp1,hp2⟩ := Prod.mk.inj (atPrime p hp)
    exact ⟨a*p,mul_ne_zero ha pp_ne,by
      rw [ub_mul hp ha pp_ne,vb_mul ha pp_ne,hp1,hp2,hu,hv,add_zero,zero_add]⟩

end E7

namespace E7
open scoped Classical
variable {p : ℕ} [Fact p.Prime]

private lemma sum_two_lift (hp : p ≠ 2) (u : PadicInt p) (a b : ZMod p)
    (h : a^2 + b^2 = PadicInt.toZMod u) (ha : a ≠ 0) :
    ∃ x y : Padic p, x^2 + y^2 = (u:Padic p) := by
  let t : PadicInt p := b.val
  have ht : PadicInt.toZMod t = b := by simp [t]
  have hr : PadicInt.toZMod (u-t^2) = a^2 := by
    rw [map_sub,map_pow,ht,← h,add_sub_cancel_right]
  obtain ⟨x,hx⟩ := lift_square hp (u-t^2) (by rw [hr]; exact pow_ne_zero 2 ha)
    (by rw [hr]; exact IsSquare.sq _)
  have he : x ^ 2 + t ^ 2 = u := by rw [sq,← hx,sub_add_cancel]
  exact ⟨x,t, by rw [← PadicInt.coe_pow,← PadicInt.coe_pow,← PadicInt.coe_add,he]⟩

lemma unit_sum_two (hp : p ≠ 2) {a : Padic p} (ha : ‖a‖ = 1) :
    ∃ x y : Padic p, x^2 + y^2 = a := by
  let u : PadicInt p := ⟨a,ha.le⟩
  have hn : PadicInt.toZMod u ≠ 0 := (red_ne_iff u).mpr (by rwa [← PadicInt.norm_coe])
  obtain ⟨r,s,h⟩ := ZMod.sq_add_sq p (PadicInt.toZMod u)
  by_cases hr : r = 0
  · have hs : s ≠ 0 := fun h0 => hn (by rw [← h,hr,h0]; norm_num)
    exact sum_two_lift hp u s r ((add_comm _ _).trans h) hs
  · exact sum_two_lift hp u r s h hr

lemma even_sum_two (hp : p ≠ 2) {a : Padic p} (ha : a ≠ 0) (hv : vb p a = 0) :
    ∃ x y : Padic p, x^2 + y^2 = a := by
  obtain ⟨x,y,h⟩ := unit_sum_two hp (oddUnit_norm ha)
  obtain ⟨z,hz⟩ := pp_square hv
  exact ⟨x*z,y*z,by rw [mul_pow,mul_pow,← add_mul,h,sq z,← hz,oddUnit_spec]⟩

lemma oddSymm {a b : Padic p} : iso a b ↔ iso b a := by
  constructor <;> rintro ⟨x,y,z,h,e⟩ <;>
    exact ⟨y,x,z,by tauto, (add_comm _ _).trans e⟩

lemma iso_of_square_left {a b : Padic p} (h : IsSquare a) : iso a b := by
  obtain ⟨r,hr⟩ := h
  exact ⟨1,0,r,Or.inl one_ne_zero, by rw [hr]; ring⟩

lemma even_even (hp : p ≠ 2) {a b : Padic p} (ha : a ≠ 0) (hb : b ≠ 0)
    (va : vb p a = 0) (vb' : vb p b = 0) : iso a b := by
  by_cases ua : ub p a = 0
  · exact iso_of_square_left ((odd_iff_square _).mpr ⟨ua,va⟩)
  by_cases ub' : ub p b = 0
  · exact oddSymm.mpr (iso_of_square_left ((odd_iff_square _).mpr ⟨ub',vb'⟩))
  have hs : IsSquare (a*b) := by
    rw [odd_iff_square,ub_mul hp ha hb,vb_mul ha hb,va,vb',
      (oddBitCases _).resolve_left ua,(oddBitCases _).resolve_left ub']
    decide
  obtain ⟨r,hr⟩ := hs
  obtain ⟨x,y,hxy⟩ := even_sum_two hp ha va
  refine ⟨b*x,r*y,a*b,Or.inr (Or.inr (mul_ne_zero ha hb)),?_⟩
  rw [mul_pow r,sq r,← hr]
  calc
    _ = a * b^2 * (x^2 + y^2) := by ring
    _ = _ := by rw [hxy]; ring

end E7

namespace E7
open scoped Classical
variable {p : ℕ} [Fact p.Prime]

lemma square_small_add (hp : p ≠ 2) {x : Padic p} (h : ‖x‖ < 1) :
    IsSquare (1+x) := by
  let t : PadicInt p := ⟨x,h.le⟩
  have ht : ‖t‖ < 1 := by rw [← PadicInt.norm_coe]; exact h
  have hs := near_one hp (1+t) (by rw [add_sub_cancel_left]; exact (PadicInt.norm_lt_one_iff_dvd _).mp ht)
  exact (square_coe _).mpr hs

lemma square_dominant (hp : p ≠ 2) {A B z : Padic p}
    (hlt : ‖B‖ < ‖A‖) (he : A + B = z^2) : IsSquare A := by
  have ha : A ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg _) hlt)
  have hq : ‖B/A‖ < 1 := by
    rw [norm_div,div_lt_one (norm_pos_iff.mpr ha)]
    exact hlt
  have hs : IsSquare ((A+B)/A) := by
    rw [add_div,div_self ha]
    exact square_small_add hp hq
  have hne : A+B ≠ 0 := by
    intro e
    have hb : B = -A := eq_neg_of_add_eq_zero_right e
    rw [hb,norm_neg] at hlt
    exact lt_irrefl _ hlt
  have hz : IsSquare (A+B) := he.symm ▸ IsSquare.sq _
  have h := hz.div hs
  rwa [div_div_cancel₀ hne] at h

lemma odd_dom (hp : p ≠ 2) {a b x y z : Padic p}
    (hlt : ‖b * y^2‖ < ‖a * x^2‖) (he : a * x^2 + b * y^2 = z^2) :
    IsSquare a := by
  have hx : x ≠ 0 := by
    intro e
    rw [e,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,norm_zero] at hlt
    exact (not_lt_of_ge (norm_nonneg _)) hlt
  have h := (square_dominant hp hlt he).div (IsSquare.sq x)
  rwa [mul_div_cancel_right₀ _ (pow_ne_zero 2 hx)] at h

lemma even_odd (hp : p ≠ 2) {a b : Padic p} (ha : a ≠ 0) (hb : b ≠ 0)
    (va : vb p a = 0) (vb' : vb p b = 1) : iso a b ↔ ub p a = 0 := by
  refine ⟨?_,fun hu => iso_of_square_left ((odd_iff_square _).mpr ⟨hu,va⟩)⟩
  rintro ⟨x,y,z,h,e⟩
  rcases lt_trichotomy ‖b*y^2‖ ‖a*x^2‖ with hlt|he|hgt
  · exact ((odd_iff_square _).mp (odd_dom hp hlt e)).1
  · have hx : a*x^2 ≠ 0 := by
      intro hx
      have hy : b*y^2 = 0 := norm_eq_zero.mp (he.trans (by rw [hx,norm_zero]))
      rw [hx,hy,add_zero] at e
      have ex : x = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hx).resolve_left ha)
      have ey : y = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hy).resolve_left hb)
      have ez : z = 0 := sq_eq_zero_iff.mp e.symm
      exact h.elim (· ex) (fun h => h.elim (· ey) (· ez))
    have hy : b*y^2 ≠ 0 := norm_ne_zero_iff.mp (he ▸ norm_ne_zero_iff.mpr hx)
    have eq : vb p (b*y^2) = vb p (a*x^2) := congrArg (fun v : ℤ => (v:ZMod 2))
      (valuation_eq_of_norm_eq hy hx he)
    rw [vb_mul hb (right_ne_zero_of_mul hy),vb_mul ha (right_ne_zero_of_mul hx),
      ((odd_iff_square _).mp (IsSquare.sq _)).2,((odd_iff_square _).mp (IsSquare.sq _)).2,
      va,vb',add_zero,add_zero] at eq
    exact (one_ne_zero eq).elim
  · have hs := odd_dom hp hgt ((add_comm _ _).trans e)
    exact (one_ne_zero (vb'.symm.trans ((odd_iff_square _).mp hs).2)).elim

end E7

namespace E7
open scoped Classical
variable {p : ℕ} [Fact p.Prime]

lemma odd_switch {a b : Padic p} (hb : b ≠ 0) : iso a b ↔ iso (-1*(a*b)) b := by
  constructor
  · rintro ⟨x,y,z,h,e⟩
    refine ⟨x,z,b*y,?_,?_⟩
    · rcases h with hx|hy|hz
      · exact Or.inl hx
      · exact Or.inr (Or.inr (mul_ne_zero hb hy))
      · exact Or.inr (Or.inl hz)
    · rw [← e]; ring
  · rintro ⟨x,y,z,h,e⟩
    refine ⟨b*x,z,b*y,?_,?_⟩
    · rcases h with hx|hy|hz
      · exact Or.inl (mul_ne_zero hb hx)
      · exact Or.inr (Or.inr (mul_ne_zero hb hy))
      · exact Or.inr (Or.inl hz)
    · rw [← e]; ring

lemma odd_iso (hp : p ≠ 2) {a b : Padic p} (ha : a ≠ 0) (hb : b ≠ 0) :
    iso a b ↔ ub p a * vb p b + vb p a * ub p b + eps p * vb p a * vb p b = 0 := by
  rcases oddBitCases (vb p a) with va|va <;> rcases oddBitCases (vb p b) with v|v
  · simp [va,v,even_even hp ha hb va v]
  · simpa only [va,v,zero_mul,mul_zero,mul_one,add_zero] using even_odd hp ha hb va v
  · rw [oddSymm,even_odd hp hb ha v va]
    simp [va,v]
  · obtain ⟨hu,hv⟩ := Prod.mk.inj (oddMinus hp)
    have hn : (-1 : Padic p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    have hm := mul_ne_zero ha hb
    have hw : vb p (-1*(a*b)) = 0 := by
      rw [vb_mul hn hm, vb_mul ha hb, hv, va, v,oddBitTwice,add_zero]
    rw [odd_switch hb,even_odd hp (mul_ne_zero hn hm) hb hw v,
      ub_mul hp hn hm, ub_mul hp ha hb,hu,va,v]
    simp only [mul_one,one_mul,add_comm (eps p)]

end E7

namespace E7
open scoped Classical

theorem odd_part : (∀ (p : ℕ) [Fact (Nat.Prime p)], p ≠ 2 →
  let uBit : Padic p → ZMod 2 := fun a =>
    if IsSquare (a * (p : Padic p) ^ (-Padic.valuation a)) then 0 else 1
  let vBit : Padic p → ZMod 2 := fun a => (Padic.valuation a : ZMod 2)
  let eps : ZMod 2 := (((p - 1) / 2 : ℕ) : ZMod 2)
  (∀ u : PadicInt p, (p : PadicInt p) ∣ (u - 1) → IsSquare u) ∧
  (∀ u : (PadicInt p)ˣ, IsSquare (u.val : Padic p) ↔ IsSquare (PadicInt.toZMod u.val)) ∧
  (∀ a b : Padic p, a ≠ 0 → b ≠ 0 →
    uBit (a * b) = uBit a + uBit b ∧ vBit (a * b) = vBit a + vBit b) ∧
  (∀ a : Padic p, a ≠ 0 → (IsSquare a ↔ uBit a = 0 ∧ vBit a = 0)) ∧
  (∀ x : ZMod 2 × ZMod 2, ∃ a : Padic p, a ≠ 0 ∧ (uBit a, vBit a) = x) ∧
  (∀ a b : Padic p, a ≠ 0 → b ≠ 0 →
    (∃ x y z : Padic p, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ a * x ^ 2 + b * y ^ 2 = z ^ 2) ↔
      uBit a * vBit b + vBit a * uBit b + eps * vBit a * vBit b = 0)) := by
  intro p inst hp uBit vBit e
  refine ⟨near_one hp,unit_square hp,?_,?_,odd_onto hp,?_⟩
  · intro a b ha hb
    exact ⟨ub_mul hp ha hb,vb_mul ha hb⟩
  · intro a _
    exact odd_iff_square a
  · intro a b
    by_cases ha : a = 0
    · simp [ha,uBit,vBit,IsSquare.zero]
    by_cases hb : b = 0
    · simp [hb,uBit,vBit,IsSquare.zero]
    exact ⟨fun h => (odd_iso hp ha hb).mp (h ha hb),
      fun h _ _ => (odd_iso hp ha hb).mpr h⟩

end E7

namespace E7
variable {p : ℕ} [Fact p.Prime]
theorem primitive3 {a b c : PadicInt p} :
    (∃ x y z : Padic p, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
      (a:Padic p)*x^2 + (b:Padic p)*y^2 = (c:Padic p)*z^2) ↔
    ∃ x y z : PadicInt p, (IsUnit x ∨ IsUnit y ∨ IsUnit z) ∧
      a*x^2 + b*y^2 = c*z^2 := by
  constructor
  · rintro ⟨x,y,z,hn,he⟩
    obtain ⟨t,ht,tx,ty,tz⟩ : ∃ t : Padic p, (t = x ∨ t = y ∨ t = z) ∧
        ‖x‖ ≤ ‖t‖ ∧ ‖y‖ ≤ ‖t‖ ∧ ‖z‖ ≤ ‖t‖ := by
      rcases le_total ‖x‖ ‖y‖ with h|h
      · rcases le_total ‖y‖ ‖z‖ with g|g
        · exact ⟨z,.inr (.inr rfl),h.trans g,g,le_rfl⟩
        · exact ⟨y,.inr (.inl rfl),h,le_rfl,g⟩
      · rcases le_total ‖x‖ ‖z‖ with g|g
        · exact ⟨z,.inr (.inr rfl),g,h.trans g,le_rfl⟩
        · exact ⟨x,.inl rfl,le_rfl,h,g⟩
    have tp : 0 < ‖t‖ := by
      rcases hn with h|h|h
      · exact (norm_pos_iff.mpr h).trans_le tx
      · exact (norm_pos_iff.mpr h).trans_le ty
      · exact (norm_pos_iff.mpr h).trans_le tz
    have lt (u : Padic p) (l : ‖u‖ ≤ ‖t‖) : ‖u/t‖ ≤ 1 := by
      rw [norm_div,div_le_one tp]; exact l
    refine ⟨⟨x/t,lt x tx⟩,⟨y/t,lt y ty⟩,⟨z/t,lt z tz⟩,?_,?_⟩
    · have hu : ‖t/t‖ = 1 := by rw [div_self (norm_pos_iff.mp tp),norm_one]
      rcases ht with rfl|rfl|rfl
      · exact .inl (PadicInt.isUnit_iff.mpr hu)
      · exact .inr (.inl (PadicInt.isUnit_iff.mpr hu))
      · exact .inr (.inr (PadicInt.isUnit_iff.mpr hu))
    · apply PadicInt.coe_inj.mp
      push_cast
      change (a:Padic p)*(x/t)^2 + (b:Padic p)*(y/t)^2 = (c:Padic p)*(z/t)^2
      rw [div_pow,div_pow,div_pow,← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,← add_div,he]
  · rintro ⟨x,y,z,h,e⟩
    refine ⟨x,y,z,?_,?_⟩
    · exact h.imp (fun u => PadicInt.coe_ne_zero.mpr u.ne_zero)
        (fun v => v.imp (fun u => PadicInt.coe_ne_zero.mpr u.ne_zero)
          (fun u => PadicInt.coe_ne_zero.mpr u.ne_zero))
    · have e' := PadicInt.coe_inj.mpr e
      push_cast at e'
      exact e'

theorem primitive {a b : PadicInt p} (h : iso (a:Padic p) (b:Padic p)) :
    ∃ x y z : PadicInt p, (IsUnit x ∨ IsUnit y ∨ IsUnit z) ∧ a*x^2+b*y^2=z^2 := by
  simpa only [PadicInt.coe_one,one_mul] using
    ((primitive3 (a:=a) (b:=b) (c:=1)).mp (by simpa only [iso,PadicInt.coe_one,one_mul] using h))
end E7

namespace E7
open scoped Classical
noncomputable section
def scal (i j : ZMod 2) : PadicInt 2 := if i=1 ∧ j=0 then 2 else 1
def dual (i j : ZMod 2) : PadicInt 2 := if i=1 ∧ j=1 then 2 else 1
lemma normal_unit {a : Padic 2} (ha : a ≠ 0) :
    ∃ u : PadicInt 2, IsUnit u ∧ (u : Padic 2) = normal a := by
  have h : (2:Padic 2) ≠ 0 := by norm_num
  have v : (normal a).valuation = 0 := by
    rw [normal,Padic.valuation_mul ha (zpow_ne_zero _ h),Padic.valuation_zpow,
      show (2:Padic 2).valuation = 1 by simp]
    simp
  have e : ‖normal a‖ = 1 := by
    rw [Padic.norm_eq_zpow_neg_valuation (show normal a ≠ 0 from mul_ne_zero ha (zpow_ne_zero _ h)),v,neg_zero,zpow_zero]
  exact ⟨⟨normal a,e.le⟩,PadicInt.isUnit_iff.mpr e,rfl⟩

private lemma extract (a : Padic 2) :
    ∃ t : Padic 2, t ≠ 0 ∧ a = normal a * (if c2 a = 1 then 2 else 1) * t^2 := by
  have h : (2:Padic 2) ≠ 0 := by norm_num
  refine ⟨(2:Padic 2)^(a.valuation/2:ℤ), zpow_ne_zero _ h,?_⟩
  have e : (if c2 a = 1 then (2:Padic 2) else 1) = 2^(a.valuation % 2 : ℤ) := by
    have t : ((a.valuation % 2:ℤ):ZMod 2) = c2 a := ZMod.intCast_mod _ 2
    rw [← t]
    rcases (show a.valuation % 2 = 0 ∨ a.valuation % 2 = 1 by omega) with h0|h1 <;> simp [*]
  rw [normal,e,pow_two, mul_assoc, mul_assoc, ← zpow_add₀ h, ← zpow_add₀ h, ← zpow_add₀ h,
      show -a.valuation + (a.valuation % 2 + (a.valuation/2 + a.valuation/2)) = 0 by omega,
      zpow_zero,mul_one]

lemma square_normal {a : Padic 2} (ha : a ≠ 0) :
    IsSquare a ↔ IsSquare (normal a) ∧ c2 a = 0 := by
  constructor
  · rintro ⟨x,rfl⟩
    have hn := left_ne_zero_of_mul ha
    have h : (2:Padic 2) ≠ 0 := by norm_num
    constructor
    · refine ⟨normal x,?_⟩
      unfold normal
      rw [Padic.valuation_mul hn hn,neg_add,zpow_add₀ h]
      ring
    · rw [c2,Padic.valuation_mul hn hn, ZMod.intCast_eq_zero_iff_even]
      exact ⟨_,rfl⟩
  · rintro ⟨⟨x,hx⟩,he⟩
    obtain ⟨t,_,ht⟩ := extract a
    refine ⟨x*t,?_⟩
    rw [he,hx,ite_eq_right zero_ne_one,mul_one] at ht
    exact ht.trans (by ring)

private lemma norm_scale (a : Padic 2) (j : ZMod 2) (u : PadicInt 2)
    (hu : (u:Padic 2) = normal a) :
    ∃ t : Padic 2, t ≠ 0 ∧ (dual (c2 a) j:Padic 2) * a =
      ((scal (c2 a) j*u:PadicInt 2):Padic 2) * t^2 := by
  obtain ⟨s,hs,he⟩ := extract a
  have h : (dual (c2 a) j:Padic 2) ≠ 0 := by unfold dual; split <;> norm_num
  refine ⟨(dual (c2 a) j:Padic 2)*s,mul_ne_zero h hs,?_⟩
  have k (i j : ZMod 2) : (dual i j:Padic 2) * (if i = 1 then 2 else 1) =
      (scal i j:Padic 2) * (dual i j:Padic 2)^2 := by
    have finite : ∀ k : ZMod 2, k = 0 ∨ k = 1 := by decide
    have co : ((2 : PadicInt 2) : Padic 2) = 2 := by
      rw [show (2 : PadicInt 2) = 1 + 1 by norm_num, PadicInt.coe_add, PadicInt.coe_one]; norm_num
    rcases finite i with rfl|rfl <;> rcases finite j with rfl|rfl <;> norm_num [dual,scal,co]
  rw [PadicInt.coe_mul,hu]
  calc
    _ = ((dual (c2 a) j:Padic 2) * (if c2 a = 1 then 2 else 1)) * normal a * s^2 := by
      conv => lhs; rhs; rw [he]
      ring
    _ = _ := by rw [k];ring

lemma reduce_iso {a b : Padic 2} (_ha : a ≠ 0) (_hb : b ≠ 0) {u v : PadicInt 2}
    (hu : (u : Padic 2) = normal a) (hv : (v : Padic 2) = normal b) :
    iso a b ↔ ∃ x y z : PadicInt 2, (IsUnit x ∨ IsUnit y ∨ IsUnit z) ∧
      scal (c2 a) (c2 b) * u * x^2 + scal (c2 b) (c2 a) * v * y^2 = dual (c2 a) (c2 b) * z^2 := by
  rw [← primitive3]
  let d := (dual (c2 a) (c2 b):Padic 2)
  have hd : d ≠ 0 := by unfold d dual;split <;> norm_num
  obtain ⟨s,hs,es⟩ := norm_scale a (c2 b) u hu
  obtain ⟨t,ht,et⟩ := norm_scale b (c2 a) v hv
  rw [show dual (c2 b) (c2 a) = dual (c2 a) (c2 b) by simp [dual,and_comm]] at et
  have eq (x y z : Padic 2) :
      ((scal (c2 a) (c2 b)*u:PadicInt 2):Padic 2)*(s*x)^2 +
        ((scal (c2 b) (c2 a)*v:PadicInt 2):Padic 2)*(t*y)^2 = d*z^2 ↔
      a*x^2+b*y^2=z^2 := by
    rw [mul_pow,mul_pow,← mul_assoc,← mul_assoc,← es,← et,mul_assoc,mul_assoc d b,← mul_add]
    exact mul_right_inj' hd
  constructor
  · rintro ⟨x,y,z,h,e⟩
    exact ⟨s*x,t*y,z,h.imp (mul_ne_zero hs) (fun hh => hh.imp_left (mul_ne_zero ht)),(eq x y z).mpr e⟩
  · rintro ⟨x,y,z,h,e⟩
    refine ⟨x/s,y/t,z,h.imp (fun hx => div_ne_zero hx hs)
      (fun hh => hh.imp_left (fun hy => div_ne_zero hy ht)),(eq _ _ _).mp ?_⟩
    rw [mul_div_cancel₀ _ hs,mul_div_cancel₀ _ ht]
    exact e
end
end E7

namespace E7
open Polynomial
noncomputable section

def red8 : PadicInt 2 →+* ZMod 8 := PadicInt.toZModPow (p:=2) 3

lemma lift8 (u : PadicInt 2) (hu : (8:PadicInt 2) ∣ u-1) : IsSquare u := by
  let f : Polynomial (PadicInt 2) := X^2 - C u
  have hn : ‖(2:PadicInt 2)‖ = (2:ℝ)⁻¹ := by
    simpa using (PadicInt.norm_p (p:=2))
  have hf : f.aeval (1:PadicInt 2) = 1-u := by simp [f]
  have hd : f.derivative.aeval (1:PadicInt 2) = 2 := by
    simp [f, Polynomial.derivative_pow]
  have h : ‖f.aeval (1:PadicInt 2)‖ < ‖f.derivative.aeval (1:PadicInt 2)‖ ^ 2 := by
    obtain ⟨w,hw⟩ := hu
    rw [hd,hf,norm_sub_rev,hw,norm_mul,show (8:PadicInt 2)=2^3 by norm_num,norm_pow,hn]
    linarith [PadicInt.norm_le_one w]
  obtain ⟨z,hz,_⟩ := hensels_lemma h
  simp [f] at hz
  exact ⟨z,by simpa only [sq] using (sub_eq_zero.mp hz).symm⟩

lemma unit8 (u : PadicInt 2) : IsUnit u ↔ red8 u ^ 2 = 1 := by
  constructor
  · intro h
    obtain ⟨v,hv⟩ := (isUnit_iff_exists_inv.mp (h.map red8))
    exact (show ∀ a b : ZMod 8, a*b = 1 → a^2 = 1 by decide) _ _ hv
  · intro h
    by_contra w
    obtain ⟨v,rfl⟩ := (PadicInt.norm_lt_one_iff_dvd u).mp (PadicInt.not_isUnit_iff.mp w)
    rw [map_mul,map_natCast,Nat.cast_ofNat] at h
    exact (show ∀ b : ZMod 8, (2*b)^2 ≠ 1 by decide) _ h

lemma square8 (u : PadicInt 2) (h : red8 u = 1) : IsSquare u := by
  apply lift8
  have h' : u-1 ∈ RingHom.ker red8 := by rw [RingHom.mem_ker,map_sub,map_one,h,sub_self]
  unfold red8 at h'
  rw [PadicInt.ker_toZModPow,Ideal.mem_span_singleton] at h'
  norm_num at h'
  exact h'

lemma unit_square8 (u : PadicInt 2) (hu : IsUnit u) :
    IsSquare (u:Padic 2) ↔ red8 u = 1 := by
  constructor
  · rintro ⟨v,eq⟩
    have hv : ‖v‖ ≤ 1 := by
      have hh := PadicInt.norm_le_one u
      rw [PadicInt.norm_def,eq,norm_mul] at hh
      nlinarith
    let w : PadicInt 2 := ⟨v,hv⟩
    have h : u = w*w := Subtype.ext eq
    have q := (unit8 u).mp hu
    rw [h,map_mul] at q ⊢
    exact (show ∀ a : ZMod 8, (a*a)^2=1 → a*a=1 by decide) _ q
  · intro h
    obtain ⟨v,hv⟩ := square8 u h
    exact ⟨v,by rw [hv,PadicInt.coe_mul]⟩
end
end E7

namespace E7
open scoped Classical
noncomputable section

def abit (q : ZMod 8) : ZMod 2 := if q=1 ∨ 5*q=1 then 0 else 1
def bbit (q : ZMod 8) : ZMod 2 := if q=1 ∨ -q=1 then 0 else 1

lemma two_bits {a : Padic 2} {u : PadicInt 2} (hu : IsUnit u)
    (eq : (u:Padic 2) = normal a) :
    a2 a = abit (red8 u) ∧ b2 a = bbit (red8 u) := by
  have h5 : IsUnit ((5:PadicInt 2)*u) := by
    rw [unit8,map_mul,map_ofNat,mul_pow,(unit8 u).mp hu,mul_one]
    decide
  have l := unit_square8 _ h5
  have m := unit_square8 _ hu.neg
  rw [PadicInt.coe_mul,show ((5:PadicInt 2):Padic 2)=5 from PadicInt.coe_natCast (p:=2) 5,map_mul,map_ofNat] at l
  rw [PadicInt.coe_neg,map_neg] at m
  simp only [a2,b2,←eq,l,m,unit_square8 u hu,abit,bbit,and_self]

lemma two_unit_values (u : PadicInt 2) (hu : IsUnit u) :
    (a2 u,b2 u,c2 u) = (abit (red8 u),bbit (red8 u),0) := by
  have h := val_zero_of_norm_one (show ‖(u:Padic 2)‖ = 1 from PadicInt.isUnit_iff.mp hu)
  obtain ⟨ha,hb⟩ := two_bits (a:=(u:Padic 2)) hu (by simp [normal,h])
  rw [ha,hb,c2,h,Int.cast_zero]

theorem atMinus : (a2 (-1),b2 (-1),c2 (-1)) = (1,0,0) := by
  have h := two_unit_values (-1) isUnit_one.neg
  rw [PadicInt.coe_neg,PadicInt.coe_one,map_neg,map_one] at h
  exact h.trans (by decide)

theorem atTwo : (a2 2,b2 2,c2 2) = (0,0,1) := by
  simp [a2,b2,c2,normal,show (2:Padic 2) ≠ 0 by norm_num]

theorem atOdd (p : ℕ) (hp : p % 2 = 1) :
    (a2 p,b2 p,c2 p) = (eps p,delt p,0) := by
  have h1 : ∀ k : Fin 8, k.val % 2 = 1 →
      (k.val:ZMod 8)^2 = 1 ∧ abit k.val = eps k.val ∧ bbit k.val = delt k.val := by decide
  specialize h1 ⟨p % 8,by omega⟩ (by dsimp;omega)
  change ((p % 8:ℕ):ZMod 8)^2 = 1 ∧ abit ((p % 8:ℕ):ZMod 8) = eps (p % 8) ∧
    bbit ((p % 8:ℕ):ZMod 8) = delt (p % 8) at h1
  have he : eps (p % 8) = eps p := by
    rw [eps,eps,ZMod.natCast_eq_natCast_iff']
    omega
  have hd : delt (p % 8) = delt p := by simp [delt]
  rw [ZMod.natCast_mod,he,hd] at h1
  have h2 := two_unit_values (p:PadicInt 2) (by rw [unit8,map_natCast]; exact h1.1)
  rw [PadicInt.coe_natCast,map_natCast,h1.2.1,h1.2.2] at h2
  exact h2
end
end E7

namespace E7
theorem two_onto (mul : ∀ a b : Padic 2, a ≠ 0 → b ≠ 0 →
    a2 (a*b) = a2 a + a2 b ∧ b2 (a*b) = b2 a + b2 b ∧ c2 (a*b) = c2 a + c2 b) :
    ∀ v : ZMod 2 × ZMod 2 × ZMod 2, ∃ a : Padic 2, a ≠ 0 ∧ (a2 a,b2 a,c2 a) = v := by
  let f := fun x => (a2 x,b2 x,c2 x)
  have fm (a b : Padic 2) (ha : a ≠ 0) (hb : b ≠ 0) : f (a*b) = f a + f b := by
    obtain ⟨u,v,w⟩ := mul a b ha hb
    exact Prod.ext u (Prod.ext v w)
  have f1 : f 1 = 0 := by
    have h := fm 1 1 one_ne_zero one_ne_zero
    rw [one_mul] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  have f5 : f 5 = (0,1,0) := by
    have h := atOdd 5 (by decide)
    norm_num only [Nat.cast_ofNat] at h
    exact h.trans (by decide)
  have bits : ∀ i : ZMod 2, i ≠ 0 → i = 1 := by decide
  rintro ⟨i,j,k⟩
  have hi : ∃ a : Padic 2, a ≠ 0 ∧ f a = (i,0,0) := by
    by_cases h : i = 0
    · rw [h];exact ⟨1,one_ne_zero,f1⟩
    rw [bits _ h];exact ⟨-1,neg_ne_zero.mpr one_ne_zero,atMinus⟩
  have hj : ∃ b : Padic 2, b ≠ 0 ∧ f b = (0,j,0) := by
    by_cases h : j = 0
    · rw [h];exact ⟨1,one_ne_zero,f1⟩
    rw [bits _ h];exact ⟨5,by norm_num,f5⟩
  have hk : ∃ c : Padic 2, c ≠ 0 ∧ f c = (0,0,k) := by
    by_cases h : k = 0
    · rw [h];exact ⟨1,one_ne_zero,f1⟩
    rw [bits _ h];exact ⟨2,by norm_num,atTwo⟩
  obtain ⟨a,ha,ea⟩ := hi
  obtain ⟨b,hb,eb⟩ := hj
  obtain ⟨c,hc,ec⟩ := hk
  refine ⟨a*b*c,mul_ne_zero (mul_ne_zero ha hb) hc,?_⟩
  change f (a*b*c) = _
  rw [fm _ _ (mul_ne_zero ha hb) hc,fm _ _ ha hb,ea,eb,ec]
  ext <;> simp
end E7

namespace E7
noncomputable section

def f8 (i j : ZMod 2) : ZMod 8 := if i=1 ∧ j=0 then 2 else 1
def g8 (i j : ZMod 2) : ZMod 8 := if i=1 ∧ j=1 then 2 else 1
def sq8 (x : Fin 3) : ZMod 8 := (x.val:ZMod 8)^2
def hit8 (a b c : ZMod 8) : Prop :=
  a^2=1 ∧ ∃ y z : Fin 3, a + b * sq8 y = c * sq8 z
instance (a b c : ZMod 8) : Decidable (hit8 a b c) := by unfold hit8; infer_instance

lemma represent8 (x : ZMod 8) : ∃ t : Fin 3, x^2 = sq8 t :=
  (show ∀ z : ZMod 8, ∃ t : Fin 3, z^2 = sq8 t by decide) x

set_option maxHeartbeats 3000000 in
theorem suffTable8 : ∀ u v : ZMod 8, u^2=1 → v^2=1 → ∀ i j : ZMod 2,
    abit u * abit v + bbit u * j + i * bbit v = 0 →
    hit8 (f8 i j*u) (f8 j i*v) (g8 i j) ∨ hit8 (f8 j i*v) (f8 i j*u) (g8 i j) := by
  decide +kernel

set_option maxHeartbeats 3000000 in
theorem necTable8 : ∀ u v : ZMod 8, u^2=1 → v^2=1 → ∀ i j : ZMod 2,
    ∀ x y z : Fin 3, (sq8 x=1 ∨ sq8 y=1 ∨ sq8 z=1) →
    (f8 i j*u) * sq8 x + (f8 j i*v) * sq8 y = g8 i j * sq8 z →
    abit u * abit v + bbit u * j + i * bbit v = 0 := by
  decide +kernel

end
end E7

namespace E7
noncomputable section

lemma hit8_lift {a b c : PadicInt 2} (h : hit8 (red8 a) (red8 b) (red8 c)) :
    ∃ x y z : PadicInt 2, IsUnit x ∧ a*x^2+b*y^2 = c*z^2 := by
  obtain ⟨ha,j,k,h⟩ := h
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp ((unit8 a).mpr ha)
  let y : PadicInt 2 := j.val
  let z : PadicInt 2 := k.val
  let t := (c*z^2-b*y^2)*v
  have hred : red8 t = 1 := by
    have hr : red8 (c*z^2-b*y^2) = red8 a := by
      rw [map_sub,map_mul,map_mul,map_pow,map_pow]
      unfold y z
      rw [map_natCast,map_natCast]
      exact sub_eq_of_eq_add h.symm
    rw [show t = (c*z^2-b*y^2)*v from rfl,map_mul,hr,←map_mul,hv,map_one]
  obtain ⟨x,hx⟩ := square8 t hred
  rw [←sq] at hx
  refine ⟨x,y,z,?_,?_⟩
  · rwa [unit8,←map_pow,←hx]
  · rw [←hx]
    calc
      _ = (c*z^2-b*y^2)*(a*v) + b*y^2 := by unfold t;ring
      _ = _ := by rw [hv,mul_one,sub_add_cancel]

theorem test8 (a b c : PadicInt 2) (u v : ZMod 8) (i j : ZMod 2)
    (hu : u^2=1) (hv : v^2=1)
    (e : red8 a = f8 i j*u) (f : red8 b = f8 j i*v) (g : red8 c = g8 i j) :
    (∃ x y z : PadicInt 2, (IsUnit x ∨ IsUnit y ∨ IsUnit z) ∧
      a*x^2+b*y^2 = c*z^2) ↔ abit u*abit v + bbit u*j+i*bbit v=0 := by
  constructor
  · rintro ⟨x,y,z,H,W⟩
    obtain ⟨l,hl⟩ := represent8 (red8 x)
    obtain ⟨m,hm⟩ := represent8 (red8 y)
    obtain ⟨n,hn⟩ := represent8 (red8 z)
    apply necTable8 u v hu hv i j l m n
    · rwa [←hl,←hm,←hn,←unit8,←unit8,←unit8]
    · have w := congrArg red8 W
      simpa only [map_add,map_mul,map_pow,hl,hm,hn,e,f,g] using w
  · intro h
    have h' := suffTable8 u v hu hv i j h
    rw [←e,←f,←g] at h'
    rcases h' with l | r
    · obtain ⟨x,y,z,hx,eq⟩ := hit8_lift l
      exact ⟨x,y,z,Or.inl hx,eq⟩
    · obtain ⟨y,x,z,hy,eq⟩ := hit8_lift r
      exact ⟨x,y,z,Or.inr (Or.inl hy),(add_comm _ _).trans eq⟩
end
end E7

namespace E7
open scoped Classical
noncomputable section
def oddF (p : ℕ) [Fact p.Prime] (x y : Padic p) : ZMod 2 :=
  ub p x * vb p y + vb p x * ub p y + eps p * vb p x * vb p y
def twoF (x y : Padic 2) : ZMod 2 :=
  a2 x * a2 y + b2 x * c2 y + c2 x * b2 y
def Total (S : Finset ℕ) (x y : ℚ) : ZMod 2 :=
  arch x y + twoF x y +
    ∑ p ∈ S, if h : p.Prime then @oddF p ⟨h⟩ x y else 0
end
end E7

namespace E7
open scoped Classical
private lemma recBit (n : ℕ) : (if (-1:ℤ)^n = -1 then 1 else 0 : ZMod 2) = n := by
  rw [neg_one_pow_eq_pow_mod_two n, ← ZMod.natCast_mod n 2]
  rcases Nat.mod_two_eq_zero_or_one n with h|h <;> rw [h] <;> decide

theorem chiMinus (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) : chi p (-1) = eps p := by
  have h := ((Fact.out : p.Prime).eq_two_or_odd).resolve_left hp
  unfold chi eps
  rw [legendreSym.at_neg_one hp,ZMod.χ₄_eq_neg_one_pow h,recBit,show p/2 = (p-1)/2 by omega]

theorem chiTwo (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) : chi p 2 = delt p := by
  have h := ((Fact.out : p.Prime).eq_two_or_odd).resolve_left hp
  unfold chi delt
  rw [legendreSym.at_two hp,ZMod.χ₈_nat_eq_if_mod_eight,ite_eq_right (by omega : p % 2 ≠ 0)]
  by_cases w : p % 8 = 3 ∨ p % 8 = 5
  · rw [ite_eq_right (by omega : ¬ (p % 8 = 1 ∨ p % 8 = 7)),ite_eq_left w]
    decide
  rw [ite_eq_left (by omega : p % 8 = 1 ∨ p % 8 = 7),ite_eq_right w]
  decide

theorem cross (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp : p ≠ 2) (hq : q ≠ 2) (hne : p ≠ q) : chi p q + chi q p = eps p * eps q := by
  have po := ((Fact.out : p.Prime).eq_two_or_odd).resolve_left hp
  have qo := ((Fact.out : q.Prime).eq_two_or_odd).resolve_left hq
  have hq0 : ((q:ℤ) : ZMod p) ≠ 0 := by exact_mod_cast ZMod.prime_ne_zero p q hne
  have hp0 : ((p:ℤ) : ZMod q) ≠ 0 := by exact_mod_cast ZMod.prime_ne_zero q p hne.symm
  unfold eps chi
  rw [show (p-1)/2 = p/2 by omega, show (q-1)/2 = q/2 by omega,
    ← Nat.cast_mul, ← recBit,← legendreSym.quadratic_reciprocity hp hq hne]
  rcases legendreSym.eq_one_or_neg_one p hq0 with a|a <;>
    rcases legendreSym.eq_one_or_neg_one q hp0 with b|b <;> rw [a,b] <;> decide
end E7

namespace E7
open scoped Classical
theorem real_iso (a b : ℝ) : iso a b ↔ ¬ (a < 0 ∧ b < 0) := by
  constructor
  · rintro ⟨x,y,z,nz,e⟩ ⟨ha,hb⟩
    have na := mul_nonpos_of_nonpos_of_nonneg ha.le (sq_nonneg x)
    have nb := mul_nonpos_of_nonpos_of_nonneg hb.le (sq_nonneg y)
    rcases nz with h|h|h
    · linarith [sq_nonneg z,mul_neg_of_neg_of_pos ha (sq_pos_of_ne_zero h)]
    · linarith [sq_nonneg z,mul_neg_of_neg_of_pos hb (sq_pos_of_ne_zero h)]
    · linarith [sq_pos_of_ne_zero h]
  · intro h
    by_cases ha : a < 0
    · have hb : 0 ≤ b := le_of_not_gt (fun v => h ⟨ha,v⟩)
      exact ⟨0,1,Real.sqrt b,Or.inr (Or.inl one_ne_zero),by simp [Real.sq_sqrt hb]⟩
    exact ⟨1,0,Real.sqrt a,Or.inl one_ne_zero,by simp [Real.sq_sqrt (le_of_not_gt ha)]⟩

theorem real_eq (a b : ℚ) : arch a b = if a < 0 ∧ b < 0 then 1 else 0 := by
  unfold arch
  have hf : iso (a:ℝ) (b:ℝ) ↔ ¬(a < 0 ∧ b < 0) := by
    rw [real_iso]
    norm_cast
  by_cases h : a < 0 ∧ b < 0 <;> simp [hf,h]

theorem real_left (x y z : ℚ) (hx : x ≠ 0) (hy : y ≠ 0) (_hz : z ≠ 0) :
    arch (x*y) z = arch x z + arch y z := by
  simp only [real_eq]
  by_cases hz : z < 0
  · rcases lt_or_gt_of_ne hx with a|a <;> rcases lt_or_gt_of_ne hy with b|b <;>
      simp only [hz,and_true,mul_neg_iff,a,b,not_lt.mpr a.le,not_lt.mpr b.le,
        and_false,false_or,or_false,
        ite_true,ite_false] <;> decide
  simp [hz]

theorem real_right (x y z : ℚ) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    arch x (y*z) = arch x y + arch x z := by
  have e (a b : ℚ) : arch a b = arch b a := by simp only [real_eq,and_comm]
  rw [e x,e x,e x,real_left y z x hy hz hx]
end E7

namespace E7
private theorem onevar (S : Finset ℕ) (f : ℚ → ZMod 2)
    (hm : ∀ x y, x ≠ 0 → y ≠ 0 → f (x*y) = f x + f y)
    (hg : ∀ x, Gen S x → x ≠ 0 → f x = 0)
    (a : ℚ) (ha : a ≠ 0) (sa : Support S a) : f a = 0 := by
  have hu : f 1 = 0 := by
    have h := hm 1 1 one_ne_zero one_ne_zero
    rw [one_mul] at h
    exact add_left_cancel ((add_zero (f 1)).trans h).symm
  have nn : ∀ n : ℕ, n ≠ 0 → (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ n → p ∈ S) → f n = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn hs
      by_cases e : n = 1
      · simpa [e] using hu
      obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd e
      have hz : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have gp : Gen S p := by
        by_cases eq : p = 2
        · exact Or.inr (Or.inl (by simp [eq]))
        exact Or.inr (Or.inr ⟨p,hs _ hp eq hpn,rfl⟩)
      obtain ⟨k,rfl⟩ := hpn
      have hk : k ≠ 0 := right_ne_zero_of_mul hn
      have lt : k < p*k := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt (Nat.pos_of_ne_zero hk)
      have H := ih k lt hk (fun q hq ne dvd => hs q hq ne (dvd_mul_of_dvd_right dvd _))
      rw [Nat.cast_mul,hm _ _ hz (by exact_mod_cast hk),hg _ gp hz,H,add_zero]
  have hd := nn a.den a.den_ne_zero (fun p hp h2 h => sa p hp h2 (Or.inr h))
  have hn : a.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr ha)
  have hm' := nn _ hn (fun p hp h2 h => sa p hp h2 (Or.inl h))
  have hf : f (a.num:ℚ) = 0 := by
    rcases le_total 0 a.num with e|e
    · rw [Nat.cast_natAbs, abs_of_nonneg e] at hm'
      exact hm'
    have h : (a.num:ℚ) = (-1:ℚ) * a.num.natAbs := by
      rw [Nat.cast_natAbs,abs_of_nonpos e,Int.cast_neg,neg_one_mul,neg_neg]
    rw [h,hm _ _ (by decide) (by exact_mod_cast hn),hg _ (Or.inl rfl) (by decide),hm',add_zero]
  have den : (a.den:ℚ) ≠ 0 := by exact_mod_cast a.den_ne_zero
  have ea : a * a.den = (a.num:ℚ) := (eq_div_iff den).mp a.num_div_den.symm
  rw [← ea,hm _ _ ha den,hd,add_zero] at hf
  exact hf

theorem reduce (S : Finset ℕ) (F : ℚ → ℚ → ZMod 2)
    (h₁ : ∀ x y z : ℚ, x ≠ 0 → y ≠ 0 → z ≠ 0 → F (x*y) z = F x z + F y z)
    (h₂ : ∀ x y z : ℚ, x ≠ 0 → y ≠ 0 → z ≠ 0 → F x (y*z) = F x y + F x z)
    (base : ∀ x y, Gen S x → Gen S y → F x y = 0) (a b : ℚ)
    (ha : a ≠ 0) (hb : b ≠ 0) (sa : Support S a) (sb : Support S b) : F a b = 0 := by
  refine onevar S (fun x => F x b) (fun x y hx hy => h₁ x y b hx hy hb) ?_ a ha sa
  intro x gx hx
  exact onevar S (F x) (fun y z hy hz => h₂ x y z hx hy hz)
    (fun y gy _ => base x y gx gy) b hb sb
end E7

namespace E7
open Finset
open scoped Classical
noncomputable section

private def o (x y : ℚ) (p : ℕ) : ZMod 2 := if hp : p.Prime then @oddF p ⟨hp⟩ x y else 0

private lemma o_eq (p : ℕ) [Fact p.Prime] (x y : ℚ) :
    o x y p = oddF p x y := by rw [o,dite_eq_left (Fact.out : p.Prime)]

private lemma swap (S : Finset ℕ) (x y : ℚ) : Total S x y = Total S y x := by
  have e1 : arch x y = arch y x := by simp only [real_eq,and_comm]
  have e2 : twoF x y = twoF y x := by unfold twoF;ring
  unfold Total
  rw [e1,e2]
  congr 1
  apply sum_congr rfl
  intro p _
  split
  · unfold oddF
    ring
  rfl

private lemma mval (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ub p (-1) = eps p ∧ vb p (-1) = 0 := by
  have h := atInt p hp (-1) (by simp)
  simpa only [Prod.mk.injEq,Int.cast_neg,Int.cast_one,chiMinus _ hp] using h
private lemma tval (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ub p 2 = delt p ∧ vb p 2 = 0 := by
  have h := atInt p hp 2 (by exact_mod_cast ZMod.prime_ne_zero p 2 hp)
  simpa only [Prod.mk.injEq,Int.cast_ofNat,chiTwo _ hp] using h
private lemma pval (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ub p p = 0 ∧ vb p p = 1 := Prod.mk.inj (atPrime p hp)
private lemma qval (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hp : p ≠ 2)
    (hne : p ≠ q) : ub p q = chi p q ∧ vb p q = 0 := by
  have h := atInt p hp q (by exact_mod_cast ZMod.prime_ne_zero p q hne)
  simpa only [Prod.mk.injEq,Int.cast_natCast] using h
private lemma twice (x : ZMod 2) : x+x=0 := by
  rw [← two_mul,show (2:ZMod 2) = 0 by decide,zero_mul]

variable {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p ∧ p ≠ 2)
include hs in
private lemma special (x y : ℚ) (hx : x = -1 ∨ x = 2) (hy : y = -1 ∨ y = 2) :
    ∑ r ∈ S, o x y r = 0 := by
  apply sum_eq_zero
  intro r hr
  let _ : Fact r.Prime := ⟨(hs r hr).1⟩
  have h := (hs r hr).2
  rw [o_eq]
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
    simp [oddF,(mval r h).2,(tval r h).2]

include hs in
private lemma sp (x : ℚ) (hx : x = -1 ∨ x = 2) (p : ℕ) (hp : p ∈ S) :
    ∑ r ∈ S, o x p r = if x = -1 then eps p else delt p := by
  let _ : Fact p.Prime := ⟨(hs p hp).1⟩
  have h := (hs p hp).2
  rw [sum_eq_single_of_mem p hp,o_eq]
  · rcases hx with rfl|rfl <;> norm_num [oddF,(mval p h).1,(mval p h).2,(tval p h).1,
      (tval p h).2,(pval p h).1,(pval p h).2]
  · intro r hr ne
    let _ : Fact r.Prime := ⟨(hs r hr).1⟩
    have h := (hs r hr).2
    rw [o_eq]
    rcases hx with rfl|rfl <;> simp [oddF,(mval r h).2,(tval r h).2,(qval r p h ne).2]

include hs in
private lemma pp (p q : ℕ) (hp : p ∈ S) (hq : q ∈ S) :
    ∑ r ∈ S, o p q r = eps p * eps q := by
  let _ : Fact p.Prime := ⟨(hs p hp).1⟩
  let _ : Fact q.Prime := ⟨(hs q hq).1⟩
  have a := (hs p hp).2
  have b := (hs q hq).2
  have van (r : ℕ) (hr : r ∈ S) (e : r ≠ p) (f : r ≠ q) : o p q r = 0 := by
    let _ : Fact r.Prime := ⟨(hs r hr).1⟩
    have h := (hs r hr).2
    rw [o_eq]
    simp [oddF,(qval r p h e).2,(qval r q h f).2]
  by_cases ne : p=q
  · subst q
    rw [sum_eq_single_of_mem p hp (fun r hr e => van r hr e e),o_eq]
    have idem : ∀ x : ZMod 2, x*x = x := by decide
    simp [oddF,(pval p a).1,(pval p a).2,idem]
  rw [← sum_erase_add _ _ hp,sum_eq_single_of_mem q (mem_erase.mpr ⟨(Ne.symm ne),hq⟩)
    (fun r hr f => van r (mem_of_mem_erase hr) (mem_erase.mp hr).1 f),o_eq,o_eq]
  simp only [Rat.cast_natCast,oddF,(pval p a).1,(pval p a).2,(pval q b).1,(pval q b).2,
    (qval p q a ne).1,(qval p q a ne).2,(qval q p b (Ne.symm ne)).1,(qval q p b (Ne.symm ne)).2,
    mul_zero,mul_one,one_mul,zero_add,add_zero]
  exact (add_comm _ _).trans (cross p q a b ne)

private lemma totalExpand (S : Finset ℕ) (x y : ℚ) :
    Total S x y = (if x < 0 ∧ y < 0 then 1 else 0) + twoF x y +
      ∑ r ∈ S, o x y r := by rw [← real_eq];rfl

theorem base (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p ∧ p ≠ 2)
    (hm : (a2 (-1),b2 (-1),c2 (-1)) = (1,0,0))
    (ht : (a2 2,b2 2,c2 2) = (0,0,1))
    (ho : ∀ p : ℕ, p % 2 = 1 → (a2 p,b2 p,c2 p) = (eps p,delt p,0)) :
    ∀ x y, Gen S x → Gen S y → Total S x y = 0 := by
  simp only [Prod.mk.injEq] at hm ht ho
  have special2 (x y : ℚ) (hx : x = -1 ∨ x = 2) (hy : y = -1 ∨ y = 2) :
      Total S x y = 0 := by
    rw [totalExpand,special hs x y hx hy]
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
      norm_num [twoF,hm.1,hm.2.1,hm.2.2,ht.1,ht.2.1,ht.2.2,twice]
  have specialP (x : ℚ) (hx : x = -1 ∨ x = 2) (p : ℕ) (hp : p ∈ S) :
      Total S x p = 0 := by
    have hd := ho p ((hs p hp).1.eq_two_or_odd.resolve_left (hs p hp).2)
    rw [totalExpand,sp hs x hx p hp]
    rcases hx with rfl|rfl <;>
      norm_num [twoF,hm.1,hm.2.1,hm.2.2,ht.1,ht.2.1,ht.2.2,hd.1,hd.2.1,hd.2.2,not_lt.mpr (Nat.cast_nonneg p : (0:ℚ) ≤ p),twice]
  intro x y gx gy
  rcases or_assoc.symm.mp gx with hx|⟨p,hp,rfl⟩
  · rcases or_assoc.symm.mp gy with hy|⟨q,hq,rfl⟩
    · exact special2 x y hx hy
    exact specialP x hx q hq
  rcases or_assoc.symm.mp gy with hy|⟨q,hq,rfl⟩
  · rw [swap]; exact specialP y hy p hp
  have hd := ho p ((hs p hp).1.eq_two_or_odd.resolve_left (hs p hp).2)
  have he := ho q ((hs q hq).1.eq_two_or_odd.resolve_left (hs q hq).2)
  rw [totalExpand,pp hs p q hp hq]
  simp [twoF,hd.1,hd.2.2,he.1,he.2.2,not_lt.mpr (Nat.cast_nonneg p : (0:ℚ) ≤ p),twice]
end
end E7

namespace E7
open scoped Classical
noncomputable section

theorem two_mul (a b : Padic 2) (ha : a ≠ 0) (hb : b ≠ 0) :
    a2 (a*b) = a2 a+a2 b ∧ b2 (a*b) = b2 a+b2 b ∧ c2 (a*b) = c2 a+c2 b := by
  obtain ⟨u,hu,eu⟩ := normal_unit ha
  obtain ⟨v,hv,ev⟩ := normal_unit hb
  have e : ((u*v:PadicInt 2):Padic 2) = normal (a*b) := by
    rw [PadicInt.coe_mul,eu,ev]
    unfold normal
    rw [Padic.valuation_mul ha hb,neg_add,zpow_add₀ (show (2:Padic 2) ≠ 0 by norm_num)]
    ring
  obtain ⟨A,B⟩ := two_bits hu eu
  obtain ⟨C,D⟩ := two_bits hv ev
  obtain ⟨E,F⟩ := two_bits (hu.mul hv) e
  rw [A,B,C,D,E,F,map_mul]
  have table : ∀ x y : ZMod 8, x^2=1 → y^2=1 →
      abit (x*y) = abit x+abit y ∧ bbit (x*y) = bbit x+bbit y := by decide
  specialize table _ _ ((unit8 _).mp hu) ((unit8 _).mp hv)
  exact ⟨table.1,table.2,by simp only [c2,Padic.valuation_mul ha hb,Int.cast_add]⟩

theorem two_square (a : Padic 2) (ha : a ≠ 0) :
    IsSquare a ↔ a2 a=0 ∧ b2 a=0 ∧ c2 a=0 := by
  obtain ⟨u,hu,eu⟩ := normal_unit ha
  obtain ⟨A,B⟩ := two_bits hu eu
  have table : ∀ x : ZMod 8, x^2=1 → (x=1 ↔ abit x=0 ∧ bbit x=0) := by decide
  rw [A,B,square_normal ha,←eu,unit_square8 u hu,table _ ((unit8 _).mp hu),and_assoc]

theorem two_iso (a b : Padic 2) (ha : a ≠ 0) (hb : b ≠ 0) :
    iso a b ↔ a2 a*a2 b + b2 a*c2 b + c2 a*b2 b = 0 := by
  obtain ⟨u,hu,eu⟩ := normal_unit ha
  obtain ⟨v,hv,ev⟩ := normal_unit hb
  obtain ⟨A,B⟩ := two_bits hu eu
  obtain ⟨C,D⟩ := two_bits hv ev
  rw [A,B,C,D,reduce_iso ha hb eu ev]
  apply test8 _ _ _ _ _ _ _ ((unit8 _).mp hu) ((unit8 _).mp hv)
  · simp [scal,f8,apply_ite red8,map_ofNat]
  · simp [scal,f8,apply_ite red8,map_ofNat]
  · simp [dual,g8,apply_ite red8,map_ofNat]

theorem two_guarded (a b : Padic 2) : a ≠ 0 → b ≠ 0 →
    iso a b ↔ a2 a*a2 b + b2 a*c2 b + c2 a*b2 b = 0 := by
  by_cases ha : a=0
  · simp [ha,a2,b2,c2,normal]
  by_cases hb : b=0
  · simp [hb,a2,b2,c2,normal]
  simpa only [ha,hb,ne_eq,not_false_eq_true,true_implies] using two_iso a b ha hb

end
end E7

namespace E7
open scoped Classical
theorem two_part :
(letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
 let u2 : Padic 2 → Padic 2 := fun a => a * (2 : Padic 2) ^ (-Padic.valuation a)
 let a2 : Padic 2 → ZMod 2 := fun a =>
   if IsSquare (u2 a) ∨ IsSquare ((5 : Padic 2) * u2 a) then 0 else 1
 let b2 : Padic 2 → ZMod 2 := fun a =>
   if IsSquare (u2 a) ∨ IsSquare (-(u2 a)) then 0 else 1
 let c2 : Padic 2 → ZMod 2 := fun a => (Padic.valuation a : ZMod 2)
 (∀ u : PadicInt 2, (8 : PadicInt 2) ∣ (u - 1) → IsSquare u) ∧
 (∀ a b : Padic 2, a ≠ 0 → b ≠ 0 →
   a2 (a * b) = a2 a + a2 b ∧ b2 (a * b) = b2 a + b2 b ∧ c2 (a * b) = c2 a + c2 b) ∧
 (∀ a : Padic 2, a ≠ 0 → (IsSquare a ↔ a2 a = 0 ∧ b2 a = 0 ∧ c2 a = 0)) ∧
 (∀ v : ZMod 2 × ZMod 2 × ZMod 2, ∃ a : Padic 2, a ≠ 0 ∧ (a2 a, b2 a, c2 a) = v) ∧
 (∀ a b : Padic 2, a ≠ 0 → b ≠ 0 →
   (∃ x y z : Padic 2, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ a * x ^ 2 + b * y ^ 2 = z ^ 2) ↔
     a2 a * a2 b + b2 a * c2 b + c2 a * b2 b = 0)) := by
  exact ⟨lift8, two_mul, two_square, two_onto two_mul, two_guarded⟩
end E7

namespace E7
theorem outside (p : ℕ) [Fact p.Prime] (x : ℚ) (_hx : x ≠ 0)
    (h1 : ¬ p ∣ x.num.natAbs) (h2 : ¬ p ∣ x.den) : vb p x = 0 := by
  rw [vb,Padic.valuation_ratCast,padicValRat,padicValInt,
      multiplicity_eq_zero_of_not_dvd h1,multiplicity_eq_zero_of_not_dvd h2]
  simp
end E7

namespace E7
open Finset
open scoped Classical
def OddLaw : Prop := (∀ (p : ℕ) [Fact (Nat.Prime p)], p ≠ 2 →
  let uBit : Padic p → ZMod 2 := fun a =>
    if IsSquare (a * (p : Padic p) ^ (-Padic.valuation a)) then 0 else 1
  let vBit : Padic p → ZMod 2 := fun a => (Padic.valuation a : ZMod 2)
  let eps : ZMod 2 := (((p - 1) / 2 : ℕ) : ZMod 2)
  (∀ u : PadicInt p, (p : PadicInt p) ∣ (u - 1) → IsSquare u) ∧
  (∀ u : (PadicInt p)ˣ, IsSquare (u.val : Padic p) ↔ IsSquare (PadicInt.toZMod u.val)) ∧
  (∀ a b : Padic p, a ≠ 0 → b ≠ 0 →
    uBit (a * b) = uBit a + uBit b ∧ vBit (a * b) = vBit a + vBit b) ∧
  (∀ a : Padic p, a ≠ 0 → (IsSquare a ↔ uBit a = 0 ∧ vBit a = 0)) ∧
  (∀ x : ZMod 2 × ZMod 2, ∃ a : Padic p, a ≠ 0 ∧ (uBit a, vBit a) = x) ∧
  (∀ a b : Padic p, a ≠ 0 → b ≠ 0 →
    (∃ x y z : Padic p, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ a * x ^ 2 + b * y ^ 2 = z ^ 2) ↔
      uBit a * vBit b + vBit a * uBit b + eps * vBit a * vBit b = 0))
def TwoLaw : Prop := (letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
 let u2 : Padic 2 → Padic 2 := fun a => a * (2 : Padic 2) ^ (-Padic.valuation a)
 let a2 : Padic 2 → ZMod 2 := fun a =>
   if IsSquare (u2 a) ∨ IsSquare ((5 : Padic 2) * u2 a) then 0 else 1
 let b2 : Padic 2 → ZMod 2 := fun a =>
   if IsSquare (u2 a) ∨ IsSquare (-(u2 a)) then 0 else 1
 let c2 : Padic 2 → ZMod 2 := fun a => (Padic.valuation a : ZMod 2)
 (∀ u : PadicInt 2, (8 : PadicInt 2) ∣ (u - 1) → IsSquare u) ∧
 (∀ a b : Padic 2, a ≠ 0 → b ≠ 0 →
   a2 (a * b) = a2 a + a2 b ∧ b2 (a * b) = b2 a + b2 b ∧ c2 (a * b) = c2 a + c2 b) ∧
 (∀ a : Padic 2, a ≠ 0 → (IsSquare a ↔ a2 a = 0 ∧ b2 a = 0 ∧ c2 a = 0)) ∧
 (∀ v : ZMod 2 × ZMod 2 × ZMod 2, ∃ a : Padic 2, a ≠ 0 ∧ (a2 a, b2 a, c2 a) = v) ∧
 (∀ a b : Padic 2, a ≠ 0 → b ≠ 0 →
   (∃ x y z : Padic 2, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ a * x ^ 2 + b * y ^ 2 = z ^ 2) ↔
     a2 a * a2 b + b2 a * c2 b + c2 a * b2 b = 0))
def GlobalLaw : Prop := (let hilbReal : ℚ → ℚ → ZMod 2 := fun a b =>
   if ∃ x y z : ℝ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ (a : ℝ) * x ^ 2 + (b : ℝ) * y ^ 2 = z ^ 2
   then 0 else 1
 let hilbPadic : ∀ (p : ℕ) [Fact (Nat.Prime p)], ℚ → ℚ → ZMod 2 := fun p _ a b =>
   if ∃ x y z : Padic p, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
       (a : Padic p) * x ^ 2 + (b : Padic p) * y ^ 2 = z ^ 2
   then 0 else 1
 ∀ a b : ℚ, a ≠ 0 → b ≠ 0 →
   let M : ℕ := a.num.natAbs * a.den * b.num.natAbs * b.den
   let oddPrimes : Finset ℕ := (Nat.primeFactors M).filter (fun p => p ≠ 2)
   (∀ (p : ℕ) [Fact (Nat.Prime p)], p ≠ 2 → ¬ (p ∣ M) → @hilbPadic p _ a b = 0) ∧
   hilbReal a b + @hilbPadic 2 ⟨Nat.prime_two⟩ a b +
     oddPrimes.attach.sum (fun p =>
       @hilbPadic p.1 ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp p.2).1⟩ a b) = 0)

lemma nz {p : ℕ} [Fact p.Prime] {x : ℚ} (h : x ≠ 0) : (x:Padic p) ≠ 0 := by exact_mod_cast h

private lemma flag (P : Prop) [Decidable P] (e : ZMod 2) (h : P ↔ e = 0) :
    (if P then (0:ZMod 2) else 1) = e := by
  by_cases k : P
  · rw [ite_eq_left k,h.mp k]
  · rw [ite_eq_right k]
    exact ((show ∀ r : ZMod 2, r = 0 ∨ r = 1 by decide) e |>.resolve_left (mt h.mpr k)).symm

lemma odd_eval (h : OddLaw) (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (x y : ℚ) (hx : x ≠ 0) (hy : y ≠ 0) : hsym p x y = oddF p x y := by
  have e := (h p hp).2.2.2.2.2 (x:Padic p) (y:Padic p)
  unfold hsym
  apply flag
  exact ⟨fun hxy => e.mp (fun _ _ => hxy),fun he => e.mpr he (nz hx) (nz hy)⟩

lemma two_eval (h : TwoLaw) (x y : ℚ) (hx : x ≠ 0) (hy : y ≠ 0) :
    hsym 2 x y = twoF x y := by
  have e := h.2.2.2.2 (x:Padic 2) (y:Padic 2)
  unfold hsym
  apply flag
  exact ⟨fun hxy => e.mp (fun _ _ => hxy),fun he => e.mpr he (nz hx) (nz hy)⟩

lemma total_zero (law : TwoLaw) (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p ∧ p ≠ 2)
    (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) (sa : Support S a) (sb : Support S b) :
    Total S a b = 0 := by
  have symm (x y : ℚ) : Total S x y = Total S y x := by
    unfold Total
    simp only [real_eq,and_comm]
    congr 1
    · unfold twoF;ring
    · apply sum_congr rfl
      intro p hp
      rw [dite_eq_left (hs p hp).1,dite_eq_left (hs p hp).1]
      unfold oddF;ring
  have left (x y z : ℚ) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
      Total S (x*y) z = Total S x z + Total S y z := by
    have two : twoF ((x*y:ℚ):Padic 2) z = twoF x z + twoF y z := by
      have ed : a2 ((x:Padic 2)*y) = a2 x + a2 y ∧
          b2 ((x:Padic 2)*y) = b2 x + b2 y ∧ c2 ((x:Padic 2)*y) = c2 x + c2 y :=
        law.2.1 _ _ (nz hx) (nz hy)
      unfold twoF
      rw [Rat.cast_mul,ed.1,ed.2.1,ed.2.2];ring
    unfold Total
    rw [real_left x y z hx hy hz,two,add_add_add_comm (arch x z),add_add_add_comm
      (arch x z + twoF x z),← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro p hp
    obtain ⟨prime,p2⟩ := hs p hp
    let _ : Fact p.Prime := ⟨prime⟩
    simp only [dite_eq_left prime,oddF,Rat.cast_mul,ub_mul p2 (nz hx) (nz hy),vb_mul (nz hx) (nz hy)]
    ring
  have right (x y z : ℚ) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
      Total S x (y*z) = Total S x y + Total S x z := by
    rw [symm x,left y z x hy hz hx,symm y x,symm z x]
  exact reduce S _ left right (base S hs atMinus atTwo atOdd) a b ha hb sa sb
end E7

namespace E7
open Finset
open scoped Classical
theorem global_part (oLaw : OddLaw) (tLaw : TwoLaw) : GlobalLaw := by
  intro a b ha hb M S
  have hm : M ≠ 0 := by
    unfold M
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr ha)) a.den_ne_zero)
      (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hb))) b.den_ne_zero
  have hs (p : ℕ) (hp : p ∈ S) : p.Prime ∧ p ≠ 2 :=
    ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
  have mem (p : ℕ) (hp : p.Prime) (h : p ≠ 2) :
      p ∈ S ↔ ((p ∣ a.num.natAbs ∨ p ∣ a.den) ∨ p ∣ b.num.natAbs) ∨ p ∣ b.den := by
    simp only [S,mem_filter,Nat.mem_primeFactors,hp,hm,h,ne_eq,not_false_eq_true,and_true,true_and]
    simp only [M,hp.dvd_mul]
  have sa : Support S a := fun p hp h hdiv => (mem p hp h).mpr (.inl (.inl hdiv))
  have sb : Support S b := by
    intro p hp h hdiv
    exact (mem p hp h).mpr (hdiv.imp_left Or.inr)
  constructor
  · intro p inst hp hM
    have h := (mem p inst.out hp).not.mp (show p ∉ S from fun hs =>
      hM (Nat.dvd_of_mem_primeFactors (mem_filter.mp hs).1))
    simp only [not_or] at h
    obtain ⟨⟨⟨hna,hda⟩,hnb⟩,hdb⟩ := h
    change hsym p a b = 0
    rw [odd_eval oLaw p hp a b ha hb,oddF,outside p a ha hna hda,outside p b hb hnb hdb]
    simp
  · have E := total_zero tLaw S hs a b ha hb sa sb
    unfold Total at E
    rw [← two_eval tLaw a b ha hb,← sum_attach] at E
    refine Eq.trans ?_ E
    apply congrArg (fun v : ZMod 2 => arch a b + hsym 2 a b + v)
    apply sum_congr rfl
    intro p _
    obtain ⟨hp,h2⟩ := hs _ p.property
    let _ : Fact p.val.Prime := ⟨hp⟩
    change hsym p.val a b = _
    rw [odd_eval oLaw p.val h2 a b ha hb,dite_eq_left hp]
end E7

theorem Conjectures.Erdos.Ms24AllgenusPadicHilbertSymbolAndTateDuality : (letI := Classical.propDecidable;
(∀ (p : ℕ) [Fact (Nat.Prime p)], p ≠ 2 →
  let uBit : Padic p → ZMod 2 := fun a =>
    if IsSquare (a * (p : Padic p) ^ (-Padic.valuation a)) then 0 else 1
  let vBit : Padic p → ZMod 2 := fun a => (Padic.valuation a : ZMod 2)
  let eps : ZMod 2 := (((p - 1) / 2 : ℕ) : ZMod 2)
  (∀ u : PadicInt p, (p : PadicInt p) ∣ (u - 1) → IsSquare u) ∧
  (∀ u : (PadicInt p)ˣ, IsSquare (u.val : Padic p) ↔ IsSquare (PadicInt.toZMod u.val)) ∧
  (∀ a b : Padic p, a ≠ 0 → b ≠ 0 →
    uBit (a * b) = uBit a + uBit b ∧ vBit (a * b) = vBit a + vBit b) ∧
  (∀ a : Padic p, a ≠ 0 → (IsSquare a ↔ uBit a = 0 ∧ vBit a = 0)) ∧
  (∀ x : ZMod 2 × ZMod 2, ∃ a : Padic p, a ≠ 0 ∧ (uBit a, vBit a) = x) ∧
  (∀ a b : Padic p, a ≠ 0 → b ≠ 0 →
    (∃ x y z : Padic p, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ a * x ^ 2 + b * y ^ 2 = z ^ 2) ↔
      uBit a * vBit b + vBit a * uBit b + eps * vBit a * vBit b = 0)) ∧
(letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
 let u2 : Padic 2 → Padic 2 := fun a => a * (2 : Padic 2) ^ (-Padic.valuation a)
 let a2 : Padic 2 → ZMod 2 := fun a =>
   if IsSquare (u2 a) ∨ IsSquare ((5 : Padic 2) * u2 a) then 0 else 1
 let b2 : Padic 2 → ZMod 2 := fun a =>
   if IsSquare (u2 a) ∨ IsSquare (-(u2 a)) then 0 else 1
 let c2 : Padic 2 → ZMod 2 := fun a => (Padic.valuation a : ZMod 2)
 (∀ u : PadicInt 2, (8 : PadicInt 2) ∣ (u - 1) → IsSquare u) ∧
 (∀ a b : Padic 2, a ≠ 0 → b ≠ 0 →
   a2 (a * b) = a2 a + a2 b ∧ b2 (a * b) = b2 a + b2 b ∧ c2 (a * b) = c2 a + c2 b) ∧
 (∀ a : Padic 2, a ≠ 0 → (IsSquare a ↔ a2 a = 0 ∧ b2 a = 0 ∧ c2 a = 0)) ∧
 (∀ v : ZMod 2 × ZMod 2 × ZMod 2, ∃ a : Padic 2, a ≠ 0 ∧ (a2 a, b2 a, c2 a) = v) ∧
 (∀ a b : Padic 2, a ≠ 0 → b ≠ 0 →
   (∃ x y z : Padic 2, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ a * x ^ 2 + b * y ^ 2 = z ^ 2) ↔
     a2 a * a2 b + b2 a * c2 b + c2 a * b2 b = 0)) ∧
(let hilbReal : ℚ → ℚ → ZMod 2 := fun a b =>
   if ∃ x y z : ℝ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ (a : ℝ) * x ^ 2 + (b : ℝ) * y ^ 2 = z ^ 2
   then 0 else 1
 let hilbPadic : ∀ (p : ℕ) [Fact (Nat.Prime p)], ℚ → ℚ → ZMod 2 := fun p _ a b =>
   if ∃ x y z : Padic p, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
       (a : Padic p) * x ^ 2 + (b : Padic p) * y ^ 2 = z ^ 2
   then 0 else 1
 ∀ a b : ℚ, a ≠ 0 → b ≠ 0 →
   let M : ℕ := a.num.natAbs * a.den * b.num.natAbs * b.den
   let oddPrimes : Finset ℕ := (Nat.primeFactors M).filter (fun p => p ≠ 2)
   (∀ (p : ℕ) [Fact (Nat.Prime p)], p ≠ 2 → ¬ (p ∣ M) → @hilbPadic p _ a b = 0) ∧
   hilbReal a b + @hilbPadic 2 ⟨Nat.prime_two⟩ a b +
     oddPrimes.attach.sum (fun p =>
       @hilbPadic p.1 ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp p.2).1⟩ a b) = 0)) := by
  classical
  have main := E7.global_part E7.odd_part E7.two_part
  unfold E7.GlobalLaw at main
  refine ⟨?_,?_,?_⟩
  · have h := E7.odd_part
    dsimp only at h ⊢
    convert h using 1
    all_goals congr! 90
  · have h := E7.two_part
    dsimp only at h ⊢
    convert h using 1
    all_goals congr! 95
  · dsimp only at main ⊢
    convert main using 1
    all_goals congr! 100
