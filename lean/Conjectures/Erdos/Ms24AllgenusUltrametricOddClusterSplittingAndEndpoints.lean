import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring
import Mathlib.Order.Interval.Finset.Nat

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

namespace E12
open Finset
open scoped Classical
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]
def bVec (C : Finset α) (i : α) : ZMod 2 := if i ∈ C then 1 else 0
def U (bs : Finset (Finset α)) := Submodule.span (ZMod 2) {u | ∃ C ∈ bs, u = bVec C}
def hb (bs : Finset (Finset α)) : ℕ := ((insert Finset.univ bs).filter (fun C =>
  ∃ i ∈ C, ∀ C' ∈ bs, C' ⊂ C → i ∉ C')).card
def Lam (bs : Finset (Finset α)) : Prop :=
  ∀ C ∈ bs, ∀ D ∈ bs, C ⊆ D ∨ D ⊆ C ∨ Disjoint C D
def Inherit (bs : Finset (Finset α)) (f : Finset α → Prop) : Prop :=
  ∀ C ∈ bs, (∀ i ∈ C, ∃ C' ∈ bs, C' ⊂ C ∧ i ∈ C') →
    ∀ C' ∈ bs, C' ⊂ C → (¬ ∃ C'' ∈ bs, C' ⊂ C'' ∧ C'' ⊂ C) → (f C' ↔ f C)
variable {p : ℕ} [Fact p.Prime]
def balls (e : α → PadicInt p) := (univ : Finset (Finset α)).filter fun C =>
  2 ≤ C.card ∧ C.card < Fintype.card α ∧
    ∀ a ∈ C, ∀ b ∈ C, ∀ c, c ∉ C → a ≠ b →
      (e a - e c).valuation < (e a - e b).valuation
def depth (e : α → PadicInt p) (C : Finset α) : ℕ :=
  WithTop.untopD 0 (((Finset.product C C).filter (fun ab => ab.1 ≠ ab.2)).inf
    (fun ab => (PadicInt.valuation (e ab.1 - e ab.2) : WithTop ℕ)))
def pDepth (e : α → PadicInt p) (C : Finset α) : ℕ :=
  (Finset.product C (Finset.univ \ C)).sup (fun ac => PadicInt.valuation (e ac.1 - e ac.2))
def eLen (e : α → PadicInt p) (C : Finset α) := depth e C - pDepth e C
def B (u v : α → ZMod 2) : ZMod 2 := ∑ i, u i * v i
def V (α : Type) [Fintype α] : Submodule (ZMod 2) (α → ZMod 2) :=
  LinearMap.ker (Finset.univ.sum (fun i : α =>
    LinearMap.proj (R := ZMod 2) (φ := fun _ : α => ZMod 2) i))
def N₀ (e : α → PadicInt p) (x : α → ZMod 2) :=
  (balls e).sum (fun C => ((eLen e C : ZMod 2) * B (bVec C) x) • bVec C)
end
end E12

namespace E12
open scoped Classical
open E7

variable {p : ℕ} [Fact p.Prime]

theorem close_bits (hp : p ≠ 2) {a b : Padic p} (h : ‖a-b‖ < ‖b‖) :
    ub p a = ub p b ∧ vb p a = vb p b := by
  have hb : b ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg _) h)
  have ha : a ≠ 0 := norm_pos_iff.mp
    ((Padic.norm_eq_of_norm_sub_lt_right h).symm ▸ norm_pos_iff.mpr hb)
  have ht : ‖a/b‖ ≤ 1 := by
    rw [norm_div,Padic.norm_eq_of_norm_sub_lt_right h,div_self (norm_ne_zero_iff.mpr hb)]
  let t : PadicInt p := ⟨a/b,ht⟩
  have h1 : ‖t-1‖ < 1 := by
    rw [← PadicInt.norm_coe,PadicInt.coe_sub,PadicInt.coe_one]
    change ‖a/b - 1‖ < 1
    rw [div_sub_one hb,norm_div,div_lt_one (norm_pos_iff.mpr hb)]
    exact h
  have hs : IsSquare (a/b) :=
    (square_coe t).mpr (near_one hp t ((PadicInt.norm_lt_one_iff_dvd _).mp h1))
  obtain ⟨u,v⟩ := (odd_iff_square _).mp hs
  have hd := div_ne_zero ha hb
  have hu := ub_mul hp hd hb
  have hv := vb_mul hd hb
  rw [div_mul_cancel₀ _ hb,u,zero_add] at hu
  rw [div_mul_cancel₀ _ hb,v,zero_add] at hv
  exact ⟨hu,hv⟩

lemma norm_comp_int {a b : PadicInt p} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : b.valuation < a.valuation) : ‖(a : Padic p)‖ < ‖(b : Padic p)‖ := by
  rw [PadicInt.norm_coe,PadicInt.norm_coe,PadicInt.norm_eq_zpow_neg_valuation ha,
    PadicInt.norm_eq_zpow_neg_valuation hb,zpow_lt_zpow_iff_right₀,neg_lt_neg_iff, Nat.cast_lt]
  · exact h
  · exact_mod_cast (Fact.out : p.Prime).one_lt

theorem close_int (hp : p ≠ 2) {a b : PadicInt p} (hd : a ≠ b)
    (h : b.valuation < (a-b).valuation) (hb : b ≠ 0) :
    ub p a = ub p b ∧ vb p a = vb p b :=
  by
    apply close_bits hp
    rw [← PadicInt.coe_sub]
    exact norm_comp_int (sub_ne_zero.mpr hd) hb h

end E12

namespace E12.Part
open Finset
open scoped Classical
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]
abbrev F := ZMod 2
def VH (H : Finset α) := Submodule.span F {u | u ∈ V α ∧ ∀ i, i ∉ H → u i = 0}
def VF (H : Finset α) := Submodule.span F {u | u ∈ V α ∧ ∀ a ∈ H, ∀ b ∈ H, u a = u b}
def inside (H : Finset α) (u : α → F) (i : α) := if i ∈ H then u i + H.sum u else 0
def outside (H : Finset α) (u : α → F) (i : α) := if i ∈ H then H.sum u else u i

lemma twice : ∀ c : F, c+c=0 := by decide
lemma cancel : ∀ a b : F, a+b=0 → a=b := by decide
omit [Fintype α] [DecidableEq α] in
lemma odd_sum {H : Finset α} (ho : Odd H.card) (x : F) : (∑ _i ∈ H, x) = x := by
  rw [sum_const,nsmul_eq_mul]
  obtain ⟨k,hk⟩ := ho
  rw [hk,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,show (2:F)=0 by decide,
      zero_mul,zero_add,one_mul]

omit [DecidableEq α] in
lemma memV (u : α → F) : u ∈ V α ↔ ∑ i, u i = 0 := by
  simp only [V,LinearMap.mem_ker,LinearMap.sum_apply,LinearMap.proj_apply]

variable {H : Finset α} {u v : α → F}

omit [DecidableEq α] in
lemma memH : u ∈ VH H ↔ u ∈ V α ∧ ∀ i, i ∉ H → u i = 0 := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span h⟩
  unfold VH at h
  induction h using Submodule.span_induction with
  | mem _ h => exact h
  | zero => exact ⟨(V α).zero_mem,fun _ _ => rfl⟩
  | add x y _ _ hx hy =>
    exact ⟨(V α).add_mem hx.1 hy.1,fun i hi => by simp [hx.2 i hi,hy.2 i hi]⟩
  | smul a x _ hx => exact ⟨(V α).smul_mem _ hx.1, fun i hi => by simp [hx.2 i hi]⟩

omit [DecidableEq α] in
lemma memF : u ∈ VF H ↔ u ∈ V α ∧ ∀ a ∈ H, ∀ b ∈ H, u a = u b := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span h⟩
  unfold VF at h
  induction h using Submodule.span_induction with
  | mem _ h => exact h
  | zero => exact ⟨(V α).zero_mem,fun _ _ _ _ => rfl⟩
  | add x y _ _ hx hy =>
    exact ⟨(V α).add_mem hx.1 hy.1,fun i hi j hj => by simp [hx.2 i hi j hj,hy.2 i hi j hj]⟩
  | smul a x _ hx => exact ⟨(V α).smul_mem _ hx.1, fun i hi j hj => by simp [hx.2 i hi j hj]⟩

omit [Fintype α] in
lemma split_eq (H : Finset α) (u : α → F) : u = inside H u + outside H u := by
  funext i
  by_cases hi : i ∈ H <;> simp [inside,outside,hi,add_assoc,twice]

lemma inside_mem (ho : Odd H.card) (u : α → F) : inside H u ∈ VH H := by
  refine memH.mpr ⟨(memV _).mpr ?_,fun i hi => by simp [inside,hi]⟩
  rw [← sum_subset (subset_univ H) (fun i _ hi => by simp [inside,hi])]
  simp only [inside]
  rw [sum_congr rfl (g:=fun i => u i + H.sum u) (fun i hi => ite_eq_left hi),
    sum_add_distrib,odd_sum ho,twice]

lemma outside_mem (ho : Odd H.card) (hu : u ∈ V α) : outside H u ∈ VF H := by
  refine memF.mpr ⟨?_,fun i hi j hj => by simp [outside,hi,hj]⟩
  have eq : u - inside H u = outside H u := sub_eq_iff_eq_add'.mpr (split_eq _ _)
  exact eq ▸ (V α).sub_mem hu (memH.mp (inside_mem ho u)).1

omit [DecidableEq α] in
lemma sumH (hu : u ∈ VH H) : H.sum u = 0 := by
  rw [sum_subset (subset_univ H) (fun i _ hi => (memH.mp hu).2 i hi)]
  exact (memV _).mp (memH.mp hu).1

omit [DecidableEq α] in
lemma orth (hne : H.Nonempty) (hu : u ∈ VH H) (hv : v ∈ VF H) : B u v = 0 := by
  obtain ⟨i,hi⟩ := hne
  unfold B
  rw [← sum_subset (subset_univ H) (fun j _ hj => by rw [(memH.mp hu).2 j hj,zero_mul])]
  rw [sum_congr rfl (g:=fun j => u j * v i) (fun j hj => by rw [(memF.mp hv).2 j hj i hi]),
    ← sum_mul,sumH hu,zero_mul]

lemma inter (ho : Odd H.card) : VH H ⊓ VF H = ⊥ := by
  apply le_bot_iff.mp
  intro x hx
  change x = 0
  funext i
  by_cases hi : i ∈ H
  · have e := sumH hx.1
    rw [sum_congr rfl (g:=fun _ => x i) (fun j hj => (memF.mp hx.2).2 j hj i hi),
        odd_sum ho] at e
    exact e
  · exact (memH.mp hx.1).2 i hi

lemma sup (ho : Odd H.card) : VH H ⊔ VF H = V α := by
  refine le_antisymm (sup_le (fun _ h => (memH.mp h).1) (fun _ h => (memF.mp h).1)) ?_
  intro x hx
  exact Submodule.mem_sup.mpr ⟨_,inside_mem ho x,_,outside_mem ho hx,(split_eq H x).symm⟩

end
end E12.Part

namespace E12.Part
open Finset
open scoped Classical
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]

lemma vf_dim {H : Finset α} (ho : Odd H.card) :
    Module.finrank F (VF H) = Fintype.card α - H.card := by
  let C := univ \ H
  let f : VF H →ₗ[F] (↥C → F) :=
    { toFun := fun u i => u.val i.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have bij : Function.Bijective f := by
    constructor
    · apply (injective_iff_map_eq_zero f).mpr
      intro u hu
      have hm : u.val ∈ VH H := by
        refine memH.mpr ⟨(memF.mp u.property).1,?_⟩
        intro i hi
        exact congrFun hu ⟨i,mem_sdiff.mpr ⟨mem_univ _,hi⟩⟩
      have ht : u.val ∈ VH H ⊓ VF H := ⟨hm,u.property⟩
      rw [inter ho] at ht
      exact Subtype.ext ht
    · intro v
      let w : α → F := fun i => if h : i ∈ C then v ⟨i,h⟩ else 0
      let s := C.sum w
      let x : α → F := fun i => if i ∈ H then s else w i
      have hm : x ∈ VF H := by
        refine memF.mpr ⟨(memV _).mpr ?_,fun i hi j hj => by simp [x,hi,hj]⟩
        rw [← sum_sdiff (subset_univ H)]
        have ec : C.sum x = C.sum w := sum_congr rfl fun i hi => by
          simp [x,(mem_sdiff.mp hi).2]
        have eh : H.sum x = s := by
          rw [sum_congr rfl (g:= fun _ => s) (fun i hi => ite_eq_left hi),odd_sum ho]
        exact (congrArg₂ (· + ·) ec eh).trans (twice s)
      refine ⟨⟨x,hm⟩,?_⟩
      funext i
      change x i.val = v i
      simp [x,w,(mem_sdiff.mp i.property).2,i.property]
  have he := (LinearEquiv.ofBijective f bij).finrank_eq
  rw [Module.finrank_pi,Fintype.card_coe] at he
  simpa [C,card_sdiff_of_subset (subset_univ H)] using he

omit [DecidableEq α] in
lemma v_dim (ho : Odd (Fintype.card α)) : 1 + Module.finrank F (V α) = Fintype.card α := by
  let f : (α → F) →ₗ[F] F := univ.sum fun i : α => LinearMap.proj (R:=F) (φ:=fun _ : α => F) i
  have hs : Function.Surjective f := by
    intro x
    refine ⟨fun _ => x,?_⟩
    simp only [f, LinearMap.sum_apply, LinearMap.proj_apply]
    exact odd_sum (H:=univ) (by simpa) x
  have he := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,Module.finrank_self,Module.finrank_pi] at he
  exact he

lemma vh_dim (hα : Odd (Fintype.card α)) {H : Finset α} (ho : Odd H.card) :
    Module.finrank F (VH H) = H.card - 1 := by
  have eq := Submodule.finrank_sup_add_finrank_inf_eq (VH H) (VF H)
  rw [sup ho,inter ho,finrank_bot,add_zero,vf_dim ho] at eq
  have h := v_dim hα
  have hm : H.card ≤ Fintype.card α := card_le_univ H
  omega

end
end E12.Part

namespace E12.Part
open Finset E7
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {α : Type}
variable {f : Padic p → F} {r : α → Padic p} {D : Padic p}
def AddBit (f : Padic p → F) : Prop := f 1 = 0 ∧
  ∀ {a b : Padic p}, a ≠ 0 → b ≠ 0 → f (a*b) = f a + f b

lemma au (hp : p ≠ 2) : AddBit (ub p) :=
  ⟨((odd_iff_square _).mp IsSquare.one).1,fun ha hb => ub_mul hp ha hb⟩

lemma av : AddBit (vb p) :=
  ⟨((odd_iff_square _).mp IsSquare.one).2,fun ha hb => vb_mul ha hb⟩

lemma nzprod (S : Finset α) (hr : ∀ i, r i ≠ 0) : S.prod r ≠ 0 :=
  prod_ne_zero_iff.mpr (fun i _ => hr i)

lemma AddBit.prod (hf : AddBit f) (S : Finset α) (h : ∀ i ∈ S, r i ≠ 0) :
    f (S.prod r) = ∑ i ∈ S, f (r i) := by
  induction S using Finset.induction_on with
  | empty => simp [hf.1]
  | @insert i S hi ih =>
    have h' : ∀ j ∈ S, r j ≠ 0 := fun j hj => h j (mem_insert_of_mem hj)
    rw [prod_insert hi,sum_insert hi,hf.2 (h _ (mem_insert_self _ _)) (prod_ne_zero_iff.mpr h'),ih h']

lemma AddBit.sum (hf : AddBit f) (S : Finset α) (ho : Odd S.card) (hd : D ≠ 0)
    (hr : ∀ i, r i ≠ 0) :
    (∑ i ∈ S, f (D*r i)) = f D + f (S.prod r) := by
  rw [hf.prod S (fun i _ => hr i)]
  simp_rw [fun i => hf.2 hd (hr i)]
  rw [sum_add_distrib,odd_sum ho]

lemma root {a : Padic p} (ha : a ≠ 0) (hu : ub p a = 0) (hv : vb p a = 0) :
    ∃ y : Padic p, y ≠ 0 ∧ y^2 = a := by
  obtain ⟨x,hx⟩ := (odd_iff_square a).mpr ⟨hu,hv⟩
  exact ⟨x,fun h => ha (by rw [hx,h,zero_mul]),by rw [sq,← hx]⟩

variable [Fintype α]

lemma AddBit.total (hf : AddBit f) (ho : Odd (Fintype.card α)) (hd : D ≠ 0)
    (hr : ∀ i, r i ≠ 0) (hz : f (D * univ.prod r) = 0) :
    (fun i => f (D*r i)) ∈ V α := by
  rw [memV,hf.sum _ (by simpa) hd hr,← hf.2 hd (nzprod _ hr)]
  exact hz

variable [DecidableEq α] {H : Finset α}

lemma AddBit.inner (hf : AddBit f) (ho : Odd H.card) (hd : D ≠ 0)
    (hr : ∀ i, r i ≠ 0) (hz : f (D * univ.prod r) = 0)
    {t : α → Padic p} (ht : ∀ j, j ∉ H → t j ≠ 0)
    (he : ∀ j, j ∉ H → f (r j) = f (t j)) :
    let C := (univ \ H).prod t
    let w := fun i => f (D*r i)
    f (D*C*H.prod r) = 0 ∧
    (∀ i ∈ H, inside H w i = f (D*C*r i)) ∧
    (∀ i, i ∉ H → outside H w i = f (D*t i)) ∧
    (∀ i ∈ H, outside H w i = f C) := by
  intro C w
  have hn : C ≠ 0 := prod_ne_zero_iff.mpr fun i hi => ht i (mem_sdiff.mp hi).2
  have ht' : f ((univ \ H).prod r) = f C := by
    rw [hf.prod _ (fun i _ => hr i),hf.prod _ (fun i hi => ht i (mem_sdiff.mp hi).2)]
    exact sum_congr rfl fun i hi => he i (mem_sdiff.mp hi).2
  rw [← prod_sdiff (subset_univ H), ← mul_assoc, hf.2 (mul_ne_zero hd (nzprod _ hr)) (nzprod _ hr),
    hf.2 hd (nzprod _ hr), ht'] at hz
  have hw : H.sum w = f C := by
    rw [show H.sum w = _ from hf.sum H ho hd hr]
    apply cancel
    rw [add_right_comm]
    exact hz
  refine ⟨?_,?_,?_,?_⟩
  · rw [hf.2 (mul_ne_zero hd hn) (nzprod _ hr),hf.2 hd hn]; exact hz
  · intro i hi
    rw [inside,ite_eq_left hi,hw,show w i = _ from hf.2 hd (hr i),
      hf.2 (mul_ne_zero hd hn) (hr i),hf.2 hd hn,add_right_comm]
  · intro i hi
    rw [outside,ite_eq_right hi,show w i = _ from hf.2 hd (hr i),hf.2 hd (ht i hi),he i hi]
  · intro i hi
    rw [outside,ite_eq_left hi,hw]

lemma AddBit.outer (hf : AddBit f) (ho : Odd H.card) (hd : D ≠ 0)
    (hr : ∀ i, r i ≠ 0) (hz : f (D * univ.prod r) = 0)
    (j : α) (he : ∀ i ∈ H, f (r i) = f (r j)) :
    let w := fun i => f (D*r i)
    f (D*r j*(univ \ H).prod r) = 0 ∧ inside H w = 0 ∧
    (∀ i, i ∉ H → outside H w i = f (D*r i)) ∧
    (∀ i ∈ H, outside H w i = f (D*r j)) := by
  intro w
  have hs : f (H.prod r) = f (r j) := by
    rw [hf.prod _ (fun i _ => hr i),sum_congr rfl he,odd_sum ho]
  have hw : H.sum w = f (D*r j) := by
    rw [show H.sum w = _ from hf.sum H ho hd hr,hs,hf.2 hd (hr j)]
  refine ⟨?_,?_,?_,?_⟩
  · rw [← prod_sdiff (subset_univ H),mul_comm _ (H.prod r),← mul_assoc,
      hf.2 (mul_ne_zero hd (nzprod _ hr)) (nzprod _ hr),hf.2 hd (nzprod _ hr),hs] at hz
    rw [hf.2 (mul_ne_zero hd (hr j)) (nzprod _ hr),hf.2 hd (hr j)]
    exact hz
  · funext i
    by_cases hi : i ∈ H
    · rw [inside,ite_eq_left hi,hw,show w i = _ from hf.2 hd (hr i),hf.2 hd (hr j),he i hi,twice]
      rfl
    · rw [inside,ite_eq_right hi]; rfl
  · intro i hi
    exact ite_eq_right hi
  · intro i hi
    rw [outside,ite_eq_left hi,hw]

end E12.Part

namespace E12.Part
open E7 Finset
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {α : Type} [Fintype α] [DecidableEq α]

lemma split_point (hp : p ≠ 2) (hα : Odd (Fintype.card α)) (e : α → PadicInt p)
    (hinj : Function.Injective e) {H : Finset α} (ho : Odd H.card)
    (hc : ∀ a ∈ H, ∀ b ∈ H, ∀ c, c ∉ H → a ≠ b →
          PadicInt.valuation (e a - e c) < PadicInt.valuation (e a - e b))
    (j : α) (hj : j ∈ H) (D x y : Padic p) (hd : D ≠ 0) (hy : y ≠ 0)
    (he : y^2 = D * ∏ i : α, (x - (e i : Padic p))) :
    let r := fun i => x - (e i : Padic p)
    let t := fun i => (e j : Padic p) - (e i : Padic p)
    let C := (univ \ H).prod t
    let u := fun i => ub p (D*r i)
    let v := fun i => vb p (D*r i)
    u ∈ V α ∧ v ∈ V α ∧ inside H u ∈ VH H ∧ outside H u ∈ VF H ∧
    inside H v ∈ VH H ∧ outside H v ∈ VF H ∧
    u = inside H u + outside H u ∧ v = inside H v + outside H v ∧
    (((∃ y₁ : Padic p, y₁ ≠ 0 ∧ y₁^2 = D*C*H.prod r) ∧
      (∀ i ∈ H, inside H u i = ub p (D*C*r i) ∧ inside H v i = vb p (D*C*r i)) ∧
      (∀ i, i ∉ H → outside H u i = ub p (D*t i) ∧ outside H v i = vb p (D*t i)) ∧
      (∀ i ∈ H, outside H u i = ub p C ∧ outside H v i = vb p C)) ∨
     ((∃ y₂ : Padic p, y₂ ≠ 0 ∧ y₂^2 = D*r j*(univ \ H).prod r) ∧
      inside H u = 0 ∧ inside H v = 0 ∧
      (∀ i, i ∉ H → outside H u i = ub p (D*r i) ∧ outside H v i = vb p (D*r i)) ∧
      (∀ i ∈ H, outside H u i = ub p (D*r j) ∧ outside H v i = vb p (D*r j)))) := by
  intro r t C u v
  change y^2 = D * univ.prod r at he
  have hprod : D * univ.prod r ≠ 0 := he ▸ pow_ne_zero 2 hy
  have hr : ∀ i, r i ≠ 0 := fun i =>
    prod_ne_zero_iff.mp (right_ne_zero_of_mul hprod) i (mem_univ i)
  have hv : IsSquare (D * univ.prod r) := he ▸ IsSquare.sq _
  obtain ⟨hz,hz'⟩ := (odd_iff_square _).mp hv
  have vu : u ∈ V α := (au hp).total hα hd hr hz
  have vv : v ∈ V α := av.total hα hd hr hz'
  refine ⟨vu,vv,inside_mem ho _,outside_mem ho vu,inside_mem ho _,outside_mem ho vv,
    split_eq _ _,split_eq _ _,?_⟩
  have hne (i : α) (hi : i ∉ H) : e j - e i ≠ 0 := by
    exact sub_ne_zero.mpr (hinj.ne (fun h => hi (h ▸ hj)))
  by_cases h : ∀ i, i ∉ H → ‖r j‖ < ‖t i‖
  · left
    have ht : ∀ i, i ∉ H → t i ≠ 0 := fun i hi => PadicInt.coe_ne_zero.mpr (hne _ hi)
    have eq (i : α) (hi : i ∉ H) : ub p (r i) = ub p (t i) ∧ vb p (r i) = vb p (t i) := by
      apply close_bits hp
      rw [show r i - t i = r j by unfold r t; ring]
      exact h i hi
    obtain ⟨h1,h2,h3,h4⟩ := (au hp).inner ho hd hr hz ht (fun i hi => (eq i hi).1)
    obtain ⟨k1,k2,k3,k4⟩ := av.inner ho hd hr hz' ht (fun i hi => (eq i hi).2)
    have cn : C ≠ 0 := prod_ne_zero_iff.mpr fun i hi => ht i (mem_sdiff.mp hi).2
    exact ⟨root (mul_ne_zero (mul_ne_zero hd cn) (nzprod H hr)) h1 k1,
      fun i hi => ⟨h2 i hi,k2 i hi⟩,fun i hi => ⟨h3 i hi,k3 i hi⟩,fun i hi => ⟨h4 i hi,k4 i hi⟩⟩
  · right
    push Not at h
    obtain ⟨c,hc',hle⟩ := h
    have eq (i : α) (hi : i ∈ H) : ub p (r i) = ub p (r j) ∧ vb p (r i) = vb p (r j) := by
      by_cases hij : j = i
      · rw [hij]; exact ⟨rfl,rfl⟩
      apply close_bits hp
      rw [show r i - r j = t i by unfold r t; ring]
      apply lt_of_lt_of_le _ hle
      unfold t
      rw [← PadicInt.coe_sub,← PadicInt.coe_sub]
      exact norm_comp_int (sub_ne_zero.mpr (hinj.ne hij))
        (hne _ hc') (hc j hj i hi c hc' hij)
    obtain ⟨h1,h2,h3,h4⟩ := (au hp).outer ho hd hr hz j (fun i hi => (eq i hi).1)
    obtain ⟨k1,k2,k3,k4⟩ := av.outer ho hd hr hz' j (fun i hi => (eq i hi).2)
    exact ⟨root (mul_ne_zero (mul_ne_zero hd (hr j)) (nzprod _ hr)) h1 k1,h2,k2,
      fun i hi => ⟨h3 i hi,k3 i hi⟩,fun i hi => ⟨h4 i hi,k4 i hi⟩⟩

end E12.Part

namespace E12
open scoped Classical
open E12.Part

theorem first : ∀ (p : ℕ) [Fact (Nat.Prime p)], p ≠ 2 →
  ∀ (g : ℕ), 1 ≤ g →
    ∀ (e : Fin (2 * g + 1) → PadicInt p), Function.Injective e →
      let ep : Fin (2 * g + 1) → Padic p := fun i => (e i : Padic p)
      let uBit : Padic p → ZMod 2 := fun a =>
        if IsSquare (a * (p : Padic p) ^ (-Padic.valuation a)) then 0 else 1
      let vBit : Padic p → ZMod 2 := fun a => (Padic.valuation a : ZMod 2)
      let B : (Fin (2 * g + 1) → ZMod 2) → (Fin (2 * g + 1) → ZMod 2) → ZMod 2 :=
        fun u v => Finset.univ.sum (fun i => u i * v i)
      let V : Submodule (ZMod 2) (Fin (2 * g + 1) → ZMod 2) :=
        LinearMap.ker (Finset.univ.sum (fun i : Fin (2 * g + 1) =>
          LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin (2 * g + 1) => ZMod 2) i))
      (∀ (H : Finset (Fin (2 * g + 1))),
        3 ≤ H.card → Odd H.card → H.card < 2 * g + 1 →
        (∀ a ∈ H, ∀ b ∈ H, ∀ c, c ∉ H → a ≠ b →
          PadicInt.valuation (e a - e c) < PadicInt.valuation (e a - e b)) →
        let VH : Submodule (ZMod 2) (Fin (2 * g + 1) → ZMod 2) :=
          Submodule.span (ZMod 2) {u | u ∈ V ∧ ∀ i, i ∉ H → u i = 0}
        let VF : Submodule (ZMod 2) (Fin (2 * g + 1) → ZMod 2) :=
          Submodule.span (ZMod 2) {u | u ∈ V ∧ ∀ a ∈ H, ∀ b ∈ H, u a = u b}
        (∀ u ∈ VH, ∀ v ∈ VF, B u v = 0) ∧
        VH ⊓ VF = ⊥ ∧ VH ⊔ VF = V ∧
        Module.finrank (ZMod 2) VH = H.card - 1 ∧
        Module.finrank (ZMod 2) VF = 2 * g + 1 - H.card ∧
        ∀ (a₀ : Fin (2 * g + 1)), a₀ ∈ H →
          ∀ (D x y : Padic p), D ≠ 0 → y ≠ 0 →
            y ^ 2 = D * Finset.univ.prod (fun i => x - ep i) →
            let cH : Padic p := (Finset.univ \ H).prod (fun c => ep a₀ - ep c)
            let u : Fin (2 * g + 1) → ZMod 2 := fun i => uBit (D * (x - ep i))
            let v : Fin (2 * g + 1) → ZMod 2 := fun i => vBit (D * (x - ep i))
            let uH : Fin (2 * g + 1) → ZMod 2 := fun i => if i ∈ H then u i + H.sum u else 0
            let uF : Fin (2 * g + 1) → ZMod 2 := fun i => if i ∈ H then H.sum u else u i
            let vH : Fin (2 * g + 1) → ZMod 2 := fun i => if i ∈ H then v i + H.sum v else 0
            let vF : Fin (2 * g + 1) → ZMod 2 := fun i => if i ∈ H then H.sum v else v i
            u ∈ V ∧ v ∈ V ∧ uH ∈ VH ∧ uF ∈ VF ∧ vH ∈ VH ∧ vF ∈ VF ∧
            u = uH + uF ∧ v = vH + vF ∧
            (((∃ y₁ : Padic p, y₁ ≠ 0 ∧ y₁ ^ 2 = (D * cH) * H.prod (fun r => x - ep r)) ∧
              (∀ r ∈ H, uH r = uBit ((D * cH) * (x - ep r)) ∧ vH r = vBit ((D * cH) * (x - ep r))) ∧
              (∀ c, c ∉ H → uF c = uBit (D * (ep a₀ - ep c)) ∧ vF c = vBit (D * (ep a₀ - ep c))) ∧
              (∀ r ∈ H, uF r = uBit cH ∧ vF r = vBit cH)) ∨
             ((∃ y₂ : Padic p, y₂ ≠ 0 ∧
                y₂ ^ 2 = D * (x - ep a₀) * (Finset.univ \ H).prod (fun c => x - ep c)) ∧
              uH = 0 ∧ vH = 0 ∧
              (∀ c, c ∉ H → uF c = uBit (D * (x - ep c)) ∧ vF c = vBit (D * (x - ep c))) ∧
              (∀ r ∈ H, uF r = uBit (D * (x - ep a₀)) ∧ vF r = vBit (D * (x - ep a₀)))))) := by
  intro p inst hp g _hg e he ep uBit vBit B V H hH ho _hh hc VH VF
  have hα : Odd (Fintype.card (Fin (2*g+1))) := by
    rw [Fintype.card_fin]
    exact ⟨g,rfl⟩
  have hf := vf_dim ho
  rw [Fintype.card_fin] at hf
  refine ⟨fun _ hu _ hv => orth (Finset.card_pos.mp (by omega : 0 < H.card)) hu hv,
    inter ho,Part.sup ho,vh_dim hα ho,hf,?_⟩
  exact split_point hp hα e he ho hc

end E12

namespace E12.Tree
open Finset
open scoped Classical
noncomputable section
variable {ι : Type} [DecidableEq ι]
omit [DecidableEq ι] in
lemma nest {B : Finset (Finset ι)} (hl : Lam B) :
    ∀ C ∈ B, ∀ D ∈ B, ∀ i ∈ C, i ∈ D → C ⊆ D ∨ D ⊆ C := by
  intro C hc D hd i hi hj
  rcases hl C hc D hd with l|l|l
  · exact Or.inl l
  · exact Or.inr l
  exact (disjoint_left.mp l hi hj).elim
def Live (B : Finset (Finset ι)) (C : Finset ι) :=
  ∃ i ∈ C, ∀ D ∈ B, D ⊂ C → i ∉ D
def Child (B : Finset (Finset ι)) (C D : Finset ι) :=
  D ⊂ C ∧ ¬ ∃ E ∈ B, D ⊂ E ∧ E ⊂ C
def kids (B : Finset (Finset ι)) (C : Finset ι) := B.filter (Child B C)
def mark (C : Finset ι) (i : ι) : ZMod 2 := if i ∈ C then 1 else 0
def space (B : Finset (Finset ι)) : Submodule (ZMod 2) (ι → ZMod 2) :=
  Submodule.span (ZMod 2) {u | ∃ C ∈ B, u = mark C}

variable {B : Finset (Finset ι)} {C : Finset ι}
lemma covers (h : ¬ Live B C) : ∀ i ∈ C, ∃ D ∈ kids B C, i ∈ D := by
  intro i hi
  let T := B.filter (fun D => D ⊂ C ∧ i ∈ D)
  have hT : T.Nonempty := by
    by_contra ht
    exact h ⟨i,hi,fun D hd l e => ht ⟨D,mem_filter.mpr ⟨hd,l,e⟩⟩⟩
  obtain ⟨D,hD,maxD⟩ := exists_max_image T Finset.card hT
  obtain ⟨hb,hl,hm⟩ := mem_filter.mp hD
  refine ⟨D,mem_filter.mpr ⟨hb,hl,?_⟩,hm⟩
  rintro ⟨E,hE,e1,e2⟩
  exact (card_lt_card e1).not_ge (maxD E (mem_filter.mpr ⟨hE,e2,e1.1 hm⟩))

lemma split (hl : Lam B) (h : ¬ Live B C) :
    mark C = ∑ D ∈ kids B C, mark D := by
  ext i
  rw [Finset.sum_apply]
  by_cases hi : i ∈ C
  · obtain ⟨D,hD,hd⟩ := covers h i hi
    rw [sum_eq_single_of_mem D hD]
    · simp [mark,hi,hd]
    intro E hE ne
    have m : i ∉ E := by
      intro he
      obtain ⟨ed,es,el⟩ := mem_filter.mp hE
      obtain ⟨dd,ds,dl⟩ := mem_filter.mp hD
      rcases nest hl E ed D dd i he hd with u|u
      · exact el ⟨D,dd,⟨u,fun v => ne (Subset.antisymm u v)⟩,ds⟩
      exact dl ⟨E,ed,⟨u,fun v => ne (Subset.antisymm v u)⟩,es⟩
    exact ite_eq_right m
  rw [sum_eq_zero]
  · exact ite_eq_right hi
  intro D hd
  exact ite_eq_right (fun he => hi ((mem_filter.mp hd).2.1.1 he))

lemma independent (hl : Lam B) (T : Finset (Finset ι)) (hs : T ⊆ B) (ht : ∀ C ∈ T, Live B C) :
    LinearIndependent (ZMod 2) (fun C : T => mark C.val) := by
  apply Fintype.linearIndependent_iff.mpr
  intro f he i
  by_contra hi
  obtain ⟨D,hD,hm⟩ := exists_max_image (univ.filter (fun u => f u ≠ 0))
    (fun u => u.val.card) ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨x,hx,own⟩ := ht _ D.property
  have e := congrFun he x
  rw [Finset.sum_apply,sum_eq_single D] at e
  · exact (mem_filter.mp hD).2 (by simpa [mark,hx] using e)
  · intro E _ ne
    rw [Pi.smul_apply]
    by_cases hfe : f E = 0
    · rw [hfe,zero_smul]
    have out : x ∉ E.val := by
      intro hex
      rcases nest hl E.val (hs E.property) D.val (hs D.property) x hex hx with l|l
      · exact own E.val (hs E.property) ⟨l,fun m => ne (Subtype.ext (Subset.antisymm l m))⟩ hex
      exact ne (Subtype.ext (eq_of_subset_of_card_le l
        (hm E (mem_filter.mpr ⟨mem_univ _,hfe⟩))).symm)
    simp [mark,out]
  · intro hn
    exact False.elim (hn (mem_univ _))

def Stable (B T : Finset (Finset ι)) :=
  ∀ C ∈ T, ¬ Live B C → ∀ D ∈ kids B C, D ∈ T

lemma rank (hl : Lam B) (T : Finset (Finset ι)) (hs : T ⊆ B) (closed : Stable B T) :
    Module.finrank (ZMod 2) (space T) = (T.filter (Live B)).card := by
  let W := T.filter (Live B)
  let v := fun C : W => mark C.val
  let R := Submodule.span (ZMod 2) (Set.range v)
  have hv : LinearIndependent (ZMod 2) v :=
    independent hl W (fun _ h => hs (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2)
  have hmem : ∀ k : ℕ, ∀ C ∈ T, C.card = k → mark C ∈ R := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro C hC eq
      by_cases hc : Live B C
      · exact Submodule.subset_span ⟨⟨C,mem_filter.mpr ⟨hC,hc⟩⟩,rfl⟩
      rw [split hl hc]
      refine Submodule.sum_mem _ (fun D hd => ?_)
      exact ih D.card ((card_lt_card (mem_filter.mp hd).2.1).trans_eq eq) D (closed C hC hc D hd) rfl
  have he : space T = R := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨C,hC,rfl⟩
      exact hmem _ C hC rfl
    · apply Submodule.span_le.mpr
      rintro _ ⟨C,rfl⟩
      exact Submodule.subset_span ⟨C.val,(mem_filter.mp C.property).1,rfl⟩
  rw [he]
  exact (finrank_span_eq_card hv).trans (Fintype.card_coe W)
end
end E12.Tree
namespace E12
open Finset E12.Tree
open scoped Classical
variable {α : Type} [DecidableEq α] {bs : Finset (Finset α)} {C : Finset α}
omit [DecidableEq α] in
lemma dead (h : ∀ i ∈ C, ∃ D ∈ bs, D ⊂ C ∧ i ∈ D) : ¬ Live bs C := by
  rintro ⟨i,hi,h0⟩
  obtain ⟨D,hD,hl,hd⟩ := h i hi
  exact h0 D hD hl hd
theorem cover (h : ∀ i ∈ C, ∃ D ∈ bs, D ⊂ C ∧ i ∈ D) :
    ∀ i ∈ C, ∃ D ∈ bs, D ⊂ C ∧ (¬ ∃ E ∈ bs, D ⊂ E ∧ E ⊂ C) ∧ i ∈ D := by
  intro i hi
  obtain ⟨D,hD,hd⟩ := covers (dead h) i hi
  obtain ⟨hb,hl,hu⟩ := mem_filter.mp hD
  exact ⟨D,hb,hl,hu,hd⟩
theorem children_sum (lam : Lam bs) (h : ∀ i ∈ C, ∃ D ∈ bs, D ⊂ C ∧ i ∈ D) :
    bVec C = ∑ D ∈ kids bs C, bVec D :=
  Tree.split lam (dead h)
end E12

namespace E12
open Finset E12.Tree
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α]

private lemma mark_sum (C : Finset α) : ∑ i, mark C i = (C.card : ZMod 2) := by
  unfold mark
  rw [← sum_filter]
  simp

private lemma universe_live (bs : Finset (Finset α)) (odd : Odd (Fintype.card α))
    (lam : Lam bs) (ev : ∀ C ∈ bs, Even C.card) : Live bs univ := by
  by_contra hl
  have e := Tree.split lam hl
  have z : ∑ i, mark (univ : Finset α) i = (0 : ZMod 2) := by
    rw [e]
    simp_rw [Finset.sum_apply]
    rw [sum_comm]
    apply sum_eq_zero
    intro D hd
    rw [mark_sum]
    exact ZMod.natCast_eq_zero_iff_even.mpr (ev D (mem_filter.mp hd).1)
  rw [mark_sum,card_univ,ZMod.natCast_eq_zero_iff_even] at z
  rw [Nat.even_iff] at z
  obtain ⟨k,hk⟩ := odd
  omega

omit [Fintype α] in
private lemma val_all (bs : Finset (Finset α)) (lam : Lam bs) :
    Module.finrank (ZMod 2) (U bs) = (bs.filter (Live bs)).card :=
  Tree.rank lam bs (Subset.refl _) (fun _ _ _ _ hd => (mem_filter.mp hd).1)

theorem dims (bs : Finset (Finset α)) (odd : Odd (Fintype.card α))
    (lam : Lam bs) (ev : ∀ C ∈ bs, Even C.card)
    (proper : ∀ C ∈ bs, 2 ≤ C.card ∧ C.card < Fintype.card α) :
    Module.finrank (ZMod 2) (U bs) = hb bs - 1 := by
  have h : (univ : Finset α) ∉ bs := fun hu => by
    have := (proper _ hu).2
    rw [card_univ] at this
    exact lt_irrefl _ this
  rw [val_all bs lam]
  have he : hb bs = ((insert univ bs).filter (Live bs)).card := by
    unfold hb
    apply congrArg Finset.card
    ext C
    simp only [mem_filter,Live]
  rw [he]
  rw [filter_insert,ite_eq_left (universe_live bs odd lam ev),
    card_insert_of_notMem (fun hi => h (mem_filter.mp hi).1),Nat.add_sub_cancel]

omit [Fintype α] in
private lemma colour_rank (bs : Finset (Finset α)) (lam : Lam bs)
    (f : Finset α → Prop) [DecidablePred f] (h : Inherit bs f) :
    Module.finrank (ZMod 2) (U (bs.filter f)) = ((bs.filter (Live bs)).filter f).card := by
  rw [filter_comm]
  apply Tree.rank lam _ (filter_subset _ _)
  intro C hc hn D hd
  obtain ⟨hC,fc⟩ := mem_filter.mp hc
  obtain ⟨hD,lt,ne⟩ := mem_filter.mp hd
  refine mem_filter.mpr ⟨hD,(h C hC ?_ D hD lt ne).mpr fc⟩
  intro i hi
  obtain ⟨E,hE,ei⟩ := covers hn i hi
  exact ⟨E,(mem_filter.mp hE).1,(mem_filter.mp hE).2.1,ei⟩

theorem colsplit (bs : Finset (Finset α)) (_odd : Odd (Fintype.card α))
    (lam : Lam bs) (_ev : ∀ C ∈ bs, Even C.card)
    (_proper : ∀ C ∈ bs, 2 ≤ C.card ∧ C.card < Fintype.card α)
    (f : Finset α → Prop) [DecidablePred f] (h : Inherit bs f) :
    U (bs.filter (fun C => ¬ f C)) ⊓ U (bs.filter f) = ⊥ ∧
    U (bs.filter (fun C => ¬ f C)) ⊔ U (bs.filter f) = U bs := by
  have hn : Inherit bs (fun C => ¬ f C) :=
    fun C hC cov D hD lt ne => not_congr (h C hC cov D hD lt ne)
  have join : U (bs.filter (fun C => ¬ f C)) ⊔ U (bs.filter f) = U bs := by
    unfold U
    rw [← Submodule.span_union]
    congr 1
    ext u
    constructor
    · rintro (⟨C,hC,rfl⟩|⟨C,hC,rfl⟩) <;> exact ⟨C,(mem_filter.mp hC).1,rfl⟩
    · rintro ⟨C,hC,rfl⟩
      by_cases fc : f C
      · exact Or.inr ⟨C,mem_filter.mpr ⟨hC,fc⟩,rfl⟩
      exact Or.inl ⟨C,mem_filter.mpr ⟨hC,fc⟩,rfl⟩
  refine ⟨Submodule.finrank_eq_zero.mp ?_,join⟩
  have d := Submodule.finrank_sup_add_finrank_inf_eq (U (bs.filter (fun C => ¬ f C))) (U (bs.filter f))
  rw [join,val_all bs lam,colour_rank bs lam _ hn,colour_rank bs lam _ h] at d
  have := card_filter_add_card_filter_not (s:=bs.filter (Live bs)) f
  omega
end E12

namespace E12
open Finset
open scoped Classical
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]
variable {p : ℕ} [Fact p.Prime] {e : α → PadicInt p}
lemma dot_sw (x y : α → ZMod 2) : B x y = B y x :=
  sum_congr rfl (fun i _ => mul_comm _ _)
lemma dot_mark (C : Finset α) (x : α → ZMod 2) : B (bVec C) x = ∑ i ∈ C, x i := by
  simp [B,bVec,ite_mul,←sum_filter]
lemma dot_add (x y z : α → ZMod 2) : B x (y+z) = B x y + B x z := by
  simp [B,mul_add,sum_add_distrib]
lemma dot_decomp {ι : Type} (s : Finset ι) (u : ι → α → ZMod 2) (x : α → ZMod 2) :
    B (∑ i ∈ s, u i) x = ∑ i ∈ s, B (u i) x := by
  simp only [B,Finset.sum_apply,Finset.sum_mul]
  rw [sum_comm]
lemma dot_smul (r : ZMod 2) (x y : α → ZMod 2) : B (r • x) y = r * B x y := by
  simp [B,Finset.mul_sum,mul_assoc]
lemma zeroV (x : α → ZMod 2) : x ∈ V α ↔ ∑ i, x i = 0 := by
  simp only [V,LinearMap.mem_ker,LinearMap.sum_apply,LinearMap.proj_apply]
lemma twice0 : ∀ x : ZMod 2, x+x = 0 := by decide
lemma zEven {n : ℕ} (hn : Even n) : (n:ZMod 2) = 0 := ZMod.natCast_eq_zero_iff_even.mpr hn
lemma indicatorV {C : Finset α} (hc : Even C.card) : bVec C ∈ V α := by
  rw [zeroV]
  simpa [bVec,←sum_filter] using zEven hc
lemma perpendicular (bs : Finset (Finset α)) (hl : Lam bs)
    (he : ∀ C ∈ bs, Even C.card) :
    ∀ C ∈ bs, ∀ D ∈ bs, B (bVec C) (bVec D) = 0 := by
  intro C hc D hd
  rcases hl C hc D hd with l|l|l
  · rw [dot_mark, sum_congr (f:=bVec D) rfl (g:=fun _ => (1:ZMod 2)) (fun i hi => ite_eq_left (l hi))]
    simpa using zEven (he C hc)
  · rw [dot_sw, dot_mark, sum_congr (f:=bVec C) rfl (g:=fun _ => (1:ZMod 2)) (fun i hi => ite_eq_left (l hi))]
    simpa using zEven (he D hd)
  · rw [dot_mark]
    exact sum_eq_zero fun i hi => ite_eq_right (disjoint_left.mp l hi)

lemma symmetricN (e : α → PadicInt p) (x y : α → ZMod 2) :
    B (N₀ e x) y = B x (N₀ e y) := by
  rw [dot_sw x]
  simp only [N₀,dot_decomp,dot_smul]
  apply sum_congr rfl
  intro i _
  ring
lemma zeroN (hl : Lam (balls e)) (he : ∀ C ∈ balls e, Even C.card) (x : α → ZMod 2) :
    N₀ e (N₀ e x) = 0 := by
  unfold N₀
  apply sum_eq_zero
  intro C hC
  rw [dot_sw,dot_decomp]
  have h := perpendicular _ hl he
  simp only [dot_smul]
  have k : (∑ i ∈ balls e, ((eLen e i:ZMod 2)*B (bVec i) x)*B (bVec i) (bVec C)) = 0 := by
    exact sum_eq_zero fun i hi => by rw [h i hi C hC,mul_zero]
  rw [k,mul_zero,zero_smul]
lemma nInV (he : ∀ C ∈ balls e, Even C.card) (x : α → ZMod 2) : N₀ e x ∈ V α :=
  Submodule.sum_mem _ fun C hC => Submodule.smul_mem _ _ (indicatorV (he C hC))
lemma involution (hl : Lam (balls e)) (he : ∀ C ∈ balls e, Even C.card) (x : α → ZMod 2) :
    x + N₀ e x + N₀ e (x + N₀ e x) = x := by
  have a : N₀ e (x + N₀ e x) = N₀ e x + N₀ e (N₀ e x) := by
    simp only [N₀,dot_add,mul_add,add_smul,sum_add_distrib]
  rw [a,zeroN hl he,add_zero,add_assoc]
  have hh : N₀ e x + N₀ e x = 0 := by funext j;exact twice0 _
  rw [hh,add_zero]
end
end E12

namespace E12
open Finset
open scoped Classical
noncomputable section

variable {α : Type} [Fintype α] [DecidableEq α] {p : ℕ} [Fact p.Prime]
variable {e : α → PadicInt p} {i j : α} {k : ℕ} {C : Finset α}

theorem lam (e : α → PadicInt p) (_he : Function.Injective e) : Lam (balls e) := by
  intro C hC D hD
  by_cases h : C ⊆ D
  · exact Or.inl h
  by_cases g : D ⊆ C
  · exact Or.inr (Or.inl g)
  obtain ⟨b,hb,hbd⟩ := not_subset.mp h
  obtain ⟨c,hc,hcc⟩ := not_subset.mp g
  refine Or.inr (Or.inr (Finset.disjoint_left.mpr ?_))
  intro a ha ha'
  have e₁ := (mem_filter.mp hC).2.2.2 a ha b hb c hcc (by rintro rfl;exact hbd ha')
  have e₂ := (mem_filter.mp hD).2.2.2 a ha' c hc b hbd (by rintro rfl;exact hcc ha)
  exact (not_lt_of_ge e₁.le) e₂

def ballAt (e : α → PadicInt p) (i : α) (k : ℕ) : Finset α :=
  univ.filter (fun j => (p:PadicInt p)^k ∣ e i-e j)

omit [DecidableEq α] in
theorem mem_ballAt : j ∈ ballAt e i k ↔ (p:PadicInt p)^k ∣ e i-e j := by
  simp [ballAt]

omit [DecidableEq α] in
theorem center_mem (e : α → PadicInt p) (i : α) (k : ℕ) : i ∈ ballAt e i k :=
  mem_ballAt.mpr (by simp)

omit [DecidableEq α] in
theorem ballAt_val (he : Function.Injective e) (hij : i ≠ j) :
    j ∈ ballAt e i k ↔ k ≤ (e i-e j).valuation := by
  rw [mem_ballAt,←Ideal.mem_span_singleton,PadicInt.mem_span_pow_iff_le_valuation _
    (sub_ne_zero.mpr (he.ne hij))]

omit [DecidableEq α] in
theorem center_change {a b : α} (ha : a ∈ ballAt e i k) :
    b ∈ ballAt e a k ↔ b ∈ ballAt e i k := by
  rw [mem_ballAt] at ha
  rw [mem_ballAt,mem_ballAt]
  constructor
  · intro h
    simpa using dvd_add ha h
  · intro h
    simpa using dvd_sub h ha

omit [DecidableEq α] in
theorem ballAt_in (he : Function.Injective e) {a b : α}
    (ha : a ∈ ballAt e i k) (hb : b ∈ ballAt e i k) (hab : a ≠ b) :
    k ≤ (e a-e b).valuation :=
  (ballAt_val he hab).mp ((center_change ha).mpr hb)

omit [DecidableEq α] in
theorem ballAt_out (he : Function.Injective e) {a b : α}
    (ha : a ∈ ballAt e i k) (hb : b ∉ ballAt e i k) :
    (e a-e b).valuation < k :=
  lt_of_not_ge fun h => hb ((center_change ha).mp
    ((ballAt_val he (by rintro rfl; exact hb ha)).mpr h))

theorem ballAt_mem (he : Function.Injective e)
    (h0 : ∃ i j, i ≠ j ∧ (e i-e j).valuation = 0)
    (hk : 0 < k) (hcard : 2 ≤ (ballAt e i k).card) : ballAt e i k ∈ balls e := by
  refine mem_filter.mpr ⟨mem_univ _,hcard,?_,?_⟩
  · apply (Finset.card_lt_iff_ne_univ _).mpr
    obtain ⟨a,b,hab,heq⟩ := h0
    intro h
    have ha : a ∈ ballAt e i k := h.symm ▸ mem_univ a
    have hb : b ∈ ballAt e i k := h.symm ▸ mem_univ b
    exact hk.not_ge ((ballAt_in he ha hb hab).trans_eq heq)
  · intro a ha b hb c hc hab
    exact lt_of_lt_of_le (ballAt_out he ha hc) (ballAt_in he ha hb hab)

omit [Fintype α] in
theorem le_depth (hC : 2 ≤ C.card) : k ≤ depth e C ↔
    ∀ a ∈ C, ∀ b ∈ C, a ≠ b → k ≤ (e a - e b).valuation := by
  let S := (C ×ˢ C).filter (fun ab => ab.1 ≠ ab.2)
  let f (ab : α × α) : WithTop ℕ := (e ab.1 - e ab.2).valuation
  obtain ⟨a,b,ha,hb,hab⟩ := Finset.one_lt_card_iff.mp hC
  have hm : (a,b) ∈ S := mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,hab⟩
  have ht : S.inf f ≠ ⊤ :=
    (lt_of_le_of_lt (Finset.inf_le (f:=f) hm) (WithTop.coe_lt_top _)).ne
  change k ≤ (S.inf f).untopD 0 ↔ _
  rw [WithTop.le_untopD_iff (fun h => (ht h).elim),Finset.le_inf_iff]
  constructor
  · intro h x hx y hy hxy
    exact WithTop.coe_le_coe.mp (h (x,y) (mem_filter.mpr
      ⟨mem_product.mpr ⟨hx,hy⟩,hxy⟩))
  · intro h xy hx
    obtain ⟨w,hxy⟩ := mem_filter.mp hx
    exact WithTop.coe_le_coe.mpr (h _ (mem_product.mp w).1 _ (mem_product.mp w).2 hxy)

theorem pDepth_lt (hk : 0 < k) : pDepth e C < k ↔
    ∀ a ∈ C, ∀ b, b ∉ C → (e a - e b).valuation < k := by
  rw [pDepth,Finset.sup_lt_iff (show ⊥ < k from hk)]
  simp [Finset.mem_product]
  exact ⟨fun h a ha b hb => h a b ha hb,fun h a b ha hb => h a ha b hb⟩

theorem sep (hC : C ∈ balls e) : pDepth e C < depth e C := by
  obtain ⟨hsize,hproper,h⟩ := (mem_filter.mp hC).2
  have hn : C ≠ univ := (Finset.card_lt_iff_ne_univ _).mp hproper
  have ex : ∃ c, c ∉ C := by
    by_contra! h'
    exact hn (Finset.ext fun x => iff_of_true (h' x) (mem_univ x))
  apply (le_depth hsize).mpr
  intro b hb d hd hbd
  obtain ⟨z,hz⟩ := ex
  have hpos : 0 < (e b-e d).valuation :=
    Nat.zero_lt_of_lt (h b hb d hd z hz hbd)
  apply (pDepth_lt hpos).mpr
  intro a ha c hc
  by_cases hab : a=b
  · exact hab.symm ▸ h b hb d hd c hc hbd
  have habv := h a ha b hb c hc hab
  have hbcv := h b hb d hd c hc hbd
  have hnz : e b-e c ≠ 0 := by
    intro heq
    rw [sub_eq_zero.mp heq] at habv
    exact (lt_irrefl _) habv
  by_contra! hw
  have w : (p:PadicInt p)^(e b-e d).valuation ∣ e a-e b := by
    rw [←Ideal.mem_span_singleton,PadicInt.mem_span_pow_iff_le_valuation _
      (show e a - e b ≠ 0 by
        intro heq
        rw [heq,PadicInt.valuation_zero] at habv
        exact Nat.not_lt_zero _ habv)]
    exact hw.trans habv.le
  have w' : (p:PadicInt p)^(e b-e d).valuation ∣ e a-e c := by
    rw [←Ideal.mem_span_singleton,PadicInt.mem_span_pow_iff_le_valuation _
      (show e a - e c ≠ 0 by
        intro heq
        rw [heq,PadicInt.valuation_zero] at hw
        exact hpos.not_ge hw)]
    exact hw
  apply hbcv.not_ge
  rw [← PadicInt.mem_span_pow_iff_le_valuation _ hnz,Ideal.mem_span_singleton]
  simpa using dvd_sub w' w

theorem edge_iff (he : Function.Injective e) (hC : C ∈ balls e)
    (hi : i ∈ C) : k ∈ Ioc (pDepth e C) (depth e C) ↔ 0 < k ∧ ballAt e i k = C := by
  have hsize := (mem_filter.mp hC).2.1
  rw [mem_Ioc]
  constructor
  · rintro ⟨hk,hk'⟩
    have h0 := Nat.zero_lt_of_lt hk
    have hout := (pDepth_lt h0).mp hk
    have hin := (le_depth hsize).mp hk'
    refine ⟨h0,Finset.ext fun j => ?_⟩
    by_cases h : i=j
    · subst j; exact iff_of_true (center_mem _ _ _) hi
    rw [ballAt_val he h]
    exact ⟨fun hv => Classical.byContradiction fun hj => (hout i hi j hj).not_ge hv,fun hj => hin i hi j hj h⟩
  · rintro ⟨hk,rfl⟩
    exact ⟨(pDepth_lt hk).mpr (fun _ ha _ hb => ballAt_out he ha hb),
      (le_depth hsize).mpr (fun _ ha _ hb hab => ballAt_in he ha hb hab)⟩

theorem depth_min (he : Function.Injective e)
    (h0 : ∃ i j, i ≠ j ∧ (e i-e j).valuation = 0)
    (hij : i ≠ j) (t : ℕ) :
    min (e i-e j).valuation t = ∑ C ∈ balls e,
      if i ∈ C ∧ j ∈ C then min (depth e C) t - pDepth e C else 0 := by
  let s := Ioc 0 (min (e i-e j).valuation t)
  have h : (s : Set ℕ).MapsTo (ballAt e i) (balls e) := by
    intro k hk
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hk
    exact ballAt_mem he h0 hl (one_lt_card_iff.mpr ⟨i,j,center_mem _ _ _,
      (ballAt_val he hij).mpr (le_min_iff.mp hu).1,hij⟩)
  have hs : min (e i-e j).valuation t = s.card := by simp [s]
  rw [hs,card_eq_sum_card_fiberwise h]
  refine sum_congr rfl fun C hC => ?_
  by_cases hm : i ∈ C ∧ j ∈ C
  · rw [ite_eq_left hm]
    have hset : s.filter (fun k => ballAt e i k=C) =
        Ioc (pDepth e C) (min (depth e C) t) := by
      ext k
      simp only [s,mem_filter,mem_Ioc,le_min_iff]
      have a := edge_iff (k:=k) he hC hm.1
      rw [mem_Ioc] at a
      constructor
      · rintro ⟨⟨hk,_,ht⟩,heq⟩
        obtain ⟨h1,h2⟩ := a.mpr ⟨hk,heq⟩
        exact ⟨h1,h2,ht⟩
      · rintro ⟨hp,hd,ht⟩
        obtain ⟨hk,heq⟩ := a.mp ⟨hp,hd⟩
        exact ⟨⟨hk,(ballAt_val he hij).mp (heq.symm ▸ hm.2),ht⟩,heq⟩
    rw [hset,Nat.card_Ioc]
  · rw [ite_eq_right hm,card_eq_zero,Finset.eq_empty_iff_forall_notMem]
    intro k hk
    obtain ⟨hw,rfl⟩ := mem_filter.mp hk
    exact hm ⟨center_mem _ _ _,(ballAt_val he hij).mpr (le_min_iff.mp (mem_Ioc.mp hw).2).1⟩

theorem depth_sum (he : Function.Injective e)
    (h0 : ∃ i j, i ≠ j ∧ (e i-e j).valuation = 0)
    (hij : i ≠ j) : (e i-e j).valuation = ∑ C ∈ balls e,
      if i ∈ C ∧ j ∈ C then eLen e C else 0 := by
  have hd := depth_min he h0 hij (e i-e j).valuation
  rw [min_self] at hd
  refine hd.trans (sum_congr rfl fun C hC => ?_)
  split
  · next h =>
      have w := (le_depth (e:=e) (k:=depth e C) (mem_filter.mp hC).2.1).mp le_rfl
      rw [min_eq_left (w _ h.1 _ h.2 hij),eLen]
  · rfl

end
end E12

namespace E12
open Finset
open scoped Classical
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]
variable {p : ℕ} [Fact p.Prime] {e : α → PadicInt p}

def edgeColumn (e : α → PadicInt p) (j i : α) : ZMod 2 :=
  ∑ C ∈ balls e, ((eLen e C:ZMod 2) * bVec C j) * bVec C i

theorem edgeColumn_off (he : Function.Injective e)
    (h0 : ∃ i j, i ≠ j ∧ (e i-e j).valuation = 0) {j i : α} (hji : j ≠ i) :
    E7.vb p ((e j:Padic p) - e i) = edgeColumn e j i := by
  rw [E7.vb,← PadicInt.coe_sub,PadicInt.valuation_coe,Int.cast_natCast,
    depth_sum he h0 hji,Nat.cast_sum,edgeColumn]
  refine sum_congr rfl fun C _ => ?_
  by_cases h : j ∈ C <;> by_cases k : i ∈ C <;> simp [bVec,h,k]

theorem edgeColumn_sum (e : α → PadicInt p) (x : α → ZMod 2) :
    (∑ j, x j • edgeColumn e j) = N₀ e x := by
  funext i
  simp only [N₀,edgeColumn,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,B,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun C _ => sum_congr rfl fun j _ => by ring

theorem omit_sum {x : α → ZMod 2} (hx : x ∈ V α) (j : α) :
    (∑ i ∈ univ.erase j, x i) = x j := by
  have h := (sum_erase_add univ x (mem_univ j)).trans ((zeroV x).mp hx)
  exact add_right_cancel (h.trans (twice0 _).symm)

theorem edgeColumn_mem (ev : ∀ C ∈ balls e, Even C.card) (j : α) :
    edgeColumn e j ∈ V α := by
  rw [zeroV]
  unfold edgeColumn
  rw [sum_comm]
  refine sum_eq_zero fun C hC => ?_
  rw [←mul_sum,(zeroV _).mp (indicatorV (ev C hC)),mul_zero]

omit [Fintype α] in
theorem ep_prod_vb (s : Finset α) (f : α → Padic p) (h : ∀ i ∈ s, f i ≠ 0) :
    E7.vb p (∏ i ∈ s, f i) = ∑ i ∈ s, E7.vb p (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [E7.vb]
  | @insert i s hi ih =>
    have h' : ∀ k ∈ s, f k ≠ 0 := fun k hk => h k (mem_insert_of_mem hk)
    rw [prod_insert hi,sum_insert hi,E7.vb_mul (h i (mem_insert_self ..))
      (prod_ne_zero_iff.mpr h'),ih h']

omit [Fintype α] [DecidableEq α] in
lemma ep_ne (he : Function.Injective e) {j i : α} (h : j ≠ i) :
    (e j:Padic p) - e i ≠ 0 :=
  sub_ne_zero.mpr fun h' => h (he (PadicInt.coe_inj.mp h'))

def endVal (e : α → PadicInt p) (D : Padic p) (j i : α) : Padic p :=
  if i = j then ∏ k ∈ univ.erase j, ((e j:Padic p)-e k)
  else D*((e j:Padic p)-e i)

theorem endpoint_vb (he : Function.Injective e)
    (h0 : ∃ i j, i ≠ j ∧ (e i-e j).valuation = 0)
    (ev : ∀ C ∈ balls e, Even C.card) {D : Padic p} (hd : D ≠ 0)
    (ho : Odd D.valuation) (j i : α) :
    E7.vb p (endVal e D j i) = edgeColumn e j i + (if i=j then 0 else 1) := by
  by_cases hij : i=j
  · subst i
    rw [endVal,ite_eq_left rfl,ite_eq_left rfl,add_zero,
      ep_prod_vb _ _ (fun k hk => ep_ne he (mem_erase.mp hk).1.symm)]
    exact (sum_congr rfl (fun _ hk =>
      edgeColumn_off he h0 (mem_erase.mp hk).1.symm)).trans (omit_sum (edgeColumn_mem ev j) j)
  · rw [endVal,ite_eq_right hij,ite_eq_right hij,E7.vb_mul hd (ep_ne he (Ne.symm hij)),
      edgeColumn_off he h0 (Ne.symm hij),show E7.vb p D = 1 from ho.intCast_zmod_two,add_comm]

theorem endpoint_ub (hp : p ≠ 2) (he : Function.Injective e) {D : Padic p} (hd : D ≠ 0)
    (u : (PadicInt p)ˣ) (hu : ¬ IsSquare (PadicInt.toZMod u.val)) (j i : α) :
    E7.ub p (endVal e ((u.val:Padic p)*D) j i) =
    E7.ub p (endVal e D j i) + (if i=j then 0 else 1) := by
  by_cases hij : i=j
  · simp [endVal,hij]
  have hval := E7.val_zero_of_norm_one (show ‖(u.val:Padic p)‖ = 1 from PadicInt.norm_units u)
  have hu1 : E7.ub p u.val = 1 := by
    simp [E7.ub,hval,E7.unit_square hp u,hu]
  rw [endVal,endVal,ite_eq_right hij,ite_eq_right hij,ite_eq_right hij,mul_assoc,
    E7.ub_mul hp (PadicInt.coe_ne_zero.mpr u.ne_zero) (mul_ne_zero hd (ep_ne he (Ne.symm hij))),
    hu1,add_comm]

theorem endpoint_shift {x : α → ZMod 2} (hx : x ∈ V α) (A B : α → α → ZMod 2)
    (h : ∀ j i, A j i = B j i + (if i=j then 0 else 1)) :
    (∑ j, x j • A j) = (∑ j, x j • B j) + x := by
  funext i
  simp only [Finset.sum_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul,h,mul_add,sum_add_distrib]
  congr 1
  rw [← sum_erase_add _ _ (mem_univ i)]
  simp only [ite_true,mul_zero,add_zero]
  refine (sum_congr rfl fun j hj => ?_).trans (omit_sum hx i)
  rw [ite_eq_right (mem_erase.mp hj).1.symm,mul_one]

theorem oddEnd (hp : p ≠ 2) {g : ℕ} (_hg : 1 ≤ g) {e : Fin (2*g+1) → PadicInt p}
    (he : Function.Injective e) (h0 : ∃ i j, i ≠ j ∧ (e i-e j).valuation = 0)
    (ev : ∀ C ∈ balls e, Even C.card) :
    ∀ (D : Padic p), D ≠ 0 → Odd (Padic.valuation D) →
      let w := endVal e
      (∀ x ∈ V (Fin (2*g+1)), ∑ j, x j • (fun i => E7.vb p (w D j i)) = x + N₀ e x) ∧
      (∀ x ∈ V (Fin (2*g+1)), (x + N₀ e x) + N₀ e (x + N₀ e x) = x) ∧
      ∀ u₀ : (PadicInt p)ˣ, ¬ IsSquare (PadicInt.toZMod u₀.val) → ∀ x ∈ V (Fin (2*g+1)),
        (∑ j, x j • (fun i => E7.ub p (w ((u₀.val:Padic p)*D) j i))) =
          (∑ j, x j • (fun i => E7.ub p (w D j i))) + x := by
  intro D hd ho
  exact ⟨fun x hx => (endpoint_shift hx _ (edgeColumn e) (endpoint_vb he h0 ev hd ho)).trans
    (by rw [edgeColumn_sum,add_comm (N₀ e x) x]),fun x _ => involution (lam e he) ev x,
    fun u hu _ hx => endpoint_shift hx _ _ (endpoint_ub hp he hd u hu)⟩
end
end E12

namespace E12
open Finset
open scoped Classical
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α] {p : ℕ} [Fact p.Prime]
variable {e : α → PadicInt p}

theorem expandCap (he : Function.Injective e)
    (h0 : ∃ i j, i ≠ j ∧ (e i-e j).valuation = 0) (ev : ∀ C ∈ balls e, Even C.card)
    (z : α → ZMod 2) (hz : z ∈ V α) (a : α) (t : ℕ)
    (hmin : ∀ i, a ≠ i → z i = ((min (e a-e i).valuation t : ℕ):ZMod 2)) :
    z = ∑ C ∈ balls e, (if a ∈ C then ((min (depth e C) t - pDepth e C : ℕ) : ZMod 2) else 0) • bVec C := by
  let y : α → ZMod 2 := ∑ C ∈ balls e, (if a ∈ C then ((min (depth e C) t - pDepth e C : ℕ) : ZMod 2) else 0) • bVec C
  have hy : y ∈ V α :=
    Submodule.sum_mem _ fun C hc => Submodule.smul_mem _ _ (indicatorV (ev C hc))
  have g (i : α) (hi : i ≠ a) : z i = y i := by
    rw [hmin i hi.symm,depth_min he h0 hi.symm t,Nat.cast_sum]
    unfold y
    rw [Finset.sum_apply]
    refine sum_congr rfl fun C _ => ?_
    by_cases hw : a ∈ C <;> by_cases hk : i ∈ C <;> simp [bVec,hw,hk]
  change z = y
  funext i
  by_cases hi : i=a
  · subst i
    rw [←omit_sum hz a,←omit_sum hy a]
    exact sum_congr rfl fun i hi => g i (mem_erase.mp hi).1
  · exact g i hi
end
end E12

namespace E12
open Finset E7
open scoped Classical
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]
variable {p : ℕ} [Fact p.Prime]
def colAt (e : α → PadicInt p) (D : Padic p) (C : Finset α) (a : α) :=
  ub p (D * (univ \ C).prod (fun c => (e a:Padic p) - e c))
def isC1 (e : α → PadicInt p) (D : Padic p) (C : Finset α) := ∀ a ∈ C, colAt e D C a = 1

lemma uprod (hp : p ≠ 2) (s : Finset α) (f : α → Padic p) (hf : ∀ i ∈ s, f i ≠ 0) :
    ub p (∏ i ∈ s, f i) = ∑ i ∈ s, ub p (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [ub]
  | @insert a s h ih =>
    have ne := fun i hi => hf i (mem_insert_of_mem hi)
    rw [prod_insert h,sum_insert h,ub_mul hp (hf a (mem_insert_self _ _))
      (prod_ne_zero_iff.mpr ne),ih ne]
lemma diff_ne {e : α → PadicInt p} (he : Function.Injective e) {a b : α} (h : a ≠ b) :
    (e a:Padic p) - e b ≠ 0 :=
  sub_ne_zero.mpr (fun k => h (he (PadicInt.coe_inj.mp k)))
lemma colsum (hp : p ≠ 2) {e : α → PadicInt p} (he : Function.Injective e)
    {D : Padic p} (hd : D ≠ 0) {C : Finset α} {a : α} (ha : a ∈ C) :
    colAt e D C a = ub p D + ∑ i ∈ univ \ C, ub p ((e a:Padic p) - e i) := by
  have h (i) (hi : i ∈ univ \ C) : (e a:Padic p) - e i ≠ 0 :=
    diff_ne he (fun eq => (mem_sdiff.mp hi).2 (eq ▸ ha))
  rw [colAt,ub_mul hp hd (prod_ne_zero_iff.mpr h),uprod hp _ _ h]
end
end E12

namespace E12
open Finset E7
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {p : ℕ} [Fact p.Prime]

theorem col_eq (hp : p ≠ 2) {e : α → PadicInt p} (he : Function.Injective e)
    {D : Padic p} (hd : D ≠ 0) : ∀ C ∈ balls e, ∀ a ∈ C, ∀ b ∈ C,
    colAt e D C a = colAt e D C b := by
  intro C hC a ha b hb
  rw [colsum hp he hd ha,colsum hp he hd hb]
  congr 1
  refine sum_congr rfl (fun c hc => ?_)
  by_cases ab : b = a
  · rw [ab]
  have hn := (mem_sdiff.mp hc).2
  have bc : b ≠ c := by rintro rfl;exact hn hb
  have h := (mem_filter.mp hC).2.2.2 b hb a ha c hn ab
  have k := norm_comp_int (sub_ne_zero.mpr (he.ne ab)) (sub_ne_zero.mpr (he.ne bc)) h
  rw [PadicInt.coe_sub,PadicInt.coe_sub,norm_sub_rev] at k
  apply (close_bits hp _).1
  rwa [sub_sub_sub_cancel_right]

private lemma outer_const (hp : p ≠ 2) {e : α → PadicInt p} (he : Function.Injective e)
    {a : α} {C : Finset α} (hC : C ∈ balls e) (ha : a ∉ C) (ev : Even C.card) :
    ∑ c ∈ C, ub p ((e a : Padic p)-e c) = 0 := by
  obtain ⟨d,hd⟩ := card_pos.mp ((by decide : 0 < 2).trans_le (mem_filter.mp hC).2.1)
  have cons (c : α) (hc : c ∈ C) :
      ub p ((e a:Padic p)-e c) = ub p ((e a:Padic p)-e d) := by
    by_cases dc : d = c
    · rw [dc]
    have da : d ≠ a := by rintro rfl; exact ha hd
    have h := (mem_filter.mp hC).2.2.2 d hd c hc a ha dc
    have k := norm_comp_int (sub_ne_zero.mpr (he.ne dc)) (sub_ne_zero.mpr (he.ne da)) h
    rw [PadicInt.coe_sub,PadicInt.coe_sub] at k
    apply (close_bits hp _).1
    rw [sub_sub_sub_cancel_left,norm_sub_rev (e a:Padic p) (e d)]
    exact k
  calc
    _ = ∑ _ ∈ C, ub p ((e a:Padic p)-e d) := sum_congr rfl cons
    _ = 0 := by rw [sum_const,nsmul_eq_mul,zEven ev,zero_mul]

theorem col_child (hp : p ≠ 2) {e : α → PadicInt p} (he : Function.Injective e)
    {D : Padic p} (hd : D ≠ 0) (ev : ∀ C ∈ balls e, Even C.card) :
    ∀ C ∈ balls e, (∀ i ∈ C, ∃ C' ∈ balls e, C' ⊂ C ∧ i ∈ C') →
      ∀ C' ∈ balls e, C' ⊂ C → (¬ ∃ C'' ∈ balls e, C' ⊂ C'' ∧ C'' ⊂ C) →
        ∀ a ∈ C', colAt e D C' a = colAt e D C a := by
  intro C _ cov H hH hlt hmax a ha
  rw [colsum hp he hd ha,colsum hp he hd (hlt.1 ha)]
  let f := fun c => ub p ((e a:Padic p)-e c)
  have kid : H ∈ Tree.kids (balls e) C := mem_filter.mpr ⟨hH,hlt,hmax⟩
  have inside : (∑ i ∈ C, f i) = ∑ i ∈ H, f i := by
    rw [← dot_mark,children_sum (lam e he) cov,dot_decomp,sum_eq_single_of_mem H kid,dot_mark]
    intro J hJ hn
    obtain ⟨hj,js,jm⟩ := mem_filter.mp hJ
    have na : a ∉ J := by
      intro aj
      rcases Tree.nest (lam e he) J hj H hH a aj ha with sub|sub
      · exact jm ⟨H,hH,⟨sub,fun v => hn (Subset.antisymm sub v)⟩,hlt⟩
      exact hmax ⟨J,hj,⟨sub,fun v => hn (Subset.antisymm v sub)⟩,js⟩
    rw [dot_mark]
    exact outer_const hp he hj na (ev J hj)
  apply congrArg (ub p D + ·)
  change (∑ i ∈ univ \ H, f i) = ∑ i ∈ univ \ C, f i
  apply add_right_cancel (b:=∑ i ∈ H, f i)
  rw [sum_sdiff (subset_univ H),← inside,sum_sdiff (subset_univ C)]
end E12

namespace E12
open Finset
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {p : ℕ} [Fact p.Prime]
def Last (e : α → PadicInt p) : Prop :=
  ∀ D : Padic p, D ≠ 0 → Even D.valuation →
    ∀ x y : Padic p, y ≠ 0 → y ^ 2 = D * (∏ i, (x - (e i:Padic p))) →
    let u := fun i => E7.ub p (D * (x - (e i:Padic p)))
    let v := fun i => E7.vb p (D * (x - (e i:Padic p)))
    let Iz := (balls e).filter (fun C => ¬isC1 e D C)
    let Jz := (balls e).filter (isC1 e D)
    (∀ C ∈ Iz, B (bVec C) u = 0) ∧
      v - Jz.sum (fun C => ((eLen e C : ZMod 2) * B (bVec C) u) • bVec C) ∈ U Iz
end E12

namespace E12
open Finset E7
open scoped Classical
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α] {p : ℕ} [Fact p.Prime]
variable {e : α → PadicInt p} {x : Padic p}

lemma norm_lt_of_val {a b : Padic p} (ha : a ≠ 0) (hb : b ≠ 0) (h : b.valuation < a.valuation) :
    ‖a‖ < ‖b‖ := by
  rw [Padic.norm_eq_zpow_neg_valuation ha,Padic.norm_eq_zpow_neg_valuation hb,
    zpow_lt_zpow_iff_right₀,neg_lt_neg_iff]
  · exact h
  · exact_mod_cast (Fact.out : p.Prime).one_lt
lemma padic_diff (e : α → PadicInt p) (a b : α) :
    ((e a:Padic p)-e b).valuation = ((e a-e b).valuation:ℤ) := by
  rw [← PadicInt.coe_sub,PadicInt.valuation_coe]
def vv (e : α → PadicInt p) (x : Padic p) (i : α) := (x - (e i : Padic p)).valuation
def uu (e : α → PadicInt p) (D x : Padic p) (i : α) := ub p (D * (x - (e i : Padic p)))
def vvD (e : α → PadicInt p) (D x : Padic p) (i : α) := vb p (D * (x - (e i : Padic p)))

lemma near_min (he : Function.Injective e)
    (hx : ∀ i, x - (e i:Padic p) ≠ 0) {j : α} (hj : ∀ i, vv e x i ≤ vv e x j)
    {i : α} (hi : j ≠ i) :
    vv e x i = min ((e j - e i).valuation:ℤ) (vv e x j) := by
  have eq : (x - (e j:Padic p)) + ((e j:Padic p) - e i) = x - e i := sub_add_sub_cancel _ _ _
  have hn : x - (e j:Padic p) + ((e j:Padic p)-e i) ≠ 0 := eq.symm ▸ hx i
  have h := Padic.le_valuation_add hn
  rw [eq,padic_diff,min_comm] at h
  change min ((e j - e i).valuation:ℤ) (vv e x j) ≤ vv e x i at h
  apply le_antisymm _ h
  rcases le_or_gt (vv e x j) ((e j - e i).valuation:ℤ) with l|l
  · rw [min_eq_right l];exact hj i
  rw [min_eq_left l.le]
  have hnorm : ‖(x-(e i:Padic p))-((e j:Padic p)-e i)‖ < ‖(e j:Padic p)-e i‖ := by
    rw [sub_sub_sub_cancel_right]
    exact norm_lt_of_val (hx j) (diff_ne he hi) (by rwa [padic_diff])
  exact ((valuation_eq_of_norm_eq (hx i) (diff_ne he hi)
    (Padic.norm_eq_of_norm_sub_lt_right hnorm)).trans (padic_diff e j i)).le

lemma wall_hi (he : Function.Injective e) (hp : p ≠ 2)
    {D : Padic p} (hd : D ≠ 0) (hx : ∀ i, x - (e i:Padic p) ≠ 0)
    {C : Finset α} (hc : C ∈ balls e) (hev : Even C.card)
    (h : ∀ i ∈ C, vv e x i < (depth e C:ℤ)) : B (bVec C) (uu e D x) = 0 := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < C.card from lt_of_lt_of_le (by decide : 0 < 2) (mem_filter.mp hc).2.1)
  have eq (i) (hi : i ∈ C) : uu e D x i = uu e D x a := by
    by_cases ai : a = i
    · rw [ai]
    have d := (le_depth (e:=e) (k:=depth e C) (mem_filter.mp hc).2.1).mp le_rfl a ha i hi ai
    have hn : ‖(x-(e i:Padic p))-(x-(e a:Padic p))‖ < ‖x-(e a:Padic p)‖ := by
      rw [sub_sub_sub_cancel_left]
      apply norm_lt_of_val (diff_ne he ai) (hx a)
      rw [padic_diff]
      exact (h a ha).trans_le (by exact_mod_cast d)
    unfold uu
    rw [ub_mul hp hd (hx i),ub_mul hp hd (hx a),(close_bits hp hn).1]
  rw [dot_mark,sum_congr rfl eq,sum_const,nsmul_eq_mul,zEven hev,zero_mul]

lemma wall_lo (he : Function.Injective e) (hp : p ≠ 2) (hα : Odd (Fintype.card α))
    {D : Padic p} (hd : D ≠ 0) (hx : ∀ i, x - (e i:Padic p) ≠ 0)
    (hu : ∑ i, uu e D x i = 0)
    {C : Finset α} (hev : Even C.card) {j : α} (hj : j ∈ C)
    (h : (pDepth e C:ℤ) < vv e x j) : B (bVec C) (uu e D x) = colAt e D C j := by
  have l : pDepth e C < (vv e x j).toNat := by omega
  have eq (i) (hi : i ∈ univ \ C) :
      uu e D x i = ub p D + ub p ((e j:Padic p) - e i) := by
    have hi' := (mem_sdiff.mp hi).2
    have fi : j ≠ i := fun e => hi' (e ▸ hj)
    have b := (pDepth_lt (e:=e) (C:=C) (k:=(vv e x j).toNat) (by omega)).mp l j hj i hi'
    have hn : ‖(x-(e i:Padic p))-((e j:Padic p)-e i)‖ < ‖(e j:Padic p)-e i‖ := by
      rw [sub_sub_sub_cancel_right]
      apply norm_lt_of_val (hx j) (diff_ne he fi)
      rw [padic_diff]
      change _ < vv e x j
      omega
    rw [uu,ub_mul hp hd (hx i),(close_bits hp hn).1]
  have f : (∑ i ∈ C, uu e D x i) + (∑ i ∈ univ \ C, uu e D x i) = 0 :=
    by rw [add_comm,sum_sdiff (subset_univ C)];exact hu
  have od : Odd (univ \ C).card := by
    rw [card_sdiff_of_subset (subset_univ C),card_univ]
    have z := card_le_univ C
    obtain ⟨r,hr⟩ := hα
    obtain ⟨s,hs⟩ := hev
    exact ⟨r-s,by omega⟩
  have k : ((univ \ C).card:ZMod 2) = 1 := by
    obtain ⟨z,hz⟩ := od
    rw [hz];push_cast;rw [show (2:ZMod 2) = 0 by decide,zero_mul,zero_add]
  rw [dot_mark,(show ∀ x y : ZMod 2, x+y=0 → x=y by decide) _ _ f,
    sum_congr rfl eq, sum_add_distrib,sum_const,nsmul_eq_mul,k,one_mul,colsum hp he hd hj]
end
end E12

namespace E12
open Finset E7
open scoped Classical
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α] {p : ℕ} [Fact p.Prime]
variable {e : α → PadicInt p} {D x : Padic p}
def cap (e : α → PadicInt p) (x : Padic p) (j : α) (C : Finset α) : ZMod 2 :=
  if j ∈ C then ((min (depth e C) (vv e x j).toNat - pDepth e C : ℕ):ZMod 2) else 0
lemma edges (he : Function.Injective e) (hp : p ≠ 2) (hα : Odd (Fintype.card α))
    (hd : D ≠ 0) (hx : ∀ i, x - (e i:Padic p) ≠ 0) (hu : ∑ i, uu e D x i = 0)
    {j : α} (hj : ∀ i, vv e x i ≤ vv e x j)
    {C : Finset α} (hc : C ∈ balls e) (hev : Even C.card) :
    (¬isC1 e D C → B (bVec C) (uu e D x) = 0) ∧
    (isC1 e D C → cap e x j C = (eLen e C:ZMod 2) * B (bVec C) (uu e D x)) := by
  have stop (ht : vv e x j < (depth e C:ℤ)) : B (bVec C) (uu e D x) = 0 :=
    wall_hi he hp hd hx hc hev (fun i _ => (hj i).trans_lt ht)
  by_cases h : j ∈ C
  · by_cases pos : (pDepth e C:ℤ) < vv e x j
    · have wt := wall_lo he hp hα hd hx hu hev h pos
      constructor
      · intro hn
        rw [wt]
        rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) (colAt e D C j) with r|r
        · exact r
        exact False.elim (hn (fun a ha => (col_eq hp he hd C hc a ha j h).trans r))
      · intro yes
        have w := wt.trans (yes j h)
        have d : depth e C ≤ (vv e x j).toNat := by
          by_contra no
          exact zero_ne_one ((stop (by omega)).symm.trans w)
        rw [cap,ite_eq_left h,min_eq_left d,w,mul_one,eLen]
    · have d := sep hc
      have k := stop (by omega)
      rw [k,mul_zero]
      exact ⟨fun _ => rfl,fun _ => by
        rw [cap,ite_eq_left h,Nat.sub_eq_zero_of_le (show min (depth e C) (vv e x j).toNat ≤ pDepth e C by omega),Nat.cast_zero]⟩
  · have w : B (bVec C) (uu e D x) = 0 := by
      apply wall_hi he hp hd hx hc hev
      intro i hi
      have neq : j ≠ i := fun r => h (r.symm ▸ hi)
      rw [near_min he hx hj neq]
      apply lt_of_le_of_lt (min_le_left _ _)
      have v := (pDepth_lt (e:=e) (C:=C) (k:=depth e C)
        (Nat.zero_lt_of_lt (sep hc))).mp (sep hc) i hi j h
      have q := valuation_eq_of_norm_eq (diff_ne he neq) (diff_ne he neq.symm)
        (norm_sub_rev _ _)
      rw [padic_diff,padic_diff] at q
      rw [q]
      exact_mod_cast v
    rw [w,mul_zero,cap,ite_eq_right h]
    exact ⟨fun _ => rfl,fun _ => rfl⟩
end
end E12

namespace E12
open Finset
open scoped Classical
noncomputable section

theorem vexp {α : Type} [Fintype α] [DecidableEq α] {p : ℕ} [Fact p.Prime]
    {e : α → PadicInt p} (he : Function.Injective e)
    (h0 : ∃ i j, i ≠ j ∧ (e i-e j).valuation = 0)
    (ev : ∀ C ∈ balls e, Even C.card) (ho : Odd (Fintype.card α))
    {D x : Padic p} (hd : D ≠ 0) (heven : Even D.valuation)
    (hx : ∀ i, x-(e i:Padic p) ≠ 0) (hv : vvD e D x ∈ V α)
    {j : α} (hj : ∀ i, vv e x i ≤ vv e x j) :
    vvD e D x = ∑ C ∈ balls e, (if j ∈ C then
      ((min (depth e C) (vv e x j).toNat - pDepth e C : ℕ):ZMod 2) else 0) • bVec C := by
  have val (i : α) : vvD e D x i = (vv e x i:ZMod 2) := by
    rw [vvD,E7.vb_mul hd (hx i),(E7.vb_zero D).mpr heven,zero_add]
    rfl
  apply expandCap he h0 ev _ hv j (vv e x j).toNat
  intro i hi
  rcases le_or_gt 0 (vv e x j) with hp|hn
  · have h : vv e x i = ((min (e j-e i).valuation (vv e x j).toNat : ℕ):ℤ) := by
      rw [near_min he hx hj hi]
      omega
    rw [val,h,Int.cast_natCast]
  · have const (a : α) (_ : a ∈ univ) : vvD e D x a = (vv e x j:ZMod 2) := by
      rw [val]
      by_cases ha : j=a
      · rw [ha]
      rw [near_min he hx hj ha,min_eq_right (hn.le.trans (Int.natCast_nonneg _))]
    have h := (zeroV _).mp hv
    rw [sum_congr rfl const,sum_const,card_univ,nsmul_eq_mul,ho.natCast_zmod_two,one_mul] at h
    rw [const i (mem_univ _),h,show (vv e x j).toNat = 0 by omega,min_eq_right (Nat.zero_le _),Nat.cast_zero]

end
end E12

namespace E12
open Finset E7
open scoped Classical
theorem last {α : Type} [Fintype α] [DecidableEq α] {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {e : α → PadicInt p} (he : Function.Injective e)
    (h0 : ∃ i j, i ≠ j ∧ (e i-e j).valuation = 0)
    (ev : ∀ C ∈ balls e, Even C.card) (ho : Odd (Fintype.card α)) : Last e := by
  intro D hd heven x y hy hs u v Iz Jz
  have hn : D * (∏ i, (x - (e i:Padic p))) ≠ 0 := hs ▸ pow_ne_zero 2 hy
  have hx : ∀ i, x - (e i:Padic p) ≠ 0 :=
    fun i => prod_ne_zero_iff.mp (right_ne_zero_of_mul hn) i (mem_univ i)
  obtain ⟨a,b⟩ := (odd_iff_square _).mp (show IsSquare (D * (∏ i, (x - (e i:Padic p)))) by
    rw [← hs];exact IsSquare.sq _)
  have hu : u ∈ V α := (Part.au hp).total ho hd hx a
  have hv : v ∈ V α := Part.av.total ho hd hx b
  have non : (univ : Finset α).Nonempty := by obtain ⟨i,_⟩ := h0;exact ⟨i,mem_univ i⟩
  obtain ⟨j,_,hj'⟩ := exists_max_image univ (vv e x) non
  have hj := fun i => hj' i (mem_univ i)
  have info := fun C hC => edges he hp ho hd hx ((zeroV _).mp hu) hj (C:=C) hC (ev _ hC)
  constructor
  · intro C hC
    exact (info C (mem_filter.mp hC).1).1 (mem_filter.mp hC).2
  · let f := fun C => cap e x j C • bVec C
    have h : v = (∑ C ∈ Jz, f C) + ∑ C ∈ Iz, f C := by
      have eq := sum_filter_add_sum_filter_not (balls e) (isC1 e D) f
      exact (vexp he h0 ev ho hd heven hx hv hj).trans eq.symm
    have eq : (∑ C ∈ Jz, ((eLen e C:ZMod 2) * B (bVec C) u) • bVec C) = ∑ C ∈ Jz, f C := by
      refine sum_congr rfl fun C hC => ?_
      have hpc := (info C (mem_filter.mp hC).1).2 (mem_filter.mp hC).2
      exact congrArg (fun r : ZMod 2 => r • bVec C) hpc.symm
    rw [eq,h,add_sub_cancel_left]
    exact Submodule.sum_mem _ fun C hC => Submodule.smul_mem _ _ (Submodule.subset_span ⟨C,hC,rfl⟩)
end E12

namespace E12
open Finset
open scoped Classical

private lemma bsz {α : Type} [Fintype α] [DecidableEq α] {p : ℕ} [Fact p.Prime]
    (e : α → PadicInt p) : ∀ C ∈ balls e, 2 ≤ C.card ∧ C.card < Fintype.card α := by
  intro C hc
  obtain ⟨_,a,b,_⟩ := mem_filter.mp hc
  exact ⟨a,b⟩

theorem body {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {g : ℕ} (hg : 1 ≤ g)
    {e : Fin (2*g+1) → PadicInt p} (he : Function.Injective e)
    (h0 : ∃ i j, i ≠ j ∧ PadicInt.valuation (e i - e j) = 0)
    (ev : ∀ C ∈ balls e, Even C.card) (last : Last e) :
    (∀ C ∈ balls e, ∀ D ∈ balls e, B (bVec C) (bVec D) = 0) ∧
    (∀ x y, B (N₀ e x) y = B x (N₀ e y)) ∧
    (∀ x, N₀ e (N₀ e x) = 0) ∧
    (∀ x ∈ V (Fin (2*g+1)), N₀ e x ∈ V (Fin (2*g+1))) ∧
    Module.finrank (ZMod 2) (U (balls e)) = hb (balls e) - 1 ∧
    (∀ (D : Padic p), D ≠ 0 → Odd (Padic.valuation D) →
      let w := endVal e
      (∀ x ∈ V (Fin (2*g+1)), ∑ j, x j • (fun i => E7.vb p (w D j i)) = x + N₀ e x) ∧
      (∀ x ∈ V (Fin (2*g+1)), (x + N₀ e x) + N₀ e (x + N₀ e x) = x) ∧
      ∀ u₀ : (PadicInt p)ˣ, ¬ IsSquare (PadicInt.toZMod u₀.val) → ∀ x ∈ V (Fin (2*g+1)),
        (∑ j, x j • (fun i => E7.ub p (w ((u₀.val:Padic p)*D) j i))) =
          (∑ j, x j • (fun i => E7.ub p (w D j i))) + x) ∧
    (∀ (D : Padic p), D ≠ 0 → Even D.valuation →
      let Iz := (balls e).filter (fun C => ¬isC1 e D C)
      let Jz := (balls e).filter (isC1 e D)
      (∀ C ∈ balls e, ∀ a ∈ C, ∀ b ∈ C, colAt e D C a = colAt e D C b) ∧
      (∀ C ∈ balls e, (∀ i ∈ C, ∃ H ∈ balls e, H ⊂ C ∧ i ∈ H) →
        ∀ H ∈ balls e, H ⊂ C → (¬ ∃ J ∈ balls e, H ⊂ J ∧ J ⊂ C) →
          ∀ a ∈ H, colAt e D H a = colAt e D C a) ∧
      U Iz ⊓ U Jz = ⊥ ∧ U Iz ⊔ U Jz = U (balls e) ∧
      ∀ x y : Padic p, y ≠ 0 → y ^ 2 = D * (∏ i, (x - (e i:Padic p))) →
        let u := fun i => E7.ub p (D * (x - (e i:Padic p)))
        let v := fun i => E7.vb p (D * (x - (e i:Padic p)))
        (∀ C ∈ Iz, B (bVec C) u = 0) ∧
        v - Jz.sum (fun C => ((eLen e C : ZMod 2) * B (bVec C) u) • bVec C) ∈ U Iz) := by
  have odd : Odd (Fintype.card (Fin (2*g+1))) := by rw [Fintype.card_fin];exact ⟨g,rfl⟩
  have proper := bsz e
  have l := lam e he
  refine ⟨perpendicular _ l ev,symmetricN e,zeroN l ev,fun x _ => nInV ev x,
    dims _ odd l ev proper,oddEnd hp hg he h0 ev,?_⟩
  intro D hd hv Iz Jz
  have ce := col_eq hp he hd
  have cc := col_child hp he hd ev
  have inh : Inherit (balls e) (isC1 e D) := by
    intro C hC cov H hH lt mx
    have step := cc C hC cov H hH lt mx
    obtain ⟨b,hb⟩ := card_pos.mp ((by decide : 0 < 2).trans_le (proper _ hH).1)
    constructor
    · intro s a ha
      rw [ce C hC a ha b (lt.1 hb),← step b hb]
      exact s b hb
    · intro s a ha
      rw [step a ha]
      exact s a (lt.1 ha)
  obtain ⟨hI,hU⟩ := colsplit _ odd l ev proper _ inh
  exact ⟨ce,cc,hI,hU,last D hd hv⟩
end E12

namespace E12
open scoped Classical
set_option maxHeartbeats 4000000 in
theorem combined : (∀ (p : ℕ) [Fact (Nat.Prime p)], p ≠ 2 →
  ∀ (g : ℕ), 1 ≤ g →
    ∀ (e : Fin (2 * g + 1) → PadicInt p), Function.Injective e →
      let ep : Fin (2 * g + 1) → Padic p := fun i => (e i : Padic p)
      let uBit : Padic p → ZMod 2 := fun a =>
        if IsSquare (a * (p : Padic p) ^ (-Padic.valuation a)) then 0 else 1
      let vBit : Padic p → ZMod 2 := fun a => (Padic.valuation a : ZMod 2)
      let B : (Fin (2 * g + 1) → ZMod 2) → (Fin (2 * g + 1) → ZMod 2) → ZMod 2 :=
        fun u v => Finset.univ.sum (fun i => u i * v i)
      let V : Submodule (ZMod 2) (Fin (2 * g + 1) → ZMod 2) :=
        LinearMap.ker (Finset.univ.sum (fun i : Fin (2 * g + 1) =>
          LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin (2 * g + 1) => ZMod 2) i))
      (∀ (H : Finset (Fin (2 * g + 1))),
        3 ≤ H.card → Odd H.card → H.card < 2 * g + 1 →
        (∀ a ∈ H, ∀ b ∈ H, ∀ c, c ∉ H → a ≠ b →
          PadicInt.valuation (e a - e c) < PadicInt.valuation (e a - e b)) →
        let VH : Submodule (ZMod 2) (Fin (2 * g + 1) → ZMod 2) :=
          Submodule.span (ZMod 2) {u | u ∈ V ∧ ∀ i, i ∉ H → u i = 0}
        let VF : Submodule (ZMod 2) (Fin (2 * g + 1) → ZMod 2) :=
          Submodule.span (ZMod 2) {u | u ∈ V ∧ ∀ a ∈ H, ∀ b ∈ H, u a = u b}
        (∀ u ∈ VH, ∀ v ∈ VF, B u v = 0) ∧
        VH ⊓ VF = ⊥ ∧ VH ⊔ VF = V ∧
        Module.finrank (ZMod 2) VH = H.card - 1 ∧
        Module.finrank (ZMod 2) VF = 2 * g + 1 - H.card ∧
        ∀ (a₀ : Fin (2 * g + 1)), a₀ ∈ H →
          ∀ (D x y : Padic p), D ≠ 0 → y ≠ 0 →
            y ^ 2 = D * Finset.univ.prod (fun i => x - ep i) →
            let cH : Padic p := (Finset.univ \ H).prod (fun c => ep a₀ - ep c)
            let u : Fin (2 * g + 1) → ZMod 2 := fun i => uBit (D * (x - ep i))
            let v : Fin (2 * g + 1) → ZMod 2 := fun i => vBit (D * (x - ep i))
            let uH : Fin (2 * g + 1) → ZMod 2 := fun i => if i ∈ H then u i + H.sum u else 0
            let uF : Fin (2 * g + 1) → ZMod 2 := fun i => if i ∈ H then H.sum u else u i
            let vH : Fin (2 * g + 1) → ZMod 2 := fun i => if i ∈ H then v i + H.sum v else 0
            let vF : Fin (2 * g + 1) → ZMod 2 := fun i => if i ∈ H then H.sum v else v i
            u ∈ V ∧ v ∈ V ∧ uH ∈ VH ∧ uF ∈ VF ∧ vH ∈ VH ∧ vF ∈ VF ∧
            u = uH + uF ∧ v = vH + vF ∧
            (((∃ y₁ : Padic p, y₁ ≠ 0 ∧ y₁ ^ 2 = (D * cH) * H.prod (fun r => x - ep r)) ∧
              (∀ r ∈ H, uH r = uBit ((D * cH) * (x - ep r)) ∧ vH r = vBit ((D * cH) * (x - ep r))) ∧
              (∀ c, c ∉ H → uF c = uBit (D * (ep a₀ - ep c)) ∧ vF c = vBit (D * (ep a₀ - ep c))) ∧
              (∀ r ∈ H, uF r = uBit cH ∧ vF r = vBit cH)) ∨
             ((∃ y₂ : Padic p, y₂ ≠ 0 ∧
                y₂ ^ 2 = D * (x - ep a₀) * (Finset.univ \ H).prod (fun c => x - ep c)) ∧
              uH = 0 ∧ vH = 0 ∧
              (∀ c, c ∉ H → uF c = uBit (D * (x - ep c)) ∧ vF c = vBit (D * (x - ep c))) ∧
              (∀ r ∈ H, uF r = uBit (D * (x - ep a₀)) ∧ vF r = vBit (D * (x - ep a₀)))))) ∧
      ((∃ i j : Fin (2 * g + 1), i ≠ j ∧ PadicInt.valuation (e i - e j) = 0) →
        let balls : Finset (Finset (Fin (2 * g + 1))) := Finset.univ.filter (fun C =>
          2 ≤ C.card ∧ C.card < 2 * g + 1 ∧
          ∀ a ∈ C, ∀ b ∈ C, ∀ c, c ∉ C → a ≠ b →
            PadicInt.valuation (e a - e c) < PadicInt.valuation (e a - e b))
        (∀ C ∈ balls, Even C.card) →
        let depth : Finset (Fin (2 * g + 1)) → ℕ := fun C =>
          WithTop.untopD 0 (((Finset.product C C).filter (fun ab => ab.1 ≠ ab.2)).inf
            (fun ab => (PadicInt.valuation (e ab.1 - e ab.2) : WithTop ℕ)))
        let pDepth : Finset (Fin (2 * g + 1)) → ℕ := fun C =>
          (Finset.product C (Finset.univ \ C)).sup (fun ac => PadicInt.valuation (e ac.1 - e ac.2))
        let eLen : Finset (Fin (2 * g + 1)) → ℕ := fun C => depth C - pDepth C
        let bVec : Finset (Fin (2 * g + 1)) → (Fin (2 * g + 1) → ZMod 2) :=
          fun C i => if i ∈ C then 1 else 0
        let N₀ : (Fin (2 * g + 1) → ZMod 2) → (Fin (2 * g + 1) → ZMod 2) := fun x =>
          balls.sum (fun C => ((eLen C : ZMod 2) * B (bVec C) x) • bVec C)
        let U : Submodule (ZMod 2) (Fin (2 * g + 1) → ZMod 2) :=
          Submodule.span (ZMod 2) {u | ∃ C ∈ balls, u = bVec C}
        let hb : ℕ := ((insert Finset.univ balls).filter (fun C =>
          ∃ i ∈ C, ∀ C' ∈ balls, C' ⊂ C → i ∉ C')).card
        (∀ C₁ ∈ balls, ∀ C₂ ∈ balls, B (bVec C₁) (bVec C₂) = 0) ∧
        (∀ x y, B (N₀ x) y = B x (N₀ y)) ∧ (∀ x, N₀ (N₀ x) = 0) ∧
        (∀ x ∈ V, N₀ x ∈ V) ∧ Module.finrank (ZMod 2) U = hb - 1 ∧
        (∀ (D : Padic p), D ≠ 0 → Odd (Padic.valuation D) →
          let w : Padic p → Fin (2 * g + 1) → Fin (2 * g + 1) → Padic p := fun D' j i =>
            if i = j then (Finset.univ.erase j).prod (fun k => ep j - ep k) else D' * (ep j - ep i)
          (∀ x ∈ V, Finset.univ.sum (fun j => x j • (fun i => vBit (w D j i))) = x + N₀ x) ∧
          (∀ x ∈ V, (x + N₀ x) + N₀ (x + N₀ x) = x) ∧
          ∀ u₀ : (PadicInt p)ˣ, ¬ IsSquare (PadicInt.toZMod u₀.val) → ∀ x ∈ V,
            Finset.univ.sum (fun j => x j • (fun i => uBit (w ((u₀.val : Padic p) * D) j i))) =
              Finset.univ.sum (fun j => x j • (fun i => uBit (w D j i))) + x) ∧
        (∀ (D : Padic p), D ≠ 0 → Even (Padic.valuation D) →
          let colAt : Finset (Fin (2 * g + 1)) → Fin (2 * g + 1) → ZMod 2 := fun C a =>
            uBit (D * (Finset.univ \ C).prod (fun c => ep a - ep c))
          let isC1 : Finset (Fin (2 * g + 1)) → Prop := fun C => ∀ a ∈ C, colAt C a = 1
          let Iz := balls.filter (fun C => ¬ isC1 C)
          let Jz := balls.filter isC1
          let UI := Submodule.span (ZMod 2) {u | ∃ C ∈ Iz, u = bVec C}
          let UJ := Submodule.span (ZMod 2) {u | ∃ C ∈ Jz, u = bVec C}
          (∀ C ∈ balls, ∀ a ∈ C, ∀ b ∈ C, colAt C a = colAt C b) ∧
          (∀ C ∈ balls, (∀ i ∈ C, ∃ C' ∈ balls, C' ⊂ C ∧ i ∈ C') →
            ∀ C' ∈ balls, C' ⊂ C → (¬ ∃ C'' ∈ balls, C' ⊂ C'' ∧ C'' ⊂ C) →
              ∀ a ∈ C', colAt C' a = colAt C a) ∧
          UI ⊓ UJ = ⊥ ∧ UI ⊔ UJ = U ∧
          ∀ x y : Padic p, y ≠ 0 → y ^ 2 = D * Finset.univ.prod (fun i => x - ep i) →
            let u : Fin (2 * g + 1) → ZMod 2 := fun i => uBit (D * (x - ep i))
            let v : Fin (2 * g + 1) → ZMod 2 := fun i => vBit (D * (x - ep i))
            (∀ C ∈ Iz, B (bVec C) u = 0) ∧
            v - Jz.sum (fun C => ((eLen C : ZMod 2) * B (bVec C) u) • bVec C) ∈ UI))) := by
  intro p inst hp g hg e he ep u v b W
  refine ⟨first p hp g hg e he,?_⟩
  intro h0 bs ev
  have same : bs = balls e := by
    ext C
    unfold bs balls
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Fintype.card_fin]
  rw [same] at ev ⊢
  have odd : Odd (Fintype.card (Fin (2*g+1))) := by simp
  have d := body hp hg he h0 ev (last hp he h0 ev odd)
  dsimp only [ep,u,v,b,W] at *
  unfold N₀ hb U endVal isC1 colAt B V eLen depth pDepth bVec E7.ub E7.vb at d
  dsimp only at d
  convert d using 1
  all_goals congr! 140
  all_goals first | rfl | exact Subsingleton.elim _ _

set_option maxHeartbeats 5000000 in
theorem combinedStd : (letI := Classical.propDecidable;
∀ (p : ℕ) [Fact (Nat.Prime p)], p ≠ 2 →
  ∀ (g : ℕ), 1 ≤ g →
    ∀ (e : Fin (2 * g + 1) → PadicInt p), Function.Injective e →
      let ep : Fin (2 * g + 1) → Padic p := fun i => (e i : Padic p)
      let uBit : Padic p → ZMod 2 := fun a =>
        if IsSquare (a * (p : Padic p) ^ (-Padic.valuation a)) then 0 else 1
      let vBit : Padic p → ZMod 2 := fun a => (Padic.valuation a : ZMod 2)
      let B : (Fin (2 * g + 1) → ZMod 2) → (Fin (2 * g + 1) → ZMod 2) → ZMod 2 :=
        fun u v => Finset.univ.sum (fun i => u i * v i)
      let V : Submodule (ZMod 2) (Fin (2 * g + 1) → ZMod 2) :=
        LinearMap.ker (Finset.univ.sum (fun i : Fin (2 * g + 1) =>
          LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin (2 * g + 1) => ZMod 2) i))
      (∀ (H : Finset (Fin (2 * g + 1))),
        3 ≤ H.card → Odd H.card → H.card < 2 * g + 1 →
        (∀ a ∈ H, ∀ b ∈ H, ∀ c, c ∉ H → a ≠ b →
          PadicInt.valuation (e a - e c) < PadicInt.valuation (e a - e b)) →
        let VH : Submodule (ZMod 2) (Fin (2 * g + 1) → ZMod 2) :=
          Submodule.span (ZMod 2) {u | u ∈ V ∧ ∀ i, i ∉ H → u i = 0}
        let VF : Submodule (ZMod 2) (Fin (2 * g + 1) → ZMod 2) :=
          Submodule.span (ZMod 2) {u | u ∈ V ∧ ∀ a ∈ H, ∀ b ∈ H, u a = u b}
        (∀ u ∈ VH, ∀ v ∈ VF, B u v = 0) ∧
        VH ⊓ VF = ⊥ ∧ VH ⊔ VF = V ∧
        Module.finrank (ZMod 2) VH = H.card - 1 ∧
        Module.finrank (ZMod 2) VF = 2 * g + 1 - H.card ∧
        ∀ (a₀ : Fin (2 * g + 1)), a₀ ∈ H →
          ∀ (D x y : Padic p), D ≠ 0 → y ≠ 0 →
            y ^ 2 = D * Finset.univ.prod (fun i => x - ep i) →
            let cH : Padic p := (Finset.univ \ H).prod (fun c => ep a₀ - ep c)
            let u : Fin (2 * g + 1) → ZMod 2 := fun i => uBit (D * (x - ep i))
            let v : Fin (2 * g + 1) → ZMod 2 := fun i => vBit (D * (x - ep i))
            let uH : Fin (2 * g + 1) → ZMod 2 := fun i => if i ∈ H then u i + H.sum u else 0
            let uF : Fin (2 * g + 1) → ZMod 2 := fun i => if i ∈ H then H.sum u else u i
            let vH : Fin (2 * g + 1) → ZMod 2 := fun i => if i ∈ H then v i + H.sum v else 0
            let vF : Fin (2 * g + 1) → ZMod 2 := fun i => if i ∈ H then H.sum v else v i
            u ∈ V ∧ v ∈ V ∧ uH ∈ VH ∧ uF ∈ VF ∧ vH ∈ VH ∧ vF ∈ VF ∧
            u = uH + uF ∧ v = vH + vF ∧
            (((∃ y₁ : Padic p, y₁ ≠ 0 ∧ y₁ ^ 2 = (D * cH) * H.prod (fun r => x - ep r)) ∧
              (∀ r ∈ H, uH r = uBit ((D * cH) * (x - ep r)) ∧ vH r = vBit ((D * cH) * (x - ep r))) ∧
              (∀ c, c ∉ H → uF c = uBit (D * (ep a₀ - ep c)) ∧ vF c = vBit (D * (ep a₀ - ep c))) ∧
              (∀ r ∈ H, uF r = uBit cH ∧ vF r = vBit cH)) ∨
             ((∃ y₂ : Padic p, y₂ ≠ 0 ∧
                y₂ ^ 2 = D * (x - ep a₀) * (Finset.univ \ H).prod (fun c => x - ep c)) ∧
              uH = 0 ∧ vH = 0 ∧
              (∀ c, c ∉ H → uF c = uBit (D * (x - ep c)) ∧ vF c = vBit (D * (x - ep c))) ∧
              (∀ r ∈ H, uF r = uBit (D * (x - ep a₀)) ∧ vF r = vBit (D * (x - ep a₀)))))) ∧
      ((∃ i j : Fin (2 * g + 1), i ≠ j ∧ PadicInt.valuation (e i - e j) = 0) →
        let balls : Finset (Finset (Fin (2 * g + 1))) := Finset.univ.filter (fun C =>
          2 ≤ C.card ∧ C.card < 2 * g + 1 ∧
          ∀ a ∈ C, ∀ b ∈ C, ∀ c, c ∉ C → a ≠ b →
            PadicInt.valuation (e a - e c) < PadicInt.valuation (e a - e b))
        (∀ C ∈ balls, Even C.card) →
        let depth : Finset (Fin (2 * g + 1)) → ℕ := fun C =>
          WithTop.untopD 0 (((Finset.product C C).filter (fun ab => ab.1 ≠ ab.2)).inf
            (fun ab => (PadicInt.valuation (e ab.1 - e ab.2) : WithTop ℕ)))
        let pDepth : Finset (Fin (2 * g + 1)) → ℕ := fun C =>
          (Finset.product C (Finset.univ \ C)).sup (fun ac => PadicInt.valuation (e ac.1 - e ac.2))
        let eLen : Finset (Fin (2 * g + 1)) → ℕ := fun C => depth C - pDepth C
        let bVec : Finset (Fin (2 * g + 1)) → (Fin (2 * g + 1) → ZMod 2) :=
          fun C i => if i ∈ C then 1 else 0
        let N₀ : (Fin (2 * g + 1) → ZMod 2) → (Fin (2 * g + 1) → ZMod 2) := fun x =>
          balls.sum (fun C => ((eLen C : ZMod 2) * B (bVec C) x) • bVec C)
        let U : Submodule (ZMod 2) (Fin (2 * g + 1) → ZMod 2) :=
          Submodule.span (ZMod 2) {u | ∃ C ∈ balls, u = bVec C}
        let hb : ℕ := ((insert Finset.univ balls).filter (fun C =>
          ∃ i ∈ C, ∀ C' ∈ balls, C' ⊂ C → i ∉ C')).card
        (∀ C₁ ∈ balls, ∀ C₂ ∈ balls, B (bVec C₁) (bVec C₂) = 0) ∧
        (∀ x y, B (N₀ x) y = B x (N₀ y)) ∧ (∀ x, N₀ (N₀ x) = 0) ∧
        (∀ x ∈ V, N₀ x ∈ V) ∧ Module.finrank (ZMod 2) U = hb - 1 ∧
        (∀ (D : Padic p), D ≠ 0 → Odd (Padic.valuation D) →
          let w : Padic p → Fin (2 * g + 1) → Fin (2 * g + 1) → Padic p := fun D' j i =>
            if i = j then (Finset.univ.erase j).prod (fun k => ep j - ep k) else D' * (ep j - ep i)
          (∀ x ∈ V, Finset.univ.sum (fun j => x j • (fun i => vBit (w D j i))) = x + N₀ x) ∧
          (∀ x ∈ V, (x + N₀ x) + N₀ (x + N₀ x) = x) ∧
          ∀ u₀ : (PadicInt p)ˣ, ¬ IsSquare (PadicInt.toZMod u₀.val) → ∀ x ∈ V,
            Finset.univ.sum (fun j => x j • (fun i => uBit (w ((u₀.val : Padic p) * D) j i))) =
              Finset.univ.sum (fun j => x j • (fun i => uBit (w D j i))) + x) ∧
        (∀ (D : Padic p), D ≠ 0 → Even (Padic.valuation D) →
          let colAt : Finset (Fin (2 * g + 1)) → Fin (2 * g + 1) → ZMod 2 := fun C a =>
            uBit (D * (Finset.univ \ C).prod (fun c => ep a - ep c))
          let isC1 : Finset (Fin (2 * g + 1)) → Prop := fun C => ∀ a ∈ C, colAt C a = 1
          let Iz := balls.filter (fun C => ¬ isC1 C)
          let Jz := balls.filter isC1
          let UI := Submodule.span (ZMod 2) {u | ∃ C ∈ Iz, u = bVec C}
          let UJ := Submodule.span (ZMod 2) {u | ∃ C ∈ Jz, u = bVec C}
          (∀ C ∈ balls, ∀ a ∈ C, ∀ b ∈ C, colAt C a = colAt C b) ∧
          (∀ C ∈ balls, (∀ i ∈ C, ∃ C' ∈ balls, C' ⊂ C ∧ i ∈ C') →
            ∀ C' ∈ balls, C' ⊂ C → (¬ ∃ C'' ∈ balls, C' ⊂ C'' ∧ C'' ⊂ C) →
              ∀ a ∈ C', colAt C' a = colAt C a) ∧
          UI ⊓ UJ = ⊥ ∧ UI ⊔ UJ = U ∧
          ∀ x y : Padic p, y ≠ 0 → y ^ 2 = D * Finset.univ.prod (fun i => x - ep i) →
            let u : Fin (2 * g + 1) → ZMod 2 := fun i => uBit (D * (x - ep i))
            let v : Fin (2 * g + 1) → ZMod 2 := fun i => vBit (D * (x - ep i))
            (∀ C ∈ Iz, B (bVec C) u = 0) ∧
            v - Jz.sum (fun C => ((eLen C : ZMod 2) * B (bVec C) u) • bVec C) ∈ UI))) := by
  have t := combined
  dsimp only at t ⊢
  convert t using 1
  all_goals congr! 120
end E12

theorem Conjectures.Erdos.Ms24AllgenusUltrametricOddClusterSplittingAndEndpoints : (letI := Classical.propDecidable;
∀ (p : ℕ) [Fact (Nat.Prime p)], p ≠ 2 →
  ∀ (g : ℕ), 1 ≤ g →
    ∀ (e : Fin (2 * g + 1) → PadicInt p), Function.Injective e →
      let ep : Fin (2 * g + 1) → Padic p := fun i => (e i : Padic p)
      let uBit : Padic p → ZMod 2 := fun a =>
        if IsSquare (a * (p : Padic p) ^ (-Padic.valuation a)) then 0 else 1
      let vBit : Padic p → ZMod 2 := fun a => (Padic.valuation a : ZMod 2)
      let B : (Fin (2 * g + 1) → ZMod 2) → (Fin (2 * g + 1) → ZMod 2) → ZMod 2 :=
        fun u v => Finset.univ.sum (fun i => u i * v i)
      let V : Submodule (ZMod 2) (Fin (2 * g + 1) → ZMod 2) :=
        LinearMap.ker (Finset.univ.sum (fun i : Fin (2 * g + 1) =>
          LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin (2 * g + 1) => ZMod 2) i))
      (∀ (H : Finset (Fin (2 * g + 1))),
        3 ≤ H.card → Odd H.card → H.card < 2 * g + 1 →
        (∀ a ∈ H, ∀ b ∈ H, ∀ c, c ∉ H → a ≠ b →
          PadicInt.valuation (e a - e c) < PadicInt.valuation (e a - e b)) →
        let VH : Submodule (ZMod 2) (Fin (2 * g + 1) → ZMod 2) :=
          Submodule.span (ZMod 2) {u | u ∈ V ∧ ∀ i, i ∉ H → u i = 0}
        let VF : Submodule (ZMod 2) (Fin (2 * g + 1) → ZMod 2) :=
          Submodule.span (ZMod 2) {u | u ∈ V ∧ ∀ a ∈ H, ∀ b ∈ H, u a = u b}
        (∀ u ∈ VH, ∀ v ∈ VF, B u v = 0) ∧
        VH ⊓ VF = ⊥ ∧ VH ⊔ VF = V ∧
        Module.finrank (ZMod 2) VH = H.card - 1 ∧
        Module.finrank (ZMod 2) VF = 2 * g + 1 - H.card ∧
        ∀ (a₀ : Fin (2 * g + 1)), a₀ ∈ H →
          ∀ (D x y : Padic p), D ≠ 0 → y ≠ 0 →
            y ^ 2 = D * Finset.univ.prod (fun i => x - ep i) →
            let cH : Padic p := (Finset.univ \ H).prod (fun c => ep a₀ - ep c)
            let u : Fin (2 * g + 1) → ZMod 2 := fun i => uBit (D * (x - ep i))
            let v : Fin (2 * g + 1) → ZMod 2 := fun i => vBit (D * (x - ep i))
            let uH : Fin (2 * g + 1) → ZMod 2 := fun i => if i ∈ H then u i + H.sum u else 0
            let uF : Fin (2 * g + 1) → ZMod 2 := fun i => if i ∈ H then H.sum u else u i
            let vH : Fin (2 * g + 1) → ZMod 2 := fun i => if i ∈ H then v i + H.sum v else 0
            let vF : Fin (2 * g + 1) → ZMod 2 := fun i => if i ∈ H then H.sum v else v i
            u ∈ V ∧ v ∈ V ∧ uH ∈ VH ∧ uF ∈ VF ∧ vH ∈ VH ∧ vF ∈ VF ∧
            u = uH + uF ∧ v = vH + vF ∧
            (((∃ y₁ : Padic p, y₁ ≠ 0 ∧ y₁ ^ 2 = (D * cH) * H.prod (fun r => x - ep r)) ∧
              (∀ r ∈ H, uH r = uBit ((D * cH) * (x - ep r)) ∧ vH r = vBit ((D * cH) * (x - ep r))) ∧
              (∀ c, c ∉ H → uF c = uBit (D * (ep a₀ - ep c)) ∧ vF c = vBit (D * (ep a₀ - ep c))) ∧
              (∀ r ∈ H, uF r = uBit cH ∧ vF r = vBit cH)) ∨
             ((∃ y₂ : Padic p, y₂ ≠ 0 ∧
                y₂ ^ 2 = D * (x - ep a₀) * (Finset.univ \ H).prod (fun c => x - ep c)) ∧
              uH = 0 ∧ vH = 0 ∧
              (∀ c, c ∉ H → uF c = uBit (D * (x - ep c)) ∧ vF c = vBit (D * (x - ep c))) ∧
              (∀ r ∈ H, uF r = uBit (D * (x - ep a₀)) ∧ vF r = vBit (D * (x - ep a₀)))))) ∧
      ((∃ i j : Fin (2 * g + 1), i ≠ j ∧ PadicInt.valuation (e i - e j) = 0) →
        let balls : Finset (Finset (Fin (2 * g + 1))) := Finset.univ.filter (fun C =>
          2 ≤ C.card ∧ C.card < 2 * g + 1 ∧
          ∀ a ∈ C, ∀ b ∈ C, ∀ c, c ∉ C → a ≠ b →
            PadicInt.valuation (e a - e c) < PadicInt.valuation (e a - e b))
        (∀ C ∈ balls, Even C.card) →
        let depth : Finset (Fin (2 * g + 1)) → ℕ := fun C =>
          WithTop.untopD 0 (((Finset.product C C).filter (fun ab => ab.1 ≠ ab.2)).inf
            (fun ab => (PadicInt.valuation (e ab.1 - e ab.2) : WithTop ℕ)))
        let pDepth : Finset (Fin (2 * g + 1)) → ℕ := fun C =>
          (Finset.product C (Finset.univ \ C)).sup (fun ac => PadicInt.valuation (e ac.1 - e ac.2))
        let eLen : Finset (Fin (2 * g + 1)) → ℕ := fun C => depth C - pDepth C
        let bVec : Finset (Fin (2 * g + 1)) → (Fin (2 * g + 1) → ZMod 2) :=
          fun C i => if i ∈ C then 1 else 0
        let N₀ : (Fin (2 * g + 1) → ZMod 2) → (Fin (2 * g + 1) → ZMod 2) := fun x =>
          balls.sum (fun C => ((eLen C : ZMod 2) * B (bVec C) x) • bVec C)
        let U : Submodule (ZMod 2) (Fin (2 * g + 1) → ZMod 2) :=
          Submodule.span (ZMod 2) {u | ∃ C ∈ balls, u = bVec C}
        let hb : ℕ := ((insert Finset.univ balls).filter (fun C =>
          ∃ i ∈ C, ∀ C' ∈ balls, C' ⊂ C → i ∉ C')).card
        (∀ C₁ ∈ balls, ∀ C₂ ∈ balls, B (bVec C₁) (bVec C₂) = 0) ∧
        (∀ x y, B (N₀ x) y = B x (N₀ y)) ∧ (∀ x, N₀ (N₀ x) = 0) ∧
        (∀ x ∈ V, N₀ x ∈ V) ∧ Module.finrank (ZMod 2) U = hb - 1 ∧
        (∀ (D : Padic p), D ≠ 0 → Odd (Padic.valuation D) →
          let w : Padic p → Fin (2 * g + 1) → Fin (2 * g + 1) → Padic p := fun D' j i =>
            if i = j then (Finset.univ.erase j).prod (fun k => ep j - ep k) else D' * (ep j - ep i)
          (∀ x ∈ V, Finset.univ.sum (fun j => x j • (fun i => vBit (w D j i))) = x + N₀ x) ∧
          (∀ x ∈ V, (x + N₀ x) + N₀ (x + N₀ x) = x) ∧
          ∀ u₀ : (PadicInt p)ˣ, ¬ IsSquare (PadicInt.toZMod u₀.val) → ∀ x ∈ V,
            Finset.univ.sum (fun j => x j • (fun i => uBit (w ((u₀.val : Padic p) * D) j i))) =
              Finset.univ.sum (fun j => x j • (fun i => uBit (w D j i))) + x) ∧
        (∀ (D : Padic p), D ≠ 0 → Even (Padic.valuation D) →
          let colAt : Finset (Fin (2 * g + 1)) → Fin (2 * g + 1) → ZMod 2 := fun C a =>
            uBit (D * (Finset.univ \ C).prod (fun c => ep a - ep c))
          let isC1 : Finset (Fin (2 * g + 1)) → Prop := fun C => ∀ a ∈ C, colAt C a = 1
          let Iz := balls.filter (fun C => ¬ isC1 C)
          let Jz := balls.filter isC1
          let UI := Submodule.span (ZMod 2) {u | ∃ C ∈ Iz, u = bVec C}
          let UJ := Submodule.span (ZMod 2) {u | ∃ C ∈ Jz, u = bVec C}
          (∀ C ∈ balls, ∀ a ∈ C, ∀ b ∈ C, colAt C a = colAt C b) ∧
          (∀ C ∈ balls, (∀ i ∈ C, ∃ C' ∈ balls, C' ⊂ C ∧ i ∈ C') →
            ∀ C' ∈ balls, C' ⊂ C → (¬ ∃ C'' ∈ balls, C' ⊂ C'' ∧ C'' ⊂ C) →
              ∀ a ∈ C', colAt C' a = colAt C a) ∧
          UI ⊓ UJ = ⊥ ∧ UI ⊔ UJ = U ∧
          ∀ x y : Padic p, y ≠ 0 → y ^ 2 = D * Finset.univ.prod (fun i => x - ep i) →
            let u : Fin (2 * g + 1) → ZMod 2 := fun i => uBit (D * (x - ep i))
            let v : Fin (2 * g + 1) → ZMod 2 := fun i => vBit (D * (x - ep i))
            (∀ C ∈ Iz, B (bVec C) u = 0) ∧
            v - Jz.sum (fun C => ((eLen C : ZMod 2) * B (bVec C) u) • bVec C) ∈ UI))) := by
  exact E12.combinedStd
