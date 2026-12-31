import ResearchSupport.DeltaGln.DeltaEuler
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.BigOperators.Intervals

/-!
Local formulas adapted from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451,
AutomorphicForms/GeneralLinear/NumberFields/AutomorphicForms/Examples/Statement.lean
and Functoriality/SmallRank/LFunctions/SatoTate/FusionRules.lean. Apache 2.0.

The discriminant form has normalized trace t and normalized determinant one.
Either root of X^2 - t*X + 1 can be used for the symmetric-power factors.
No assumption on the multiplicity of the two roots is required.
-/
set_option autoImplicit false
noncomputable section
namespace GoldbachGL.DeltaEuler
open Finset

open Polynomial in
def two (t d : ℂ) : Multiset ℂ := (X ^ 2 - C t * X + C d).roots

def symRoots (α : ℂ) (m : ℕ) : Multiset ℂ :=
  (range (m+1)).val.map fun j => α ^ (m-j) * α⁻¹ ^ j

def satakeInv (α : ℂ) (m : ℕ) (c x : ℂ) : ℂ :=
  ((symRoots α m).map fun z => 1 - c*z*x).prod

theorem satakeInv_prod (α : ℂ) (m : ℕ) (c x : ℂ) :
    satakeInv α m c x =
      ∏ j ∈ range (m+1), (1 - c*(α^(m-j)*α⁻¹^j)*x) := by
  rw [satakeInv, symRoots, Multiset.map_map]
  rfl

theorem satakeInv_invert (α : ℂ) (m : ℕ) (c x : ℂ) :
    satakeInv α⁻¹ m c x = satakeInv α m c x := by
  rw [satakeInv_prod, satakeInv_prod, ← prod_range_reflect
    (fun j => 1 - c*(α^(m-j)*α⁻¹^j)*x) (m+1)]
  refine prod_congr rfl fun j hj => ?_
  have hj' : j ≤ m := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [Nat.add_sub_cancel, Nat.sub_sub_self hj', inv_inv, mul_comm (α⁻¹ ^ _)]

open Polynomial in
theorem two_split (α β : ℂ) : two (α+β) (α*β) = {α,β} := by
  rw [two, map_add, map_mul,
    show X^2 - (C α + C β)*X + C α*C β = (X-C α)*(X-C β) by ring,
    roots_mul (mul_ne_zero (X_sub_C_ne_zero α) (X_sub_C_ne_zero β)),
    roots_X_sub_C, roots_X_sub_C]
  rfl

def unitRoot (t : ℝ) := Complex.exp ((t:ℂ) * Complex.I)

theorem unitRoot_ne_zero (t : ℝ) : unitRoot t ≠ 0 := Complex.exp_ne_zero _

theorem unitRoot_trace (t : ℝ) :
    unitRoot t + (unitRoot t)⁻¹ = 2 * (Real.cos t : ℂ) := by
  unfold unitRoot
  rw [← Complex.exp_neg, Complex.ofReal_cos, Complex.cos, neg_mul]
  ring

theorem two_cos (t : ℝ) :
    two (2 * (Real.cos t : ℂ)) 1 = {unitRoot t, (unitRoot t)⁻¹} := by
  have h := two_split (unitRoot t) (unitRoot t)⁻¹
  rw [unitRoot_trace, mul_inv_cancel₀ (unitRoot_ne_zero _)] at h
  exact h

theorem phase_eq_roots (t : ℝ) {m j : ℕ} (hj : j ≤ m) :
    (unitRoot t)^(m-j) * (unitRoot t)⁻¹^j = phase m j t := by
  unfold unitRoot phase
  rw [← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
    ← Complex.exp_add, Nat.cast_sub hj]
  congr 1
  push_cast
  ring

theorem satakeInv_phase (m : ℕ) (c x : ℂ) {α : ℂ} {t : ℝ}
    (hα : α ∈ two (2 * (Real.cos t : ℂ)) 1) :
    satakeInv α m c x = ∏ j ∈ range (m+1), (1 - c * phase m j t * x) := by
  rw [two_cos] at hα
  change α ∈ unitRoot t ::ₘ { (unitRoot t)⁻¹ } at hα
  rw [Multiset.mem_cons, Multiset.mem_singleton] at hα
  have hroot : satakeInv α m c x = satakeInv (unitRoot t) m c x := by
    rcases hα with rfl | rfl
    · rfl
    · exact satakeInv_invert _ _ _ _
  rw [hroot, satakeInv_prod]
  exact prod_congr rfl fun j hj => by rw [phase_eq_roots t (Nat.le_of_lt_succ (mem_range.mp hj))]

variable (θ : ℕ → ℝ) (m : ℕ) {h : ℕ} (χ : DirichletCharacter ℂ h)

theorem satakeInv_bad (p : Nat.Primes) (hp : (p:ℕ) ∣ h) (α s : ℂ) :
    satakeInv α m (χ p) ((p:ℂ)^(-s)) = 1 := by
  have hz : χ p = 0 := χ.map_nonunit (fun hu =>
    p.property.coprime_iff_not_dvd.mp ((ZMod.isUnit_iff_coprime p h).mp hu) hp)
  simp [satakeInv_prod, hz]

theorem factor_satake (s : ℂ) (p : Nat.Primes) {α : ℂ}
    (hα : α ∈ two (2 * (Real.cos (θ p) : ℂ)) 1) :
    factor θ m χ s p = (satakeInv α m (χ p) ((p:ℂ)^(-s)))⁻¹ := by
  rw [factor, prod_inv_distrib, satakeInv_phase m _ _ hα]

theorem eulerOn_of_satake {F : ℂ → ℂ} {u : ℕ → ℂ} {α : Nat.Primes → ℂ}
    (ht : ∀ p : Nat.Primes, u p = 2 * (Real.cos (θ p) : ℂ))
    (hα : ∀ p : Nat.Primes, α p ∈ two (u p) 1)
    (he : ∀ s : ℂ, 1 < s.re → HasProd (fun p : Nat.Primes =>
      (satakeInv (α p) m (χ p) ((p:ℂ)^(-s)))⁻¹) (F s)) :
    EulerOn θ m χ F := by
  intro s hs
  refine (he s hs).congr_fun fun p => ?_
  exact factor_satake θ m χ s p ((ht p) ▸ hα p)

end GoldbachGL.DeltaEuler
