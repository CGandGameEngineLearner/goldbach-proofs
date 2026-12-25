import Mathlib.NumberTheory.Dioph
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Conjectures.CenterManuscripts.SexticCompleteFamily.DprmCore.BfaChoose

/- Adapted from CGandGameEngineLearner/goldbach-proofs at 6ac06bbbd (Apache-2.0). -/
/-!
The product `∏ k < n, (1 + (k + 1) * t)` is given by a Diophantine formula when `t ≥ 1`:
modulo `N = t * (1 + n * t) ^ n + 1` the number `q = (t - 1) * (1 + n * t) ^ n + 1`
inverts `t`, and `t ^ n * (q + n)! / q!` is congruent to the product.
-/

namespace DprmCore

open Dioph

open scoped Nat

/-- The product of the moduli `1 + (k + 1) * t` for `k < n`. -/
def modProd (n t : ℕ) : ℕ := ∏ k ∈ Finset.range n, (1 + (k + 1) * t)

/-- A closed formula agreeing with `modProd n t` whenever `1 ≤ t`. -/
def prodFormula (n t : ℕ) : ℕ :=
  t ^ n * (((t - 1) * (1 + n * t) ^ n + 1 + n)! / ((t - 1) * (1 + n * t) ^ n + 1)!)
    % (t * (1 + n * t) ^ n + 1)

theorem modProd_eq_formula (n t : ℕ) (ht : 1 ≤ t) : modProd n t = prodFormula n t := by
  unfold modProd prodFormula
  set X := (1 + n * t) ^ n with hX
  set q := (t - 1) * X + 1 with hq
  set N := t * X + 1 with hN
  have hX1 : 1 ≤ X := Nat.one_le_pow _ _ (by omega)
  have hN2 : 2 ≤ N := by
    have : 1 ≤ t * X := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    omega
  have htq : t * q % N = 1 := by
    have e : t * q = (t - 1) * N + 1 := by
      obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      rw [hq, hN, Nat.add_sub_cancel]
      ring
    rw [e, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hfact : (q + n)! / q ! = ∏ k ∈ Finset.range n, (q + 1 + k) := by
    rw [← Nat.ascFactorial_eq_div, Nat.ascFactorial_eq_prod_range]
  have hprod : t ^ n * ∏ k ∈ Finset.range n, (q + 1 + k)
      = ∏ k ∈ Finset.range n, (t * q + (k + 1) * t) := by
    calc t ^ n * ∏ k ∈ Finset.range n, (q + 1 + k)
        = (∏ _k ∈ Finset.range n, t) * ∏ k ∈ Finset.range n, (q + 1 + k) := by
          rw [Finset.prod_const, Finset.card_range]
      _ = ∏ k ∈ Finset.range n, (t * (q + 1 + k)) := by rw [Finset.prod_mul_distrib]
      _ = ∏ k ∈ Finset.range n, (t * q + (k + 1) * t) :=
          Finset.prod_congr rfl (fun k _ => by ring)
  have hmod : (∏ k ∈ Finset.range n, (t * q + (k + 1) * t)) % N
      = (∏ k ∈ Finset.range n, (1 + (k + 1) * t)) % N := by
    rw [Finset.prod_nat_mod, Finset.prod_nat_mod (Finset.range n) N (fun k => 1 + (k + 1) * t)]
    congr 1
    apply Finset.prod_congr rfl
    intro k _
    rw [Nat.add_mod, htq]
    conv_rhs => rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < N by omega)]
  have hlt : ∏ k ∈ Finset.range n, (1 + (k + 1) * t) < N := by
    have hle : ∏ k ∈ Finset.range n, (1 + (k + 1) * t) ≤ (1 + n * t) ^ (Finset.range n).card := by
      apply Finset.prod_le_pow_card
      intro k hk
      have : k + 1 ≤ n := Finset.mem_range.1 hk
      have : (k + 1) * t ≤ n * t := Nat.mul_le_mul_right t this
      omega
    rw [Finset.card_range] at hle
    have : X < N := by
      have : X ≤ t * X := Nat.le_mul_of_pos_left X (by omega)
      omega
    exact lt_of_le_of_lt hle this
  rw [hfact, hprod, hmod, Nat.mod_eq_of_lt hlt]

theorem prodFormula_dioph {α : Type} {f g : (α → ℕ) → ℕ} (df : DiophFn f) (dg : DiophFn g) :
    DiophFn fun v => prodFormula (f v) (g v) := by
  have dX : DiophFn fun v => (1 + f v * g v) ^ f v :=
    pow_dioph (add_dioph (const_dioph 1) (mul_dioph df dg)) df
  have dq : DiophFn fun v => (g v - 1) * (1 + f v * g v) ^ f v + 1 :=
    Dioph.add_dioph (mul_dioph (sub_dioph dg (const_dioph 1)) dX) (const_dioph 1)
  have dN : DiophFn fun v => g v * (1 + f v * g v) ^ f v + 1 :=
    Dioph.add_dioph (mul_dioph dg dX) (const_dioph 1)
  exact mod_dioph (mul_dioph (pow_dioph dg df)
    (div_dioph (factorial_dioph (add_dioph dq df)) (factorial_dioph dq))) dN

end DprmCore
