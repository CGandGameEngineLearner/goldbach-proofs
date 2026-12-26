import Conjectures.Goldbach.Ogp06SquareMobius.Dw.Cubic

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Dw.Equations.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

/-! The relative operators for the phases u P(s,y) and u² P(s,y).
The index for a high ordinary coordinate is its exponent minus one.
In the odd part of the u² block, index j means exponent 2*j+1. -/
noncomputable section
namespace OGP.Dw.Rows
open R40.PAdic R44 Polynomial Module Finset

variable {p : ℕ} [hp : Fact p.Prime] (D : Scale p) {M : Type}
  [AddCommGroup M] [Module ℂ_[p] M] (S : End ℂ_[p] M) (P : Bi)

def shiftNum (p : ℕ) [Fact p.Prime] (o : Bool) : ℂ_[p] := if o then 2⁻¹ else 1
abbrev Array2 (M : Type) := ℕ → ℕ → M

def DU (o : Bool) (X : Array2 M) (j : ℕ) :=
  if o then (2*j+1) • X j + (2*D.pi) • op (plug S) P (X (j+1))
  else j • X (j-1) + D.pi • op (plug S) P (X j)

def DY (X : Array2 M) (j : ℕ) := second S P D (X j) (X (j+1))

def loosen (o : Bool) (T : Array2 M) (j : ℕ) :=
  if o then (2:ℂ_[p])⁻¹ • D.pi⁻¹ • T j else D.pi⁻¹ • T (j+1)

def firstCondition (o : Bool) (T X : Array2 M) :=
  o = false → op (plug S) P (X 0) = D.pi⁻¹ • T 0

theorem DU_iff (o : Bool) (T X : Array2 M) :
    DU D S P o X = T ↔ firstCondition D S P o T X ∧
      ∀ j, op (plug S) P (X (j+1)) = loosen D o T j +
        nextWeight D (shiftNum p o) j • X j := by
  have h₁ (j : ℕ) : (j+1:ℕ) • X j = (-D.pi * nextWeight D (shiftNum p false) j) • X j := by
    rw [← Nat.cast_smul_eq_nsmul ℂ_[p], Nat.cast_succ]
    congr 1
    rw [nextWeight,shiftNum,ite_eq_right (by decide),neg_mul_neg,← mul_assoc,mul_inv_cancel₀ D.pi_ne,one_mul]
  have h₂ (j : ℕ) : (2*j+1) • X j = (-(2*D.pi) * nextWeight D (shiftNum p true) j) • X j := by
    rw [← Nat.cast_smul_eq_nsmul ℂ_[p]]
    congr 1
    rw [nextWeight,shiftNum,ite_eq_left rfl,neg_mul_neg,← mul_assoc,mul_assoc (2:ℂ_[p]) D.pi D.pi⁻¹,
      mul_inv_cancel₀ D.pi_ne]
    push_cast
    ring
  have two : (2:ℂ_[p]) ≠ 0 := two_ne_zero
  cases o with
  | true =>
    have u (j : ℕ) : DU D S P true X j = T j ↔
        op (plug S) P (X (j+1)) = loosen D true T j + nextWeight D (shiftNum p true) j • X j := by
      rw [DU,ite_eq_left rfl,h₂,mul_smul,neg_smul,neg_add_eq_sub,← smul_sub,
        ← eq_inv_smul_iff₀ (mul_ne_zero two D.pi_ne),mul_inv,mul_smul,sub_eq_iff_eq_add,
        loosen,ite_eq_left rfl]
    rw [funext_iff]
    simp [u,firstCondition]
  | false =>
    have u (j : ℕ) : DU D S P false X (j+1) = T (j+1) ↔
        op (plug S) P (X (j+1)) = loosen D false T j + nextWeight D (shiftNum p false) j • X j := by
      rw [DU,ite_eq_right (by decide),Nat.add_sub_cancel,h₁,mul_smul,neg_smul,neg_add_eq_sub,← smul_sub,
        ← eq_inv_smul_iff₀ D.pi_ne,sub_eq_iff_eq_add,loosen,ite_eq_right (by decide)]
    have cases_all (f : ℕ → Prop) : (∀ n, f n) ↔ f 0 ∧ (∀ n, f (n+1)) :=
      ⟨fun a => ⟨a _,fun _ => a _⟩,fun ⟨h,t⟩ n => by cases n; exact h; exact t _⟩
    rw [funext_iff,cases_all]
    simp only [u,firstCondition,true_implies]
    rw [DU,ite_eq_right (by decide),zero_smul,zero_add,eq_inv_smul_iff₀ D.pi_ne]

theorem null_iff (o : Bool) (X : Array2 M) :
    DU D S P o X = 0 ↔ (o = false → op (plug S) P (X 0) = 0) ∧
      Law D S P (shiftNum p o) X := by
  rw [DU_iff]
  simp only [firstCondition,Pi.zero_apply,smul_zero,loosen,ite_self,zero_add,Law]

variable {D : Scale p} (g : Gauge D M) {r c l t : ℕ}
theorem shift_small (q : 2 < p) (o : Bool) : ‖shiftNum p o‖ ≤ 1 := by
  have e : ‖(2:ℂ_[p])‖ = 1 := by simpa using cp_unit p (n:=2) (by decide) q
  cases o <;> simp [shiftNum,e]

def Gauge.Table (g : Gauge D M) (c t l : ℕ) (X : Array2 M) :=
  ∀ j, g.RowsAt c (l+t*j) (X j)

theorem Gauge.table_mono {c' t' l' : ℕ} {X : Array2 M} (x : g.Table c t l X)
    (b : c ≤ c') (d : t ≤ t') (e : l ≤ l') : g.Table c' t' l' X :=
  fun j => g.rows_mono (x j) b (Nat.add_le_add e (Nat.mul_le_mul_right _ d))

theorem solve_DU (o : Bool) (q : 2 < p) (m : P.Monic)
    (b : g.HasCost S r) (u : r*height P ≤ c) (v : 192 ≤ t)
    {T : Array2 M} (a : g.Table c t l T) :
    ∃ X, g.Table c t (l+t+192) X ∧ DU D S P o X = T := by
  have w (j) : g.RowsAt c (l+t+192+t*j) (loosen D o T j) := by
    unfold loosen
    split
    · intro k
      exact g.mono (by omega) (g.half q (g.invPi (a j k)))
    exact g.rows_mono (g.rows_invPi (a (j+1))) le_rfl (by rw [Nat.mul_succ];omega)
  obtain ⟨x₀,h,e⟩ := solve_monic g S m b u (g.rows_invPi (a 0))
  obtain ⟨X,z,d,f⟩ := solve_u g S m b u (shift_small q o) v w
    (g.rows_mono h le_rfl (by simp))
  exact ⟨X,d,(DU_iff D S P o T X).mpr ⟨fun _ => z.symm ▸ e,f⟩⟩
end OGP.Dw.Rows
