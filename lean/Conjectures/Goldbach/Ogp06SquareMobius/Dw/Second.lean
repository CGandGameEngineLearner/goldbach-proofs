import Conjectures.Goldbach.Ogp06SquareMobius.Dw.Integrate

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Dw.Second.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

/-! Integrating the second variable on the kernel of the first differential. -/
noncomputable section
namespace OGP.Dw.Rows
open R40.PAdic R44 Polynomial Module Finset
variable {p : ℕ} [hp : Fact p.Prime] {D : Scale p} {M : Type}
  [AddCommGroup M] [Module ℂ_[p] M] (S : End ℂ_[p] M) (P : Bi)

def compatible (a : ℂ_[p]) (j : ℕ) (T Z : ℕ → M) :=
  op (plug S) P T = Q ℂ_[p] M (op (plug S) P Z) +
    (1-((j:ℂ_[p])+a)) • op (plug S) (derivative P) Z

def sought (D : Scale p) (T Z : ℕ → M) := D.pi⁻¹ • (T - Q ℂ_[p] M Z)

def second (D : Scale p) (Z Z' : ℕ → M) :=
  Q ℂ_[p] M Z + D.pi • op (plug S) (derivative P) Z'

theorem compatible_eq {a : ℂ_[p]} {j : ℕ} {T Z : ℕ → M} (e : compatible S P a j T Z) :
    op (plug S) P (sought D T Z) =
      op (plug S) (derivative P) (nextWeight D a j • Z) := by
  rw [sought,map_smul,map_sub,e,commute_Q,map_smul,nextWeight,neg_smul,mul_smul]
  rw [sub_smul,one_smul,← smul_neg]
  congr 1
  abel

theorem update {a : ℂ_[p]} {j : ℕ} {T T' Z Z' : ℕ → M}
    (t : op (plug S) P T' = nextWeight D a j • T)
    (e : op (plug S) P Z' = nextWeight D a j • Z)
    (w : op (plug S) (derivative P) Z' = sought D T Z) :
    compatible S P a (j+1) T' Z' := by
  rw [compatible,t,e,w,sought,map_smul,Nat.cast_succ]
  rw [show 1-((j:ℂ_[p])+1+a) = -(j+a) by ring,smul_comm (-(j+a)) D.pi⁻¹]
  rw [neg_smul,smul_sub,nextWeight,neg_smul,mul_smul,neg_smul,mul_smul,smul_neg,smul_sub]
  abel

theorem second_eq {T Z Z' : ℕ → M}
    (w : op (plug S) (derivative P) Z' = sought D T Z) : second S P D Z Z' = T := by
  rw [second,w,sought,smul_inv_smul₀ D.pi_ne,add_sub_cancel]

variable (g : Gauge D M)
def stepFee (r u c : ℕ) (A B : Bi) : ℕ := 192 + max (toll c r A) (toll c r B) + u

theorem solve_y {r u c l t : ℕ} {A B : Bi} {R : ℤ[X]}
    (bez : A*P+B*derivative P=C R)
    (J : End ℂ_[p] M) (j : J * plug S R = 1) (j' : plug S R * J = 1)
    (b : g.HasCost S r) (w : g.HasCost J u)
    {a : ℂ_[p]} (e : ‖a‖ ≤ 1) (fee : stepFee r u c A B ≤ t)
    {T : ℕ → ℕ → M} (hT : ∀ j, g.RowsAt c (l+t*j) (T j)) (law : Law D S P a T)
    {x₀ : ℕ → M} (init : g.RowsAt c l x₀) (start : compatible S P a 0 (T 0) x₀) :
    ∃ X : ℕ → ℕ → M, X 0 = x₀ ∧ (∀ j, g.RowsAt c (l+t*j) (X j)) ∧
      Law D S P a X ∧ ∀ j, second S P D (X j) (X (j+1)) = T j := by
  let State (n : ℕ) := {x : ℕ → M //
    g.RowsAt c (l+t*n) x ∧ compatible S P a n (T n) x}
  have step (n : ℕ) (x : State n) :
      ∃ y : State (n+1), op (plug S) P y.val = nextWeight D a n • x.val ∧
        second S P D x.val y.val = T n := by
    let U := nextWeight D a n • x.val
    let V := sought D (T n) x.val
    let Y := lift ℂ_[p] M J (op (plug S) A U + op (plug S) B V)
    have r : op (plug S) P Y = U ∧ op (plug S) (derivative P) Y = V :=
      bezout_solve (plug S) bez J j j' (compatible_eq S P x.property.2)
    have h₁ := op_cost S g b A (next_bound g e n x.property.1)
    have h₂ := op_cost S g b B (g.rows_invPi (g.rows_sub (hT n) (g.rows_Q x.property.1)))
    have h : g.RowsAt c (l+t*(n+1)) Y := by
      apply g.rows_mono (g.rows_map w (g.rows_plus
        (g.rows_mono h₁ le_rfl (Nat.add_le_add_left (le_max_left _ _) _))
        (g.rows_mono h₂ le_rfl (Nat.add_le_add_left (le_max_right _ _) _)))) le_rfl
      rw [Nat.mul_succ]
      unfold stepFee at fee
      omega
    exact ⟨⟨Y,h,update S P (law n) r.1 r.2⟩,r.1,second_eq S P r.2⟩
  let X : (n : ℕ) → State n :=
    Nat.rec ⟨x₀,by simpa using init,start⟩ (fun n x => (step n x).choose)
  exact ⟨fun n => (X n).val,rfl,fun n => (X n).property.1,
    fun n => (step n (X n)).choose_spec.1,fun n => (step n (X n)).choose_spec.2⟩

theorem start_linear {T : ℕ → M} (h : op (plug S) P T = 0) :
    compatible S P (1:ℂ_[p]) 0 T 0 := by simp [compatible,h]

end OGP.Dw.Rows
