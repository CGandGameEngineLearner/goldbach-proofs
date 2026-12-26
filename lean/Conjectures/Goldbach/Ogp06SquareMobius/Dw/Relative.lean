import Conjectures.Goldbach.Ogp06SquareMobius.Dw.Equations

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Dw.Relative.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

/-! A uniform pair of relative inverse estimates. -/
noncomputable section
namespace OGP.Dw.Rows
open R40.PAdic R44 Polynomial Module Finset

structure Block (R : ℤ[X]) where
  P : Bi
  M : P.Monic
  odd : Bool
  ell : odd = true → ∃ A B U, P = cubic A B U
  L : Bi
  H : Bi
  bez : L*P+H*derivative P = C R

theorem coeff_height_all (P : Bi) (i : ℕ) : (P.coeff i).natDegree ≤ height P := by
  rcases le_or_gt i P.natDegree with e|e
  · exact coeff_height P e
  rw [coeff_eq_zero_of_natDegree_lt e,natDegree_zero]
  exact Nat.zero_le _

theorem cubic_heights (A B U : ℤ[X]) :
    A.natDegree ≤ height (cubic A B U) ∧ B.natDegree ≤ height (cubic A B U) ∧
    U.natDegree ≤ height (cubic A B U) := by
  have f : ∀ i, ((cubic A B U).coeff i).natDegree ≤ height (cubic A B U) :=
    coeff_height_all _
  refine ⟨?_,?_,?_⟩
  · simpa [cubic,coeff_add,coeff_C_mul,coeff_C,coeff_X_pow] using f 2
  · simpa [cubic,coeff_add,coeff_C_mul,coeff_C,coeff_X_pow] using f 1
  simpa [cubic,coeff_add,coeff_C_mul,coeff_C,coeff_X_pow] using f 0

variable {p : ℕ} [hp : Fact p.Prime] {D : Scale p} {M : Type}
  [AddCommGroup M] [Module ℂ_[p] M] (S J : End ℂ_[p] M) {R : ℤ[X]}
  (z : Block R) (g : Gauge D M) {r u l t : ℕ}

def Block.width (z : Block R) (r : ℕ) := r + r * height z.P
def Block.price (z : Block R) (r u : ℕ) :=
  z.width r + 384 + stepFee r u (z.width r + 384) z.L z.H

theorem Block.width_le (z : Block R) (r : ℕ) : r ≤ z.width r := Nat.le_add_right _ _
theorem Block.price_le (z : Block R) (r u : ℕ) : z.width r + 384 ≤ z.price r u :=
  Nat.le_add_right _ _

theorem u_pre (s : g.HasCost S r) (q : 2 < p) (b : z.price r u ≤ t)
    {T : Array2 M} (x : g.Table r r l T) :
    ∃ X, g.Table t t (l+t+192) X ∧ DU D S z.P z.odd X = T := by
  have e := z.price_le r u
  have f := z.width_le r
  have o : r*height z.P ≤ z.width r := Nat.le_add_left _ _
  exact solve_DU S z.P g _ q z.M s (o.trans (by omega)) (by omega)
    (g.table_mono x (by omega) (by omega) le_rfl)

theorem y_pre (s : g.HasCost S r) (w : g.HasCost J u)
    (j : J * plug S R = 1) (j' : plug S R * J = 1)
    (q : 2 < p) (b : z.price r u ≤ t) {T : Array2 M} (x : g.Table r r l T)
    (null : DU D S z.P z.odd T = 0) :
    ∃ X, g.Table t t (l+toll (z.width r) r z.P) X ∧
        DU D S z.P z.odd X = 0 ∧ DY D S z.P X = T := by
  obtain ⟨h,law⟩ := (null_iff D S z.P z.odd T).mp null
  let c := z.width r
  have e : c+384 ≤ t := (z.price_le _ _).trans b
  have f : r ≤ c := z.width_le _
  have o : r*height z.P ≤ c := Nat.le_add_left _ _
  have ini : ∃ x₀ : ℕ → M,
      g.RowsAt (c+384) (l+toll c r z.P) x₀ ∧
      compatible S z.P (shiftNum p z.odd) 0 (T 0) x₀ ∧
      (z.odd = false → op (plug S) z.P x₀ = 0) := by
    cases ho : z.odd
    · exact ⟨0,g.rows_zero,start_linear S z.P (h ho),fun _ => map_zero _⟩
    obtain ⟨A,B,U,k⟩ := z.ell ho
    have v : g.RowsAt c l (T 0) := g.rows_mono (x 0) f (by simp)
    rw [k] at o ⊢
    obtain ⟨a,b,u⟩ := cubic_heights A B U
    obtain ⟨x₀,g₀,k₀⟩ := make_initial S A B U g s
      ((Nat.mul_le_mul_left _ a).trans o) ((Nat.mul_le_mul_left _ b).trans o)
      ((Nat.mul_le_mul_left _ u).trans o) (op_cost S g s _ v)
    exact ⟨x₀,g₀,k₀,fun d => by cases d⟩
  obtain ⟨x₀,g₀,k₀,m⟩ := ini
  have fee : stepFee r u (c+384) z.L z.H ≤ t := (Nat.le_add_left _ _).trans b
  have hT : g.Table (c+384) t (l+toll c r z.P) T :=
    g.table_mono x (by omega) (by omega) (Nat.le_add_right _ _)
  obtain ⟨X,hX,gX,qX,dX⟩ := solve_y S z.P g z.bez J j j' s w (shift_small q _) fee
    hT law g₀ k₀
  refine ⟨X,g.table_mono gX e le_rfl le_rfl,(null_iff _ _ _ _ _).mpr ⟨?_,qX⟩,funext dX⟩
  rw [hX]
  exact m
end OGP.Dw.Rows
