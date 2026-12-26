import Conjectures.Goldbach.Ogp06SquareMobius.Dw.Second

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Dw.Odds.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

/-! The cost of the denominators in the initial elliptic equation is at most
that of a single factorial. -/
noncomputable section
namespace OGP.Dw.Rows
open R40.PAdic R44 Polynomial Module Finset

def odds (K : Type) [Field K] : ℕ → K
  | 0 => 1
  | n+1 => (2*(n:K)+1)*odds K n

variable {p : ℕ} [hp : Fact p.Prime] {D : Scale p} {M : Type}
  [AddCommGroup M] [Module ℂ_[p] M]
theorem odds_ne (n : ℕ) : odds ℂ_[p] n ≠ 0 := by
  induction n with
  | zero => exact one_ne_zero
  | succ n ih =>
    rw [odds]
    exact mul_ne_zero (by exact_mod_cast (show 2*n+1 ≠ 0 by omega)) ih

theorem odds_small (n : ℕ) : ‖odds ℂ_[p] n‖ ≤ 1 := by
  induction n with
  | zero => exact norm_one.le
  | succ n ih =>
    rw [odds,norm_mul]
    have b := IsUltrametricDist.norm_natCast_le_one ℂ_[p] (2*n+1)
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at b
    exact (mul_le_of_le_one_left (norm_nonneg _) b).trans ih

theorem odds_below (n : ℕ) : ‖((2*n).factorial:ℂ_[p])‖ ≤ ‖odds ℂ_[p] n‖ := by
  induction n with
  | zero => simp [odds]
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,Nat.factorial_succ,Nat.factorial_succ,
      Nat.cast_mul,Nat.cast_mul,norm_mul,norm_mul,odds,norm_mul]
    have e : ((↑(2*n+1):ℂ_[p])) = 2*(n:ℂ_[p])+1 := by push_cast; rfl
    rw [e]
    exact (mul_le_of_le_one_left (by positivity)
      (IsUltrametricDist.norm_natCast_le_one _ _)).trans
        (mul_le_mul_of_nonneg_left ih (norm_nonneg _))

theorem odds_inv (D : Scale p) (n : ℕ) :
    ‖(odds ℂ_[p] n)⁻¹‖ ≤ base D ^ (384*n) := by
  have b : 1 ≤ ‖D.basis (2*n)‖ := by
    rw [D.basis_norm]
    exact one_le_pow₀ D.gt.le
  rw [Scale.basis,norm_mul,norm_pow,D.c_norm,← base_power D,← pow_mul,← pow_mul] at b
  rw [norm_inv,inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr (odds_ne _))]
  rw [show 8*(24*(2*n))=384*n by omega] at b
  exact b.trans (mul_le_mul_of_nonneg_left (odds_below _) (pow_nonneg (base_pos D).le _))

variable (g : Gauge D M)
theorem odds_up {k i j : ℕ} (d : i ≤ j) {x : M} (h : g.ok k (odds ℂ_[p] i • x)) :
    g.ok k (odds ℂ_[p] j • x) := by
  induction j, d using Nat.le_induction with
  | base => exact h
  | succ j _ ih =>
    rw [odds,mul_smul]
    apply g.small _ ih
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using
      IsUltrametricDist.norm_natCast_le_one ℂ_[p] (2*j+1)

theorem odds_down {k n : ℕ} {x : M} (h : g.ok k (odds ℂ_[p] n • x)) :
    g.ok (k+384*n) x := by
  have r := g.scale (odds_inv D n) h
  rwa [inv_smul_smul₀ (odds_ne n)] at r

theorem lag_criteria (d : ℕ) (F : ℕ → (ℕ → M) → M) (H : ℕ → M → Prop)
    (dep : ∀ k a b, (∀ i, i < k+d → a i = b i) → F k a = F k b)
    (h0 : ∀ k, H k 0)
    (bound : ∀ k a, (∀ i, i < k+d → H i (a i)) → H (k+d) (F k a)) :
    ∃ x : ℕ → M, (∀ n, H n (x n)) ∧ ∀ k, x (k+d) = F k x := by
  let U (n : ℕ) (x : ℕ → M) := if d ≤ n then F (n-d) x else 0
  have loc : ∀ n a b, (∀ i, i < n → a i = b i) → U n a = U n b := by
    intro n a b h
    unfold U
    split
    · exact dep _ _ _ (fun i hi => h i (by omega))
    rfl
  refine ⟨recRow U,?_,fun k => ?_⟩
  · intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rw [recRow_eq U loc n]
      unfold U
      split
      next e =>
        have h := bound (n-d) (recRow U)
        rw [Nat.sub_add_cancel e] at h
        exact h ih
      exact h0 _
  rw [recRow_eq U loc]
  simp [U]
end OGP.Dw.Rows
