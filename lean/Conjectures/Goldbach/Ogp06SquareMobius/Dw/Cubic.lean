import Conjectures.Goldbach.Ogp06SquareMobius.Dw.Odds

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Dw.Cubic.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

/-! Initial condition for an elliptic block with arbitrary Weierstrass coefficients. -/
noncomputable section
namespace OGP.Dw.Rows
open R40.PAdic R44 Polynomial Module Finset
variable {p : ℕ} [hp : Fact p.Prime] {D : Scale p} {M : Type}
  [AddCommGroup M] [Module ℂ_[p] M] (S : End ℂ_[p] M)
  (A B U : ℤ[X])

def cubic : Bi := X^3 + C A * X^2 + C B * X + C U

theorem cubic_at (x : ℕ → M) (k : ℕ) :
    op (plug S) (cubic A B U) x k =
      x (k+3) + plug S A (x (k+2)) + plug S B (x (k+1)) + plug S U (x k) := by
  simp only [cubic,map_add,LinearMap.add_apply,Pi.add_apply,op_C,map_mul,
    map_pow,op_X,mul_apply_eq_comp,lift_at,Y_pow]
  rfl

theorem cubic_prime (x : ℕ → M) (k : ℕ) :
    op (plug S) (derivative (cubic A B U)) x k =
      (3:ℕ) • x (k+2) + (2:ℕ) • plug S A (x (k+1)) + plug S B (x k) := by
  have q : derivative (cubic A B U) =
      (3:Bi) * X^2 + 2 * (C A * X) + C B := by
    simp only [cubic,map_add,derivative_mul,derivative_C,derivative_X,
      derivative_X_pow,zero_mul,zero_add,add_zero,mul_one]
    norm_num
    simp only [map_ofNat]
    ring
  rw [q]
  simp only [map_add,LinearMap.add_apply,Pi.add_apply,op_C,map_mul,map_pow,
    op_X,mul_apply_eq_comp,lift_at,map_ofNat]
  rfl

def rest (k : ℕ) (x : ℕ → M) :=
  (2*k+2) • plug S A (x (k+1)) + (2*k+1) • plug S B (x k) +
  (2*k) • plug S U (x (k-1))

theorem init_equation (x : ℕ → M) (k : ℕ) :
    (2:ℕ) • Q ℂ_[p] M (op (plug S) (cubic A B U) x) k +
      op (plug S) (derivative (cubic A B U)) x k =
    (2*k+3) • x (k+2) + rest S A B U k x := by
  rw [Q_at,cubic_prime,rest]
  cases k with
  | zero => simp; abel
  | succ k =>
    rw [Nat.succ_sub_one,cubic_at,smul_smul]
    simp only [smul_add,add_smul,Nat.add_assoc]
    abel

def initStep (Y : ℕ → M) (k : ℕ) (x : ℕ → M) :=
  (((2*k+3:ℕ):ℂ_[p]))⁻¹ • ((2:ℕ) • Y k - rest S A B U k x)

theorem initStep_eq (Y x : ℕ → M) (e : ∀ k, x (k+2) = initStep S A B U Y k x) :
    Q ℂ_[p] M (op (plug S) (cubic A B U) x) +
      (2:ℂ_[p])⁻¹ • op (plug S) (derivative (cubic A B U)) x = Y := by
  funext k
  rw [Pi.add_apply,Pi.smul_apply]
  apply (smul_right_injective _ (by norm_num : (2:ℂ_[p]) ≠ 0))
  dsimp only
  rw [smul_add,smul_inv_smul₀ (by norm_num : (2:ℂ_[p]) ≠ 0),
    ← Nat.cast_ofNat (R:=ℂ_[p]) (n:=2),Nat.cast_smul_eq_nsmul,
    Nat.cast_smul_eq_nsmul,init_equation,e,initStep,← Nat.cast_smul_eq_nsmul ℂ_[p] (2*k+3),
    smul_inv_smul₀ (by exact_mod_cast (show 2*k+3 ≠ 0 by omega)),sub_add_cancel]

variable (g : Gauge D M) {c l r : ℕ}
theorem weighted_term (s : g.HasCost S r) (T : ℤ[X]) (b : r*T.natDegree ≤ c)
    {k i : ℕ} (d : i ≤ k+1) {x : M} (a : g.ok (l+c*i) (odds ℂ_[p] i • x)) (j : ℕ) :
    g.ok (l+c*(k+2)) (odds ℂ_[p] (k+1) • (j • plug S T x)) := by
  rw [smul_comm,← map_smul]
  apply g.nats
  apply g.mono _ (plug_cost S g s T (odds_up g d a))
  have u := Nat.mul_le_mul_left c d
  rw [show k+2=k+1+1 by omega,Nat.mul_succ]
  omega

theorem make_initial (s : g.HasCost S r)
    (a : r*A.natDegree ≤ c) (b : r*B.natDegree ≤ c) (u : r*U.natDegree ≤ c)
    {T : ℕ → M} (y : g.RowsAt c l (op (plug S) (cubic A B U) T)) :
    ∃ x : ℕ → M, g.RowsAt (c+384) l x ∧ compatible S (cubic A B U) (2:ℂ_[p])⁻¹ 0 T x := by
  let Y := op (plug S) (cubic A B U) T
  let F := initStep S A B U Y
  let H (k : ℕ) (z : M) := g.ok (l+c*k) (odds ℂ_[p] k • z)
  have dep : ∀ k x z, (∀ i, i < k+2 → x i = z i) → F k x = F k z := by
    intro k x z eq
    simp only [F,initStep,rest,eq (k+1) (by omega),eq k (by omega),eq (k-1) (by omega)]
  have hz : ∀ k, H k 0 := fun k => by simp only [H,smul_zero]; exact g.zero _
  have bound : ∀ k x, (∀ i, i < k+2 → H i (x i)) → H (k+2) (F k x) := by
    intro k x ih
    unfold H F initStep
    have h : odds ℂ_[p] (k+2) = ((2*k+3 : ℕ) : ℂ_[p]) * odds ℂ_[p] (k+1) := by
      rw [odds]
      push_cast
      ring
    rw [h,mul_smul,smul_comm (odds ℂ_[p] (k+1)),smul_inv_smul₀
      (by exact_mod_cast (show 2*k+3 ≠ 0 by omega)),smul_sub]
    apply g.sub
    · refine g.mono (Nat.add_le_add_left (Nat.mul_le_mul_left c (by omega)) l)
        (g.small (odds_small _) (g.nats _ (y k)))
    rw [rest,smul_add,smul_add]
    exact g.plus (g.plus (weighted_term S g s A a le_rfl (ih (k+1) (by omega)) _)
      (weighted_term S g s B b (by omega) (ih k (by omega)) _))
      (weighted_term S g s U u (by omega) (ih (k-1) (by omega)) _)
  obtain ⟨x,v,e⟩ := lag_criteria 2 F H dep hz bound
  refine ⟨x,fun i => ?_,?_⟩
  · rw [Nat.add_mul,← Nat.add_assoc]
    exact odds_down g (v _)
  rw [compatible,Nat.cast_zero,zero_add,show (1:ℂ_[p])-2⁻¹=2⁻¹ by norm_num]
  exact (initStep_eq S A B U Y x e).symm
end OGP.Dw.Rows
