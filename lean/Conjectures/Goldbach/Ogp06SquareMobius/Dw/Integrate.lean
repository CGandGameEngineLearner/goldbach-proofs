import Conjectures.Goldbach.Ogp06SquareMobius.Dw.Growth

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Dw.Integrate.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

/-! Integration of a monic recurrence with an explicit bound on coefficient growth. -/
noncomputable section
namespace OGP.Dw.Rows
open R40.PAdic R44 Polynomial Module Finset

variable {M : Type} [AddCommGroup M]
def recRow (F : ℕ → (ℕ → M) → M) (n : ℕ) : M :=
  F n (fun i => if _ : i < n then recRow F i else 0)
termination_by n

theorem recRow_eq (F : ℕ → (ℕ → M) → M)
    (dep : ∀ n a b, (∀ i, i < n → a i = b i) → F n a = F n b) (n : ℕ) :
    recRow F n = F n (recRow F) := by
  rw [recRow]
  exact dep _ _ _ (fun _ hi => dite_eq_left hi)

variable {p : ℕ} [hp : Fact p.Prime] {D : Scale p} [Module ℂ_[p] M]
  (g : Gauge D M) {r c l : ℕ}

theorem solve_lag (d : ℕ) (F : ℕ → (ℕ → M) → M)
    (dep : ∀ k a b, (∀ i, i < k+d → a i = b i) → F k a = F k b)
    (bound : ∀ k a, (∀ i, i < k+d → g.ok (l+c*i) (a i)) → g.ok (l+c*(k+d)) (F k a)) :
    ∃ x : ℕ → M, g.RowsAt c l x ∧ ∀ k, x (k+d) = F k x := by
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
      exact g.zero _
  rw [recRow_eq U loc]
  simp [U]

theorem solve_leading (d : ℕ) (A : ℕ → End ℂ_[p] M)
    (b : ∀ j < d, g.HasCost (A j) c)
    {y : ℕ → M} (t : g.RowsAt c l y) :
    ∃ x : ℕ → M, g.RowsAt c l x ∧ ∀ k,
      (∑ j ∈ range d, A j (x (k+j))) + x (k+d) = y k := by
  let F (k : ℕ) (x : ℕ → M) := y k - ∑ j ∈ range d, A j (x (k+j))
  have dep : ∀ k a b, (∀ i, i < k+d → a i = b i) → F k a = F k b := by
    intro k a b e
    apply congrArg (y k - ·)
    exact sum_congr rfl (fun j hj => congrArg (A j) (e _ (Nat.add_lt_add_left (mem_range.mp hj) k)))
  have bound : ∀ k a, (∀ i, i < k+d → g.ok (l+c*i) (a i)) → g.ok (l+c*(k+d)) (F k a) := by
    intro k a e
    apply g.sub
    · exact g.mono (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) _) (t k)
    apply g.sum
    intro j hj
    have h := mem_range.mp hj
    refine g.mono ?_ (b j h (e (k+j) (by omega)))
    rw [Nat.add_assoc,← Nat.mul_succ]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left c (by omega)) l
  obtain ⟨x,hx,h⟩ := solve_lag g d F dep bound
  exact ⟨x,hx,fun k => by rw [h k]; unfold F; abel⟩

variable (S : End ℂ_[p] M) {P : Bi}
theorem solve_monic (m : P.Monic) (b : g.HasCost S r) (u : r*height P ≤ c)
    {y : ℕ → M} (t : g.RowsAt c l y) :
    ∃ x : ℕ → M, g.RowsAt c l x ∧ op (plug S) P x = y := by
  have w (j : ℕ) (hj : j < P.natDegree) : g.HasCost (plug S (P.coeff j)) c := by
    intro l x a
    exact g.mono (Nat.add_le_add_left ((Nat.mul_le_mul_left r (coeff_height P hj.le)).trans u) _)
      (plug_cost S g b _ a)
  obtain ⟨x,h,e⟩ := solve_leading g P.natDegree _ w t
  exact ⟨x,h,funext fun k => (op_at_monic _ m x k).trans (e k)⟩

def nextWeight (D : Scale p) (a : ℂ_[p]) (k : ℕ) := -(D.pi⁻¹ * (k+a))

def Law (D : Scale p) (S : End ℂ_[p] M) (P : Bi) (a : ℂ_[p]) (T : ℕ → ℕ → M) :=
  ∀ j, op (plug S) P (T (j+1)) = nextWeight D a j • T j

theorem next_bound {a : ℂ_[p]} (e : ‖a‖ ≤ 1) (k : ℕ) {x : ℕ → M} (t : g.RowsAt c l x) :
    g.RowsAt c (l+192) (nextWeight D a k • x) := by
  have h : ‖(k:ℂ_[p]) + a‖ ≤ 1 :=
    (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (IsUltrametricDist.norm_natCast_le_one _ _) e)
  intro i
  rw [Pi.smul_apply,nextWeight,neg_smul,mul_smul]
  exact g.mono (by omega) (g.neg (g.invPi (g.small h (t i))))

theorem solve_u (m : P.Monic) (b : g.HasCost S r) (u : r*height P ≤ c)
    {a : ℂ_[p]} (e : ‖a‖ ≤ 1) {t : ℕ} (v : 192 ≤ t)
    {T : ℕ → ℕ → M} (hT : ∀ j, g.RowsAt c (l+t*j) (T j))
    {x₀ : ℕ → M} (init : g.RowsAt c l x₀) :
    ∃ X : ℕ → ℕ → M, X 0 = x₀ ∧ (∀ j, g.RowsAt c (l+t*j) (X j)) ∧
      ∀ j, op (plug S) P (X (j+1)) = T j + nextWeight D a j • X j := by
  have step (j : ℕ) (x : {x : ℕ → M // g.RowsAt c (l+t*j) x}) :
      ∃ y : {y : ℕ → M // g.RowsAt c (l+t*(j+1)) y},
        op (plug S) P y.val = T j + nextWeight D a j • x.val := by
    have w := next_bound g e j x.property
    obtain ⟨y,d,z⟩ := solve_monic g S m b u (g.rows_plus
      (g.rows_mono (hT j) le_rfl (Nat.le_add_right _ _)) w)
    exact ⟨⟨y,g.rows_mono d le_rfl (by rw [Nat.mul_succ];omega)⟩,z⟩
  let X : (j : ℕ) → {x : ℕ → M // g.RowsAt c (l+t*j) x} :=
    Nat.rec ⟨x₀,by simpa using init⟩ (fun j x => (step j x).choose)
  exact ⟨fun j => (X j).val,rfl,fun j => (X j).property,fun j => (step j (X j)).choose_spec⟩
end OGP.Dw.Rows
