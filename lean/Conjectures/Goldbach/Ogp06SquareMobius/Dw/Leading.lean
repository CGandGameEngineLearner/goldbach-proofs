import Conjectures.Goldbach.Ogp06SquareMobius.Dw.Pair

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Dw.Leading.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

/-! Right inverse for a one-variable polynomial in the parameter shift.
The leading coefficient is required to be a p-adic unit. -/
noncomputable section
namespace OGP.Dw.Family
open R40.PAdic R44 Rows Polynomial Module Finset
variable {f : Family} {p : ℕ} [Fact p.Prime] (D : Scale p)
def scalar : Gauge D ℂ_[p] where
  ok k x := ‖x‖ ≤ base D^k
  zero _ := by rw [norm_zero]; exact pow_nonneg (base_pos _).le _
  mono e h := h.trans (pow_le_pow_right₀ (base_large D).le e)
  plus a b := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
  scale {k r x c} e h := by
    rw [smul_eq_mul,norm_mul,add_comm,pow_add]
    exact mul_le_mul e h (norm_nonneg _) (pow_nonneg (base_pos _).le _)

theorem shift_solve (P : ℤ[X]) (e : ‖(P.leadingCoeff : ℂ_[p])‖ = 1)
    {r n : ℕ} (x : ℕ → ℂ_[p]) (b : (scalar D).RowsAt r n x) :
    ∃ y : ℕ → ℂ_[p], (scalar D).RowsAt r n y ∧ ∀ k,
      (∑ j ∈ range (P.natDegree+1), P.coeff j • y (k+j)) = x k := by
  let c := (P.leadingCoeff:ℂ_[p])⁻¹
  have hn : c ≠ 0 := inv_ne_zero ((norm_ne_zero_iff).mp (by rw [e]; exact one_ne_zero))
  have v : ‖c‖ ≤ 1 := by rw [show c = _ from rfl,norm_inv,e,inv_one]
  let B (j : ℕ) : End ℂ_[p] ℂ_[p] := c • (P.coeff j • (1 : End ℂ_[p] ℂ_[p]))
  have u (j) (_ : j < P.natDegree) : (scalar D).HasCost (B j) r := by
    intro l z a
    exact (scalar D).mono (Nat.le_add_right _ _) ((scalar D).small v ((scalar D).ints _ a))
  obtain ⟨y,o,t⟩ := solve_leading (scalar D) P.natDegree B u
    (y:=fun k => c • x k) (l:=n) (fun k => (scalar D).small v (b k))
  refine ⟨y,o,fun k => ?_⟩
  apply (smul_right_injective _ hn)
  dsimp only
  rw [sum_range_succ,smul_add,Finset.smul_sum,show P.coeff P.natDegree = P.leadingCoeff from rfl,← Int.cast_smul_eq_zsmul ℂ_[p] P.leadingCoeff]
  have q : c • ((P.leadingCoeff : ℂ_[p]) • y (k+P.natDegree)) = y (k+P.natDegree) :=
    inv_smul_smul₀ ((norm_ne_zero_iff).mp (by rw [e];exact one_ne_zero)) _
  rw [q]
  exact t k

def replaceAt (v : f.V) (j : ℕ) (w : f.Addr) : f.Addr := Function.update w v j

@[simp] theorem replace_self (v : f.V) (j : ℕ) (w : f.Addr) : replaceAt v j w v = j := by
  simp [replaceAt]
@[simp] theorem replace_id (v : f.V) (w : f.Addr) : replaceAt v (w v) w = w := by simp [replaceAt]
@[simp] theorem replace_twice (v : f.V) (j k : ℕ) (w : f.Addr) :
    replaceAt v j (replaceAt v k w) = replaceAt v j w := by simp [replaceAt]

theorem mass_replace (v : f.V) (j : ℕ) (w : f.Addr) :
    mass (replaceAt v j w) = mass (replaceAt v 0 w) + j := by
  unfold replaceAt
  have := mass_update v j w
  have := mass_update v 0 w
  omega

theorem step_pow (v : f.V) (x : f.Store p) (j k : ℕ) (w : f.Addr) :
    (step p v ^ k) x (replaceAt v j w) = x (replaceAt v (j+k) w) := by
  induction k generalizing j with
  | zero => rfl
  | succ k h =>
    rw [pow_succ',mul_apply_eq_comp,step,pull_at,bump,replace_self]
    change (step p v^k) x (replaceAt v (j+1) (replaceAt v j w)) = _
    rw [replace_twice,h,show j+1+k = j+(k+1) by omega]

theorem eval_shift (v : f.V) (x : f.Store p) (P : ℤ[X]) (j : ℕ) (w : f.Addr) :
    plug (step p v) P x (replaceAt v j w) =
      ∑ k ∈ range (P.natDegree+1), P.coeff k • x (replaceAt v (j+k) w) := by
  rw [plug_at]
  simp only [Finset.sum_apply,Pi.smul_apply,step_pow]

theorem solve_parameter (P : ℤ[X]) (e : ‖(P.leadingCoeff : ℂ_[p])‖ = 1)
    {r n : ℕ} {x : f.Store p} (a : normed D r n x) :
    ∃ y : f.Store p, normed D r n y ∧ plug (f.baseS p) P y = x := by
  have h (w : f.Addr) : (scalar D).RowsAt r (n+r*mass (replaceAt none 0 w))
      (fun j => x (replaceAt none j w)) := by
    intro k
    have b := a (replaceAt none k w)
    rw [mass_replace,Nat.mul_add,← Nat.add_assoc] at b
    exact b
  choose Y v g using fun w => shift_solve D P e _ (h w)
  let y (w : f.Addr) := Y (replaceAt none 0 w) (w none)
  refine ⟨y,fun w => ?_,?_⟩
  · have t := v (replaceAt none 0 w) (w none)
    have u := mass_replace none (w none) w
    rw [replace_id] at u
    rw [replace_twice,Nat.add_assoc,← Nat.mul_add,← u] at t
    exact t
  funext w
  have t := eval_shift none y P (w none) w
  simp only [replace_id] at t
  rw [baseS,t]
  have q := g (replaceAt none 0 w) (w none)
  simp only [replace_twice,replace_id] at q
  simpa only [y,replace_twice,replace_self] using q
end OGP.Dw.Family
