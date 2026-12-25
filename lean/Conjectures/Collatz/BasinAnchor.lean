import Conjectures.Collatz.BasinAnchor.Cubic
import Conjectures.Collatz.GridAnchorRate

/- Growth of synchronized blocks. The finite dyadic estimate is proved
in AnchorFusion.cubic_bound, with a cubic logarithmic loss. Use the
verified GridAnchorRate for the final interval and rounding argument.

References for the mathematics underlying the coordinate choices:
David Leen, Exact rates in Collatz synchronization,
https://doi.org/10.5281/zenodo.23268751
Lyapunov Weaver, Synchronization of growing Collatz blocks and
selected references, Theorem 1, https://rstation.ai/problems/collatz/papers/124/v1
The finite occupation, first-crossing count, and initial segment charge
arguments in the accompanying modules are proved from scratch. -/

open Filter

theorem Conjectures.Collatz.BasinAnchor : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let cnt : ℕ → (ℕ → Prop) → ℕ := fun n p => (@Finset.filter ℕ p (fun i => Classical.propDecidable (p i)) (Finset.range n)).card; let L : ℕ → ℕ := fun X => Nat.ceil (Real.exp (Real.rpow (Real.log X) (1 / 9))); let K : ℕ → ℕ := fun X => Nat.floor ((2 * (X : ℝ)) / Real.rpow (Real.log X) (1 / 10)) / L X; let bad : ℕ → ℕ → ℕ → ℕ → ℕ := fun X l k h => cnt ((k - 1) * l) (fun j => ¬ ∀ i : ℕ, i < 2 * l → Tn h (X + 1 + j + i) = Tn h (X + 1 + j)); ∀ t : ℕ, 0 < t → ∀ ε : ℝ, 0 < ε → ∃ A : ℕ, ∀ X : ℕ, A ≤ X → 0 < X ∧ 0 < L X ∧ 0 < K X ∧ K X * L X ≤ X ∧ ∃ h : ℕ, t * 2 ^ h ≤ X ∧ (L X : ℝ) + bad X (L X) (K X) h ≤ ε * (K X : ℝ) * L X)) := by
  classical
  intro T Tn cnt L K bad t ht ε he
  obtain ⟨D,Dpos,h⟩ := Conjectures.Collatz.GridAnchorRate AnchorFusion.block_bound
  obtain ⟨A,hA⟩ := h t ht
  have lim : Tendsto (fun X : ℕ => Real.rpow (Real.log X) (1/18)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/18)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop A,lim.eventually (eventually_ge_atTop (D/ε))] with X hX hx
  obtain ⟨xp,lp,kp,kl,prot,charge⟩ := hA X hX
  let j := ⌊Real.log X / (2 * Real.log 2)⌋₊
  let r := Real.rpow (Real.log X) (1/18)
  refine ⟨xp,lp,kp,kl,j,prot,?_⟩
  change D / ε ≤ r at hx
  have hD := (div_le_iff₀ he).mp hx
  change ((L X:ℝ) + bad X (L X) (K X) j) * r ≤ D * (K X:ℝ) * L X at charge
  have hp : 0 < r := (div_pos Dpos he).trans_le hx
  apply le_of_mul_le_mul_right _ hp
  exact charge.trans (by
    have e := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD
      (Nat.cast_nonneg (α := ℝ) (K X))) (Nat.cast_nonneg (α := ℝ) (L X))
    linarith only [e])
