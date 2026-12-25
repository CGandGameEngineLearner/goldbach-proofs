module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Cone

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.MeasureGeLeExpMulMgfCharFunDualTheory
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} {n : ℕ} {ζ : Ultralimits.BotStepLinesCases W n} {κ κ₁ : ℝ} {l : ℝ≥0}
  {τ : Type} [Fintype τ] [DecidableEq τ] {E : τ → MixedSampleSpace → ZMod (p ^ n)}

def inrEqPow (n : ℕ) (α : τ) (i : ℕ) : τ × Fin n → ℝ≥0 := fun q => if q.1 = α ∧ (q.2 : ℕ) + 1 = i then 1 else 0

omit [Fintype τ] in
theorem valueEqZero_186 (α : τ) : inrEqPow n α 0 = 0 := funext fun q => by simp [inrEqPow]

omit [Fintype τ] in
theorem addEqSingle_2 (α : τ) (i : Fin n) : inrEqPow n α (i + 1) = Pi.single (α, i) 1 := funext fun q => by
  simp [inrEqPow, Pi.single_apply, Prod.ext_iff, Fin.ext_iff]

variable (h : Ultralimits.SubmoduleZModSmulOnePointData ζ κ κ₁ l) (hE : IsUniformLocal fun ω α => E α ω)
include h hE

theorem valueEqZero_87 : ζ E 0 = 0 := by simpa using h.smul E 0 0 hE

theorem sumEqSpan_2 {J : Type} (s : Finset J) (a : J → τ × Fin n → ℝ≥0) :
    ζ E (∑ k ∈ s, a k) = boxSum s fun k => ζ E (a k) := by
  rw [boxSum, ← Finset.sum_map_toList]
  induction s.toList with
  | nil => exact valueEqZero_87 h hE
  | cons k l ih => rw [List.map_cons, List.sum_cons, h.add E _ _ hE, ih, List.map_cons, List.foldr_cons]

theorem addEqSingle (α : τ) (i : Fin n) : ζ E (inrEqPow n α (i + 1)) = ζ (fun _ : Unit => E α) (Pi.single ((), i) 1) := by
  refine (h.sub E ⟨fun _ : Unit => α, fun _ _ _ => rfl⟩ (inrEqPow n α (i + 1)) hE
    fun q hq => ite_eq_right fun e => hq ⟨(), e.1.symm⟩).trans (congrArg _ (funext fun q => ?_))
  change inrEqPow n α (i + 1) (α, q.2) = _
  simp [inrEqPow, Pi.single_apply, Prod.ext_iff, Fin.ext_iff]

theorem matrixIdentity_232 (a b c : τ × Fin n → ℝ≥0) : conePairing (ζ E a) (ζ E (b + c)) = conePairing (ζ E a) (ζ E b) + conePairing (ζ E a) (ζ E c) := by
  simp only [h.gram E _ _ hE, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]

theorem matrixEqMin_7 (α γ : τ) {i k : ℕ} (hi : i ≤ n) (hk : k ≤ n) :
    conePairing (ζ E (inrEqPow n α i)) (ζ E (inrEqPow n γ k)) = if α = γ then (min i k : ℕ) * κ else 0 := by
  rcases i with _ | i
  · simp [valueEqZero_186, valueEqZero_87 h hE]
  rcases k with _ | k
  · simp [valueEqZero_186, valueEqZero_87 h hE]
  rw [addEqSingle_2 α ⟨i, hi⟩, addEqSingle_2 γ ⟨k, hk⟩, h.gram E _ _ hE,
    Finset.sum_eq_single_of_mem (α, ⟨i, hi⟩) (Finset.mem_univ _) fun x _ hx => by simp [hx],
    Finset.sum_eq_single_of_mem (γ, ⟨k, hk⟩) (Finset.mem_univ _) fun x _ hx => by simp [hx]]
  simp [Ultralimits.cardEqT, min_add_add_right]

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.MeasureGeLeExpMulMgfCharFunDualTheory
