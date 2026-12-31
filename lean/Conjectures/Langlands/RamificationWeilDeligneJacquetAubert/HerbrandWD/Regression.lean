
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.HerbrandWD.Breakpoints
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.HerbrandWD.Cancellation
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.HerbrandWD.SpecialRep
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.HerbrandWD.TensorWD

/-! Exact checks. Each checkpoint records the lower time, subgroup time,
and upper time, in that order. -/

noncomputable section
namespace LFInfra.HerbrandWD
namespace Regression

theorem cyclic_breaks :
    let F := series evenC4 ⊥ bot_le
    Checkpoint evenC4 F 1 1 1 ∧ Checkpoint evenC4 F 3 3 2 ∧
    Checkpoint evenC4 F 5 4 (5/2) ∧ Checkpoint evenC4 F 7 5 3 := by
  have h := series_values evenC4 ⊥ bot_le
  have k := series_values (⊤ : Subgroup evenC4) ⊥ bot_le
  norm_num [card_C4, card_even, Subgroup.card_bot, Subgroup.card_top] at h k
  dsimp only
  refine ⟨checkpoint _ _ _ _ _ h.1 ?_, checkpoint _ _ _ _ _ h.2.1 ?_,
    checkpoint _ _ _ _ _ h.2.2.1 ?_, checkpoint _ _ _ _ _ h.2.2.2 ?_⟩
  all_goals rw [restrict_series, Subgroup.bot_subgroupOf]
  · exact k.1
  · exact k.2.1
  · exact k.2.2.1
  · exact k.2.2.2

theorem dihedral_breaks :
    let _ := rotations_normal
    let F := series rotations halfTurns half_le
    Checkpoint rotations F 1 1 1 ∧ Checkpoint rotations F 3 3 2 ∧
    Checkpoint rotations F 5 4 (5/2) ∧ Checkpoint rotations F 7 (9/2) (11/4) := by
  let := rotations_normal
  have h := series_values rotations halfTurns half_le
  have k := series_values (⊤ : Subgroup rotations) (halfTurns.subgroupOf rotations) le_top
  have hc : Nat.card (halfTurns.subgroupOf rotations) = 2 :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe half_le).toEquiv).trans card_halfTurns
  norm_num [DihedralGroup.card, D4, card_rotations, card_halfTurns, Subgroup.card_top, hc] at h k
  dsimp only
  refine ⟨checkpoint _ _ _ _ _ h.1 ?_, checkpoint _ _ _ _ _ h.2.1 ?_,
    checkpoint _ _ _ _ _ h.2.2.1 ?_, checkpoint _ _ _ _ _ h.2.2.2 ?_⟩
  all_goals rw [restrict_series]
  · exact k.1
  · exact k.2.1
  · exact k.2.2.1
  · exact k.2.2.2

open Swan

theorem cubic_cancellation :
    let χ := character 3
    let S := plateau (Cp 3) 2
    Single (line χ) S 2 ∧ Single (line χ⁻¹) S 2 ∧
    sw (line χ) S = 2 ∧ sw (line χ⁻¹) S = 2 ∧ sw ((line χ).tprod (line χ⁻¹)) S = 0 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, _⟩ := same_jump (p := 3) (b := 2) (by decide) (by decide)
  exact ⟨h₁, h₂, by simpa using h₃, by simpa using h₄, h₅⟩

open WD Module Polynomial
variable {K : Type*} [Field K] (a b c : Kˣ)

private theorem two_factors {m n : ℕ} (h : min m n = 2) :
    finrank K (Kernel K m n) = 2 ∧ inverseL m n a b c =
      (1 - C ((a : K) * b) * X) * (1 - C ((a : K) * b * c) * X) := by
  rw [kernel_dim, inverseL_formula, h]
  simp [Finset.prod_range_succ]

theorem tensor_23 : finrank K (Kernel K 2 3) = 2 ∧ inverseL 2 3 a b c =
    (1 - C ((a : K) * b) * X) * (1 - C ((a : K) * b * c) * X) :=
  two_factors a b c (by decide)

theorem tensor_32 : finrank K (Kernel K 3 2) = 2 ∧ inverseL 3 2 a b c =
    (1 - C ((a : K) * b) * X) * (1 - C ((a : K) * b * c) * X) :=
  two_factors a b c (by decide)

theorem tensor_22 : finrank K (Kernel K 2 2) = 2 ∧ inverseL 2 2 a b c =
    (1 - C ((a : K) * b) * X) * (1 - C ((a : K) * b * c) * X) :=
  two_factors a b c (by decide)

theorem naive_product_fails (K : Type*) [Field K] :
    finrank K (LinearMap.ker (lower K K 2)) * finrank K (LinearMap.ker (lower K K 2)) <
    finrank K (Kernel K 2 2) := by
  rw [single_kernel_dim K (by decide : 0 < 2), kernel_dim]
  decide

end Regression
end LFInfra.HerbrandWD
