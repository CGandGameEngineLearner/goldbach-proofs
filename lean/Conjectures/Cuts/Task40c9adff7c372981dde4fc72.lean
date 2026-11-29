import Mathlib

namespace Conjectures.Cuts.Task40c9adff7c372981dde4fc72_aux

/-- The `k`-subsets of `univ` all of whose rows carry the colour `c` in column `j` are
exactly the `k`-subsets of the colour class of column `j`. -/
private lemma filter_powersetCard_univ {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (c : ℝ)
    (j : Fin n) (k : ℕ) :
    (Finset.powersetCard k (Finset.univ : Finset (Fin m))).filter
        (fun S => ∀ i ∈ S, M i j = c) =
      Finset.powersetCard k ({i : Fin m | M i j = c} : Finset (Fin m)) := by
  classical
  ext S
  simp only [Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨_, hcard⟩, hcol⟩
    refine ⟨fun i hi => ?_, hcard⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hcol i hi
  · rintro ⟨hsub, hcard⟩
    refine ⟨⟨fun i _ => Finset.mem_univ i, hcard⟩, fun i hi => ?_⟩
    have hi' := hsub hi
    simpa using hi'

end Conjectures.Cuts.Task40c9adff7c372981dde4fc72_aux

theorem Conjectures.Cuts.Task40c9adff7c372981dde4fc72 :
    ∀ (x1 x2 : ℕ) (x3 : Matrix (Fin x1) (Fin x2) ℝ),   (∀ (x4 : Fin x1) (x5 : Fin x2), x3 x4 x5 = (0 : ℝ) ∨ x3 x4 x5 = (1 : ℝ)) →     ∀ (x5 : ℝ),       x5 = (0 : ℝ) ∨ x5 = (1 : ℝ) →         ∀ (x7 : ℕ),           have x8 : Finset (Fin x1) → Finset (Fin x2) := fun (x8 : Finset (Fin x1)) => {x9 : Fin x2 | ∀ x10 ∈ x8, x3 x10 x9 = x5};           have x9 : Fin x2 → Finset (Fin x1) := fun (x9 : Fin x2) => {x10 : Fin x1 | x3 x10 x9 = x5};           ∑ x10 ∈ Finset.powersetCard x7 Finset.univ, (x8 x10).card = ∑ x10 : Fin x2, (x9 x10).card.choose x7 := by
  intro x1 x2 x3 _ x5 _ x7
  dsimp only
  classical
  calc ∑ S ∈ Finset.powersetCard x7 (Finset.univ : Finset (Fin x1)),
        ({j : Fin x2 | ∀ i ∈ S, x3 i j = x5} : Finset (Fin x2)).card
      = ∑ S ∈ Finset.powersetCard x7 (Finset.univ : Finset (Fin x1)),
          ∑ j : Fin x2, if ∀ i ∈ S, x3 i j = x5 then (1 : ℕ) else 0 := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.card_filter]
    _ = ∑ j : Fin x2, ∑ S ∈ Finset.powersetCard x7 (Finset.univ : Finset (Fin x1)),
          if ∀ i ∈ S, x3 i j = x5 then (1 : ℕ) else 0 := Finset.sum_comm
    _ = ∑ j : Fin x2,
        ((Finset.powersetCard x7 (Finset.univ : Finset (Fin x1))).filter
          (fun S => ∀ i ∈ S, x3 i j = x5)).card := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.card_filter]
    _ = ∑ j : Fin x2,
        (Finset.powersetCard x7 ({i : Fin x1 | x3 i j = x5} : Finset (Fin x1))).card := by
        refine Finset.sum_congr rfl fun j _ => ?_
        exact congrArg Finset.card
          (Conjectures.Cuts.Task40c9adff7c372981dde4fc72_aux.filter_powersetCard_univ x3 x5 j x7)
    _ = ∑ j : Fin x2, ({i : Fin x1 | x3 i j = x5} : Finset (Fin x1)).card.choose x7 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        exact Finset.card_powersetCard x7 _
