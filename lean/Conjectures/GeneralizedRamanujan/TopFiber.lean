import Mathlib

/-!
# Top fiber over a commutative local ring

Source: `04-temperedness/paper.md#L280` of
`LUOLINGc325/EDGE-Public` (function-field-ramanujan-and-reciprocity), step C3.

Statement (volume 4, B6): let `R` be a commutative local ring and `M` a nonzero
finite `R`-module.  Then some `x : M` does not lie in the submodule
`maximalIdeal R • ⊤`, i.e. the top fiber `M / (maximalIdeal R) • M` is nonzero.
This is Nakayama's lemma applied to the maximal ideal: since the maximal ideal
lies in every ideal's Jacobson radical (`IsLocalRing.maximalIdeal_le_jacobson`),
`maximalIdeal R • ⊤ ≠ ⊤` for finite nonzero `M` by
`Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator` (in the annihilator
view, `Ring.jacobson R = maximalIdeal R`).
-/

theorem Conjectures.GeneralizedRamanujan.TopFiber : (by
  classical
  exact ∀ (R M : Type) [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M] [Module.Finite R M] [Nontrivial M], ∃ x : M, x ∉ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R M))) := by
  intro R M _ _ _ _ _ _
  have hne : (IsLocalRing.maximalIdeal R • (⊤ : Submodule R M)) ≠ ⊤ := by
    intro h
    exact Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator
      (IsLocalRing.maximalIdeal_le_jacobson (Module.annihilator R M)) h.symm
  by_contra h
  push Not at h
  exact hne (le_antisymm le_top (fun x _ => h x))
