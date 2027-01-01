import Mathlib

namespace CPR

theorem uniform {A W H : Type} [AddCommGroup W] [Module ℂ W]
    [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]
    (T : A → W) (L : H →ₗ[ℂ] W)
    (h : ∀ φ, L φ ∈ Submodule.span ℂ (Set.range T)) :
    ∃ (m : ℕ) (b : Fin m → A), ∀ φ : H, ∃ z : Fin m → ℂ,
      ∑ j, z j • T (b j) = L φ := by
  classical
  have hl : LinearMap.range L ≤ Submodule.span ℂ (Set.range T) := by
    rintro _ ⟨φ,rfl⟩
    exact h φ
  rw [Submodule.span_range_eq_iSup] at hl
  have hc := (Submodule.fg_iff_compact (LinearMap.range L)).mp Submodule.FG.of_finite
  obtain ⟨s,hs⟩ := hc.exists_finset_of_le_iSup (fun i => Submodule.span ℂ {T i}) hl
  let e := (Fintype.equivFin s).symm
  refine ⟨_,fun j => (e j).val, fun φ => ?_⟩
  apply (Submodule.mem_span_range_iff_exists_fun ℂ).mp
  apply le_trans hs _ (LinearMap.mem_range_self L φ)
  apply iSup_le
  intro i
  apply iSup_le
  intro hi
  rw [Submodule.span_singleton_le_iff_mem]
  apply Submodule.subset_span
  exact ⟨e.symm ⟨i,hi⟩, by simp⟩

end CPR