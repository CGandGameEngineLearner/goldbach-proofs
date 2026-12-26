import Mathlib

/-!
# No second line (Langlands desk, edge-langlands, 06-symplectic-tower)

Manuscript link: EDGE-Public `papers/function-field-ramanujan-and-reciprocity/06-symplectic-tower/paper.md`
(fixed commit 9eae387a1d9a97f76bf88f0f92381f17e39277b2).

Step V2: in a finite-dimensional complex vector space V, if U ≤ V has
`finrank ℂ U ≤ 1` and `v ∈ U` is nonzero, then every `x ∈ U` is uniquely a
complex scalar multiple of `v` (i.e. U has no second line: dim U = 1 and
U = span ℂ {v}).

Proof: `span ℂ {v} ≤ U` and `finrank ℂ (span ℂ {v}) = 1` (as `v ≠ 0`), so
`1 = finrank (span {v}) ≤ finrank U ≤ 1`; equal finranks of ≤-nested subspaces
give `span ℂ {v} = U`.  Membership in the span gives the scalar `a`, and
uniqueness follows from `(b - a) • v = 0` with `v ≠ 0`.
-/

theorem Conjectures.Langlands.NoSecondLine : (by
  classical
  exact ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (U : Submodule ℂ V) (v : V), Module.finrank ℂ U ≤ 1 → v ∈ U → v ≠ 0 → ∀ x ∈ U, ∃! a : ℂ, x=a • v) := by
  intro V _ _ _ U v hU hv hv0 x hx
  -- `span ℂ {v}` sits inside `U`
  have hle : Submodule.span ℂ ({v} : Set V) ≤ U :=
    Submodule.span_le.mpr (by simpa using hv)
  -- it is exactly one-dimensional because `v ≠ 0`
  have hrank_span : Module.finrank ℂ (Submodule.span ℂ ({v} : Set V)) = 1 := by
    rw [finrank_span_singleton hv0]
  -- squeeze: `1 ≤ finrank U ≤ 1`
  have hrankU : Module.finrank ℂ U = 1 := by
    refine le_antisymm hU ?_
    calc (1 : ℕ) = Module.finrank ℂ (Submodule.span ℂ ({v} : Set V)) := hrank_span.symm
      _ ≤ Module.finrank ℂ U := Submodule.finrank_mono hle
  -- equal finranks for nested subspaces forces equality
  have heq : Submodule.span ℂ ({v} : Set V) = U :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [hrank_span, hrankU])
  have hxspan : x ∈ Submodule.span ℂ ({v} : Set V) := by rw [heq]; exact hx
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hxspan
  refine ⟨a, ha.symm, ?_⟩
  intro b hb
  have hba : b • v = a • v := by rw [← hb, ← ha]
  have hzero : (b - a) • v = 0 := by rw [sub_smul, hba, sub_self]
  have h' : b - a = 0 := by
    rcases smul_eq_zero.mp hzero with h | h
    · exact h
    · exact absurd h hv0
  exact sub_eq_zero.mp h'
