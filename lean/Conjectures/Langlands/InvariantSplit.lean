import Mathlib

/-!
Manuscript correspondence: EDGE-Public
`papers/function-field-ramanujan-and-reciprocity/06-symplectic-tower/paper.md`
Volume 6, step V2 (invariant split): given an invariant vector `v` and an
invariant functional `l` normalised by `l v = 1`, every invariant vector `x`
splits uniquely as `x = l x • v + (x - l x • v)`, where the second summand is
again invariant and lies in the kernel of `l`.
-/

theorem Conjectures.Langlands.InvariantSplit : (by
  classical
  exact ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (G : Type) [Group G] (ρ : G →* Module.End ℂ V) (v : V) (l : V →ₗ[ℂ] ℂ), l v=1 → (∀ g, ρ g v=v) → (∀ g x, l (ρ g x)=l x) → ∀ x, (∀ g, ρ g x=x) → ∃! a : ℂ, l (x-a • v)=0 ∧ ∀ g, ρ g (x-a • v)=x-a • v) := by
  classical
  intro V _ _ G _ ρ v l hv _hfixv _hinv x _hx
  refine ⟨l x, ⟨?_, ?_⟩, ?_⟩
  · -- `l (x - l x • v) = 0`
    rw [map_sub, map_smul, hv]
    simp
  · -- `x - l x • v` is invariant under `ρ`
    intro g
    rw [map_sub, map_smul, _hx g, _hfixv g]
  · -- uniqueness: if `l (x - a • v) = 0` then `a = l x`
    rintro a ⟨h1, _⟩
    rw [map_sub, map_smul, hv] at h1
    simp only [smul_eq_mul, mul_one] at h1
    exact (sub_eq_zero.mp h1).symm
