import Mathlib

/-!
# Twisted orbit lemma (Volume 4, B6 / C3 of the manuscript)

Corresponds to the step in
`papers/function-field-ramanujan-and-reciprocity/04-temperedness/paper.md` (line 287)
claiming that for an involution `e` commuting with the `G`-action, the translate
`e(orbit G x)` of an orbit is either that same orbit or disjoint from it, and that
equality holds exactly when `e x` lies in the orbit of `x`.

Proof: `e` identifies `orbit G (e x)` with `Set.image e (orbit G x)` by
commutation; orbit equality is decided by `MulAction.orbit_eq_iff`, and the
dichotomy is `MulAction.orbit.eq_or_disjoint`.
-/

theorem Conjectures.GeneralizedRamanujan.TwistedOrbit : (by
  classical
  exact ∀ (G : Type) [Group G] (X : Type) [MulAction G X] (e : X ≃ X) (x : X), Function.Involutive e → (∀ (g : G) y, e (g • y)=g • e y) → let S := MulAction.orbit G x; ((Set.image e S = S ↔ e x ∈ S) ∧ (Set.image e S = S ∨ Disjoint (Set.image e S) S))) := by
  classical
  intro G _ X _ e x he hec
  -- the image of the orbit of `x` under `e` is the orbit of `e x`
  have himg : Set.image e (MulAction.orbit G x) = MulAction.orbit G (e x) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [MulAction.mem_orbit_iff] at hz
      obtain ⟨g, rfl⟩ := hz
      rw [MulAction.mem_orbit_iff]
      exact ⟨g, (hec g x).symm⟩
    · intro hy
      rw [MulAction.mem_orbit_iff] at hy
      obtain ⟨g, rfl⟩ := hy
      exact ⟨g • x, MulAction.mem_orbit x g, hec g x⟩
  refine ⟨?_, ?_⟩
  · rw [himg, MulAction.orbit_eq_iff]
  · rw [himg]
    exact MulAction.orbit.eq_or_disjoint (e x) x
