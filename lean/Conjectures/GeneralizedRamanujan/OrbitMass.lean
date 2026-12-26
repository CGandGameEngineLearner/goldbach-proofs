import Mathlib

/--
Manuscript correspondence: EDGE-Public, `papers/function-field-ramanujan-and-reciprocity`,
`04-temperedness/paper.md` L161 (Volume 4, B3): for a finite group acting on a set, the
mass of each orbit (orbit cardinality divided by the group order) equals the inverse of
the order of the stabilizer of any representative. This is the function-field analogue
of the Plancherel / Weyl integration formula used in step C3 (generic temperedness).

Formal proof: use Mathlib's orbit-stabilizer theorem
`MulAction.card_orbit_mul_card_stabilizer_eq_card_group` together with the group
isomorphism `MulAction.stabilizerEquivStabilizer` between the stabilizers of two points
lying in the same orbit.
-/
theorem Conjectures.GeneralizedRamanujan.OrbitMass : (by
  classical
  exact ∀ (G : Type) [Group G] [Fintype G] (X : Type) [MulAction G X] (x : X), ∀ y ∈ MulAction.orbit G x, (Nat.card (MulAction.orbit G x) : ℚ) / Fintype.card G = 1 / (Nat.card (MulAction.stabilizer G y) : ℚ)) := by
  classical
  intro G _ _ X _ x y hy
  haveI : Fintype (MulAction.orbit G x) := (Set.finite_range _).fintype
  obtain ⟨g, rfl⟩ := hy
  -- Orbit-stabilizer theorem in Mathlib.
  have hOS : Fintype.card (MulAction.orbit G x) * Fintype.card (MulAction.stabilizer G x)
      = Fintype.card G :=
    MulAction.card_orbit_mul_card_stabilizer_eq_card_group G x
  -- Stabilizers of points in the same orbit are isomorphic, hence equinumerous.
  have hstab : Nat.card (MulAction.stabilizer G (g • x))
      = Nat.card (MulAction.stabilizer G x) :=
    (Nat.card_congr (MulAction.stabilizerEquivStabilizer (G := G) (g := g)
      (a := x) (b := g • x) rfl).toEquiv).symm
  -- Cast the orbit and stabilizer cardinalities to `Fintype.card`.
  rw [Nat.card_eq_fintype_card, hstab, Nat.card_eq_fintype_card]
  have hB : (0 : ℚ) < (Fintype.card (MulAction.stabilizer G x) : ℚ) := by
    have hne : Nonempty (MulAction.stabilizer G x) := ⟨⟨1, MulAction.one_smul x⟩⟩
    exact_mod_cast Fintype.card_pos_iff.mpr hne
  have hC : (0 : ℚ) < (Fintype.card G : ℚ) := by
    have hne : Nonempty G := ⟨1⟩
    exact_mod_cast Fintype.card_pos_iff.mpr hne
  have hOSq : (Fintype.card (MulAction.orbit G x) : ℚ)
      * (Fintype.card (MulAction.stabilizer G x) : ℚ) = (Fintype.card G : ℚ) := by
    exact_mod_cast hOS
  rw [div_eq_div_iff hC.ne' hB.ne']
  linarith [hOSq]
