import New.Reduction.Data.AdmissibleData

/-!
# Signed powers on the cyclotomic labels of the marked places

The local crystalline reader and the lower-witness near pairs use the same certificate on the
coordinate image of the marked places. Repetitions of labels are allowed in all three positions.
-/

/-- A small-prime certificate on the thinned set of conductor labels. The base label and its
two signed returns may coincide. The two signs are independent. -/
def New.Selmer.SignedLabelCertificate (N ℓ R : ℕ) (C : Set (ZMod N)ˣ) : Prop :=
  ∀ i j : ℕ, 0 < i → i < j → j < R →
    ¬∃ w ∈ C, ∃ v ∈ C, ∃ u ∈ C, ∃ ε ε' : ℤˣ,
      (ZMod.unitsMap (Nat.ordCompl_dvd N ℓ) (v / w)).val = (ε : ℤ) * ℓ ^ i ∧
      (ZMod.unitsMap (Nat.ordCompl_dvd N ℓ) (u / w)).val = (ε' : ℤ) * ℓ ^ j

/-- The sparsity field of the native datum certifies its set of marked cyclotomic labels at each
small prime. This image forgets the native row, so two distinct places can have the same label. -/
theorem New.Data.signedLabelCertificate {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : Parameters k} (D : Data P) {p : ℕ} (hp : p.Prime)
    (hsmall : p ≤ D.k * D.t) :
    Selmer.SignedLabelCertificate D.q₁ p (l₀ D.towerExp)
      (P.placeCoord D.towerExp '' (D.bPlaces : Set _)) := by
  rintro i j hi hij hj ⟨_, ⟨w, hw, rfl⟩, _, ⟨v, hv, rfl⟩, _, ⟨u, hu, rfl⟩, ε, ε', h₁, h₂⟩
  exact D.sparse p hp hsmall i j hi hij hj ⟨w, hw, v, hv, u, hu, ε, ε', h₁, h₂⟩

/-- The lower bound on the number of marked places guarantees a marked label at every stage. -/
theorem New.Data.bPlaces_nonempty {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : Parameters k} (D : Data P) : D.bPlaces.Nonempty := by
  by_contra hempty
  have hpos : 0 < (towerDeg D.towerExp : ℝ) := Nat.cast_pos.2 (NeZero.pos _)
  exact hpos.not_ge (by
    simpa [Finset.not_nonempty_iff_eq_empty.mp hempty] using D.towerDeg_le_card_bPlaces_mul)
