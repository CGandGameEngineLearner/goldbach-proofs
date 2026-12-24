import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Torsion

open scoped WeierstrassCurve.Affine

namespace MazurTorsion

def cyclicOrders : Finset ℕ :=
  {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12}

def bicyclicParameters : Finset ℕ :=
  {1, 2, 3, 4}

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

abbrev RationalTorsion :=
  AddCommGroup.torsion (E⁄ℚ).Point

def HasMazurClassification : Prop :=
  (∃ n ∈ cyclicOrders, Nonempty (RationalTorsion E ≃+ ZMod n)) ∨
    ∃ m ∈ bicyclicParameters, Nonempty (RationalTorsion E ≃+ (ZMod 2 × ZMod (2 * m)))

def HasMazurClassificationIfFinite : Prop :=
  ∀ _h : (AddCommGroup.torsion (E⁄ℚ).Point : Set (E⁄ℚ).Point).Finite,
    HasMazurClassification E

omit [E.IsElliptic] in

theorem torsion_ncard_le_of_classification (h : HasMazurClassification E) :
    (AddCommGroup.torsion (E⁄ℚ).Point : Set (E⁄ℚ).Point).ncard ≤ 16 := by
  change Nat.card (RationalTorsion E) ≤ 16
  rcases h with ⟨n, hn, ⟨e⟩⟩ | ⟨m, hm, ⟨e⟩⟩
  · rw [Nat.card_congr e.toEquiv, Nat.card_zmod]
    simp only [cyclicOrders, Finset.mem_insert, Finset.mem_singleton] at hn
    omega
  · rw [Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
    simp only [bicyclicParameters, Finset.mem_insert, Finset.mem_singleton] at hm
    omega

omit [E.IsElliptic] in

theorem torsion_ncard_le_of_classification_if_finite
    (h : HasMazurClassificationIfFinite E) :
    (AddCommGroup.torsion (E⁄ℚ).Point : Set (E⁄ℚ).Point).ncard ≤ 16 := by
  rcases (AddCommGroup.torsion (E⁄ℚ).Point : Set (E⁄ℚ).Point).finite_or_infinite with
    hfinite | hinfinite
  · exact torsion_ncard_le_of_classification E (h hfinite)
  · rw [hinfinite.ncard]
    omega

end MazurTorsion
