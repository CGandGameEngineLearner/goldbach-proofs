import Mathlib
import Conjectures.SampleCompression.RadiusThreePairs.Transfer
import Conjectures.SampleCompression.RadiusThreePairs.Reconstruction

/-- A common radius-three ball permits exact pair reconstruction, even
on infinite samples satisfying just the indicated local conditions. -/
theorem Conjectures.SampleCompression.RadiusThreePairs : (by
  classical
  let VC2 (X : Type) (C : Set (X → Bool)) :=
    ∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ C, ∀ x ∈ D, h x = f x) → D.card ≤ 2
  let Fits {X : Type} (h : X → Bool) (T : Finset (X × Bool)) :=
    ∀ x c, (x,c) ∈ T → h x = c
  exact ∀ (X : Type) (C : Set (X → Bool)) (b : X → Bool), VC2 X C →
    (∀ h ∈ C, ∀ D : Finset X, (∀ x ∈ D, h x ≠ b x) → D.card ≤ 3) →
    ∃ g : Finset (X × Bool) → X → Bool, ∀ S : Set (X × Bool), S.Nontrivial →
      (∀ D : Finset X, (∀ x ∈ D, (x, !b x) ∈ S) → D.card ≤ 3) →
      (∀ U : Finset (X × Bool), (↑U : Set (X × Bool)) ⊆ S → U.card ≤ 3 →
        ∃ h ∈ C, Fits h U) →
      ∃ T : Finset (X × Bool), (↑T : Set (X × Bool)) ⊆ S ∧ T.card = 2 ∧
        ∀ x c, (x,c) ∈ S → g T x = c) := by
  classical
  exact fun _ C b vc rad => PairBall.lift_local (fun _ hs hv => PairBall.radius_pairs hs hv) C b vc rad
