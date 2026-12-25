import Mathlib
import Conjectures.Bsd.LfunctionRational.Part57

/-!
Reuses verified module `Conjectures.Bsd.LfunctionRational.Part57`
(`OAI.NumberTheory.RankCircuits.XL.Reef.geometry`, Apache-2.0,
from `openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2`).
-/

theorem Conjectures.CenterManuscripts.FieldDivisionGeometry : (by
  classical
  exact ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic], ∀ m : ℕ, 2 ≤ m → let B := (E.toAffine.baseChange (AlgebraicClosure K)).Point; ∀ P : B, Finite {Q : B // m • Q = P} ∧ Nat.card {Q : B // m • Q = P} = m^2) := by
  classical
  intro K _ _ E _ m hm B P
  have hm0 : m ≠ 0 := by omega
  haveI : (E.baseChange (AlgebraicClosure K)).IsElliptic :=
    ⟨by simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ] using
      E.isUnit_Δ.map (algebraMap K (AlgebraicClosure K))⟩
  have hfib : OAI.NumberTheory.RankCircuits.XL.Reef.Fibrous
      (OAI.NumberTheory.RankCircuits.XL.Reef.Pt (E.baseChange (AlgebraicClosure K))) :=
    OAI.NumberTheory.RankCircuits.XL.Reef.geometry.fibrous (E.baseChange (AlgebraicClosure K))
  exact ⟨hfib.finite hm0 P, hfib m hm0 P⟩
