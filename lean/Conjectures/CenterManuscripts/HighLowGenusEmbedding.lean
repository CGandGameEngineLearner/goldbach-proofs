import Mathlib
import Conjectures.CenterManuscripts.PlaceUniformizerInverse
import Conjectures.CenterManuscripts.PlacePrincipalPartsFinite
import Conjectures.CenterManuscripts.PlacePoleAlternatives
import Conjectures.CenterManuscripts.PlaceSimplePoleEmbedding
import Conjectures.CenterManuscripts.PlacePoleCubicGenerators
import Conjectures.CenterManuscripts.PlaceCubicFieldEmbedding

open Conjectures.CenterManuscripts

theorem Conjectures.CenterManuscripts.HighLowGenusEmbedding : (by
  classical
  exact let V := fun (F : Type) [Field F] [Algebra ℚ F] => {v : Subalgebra ℚ F // v ≠ ⊤ ∧ ∀ x : F, x ∈ v ∨ x⁻¹ ∈ v}; let R := fun (F : Type) [Field F] [Algebra ℚ F] => {v : V F | Nonempty (↥v.1 →ₐ[ℚ] ℚ)}; let genus := fun (F : Type) [Field F] [Algebra ℚ F] => let A := Submodule.span ℚ {f : V F → F | {v | f v ∉ v.1}.Finite}; let B := Submodule.span ℚ {f : V F → F | ∃ c : F, ∀ v, f v - c ∈ v.1}; Module.finrank ℚ (A ⧸ B.comap A.subtype); ∀ (F : Type) [Field F] [Algebra ℚ F] [Algebra (RatFunc ℚ) F] [IsScalarTower ℚ (RatFunc ℚ) F] [FiniteDimensional (RatFunc ℚ) F], (R F).Nonempty → genus F ≤ 1 → ∃ (E : WeierstrassCurve (AlgebraicClosure ℚ)) (_e : E.IsElliptic), Nonempty (F →ₐ[ℚ] E.toAffine.FunctionField)) := by

  classical
  intro V R genus F _ _ _ _ _ hR hG
  obtain ⟨v,hv⟩ := hR
  obtain ⟨t,ht⟩ := PlaceUniformizerInverse F v hv
  have alt := PlacePoleAlternatives PlacePrincipalPartsFinite F v hv t ht hG
  by_cases h : ∃ x : F, (∀ w : V F, w ≠ v → x ∈ w.1) ∧ x / t^1 ∈ v.1 ∧
      (x = t^1 ∨ (x / t^1 - 1)⁻¹ ∉ v.1)
  · exact PlaceSimplePoleEmbedding F v hv t ht h
  · obtain ⟨x,y,hx,hy⟩ := alt.resolve_left h
    exact PlaceCubicFieldEmbedding F x y (PlacePoleCubicGenerators F v hv t ht h x y hx hy)
