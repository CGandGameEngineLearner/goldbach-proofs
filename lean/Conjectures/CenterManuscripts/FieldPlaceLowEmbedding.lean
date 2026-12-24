import Mathlib
import Conjectures.CenterManuscripts.FieldPoleAlternatives
import Conjectures.CenterManuscripts.FieldPoleCubicEmbedding
import Conjectures.CenterManuscripts.FieldPolePrincipalParts
import Conjectures.CenterManuscripts.FieldPoleSimpleEmbedding
import Conjectures.CenterManuscripts.FieldPoleCubicGenerators

/- We use these verified community results by their canonical submission IDs.
Conjectures.CenterManuscripts.FieldPoleAlternatives  @carl-joseph-lee sub_cae3004c7f6a535ec3e42077c9ae0f17
Conjectures.CenterManuscripts.FieldPoleCubicEmbedding  @carl-joseph-lee sub_dbb21006c8d18ce875b4a796fcb32c2b
Conjectures.CenterManuscripts.FieldPolePrincipalParts  @carl-joseph-lee sub_f031bd74742864f4acdcc6c9cc535d21
Conjectures.CenterManuscripts.FieldPoleSimpleEmbedding  @fyyyaug sub_d2ea3f01db57b235cf8a390962c41dc5
Conjectures.CenterManuscripts.FieldPoleCubicGenerators  @carl-joseph-lee sub_d2a8cb23075a8a890b590ef445a63979
We use the canonical generator theorem to avoid duplicating its proof. -/

theorem Conjectures.CenterManuscripts.FieldPlaceLowEmbedding : (by
  classical
  exact let V := fun (K F : Type) [Field K] [Field F] [Algebra K F] => {v : Subalgebra K F // v ≠ ⊤ ∧ ∀ x : F, x ∈ v ∨ x⁻¹ ∈ v}; let R := fun (K F : Type) [Field K] [Field F] [Algebra K F] => {v : V K F | Nonempty (↥v.1 →ₐ[K] K)}; let genus := fun (K F : Type) [Field K] [Field F] [Algebra K F] => let A := Submodule.span K {f : V K F → F | {v | f v ∉ v.1}.Finite}; let B := Submodule.span K {f : V K F → F | ∃ c : F, ∀ v, f v - c ∈ v.1}; Module.finrank K (A ⧸ B.comap A.subtype); ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FiniteDimensional (RatFunc K) F], (R K F).Nonempty → genus K F ≤ 1 → let L := AlgebraicClosure K; ∃ (E : WeierstrassCurve L) (_e : E.IsElliptic) (i : F →+* E.toAffine.FunctionField), ∀ z : K, i (algebraMap K F z) = algebraMap L E.toAffine.FunctionField (algebraMap K L z)) := by
  intro V R genus K F _ _ _ _ _ _ _ hR hg
  obtain ⟨v, hv⟩ := hR
  obtain ⟨t, ht, ha⟩ := Conjectures.CenterManuscripts.FieldPoleAlternatives
    Conjectures.CenterManuscripts.FieldPolePrincipalParts K F v hv hg
  by_cases hs : ∃ x : F, (∀ w : V K F, w ≠ v → x ∈ w.1) ∧ x / t^1 ∈ v.1 ∧ (x = t^1 ∨ (x / t^1 - 1)⁻¹ ∉ v.1)
  · exact Conjectures.CenterManuscripts.FieldPoleSimpleEmbedding K F v hv t ht hs
  · obtain ⟨x,y,hx,hy⟩ := ha.resolve_left hs
    exact Conjectures.CenterManuscripts.FieldPoleCubicEmbedding K F x y
      (Conjectures.CenterManuscripts.FieldPoleCubicGenerators K F v hv t ht hs x y hx hy)
