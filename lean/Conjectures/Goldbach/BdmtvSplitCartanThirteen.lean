import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage1.Main
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DiskElimination

-- SPDX-License-Identifier: Apache-2.0

theorem Conjectures.Goldbach.BdmtvSplitCartanThirteen : (by
  classical
  exact
    let p : ℕ := 13
    let K := AlgebraicClosure ℚ
    let T (E : WeierstrassCurve ℚ) : AddSubgroup (E.toAffine.baseChange K).Point :=
      ((p:ℤ) • AddMonoidHom.id (E.toAffine.baseChange K).Point).ker
    let act (E : WeierstrassCurve ℚ) (g : K ≃ₐ[ℚ] K) (P : T E) : T E :=
      let h := WeierstrassCurve.Affine.Point.map (W' := E.toAffine) g.toAlgHom
      ⟨h P.val, by
        change (p:ℤ) • h P.val = 0
        rw [← map_zsmul,show (p:ℤ) • P.val = 0 from P.property,map_zero]⟩
    ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
      (∃ (e : T E ≃+ (Fin 2 → ZMod p)) (U V : Submodule (ZMod p) (Fin 2 → ZMod p)),
        U ≠ ⊥ ∧ V ≠ ⊥ ∧ IsCompl U V ∧
        ∀ g : K ≃ₐ[ℚ] K,
          let sends (D R : Submodule (ZMod p) (Fin 2 → ZMod p)) :=
            ∀ v ∈ D, e (act E g (e.symm v)) ∈ R
          (sends U U ∧ sends V V) ∨ (sends U V ∧ sends V U)) →
        ∃ n : ℤ, E.j = (n:ℚ)) := by
  exact BdmtvSplitCartan13.Stage1.stage1_moduli_reduction
    BdmtvSplitCartan13.Stage4.qf_rational_points
