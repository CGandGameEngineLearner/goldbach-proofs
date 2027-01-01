import GoodRestriction
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Module Integration
open scoped Matrix.Norms.Operator
variable {F : Type} [Field F] {m n r : ℕ} {B : MatrixFrame F m}
    {G : QuasiSplitModel F n}

abbrev taut (B : MatrixFrame F m) : inside B.G B.J →* End ℂ (Fin m → ℂ) :=
  (Units.coeHom _).comp (B.G.subtype.comp (inside B.G B.J).subtype)

theorem taut_rational : RationalSingle (taut B) := by
  intro x l
  let f : End ℂ (Fin m → ℂ) →ₗ[ℂ] ℂ := l.comp (show End ℂ (Fin m → ℂ) →ₗ[ℂ] (Fin m → ℂ) from { toFun := fun A => A x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl })
  let p : TuplePolynomial (End ℂ (Fin m → ℂ)) 1 := MvPolynomial.X (0,true,f)
  refine ⟨⟨tupleFunction B.G p,⟨p,rfl⟩⟩,fun a => ?_⟩
  exact MvPolynomial.eval_X _

theorem taut_diff : SingleDiff (taut B) Matrix.toLinAlgEquiv'.toLinearMap := by
  intro u hu _ _ Y hd l
  let f := (l.comp (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin m)).toLinearMap).toContinuousLinearMap
  exact f.hasFDerivAt.comp_hasDerivAt 0 hd

theorem based_faithful (D : BasedDual G B r) : TangentTraceFaithful B.J := by
  intro X hx he
  obtain ⟨Y,rfl⟩ := (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin m)).surjective X
  exact (taut_diff (B := B)).trace_faithful D.target taut_rational D.red
    ⟨tangent_to_lie hx,fun Z hz => he _ (lie_tangent hz)⟩
