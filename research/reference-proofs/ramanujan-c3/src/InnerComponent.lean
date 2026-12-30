import ChartCharacter
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Matrix.GeneralLinearGroup Field
noncomputable section
variable {F K E : Type} [Field F] [Field K] [Field E] {n : ℕ} (H : GroupModel F n)

variable {H} {a : InnerCocycle H} (P : InnerPresentation a)


theorem inner_component (x : P.model.points F) (c : RationalCharacter H)
    (r : Fˣ) (hr : algebraMap F (AlgebraicClosure F) r.val = (c.χ _ (innerPoint P x)).val)
    (v : Ramanujan.Place F) (y : H.localPoints v)
    (hy : y.val = P.b v * (P.model.atLocal v x).val * (P.b v)⁻¹) :
    c.component v y = Units.map (embedLocal v).toMonoidHom r := by
  let K := LocalField v
  let : Algebra F K := (embedLocal v).toAlgebra
  let E := AlgebraicClosure K
  let j := algebraMap K E
  have hj : j.comp (algebraMap F K) = algebraMap F E := by
    exact (IsScalarTower.algebraMap_eq F K E).symm
  obtain ⟨i,hi⟩ := P.chart v
  apply Units.ext
  refine char_across H c i j hj y (innerPoint P x) ⟨_,hi⟩ ?_ r hr
  rw [hy]
  exact chart_matrix i j hj x.val (P.b v) P.u
