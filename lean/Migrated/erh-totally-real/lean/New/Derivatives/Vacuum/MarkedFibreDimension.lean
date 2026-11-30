import Lib.Shimura.AbelianScheme.NumberRingDimension
import Lib.Shimura.AbelianScheme.GlobalGoodLineBundle
import Lib.Shimura.Uniformisation.LieExponential
import New.Derivatives.Vacuum.ProjectiveSignedThetaDivisor

/-! # Relative dimension of the marked theta model

The marked uniformisation and the Lie exponential of the projective complex
fibre count the same two-torsion group. This fixes the relative dimension of
the abelian scheme over the whole number ring.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry NumberField New

namespace ERH.VacuumDescent.CubicalFibreModel

theorem HasMarkedThetaPowers.relativeDimension
    {E K : Type} [Field E] [CMType E] [WeilData E] [Field K] [NumberField K] {σ : K →+* ℂ}
    {D : PrincipalThetaModel K}
    {u : Uniformisation ((Over.pullback (complexBase σ)).obj D.group) (InfinitePlace E × Unit → ℂ)}
    (h : HasMarkedThetaPowers (E := E) D u) :
    SmoothOfRelativeDimension (Fintype.card (InfinitePlace E)) D.group.hom := by
  obtain ⟨g, hg⟩ := IsAbelianScheme.exists_relativeDimension_numberRing D.group
  obtain ⟨_, _, J, hfin, N, _, emb, _⟩ := h
  let Y := (Over.pullback (complexBase σ)).obj D.group
  let : IsAbelianScheme Y := isAbelianScheme_pullback (complexBase σ) D.group
  have hg' : SmoothOfRelativeDimension g Y.hom :=
    inferInstanceAs (SmoothOfRelativeDimension g (Limits.pullback.snd D.group.hom (complexBase σ)))
  let v := (emb.nonempty_uniformisation hg').some
  have hcard := (u.card_torsion (m := 2) (by decide)).symm.trans (v.card_torsion (m := 2) (by decide))
  have he := Nat.pow_right_injective (by decide : 2 ≤ 2) hcard
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_unit, mul_one, Fintype.card_fin] at he
  exact (Nat.mul_right_cancel (by decide : 0 < 2) he).symm ▸ hg

end ERH.VacuumDescent.CubicalFibreModel
