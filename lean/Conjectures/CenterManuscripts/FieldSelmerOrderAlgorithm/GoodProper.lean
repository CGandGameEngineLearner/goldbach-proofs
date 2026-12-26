import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Final
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.GoodSpec

namespace SelOrder.Good
noncomputable section
open scoped Classical
open Conjectures.CenterManuscripts PRank PRank.Witness NumberField IntegralOrbit
open WeierstrassCurve hiding IsIntegral


open IsDedekindDomain HeightOneSpectrum UniformSpace

variable {K : Type} [Field K] [NumberField K]
abbrev vnorm (v : Place K) :=
  Valued.toNontriviallyNormedField (v.adicCompletion K) (WithZero (Multiplicative ℤ))

lemma local_compact (v : Place K) : LocallyCompactSpace (v.adicCompletion K) := by
  let q := v.under (𝓞 ℚ)
  have hl : v.asIdeal.LiesOver q.asIdeal := by
    dsimp [q, under];infer_instance
  let f := algebraMap (WithVal (q.valuation ℚ)) (WithVal (v.valuation K))
  have hc : Continuous f := (uniformContinuous_algebraMap_liesOver ℚ K q v).continuous
  let h := (adicCompletion.equiv K v).symm.toRingHom.comp
    ((Completion.mapRingHom f hc).comp (adicCompletion.equiv ℚ q).toRingHom)
  have hcont : Continuous h := by
    apply (adicCompletion.isUniformInducing_toCompletion K v).isInducing.continuous_iff.mpr
    exact (@Completion.continuous_map (WithVal (q.valuation ℚ)) _
      (WithVal (v.valuation K)) _ f).comp
      (adicCompletion.isUniformInducing_toCompletion ℚ q).isInducing.continuous
  letI := h.toAlgebra
  haveI : IsScalarTower ℚ (q.adicCompletion ℚ) (v.adicCompletion K) :=
    .of_algebraMap_eq fun x => by
      apply (adicCompletion.equiv K v).injective
      change _ = Completion.mapRingHom f hc (↑(WithVal.toVal (q.valuation ℚ) x))
      rw [Completion.mapRingHom_coe];rfl
  haveI : ContinuousSMul (q.adicCompletion ℚ) (v.adicCompletion K) := by
    constructor
    simp only [Algebra.smul_def]
    exact (hcont.comp continuous_fst).mul continuous_snd
  haveI : LocallyCompactSpace (q.adicCompletion ℚ) :=
    (Rat.HeightOneSpectrum.adicCompletion.padicEquiv q).toHomeomorph.isOpenEmbedding.locallyCompactSpace
  letI := vnorm q
  exact LocallyCompactSpace.of_finiteDimensional_of_complete (q.adicCompletion ℚ) _

lemma proper (v : Place K) : ProperSpace (v.adicCompletion K) := by
  letI := vnorm v
  have := local_compact v
  exact ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace _

end
end SelOrder.Good
