import Lib.Shimura.Uniformisation.LieExponential
import New.Derivatives.Vacuum.CubicalFibreUniformisation

/-!
# The complex uniformisation with half-ideal periods, from any uniformisation

`ERH.VacuumDescent.CubicalFibreModel.HasCMUniformisation` asks for a uniformisation of the complex
fibre of a cubical fibre model by `ℂ^(Φ × Unit)` whose period lattice is the lattice of the Weil
dictionary. This file shows that it is enough to know the period lattice of one uniformisation up
to a complex linear isomorphism.

## Main statements

* `New.Uniformisation.ofLinearEquiv`: a uniformisation by `W` and a continuous linear isomorphism
  `T : V ≃ W` give a uniformisation by `V`, with lattice the preimage of the lattice.
* `ERH.VacuumDescent.CubicalFibreModel.HasCMUniformisation.of_linearEquiv`: if the complex fibre of
  the model has a uniformisation `u₀` by `W` and `T : ℂ^(Φ × Unit) ≃ W` is a complex linear
  isomorphism carrying the lattice of the Weil dictionary onto the lattice of `u₀`, then the model
  has the complex uniformisation with half-ideal periods.
* `ERH.VacuumDescent.CubicalFibreModel.HasCMUniformisation.of_isProjEmbedding`: the same when the
  complex fibre is smooth of relative dimension `d` and projectively embedded, the uniformisation
  by `ℂ^d` being supplied by `New.LineBundle.IsProjEmbedding.nonempty_uniformisation`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory NumberField New New.Space

namespace New

variable {A : Over (Spec (CommRingCat.of ℂ))} [AddObj A] {V W : Type} [FinComplexSpace V]
  [FinComplexSpace W]

/-- A continuous complex linear isomorphism, as a continuous real linear isomorphism. -/
def complexToRealEquiv (T : V ≃L[ℂ] W) : V ≃L[ℝ] W :=
  { T.toLinearEquiv.restrictScalars ℝ with
    continuous_toFun := T.continuous
    continuous_invFun := T.symm.continuous }

/-- Transport of a uniformisation along a continuous complex linear isomorphism of the
uniformising spaces: the lattice is the preimage of the lattice. -/
def Uniformisation.ofLinearEquiv (u : Uniformisation A W) (T : V ≃L[ℂ] W) :
    Uniformisation A V where
  expMap := u.expMap.comp (T : V →L[ℂ] W).toLinearMap.toAddMonoidHom
  lattice := ZLattice.comap ℝ u.lattice (complexToRealEquiv T).toLinearMap
  isFullRankLattice := { toDiscreteTopology := inferInstance, toIsZLattice := inferInstance }
  surjective := u.surjective.comp T.surjective
  eq_zero_iff z := by
    change T z ∈ u.lattice ↔ u.expMap (T z) = 0
    exact u.eq_zero_iff (T z)
  immersive z := by
    refine ⟨(u.holomorphicAt (T z)).comp ((T : V →L[ℂ] W).analyticAt z), fun v hv ↦ ?_⟩
    have h := (isJet_comp_iff (φ := atGeneric u.expMap) (v := v)
      (T : V →L[ℂ] W).hasFDerivAt (u.holomorphicAt (T z))).1 hv
    exact T.injective (((u.immersive (T z)).2 (T v) h).trans (map_zero T).symm)
  universal γ hγ := by
    obtain ⟨F, hF⟩ := u.universal γ hγ
    exact ⟨(T.symm : W →L[ℂ] V).comp F, fun z ↦ by simpa using hF z⟩

@[simp]
lemma Uniformisation.mem_lattice_ofLinearEquiv (u : Uniformisation A W) (T : V ≃L[ℂ] W) (z : V) :
    z ∈ (u.ofLinearEquiv T).lattice ↔ T z ∈ u.lattice := Iff.rfl

end New

namespace ERH.VacuumDescent.CubicalFibreModel

variable {K : Type} [Field K] {σ : K →+* ℂ} {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
  {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- **The complex uniformisation with half-ideal periods from any uniformisation.** If the complex
fibre of the model has a uniformisation `u₀` by a space `W`, and `T` is a complex linear
isomorphism from `ℂ^(Φ × Unit)` onto `W` that carries the lattice of the Weil dictionary onto the
period lattice of `u₀`, then the model has the complex uniformisation with half-ideal periods. -/
theorem HasCMUniformisation.of_linearEquiv {P : Parameters k} {n : ℕ} {W : Type}
    [FinComplexSpace W]
    (u₀ : Uniformisation ((Over.pullback (complexBase σ)).obj M.group) W)
    (T : (InfinitePlace (P.E n) × Unit → ℂ) ≃L[ℂ] W)
    (hT : ∀ z, T z ∈ u₀.lattice ↔ z ∈ realLattice (P.E n) Unit) :
    HasCMUniformisation σ M P n :=
  ⟨u₀.ofLinearEquiv T, Submodule.ext fun z ↦ by rw [Uniformisation.mem_lattice_ofLinearEquiv, hT]⟩

/-- **The complex uniformisation with half-ideal periods from a projective embedding.** Let the
complex fibre of the model be smooth of relative dimension `d` and embedded in projective space by
a linear system `N`; then it is uniformised by `ℂ^d`
(`New.LineBundle.IsProjEmbedding.nonempty_uniformisation`). If for every uniformisation `u₀` by
`ℂ^d` some complex linear isomorphism `ℂ^(Φ × Unit) ≃ ℂ^d` carries the lattice of the Weil
dictionary onto the period lattice of `u₀` (the period lattice is that of the type
`(𝓞_E, Φ, I⁻¹)`), then the model has the complex uniformisation with half-ideal periods. -/
theorem HasCMUniformisation.of_isProjEmbedding {P : Parameters k} {n : ℕ} {ι : Type} [Finite ι]
    {N : LineBundle ((Over.pullback (complexBase σ)).obj M.group).left ι} {d : ℕ}
    (hN : N.IsProjEmbedding ((Over.pullback (complexBase σ)).obj M.group).hom)
    (hd : SmoothOfRelativeDimension d ((Over.pullback (complexBase σ)).obj M.group).hom)
    (hT : ∀ u₀ : Uniformisation ((Over.pullback (complexBase σ)).obj M.group) (Fin d → ℂ),
      ∃ T : (InfinitePlace (P.E n) × Unit → ℂ) ≃L[ℂ] (Fin d → ℂ),
        ∀ z, T z ∈ u₀.lattice ↔ z ∈ realLattice (P.E n) Unit) :
    HasCMUniformisation σ M P n := by
  obtain ⟨u₀⟩ := hN.nonempty_uniformisation hd
  obtain ⟨T, hT⟩ := hT u₀
  exact HasCMUniformisation.of_linearEquiv u₀ T hT

end ERH.VacuumDescent.CubicalFibreModel
