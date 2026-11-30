import Lib.CM.Colmez.UniformisationPeriodDatum
import Lib.CM.Colmez.FaltingsHeightFunction
import Lib.Shimura.Uniformisation.LieExponential
import Lib.Shimura.AbelianScheme.Pairings

/-!
# The Faltings height of an abelian scheme with a projective embedding exists

Let `A` be an abelian scheme over `Spec 𝓞 K` (`New.IsAbelianScheme`), smooth of relative dimension
`d`, with a projective embedding (`LineBundle.IsProjEmbedding`). Then:

* there is a chart `z : Fin d → Γ(A, V)` at the origin of the generic fibre
  (`New.exists_isLieChart`);
* for every embedding `σ : K →+* ℂ` the fibre of `A` over `ℂ` is an abelian scheme with the
  pulled-back projective embedding, smooth of relative dimension `d`, hence has a uniformisation
  by `ℂ^d` (`LineBundle.IsProjEmbedding.nonempty_uniformisation`);
* so `A` has period data at every embedding (`exists_isPeriodDatum_of_uniformisation`) and
  **some real number is the Faltings height of `A` in the chart `z`**
  (`exists_isLieChart_isFaltingsHeight`).

No hypothesis is left on the complex fibres. With erh-14's uniqueness (the Lie lattice of a smooth
group scheme is a full lattice; `faltingsHeight A` is a function of `A`,
`FaltingsHeightFunction.lean`) this gives `isFaltingsHeight_faltingsHeight_of_isProjEmbedding`:
**`faltingsHeight A` is the Faltings height of `A` in every chart**, for every abelian scheme over
`Spec 𝓞 K` with a projective embedding.
-/

noncomputable section

namespace New.Arakelov

open CategoryTheory AlgebraicGeometry CommRingCat NumberField MonoidalCategory

variable {K : Type} [Field K] [NumberField K] {A : Over (Spec (of (𝓞 K)))} [IsAbelianScheme A]

/-- **Existence of the Faltings height.** An abelian scheme over `Spec 𝓞 K`, smooth of relative
dimension `d`, with a projective embedding, has a chart at the origin of its generic fibre in which
its Faltings height exists. -/
theorem exists_isLieChart_isFaltingsHeight {κ : Type} [Finite κ] {N : LineBundle A.left κ}
    (hN : N.IsProjEmbedding A.hom) {d : ℕ} (hd : SmoothOfRelativeDimension d A.hom) :
    ∃ (V : A.left.Opens) (z : Fin d → Γ(A.left, V)) (m : ℤ → Matrix (Fin d) (Fin d) (of K)),
      IsLieChart A (genericBase K) V z m ∧ ∃ x : ℝ, IsFaltingsHeight A z x := by
  obtain ⟨V, z, m, hm⟩ := exists_isLieChart (O := ℤ) hd (genericBase K)
  have hz : IsLieChart A (genericBase K) V z fun a ↦ (m a).map (𝟙 (of K)) := hm (by simp)
  refine ⟨V, z, _, hz, exists_isFaltingsHeight_of_uniformisation hz fun σ ↦ ?_⟩
  have h := Variety.isGroupBaseChange_counit (O := ℤ) (complexBase σ) (A := A)
  have hN' := hN.of_isPullback h.isPullback
  have hd' : SmoothOfRelativeDimension d ((Over.pullback (complexBase σ)).obj A).hom :=
    MorphismProperty.of_isPullback h.isPullback hd
  exact ⟨_, inferInstance, inferInstance, _, h, hN'.nonempty_uniformisation hd'⟩

/-- **The Faltings height of an abelian scheme with a projective embedding: existence and
uniqueness.** For an abelian scheme `A` over `Spec 𝓞 K`, smooth of relative dimension `d`, with a
projective embedding, the real number `faltingsHeight A` is the Faltings height of `A` computed in
every chart at the origin of the generic fibre (existence: `exists_isLieChart_isFaltingsHeight`;
independence of the chart and of the period data: erh-14's `IsFaltingsHeight.of_chart_of_smooth`
and `faltingsHeight_eq`). -/
theorem isFaltingsHeight_faltingsHeight_of_isProjEmbedding {κ : Type} [Finite κ]
    {N : LineBundle A.left κ} (hN : N.IsProjEmbedding A.hom) {d : ℕ}
    (hd : SmoothOfRelativeDimension d A.hom) {n : ℕ} {V : A.left.Opens}
    {z : Fin n → Γ(A.left, V)} {m : ℤ → Matrix (Fin n) (Fin n) (of K)}
    (hz : IsLieChart A (genericBase K) V z m) : IsFaltingsHeight A z (faltingsHeight A) := by
  obtain ⟨V₀, z₀, m₀, hz₀, x, hx⟩ := exists_isLieChart_isFaltingsHeight hN hd
  obtain rfl := eq_of_isLieChart hz₀ hz
  exact (isFaltingsHeight_faltingsHeight hd hz₀ hx).of_chart_of_smooth hd hz₀ hz

/-- The chart index of an abelian scheme smooth of relative dimension `d` has `d` elements. -/
theorem eq_of_isLieChart_of_smooth {d : ℕ} (hd : SmoothOfRelativeDimension d A.hom) {n : ℕ}
    {V : A.left.Opens} {z : Fin n → Γ(A.left, V)} {m : ℤ → Matrix (Fin n) (Fin n) (of K)}
    (hz : IsLieChart A (genericBase K) V z m) : n = d := by
  obtain ⟨V₀, z₀, m₀, hm₀⟩ := exists_isLieChart (O := ℤ) hd (genericBase K)
  exact (eq_of_isLieChart (hm₀ (φ := 𝟙 (of K)) (by simp)) hz).symm

end New.Arakelov
