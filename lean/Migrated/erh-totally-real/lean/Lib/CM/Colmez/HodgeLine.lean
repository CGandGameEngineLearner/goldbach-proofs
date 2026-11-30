import Lib.General.NumberTheory.HermitianLattices

/-!
# The Hodge line of a point of an arithmetic curve, as a hermitian lattice of rank one

In Yuan–Zhang, *On the averaged Colmez conjecture*, Theorems 1.6 and 1.7 are two evaluations of one
number, the height `h_{L̄_U}(P_U)` of the CM point `P_U` of the Shimura curve `X_U` for the
arithmetic Hodge bundle `L̄_U` (Theorem 4.7). If the CM point is defined over a number field `K`
and `P̄ : Spec 𝓞 K → 𝒳_U` is its closure in the integral model, `P̄^* L̄_U` is a hermitian line
bundle on `Spec 𝓞 K`: a rank-one `𝓞 K`-lattice in a one-dimensional `K`-vector space, with a
hermitian metric at every embedding `σ : K →+* ℂ` (from `‖dz‖ = 2 Im z`), and the source's
height is `h_{L̄_U}(P_U) = deĝ(P̄^* L̄_U) / [K : F]`: the degree is divided by the degree over the
totally real field `F` (p. 4 of the source: `1 / [F(P_U) : F]`), not over `ℚ`.

`HodgeLine K` is the type of such data, written in the coordinate of a generator of the
`K`-line: a submodule of `K` and a family of hermitian forms on `K`. `HodgeLine.height` is its
normalised Arakelov degree (`New.Arakelov.deg`), which divides by `[K : ℚ]`. So
**the source's height is `[F : ℚ] · HodgeLine.height`**, and a statement that equates
`HodgeLine.height` with the right side of Theorem 1.6 or 1.7 (both in the source's normalisation,
of size `[F : ℚ]`) must carry this factor. (Until 28 November 2026 this docstring said
`h_{L̄_U}(P_U) = deĝ / [K : ℚ]`, which is wrong for `F ≠ ℚ`; found by erh-14.)
This is the common Lean type of the number `H` of
`ERH.Colmez.cancel_hodge_height`: Theorem 1.6 (erh-15) and Theorem 1.7 (erh-26) have to be stated
for one and the same term of this type, constructed from the integral model.

Nothing is proved here; the construction of the Hodge line of the CM point is the foundation
owned by erh-15 (integral model of the curve, Theorem 4.7).
-/

noncomputable section

namespace New.Arakelov

open NumberField

/-- A hermitian `𝓞 K`-lattice of rank one, in a coordinate: the pull-back of a hermitian line
bundle of an arithmetic curve along an `𝓞 K`-point. -/
structure HodgeLine (K : Type*) [Field K] [NumberField K] where
  /-- The lattice, a submodule of the one-dimensional space `K`. -/
  lattice : Submodule (𝓞 K) K
  /-- The hermitian forms at the complex embeddings. -/
  metric : HermFam K K

/-- The height of a Hodge line: its normalised Arakelov degree, divided by `[K : ℚ]`.
Yuan–Zhang's `h_{L̄_U}(P_U)` (divided by `[K : F]`) is `[F : ℚ]` times this. -/
def HodgeLine.height {K : Type*} [Field K] [NumberField K] (H : HodgeLine K) : ℝ :=
  deg H.metric H.lattice

end New.Arakelov
