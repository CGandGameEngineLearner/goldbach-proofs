-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.Statement.TangentLines
import GaussianModel.Foundations.Statement.FieldOfIntegers
import GaussianModel.Foundations.Statement.LinesOfPrimes

namespace GaussianFoundations.Moduli
open Filter Galois Lines Places Integers
variable {L L' : Lin} [World L] [Sheaves L] [Places L] [World L'] [Sheaves L'] [Places L']

def IsomorphicLines {Ω : Lin} [Tensor Ω] [Complete Ω] (A A' : Flags Ω) : Prop := A.HasGraph A' ∧ ((⊤ : SubField Ω).Rich → A.StrictlyIsomorphic A')

structure HasTangent (c : SmoothCurve L) {Φ : Lin} [Tensor Φ] (x : c.Valued Φ) : Prop where
  exists_line : ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (y : c.Valued Ω) (A : Flags Ω),
    (⊤ : SubField Ω).Rich ∧ c.SamePoint x y ∧ A.unit = 1 ∧ c.IsTangent y A
  enlarge {K : Lin} [Tensor K] {y : c.Valued K} : c.SamePoint x y → ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (j : SitedFieldEmbedding K Ω) (A : Flags Ω),
    ((⊤ : SubField K).Rich → (⊤ : SubField Ω).Rich) ∧ A.unit = 1 ∧ c.IsTangent (c.extend j y) A
  rescale {Ω : Lin} [Tensor Ω] [Complete Ω] {y : c.Valued Ω} {A A' : Flags Ω} {ξ : ℝ} : c.SamePoint x y → c.IsTangent y A →
    c.IsTangent (c.shift ξ y) A' → IsomorphicLines A (A'.rescale (Real.exp ξ))
  converse {Ω : Lin} [Tensor Ω] [Complete Ω] {y : c.Valued Ω} {A A' : Flags Ω} {ξ : ℝ} : c.SamePoint x y → c.IsTangent y A →
    A'.IsLine → A.HasGraph (A'.rescale (Real.exp ξ)) → c.IsTangent (c.shift ξ y) A'

structure HasTangentOfPeriodsNeTop (c : SmoothCurve L) {Φ : Lin} [Tensor Φ] (x : c.Valued Φ) : Prop where
  tangent : c.periods x ≠ ⊤ → HasTangent c x
  length {ℓ : ℝ} : Flow.line.HasLength (c.periods x) ℓ → ∃ p n : ℕ, p.Prime ∧ ℓ = Real.log (p ^ n)
  char {p n : ℕ} {Ω : Lin} [Tensor Ω] [Complete Ω] {y : c.Valued Ω} {A : Flags Ω} : p.Prime →
    Flow.line.HasLength (c.periods x) (Real.log (p ^ n)) → c.SamePoint x y → c.IsTangent y A → IsomorphicLines A (A.rescale p)

structure CurveModuliProperties (c : SmoothCurve L) : Prop where
  stages : c.stages.NeBot
  place (v : L.Place) : HasTangentOfPeriodsNeTop c (c.place v)
  regular {Φ : Lin} [Tensor Φ] (x : c.Valued Φ) : c.IsRegular x → HasTangentOfPeriodsNeTop c x
  infinite : {p | c.HasChar p}.Infinite

def Extends {L₀ : Lin} [World L₀] {k F : SubField L₀} (τ : PartialFieldEmb F L) (e : PartialFieldEmb k L) : Prop :=
  ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L₀.Sub ι⦄, k X → τ X = e X

structure CurveModuliStructure (c : SmoothCurve L) : Prop where
  generic : HasTangent c (c.embed ((SitedFieldEmbedding.id L).toPartialFieldEmb c.field))
  unique : ∃! M, c.IsModuli M
  consts_lt {M} : c.IsModuli M → c.consts < M
  flow {M} {ι : Type} [Finite ι] (ξ) {X : L.Sub ι} : c.IsModuli M → M X → M (c.flow ξ X)
  rich {F} : c.consts ≤ F → F ≤ c.field → F.Rich
  finite {M} : c.IsModuli M → FiniteOver M c.field
  integers {M} {L₀ : Lin} [World L₀] [Large L₀] (Θ : Integers.Theta L₀) (e : PartialFieldEmb (constants L₀) L) : c.IsModuli M → e.range ≤ c.consts →
    ∃ τ : PartialFieldEmb Θ.field L, Extends τ e ∧ M = c.consts ⊔ τ.range ∧ ∀ t ξ, τ (Θ.A (t + ξ)) = c.flow ξ (τ (Θ.A t))

def Commutes (c : SmoothCurve L) (c' : SmoothCurve L') {M : SubField L} (τ : PartialFieldEmb M L') : Prop :=
  ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄ (ξ), M X → τ (c.flow ξ X) = c'.flow ξ (τ X)

def Proportional {F : SubField L} (τ : PartialFieldEmb F L') : Prop := ∃ a > 0, ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, F X →
  (Bdl (τ X) ↔ Bdl X) ∧ (Bdl X → ht (τ X) = a * ht X) ∧ ∀ X', F X' → IsSubbundlePair X' X → ∀ w, h0 (τ X') (τ X) (a * w) = a * h0 X' X w

structure CurveModuliLaws (c : SmoothCurve L) : Prop where
  curve : ∃ c₀ : SmoothCurve L, c.IsModuli c₀.field ∧ c₀.IsModuli c₀.field ∧ c.Covers c₀ ∧ c₀.AlmostAllPrimes ∧ ∀ p, c₀.HasChar p → c.HasChar p
  shared {L' : Lin} [World L'] [Sheaves L'] [Places L'] (c' : SmoothCurve L') : {p | c.HasChar p ∧ c'.HasChar p}.Infinite
  same {L' : Lin} [World L'] [Sheaves L'] [Places L'] (c' : SmoothCurve L') {M M'} (e : PartialFieldEmb c.consts L') :
    c.IsModuli M → c'.IsModuli M' → e.range = c'.consts → ∃ τ : PartialFieldEmb M L', Extends τ e ∧ Commutes c c' τ ∧ τ.range = M'
  covers {L' : Lin} [World L'] [Sheaves L'] [Places L'] (c' : SmoothCurve L') (e : PartialFieldEmb c.consts L') : e.range = c'.consts →
    ∃ (d : SmoothCurve L) (d' : SmoothCurve L') (τ : PartialFieldEmb d.field L'),
      c.Covers d ∧ c'.Covers d' ∧ Extends τ e ∧ Commutes d d' τ ∧ τ.range = d'.field ∧ Proportional τ

end GaussianFoundations.Moduli
