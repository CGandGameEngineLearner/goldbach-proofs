import Lib.CM.Colmez.FaltingsHeightExists
import Lib.CM.Colmez.BaseChangePeriodDatum
import Lib.CM.Colmez.DegreeBaseChange
import New.Derivatives.Vacuum.YuanZhangAnalytic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Unified Geometric Faltings Height for Bottom CM Models & Base-Change Invariance

Unifies Team E T4's geometric Faltings-height library (`Lib.CM.Colmez.*`, authors `erh-14`,
`erh-15`, `erh-26`) with Team CONJUGATE DATUM's analytic (`YuanZhangAnalytic.lean`) and
non-monogenic local discriminant (`YuanZhangDiscriminant.lean`) Yuan–Zhang theory (`STEER-1902`,
`#1859`):

1. **§1 — Base-Change Invariance of Faltings Height (`New.Arakelov`):**
   * `New.Arakelov.IsFaltingsHeight.baseChange`: combines `lieLattice_baseChange`,
     `IsPeriodDatum.baseChange`, and `deg_ofPeriods_extLattice` to show that if `x` is the
     Faltings height of a smooth commutative group scheme `A / Spec (𝓞 K)` in chart `z`, then `x`
     is also the Faltings height of its base change `A' / Spec (𝓞 K')` in `pullChart p z` for any
     number field extension `K ⊆ K'`.
   * `New.Arakelov.faltingsHeight_baseChange`: for any smooth projectively embedded abelian scheme
     `A / Spec (𝓞 K)` and any base change `A' / Spec (𝓞 K')` along `K ⊆ K'`,
     `New.Arakelov.faltingsHeight A' = New.Arakelov.faltingsHeight A` unconditionally.

2. **§2 — The ONE Unified Team C Bottom-CM Faltings Height (`ERH.BottomCMModelFamily`):**
   * `ERH.BottomCMModelFamily P`: packages, for each bottom CM type `Φ : P.BottomCMType`, an
     integral abelian-scheme model `A Φ` over `Spec (𝓞 (K Φ))` (smooth of relative dimension
     `[k : ℚ]`, with a projective embedding) — zero free real height parameters.
   * `ERH.BottomCMModelFamily.height M Φ := New.Arakelov.faltingsHeight (M.A Φ)`: the unique
     chart-independent, period-independent, base-change-invariant Faltings height of `M.A Φ`.
    * Direct constructors of `ERH.YuanZhangAveraged P M.height` from completed L-function
      logarithmic derivatives (`completedQuadL` at `0` / `1`) or the Dedekind zeta logarithmic
      derivative difference (`(ζ_F*'/ζ_F* - ζ_k*'/ζ_k*)(1)`).

**Next consumer:** `ERH.YuanZhangAveraged` (`HeckeThetaFold.lean:5255`),
`EndpointInputs.main_of_thetaModel_cubicalSections` (`EndpointInputs.lean:555`),
Team E T4 (`#1859`, averaged Colmez) & T5 (`#1842`, integral CM abelian scheme models),
and Team CONJUGATE DATUM's aggregator (`ConjugateAll.lean`).
-/

noncomputable section

open CategoryTheory AlgebraicGeometry CommRingCat NumberField

namespace New.Arakelov

/-! ## §1. Base-Change Invariance of Faltings Height -/

section BaseChange

variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
  {A : Over (Spec (of (𝓞 K)))} [AddObj A] {A' : Over (Spec (of (𝓞 K')))} [AddObj A']
  {O : Type} [Ring O] [ModuleObj O A] [ModuleObj O A']
  {p : (Over.map (intBase K K')).obj A' ⟶ A}

/-- **Base-change invariance of `IsFaltingsHeight`:** if `A / Spec 𝓞 K` is smooth of relative
dimension `d` and `A' / Spec 𝓞 K'` is its base change along an extension of number fields
`K ⊆ K'`, then any Faltings height `x` of `A` in a Lie chart `z` is also a Faltings height of
`A'` in the pulled-back chart `pullChart p z`. -/
theorem IsFaltingsHeight.baseChange {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : A.left.Opens} {z : ι → Γ(A.left, V)} {m : O → Matrix ι ι (of K)}
    {d : ℕ} (h : IsGroupBaseChange (intBase K K') p)
    (hsm : SmoothOfRelativeDimension d A.hom)
    (hz : IsLieChart A (genericBase K) V z m)
    {x : ℝ} (hx : IsFaltingsHeight A z x) :
    IsFaltingsHeight A' (pullChart p z) x := by
  obtain ⟨P, hP, κ, hκ, hPD, rfl⟩ := hx
  refine ⟨fun σ' ↦ P (σ'.comp (algebraMap K K')), fun σ' ↦ hP _,
    fun σ' ↦ κ (σ'.comp (algebraMap K K')), fun σ' ↦ hκ _,
    fun σ' ↦ (hPD (σ'.comp (algebraMap K K'))).baseChange h, ?_⟩
  rw [faltingsHeightInChart, faltingsHeightInChart, lieLattice_baseChange h hsm hz]
  have hdeg := deg_ofPeriods_extLattice (K := K) (K' := K') P hP κ hκ (lieLattice_fg hsm hz)
  exact congrArg Neg.neg hdeg.symm

end BaseChange

section BaseChangeHeight

variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
  {A : Over (Spec (of (𝓞 K)))} [IsAbelianScheme A]
  {A' : Over (Spec (of (𝓞 K')))} [AddObj A']
  {p : (Over.map (intBase K K')).obj A' ⟶ A}

/-- **Base-change invariance of `New.Arakelov.faltingsHeight`:** for any smooth abelian scheme
`A / Spec 𝓞 K` with a projective embedding and any base change `A' / Spec 𝓞 K'` to a larger
number field `K'`, `faltingsHeight A' = faltingsHeight A` unconditionally. -/
theorem faltingsHeight_baseChange
    {κ : Type} [Finite κ] {N : LineBundle A.left κ} (hN : N.IsProjEmbedding A.hom)
    {d : ℕ} (hsm : SmoothOfRelativeDimension d A.hom)
    (h : IsGroupBaseChange (intBase K K') (R := ℤ) p) :
    faltingsHeight A' = faltingsHeight A := by
  obtain ⟨V, z, m, hz, x, hx⟩ := exists_isLieChart_isFaltingsHeight hN hsm
  have hsm' : SmoothOfRelativeDimension d A'.hom :=
    MorphismProperty.of_isPullback h.isPullback hsm
  have hz' : IsLieChart A' (genericBase K') (p.left ⁻¹ᵁ V) (pullChart p z)
      (fun a ↦ (m a).map (ofHom (algebraMap K K'))) :=
    isLieChart_pullChart h hz
  have hx' : IsFaltingsHeight A' (pullChart p z) x :=
    hx.baseChange h hsm hz
  rw [faltingsHeight_eq hsm' hz' hx', faltingsHeight_eq hsm hz hx]

end BaseChangeHeight

section RingHomInvariance

variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K']

/-- The ring homomorphism `𝓞 K →+* 𝓞 K'` induced by any ring homomorphism `φ : K →+* K'`. -/
def ringOfIntegersMap (φ : K →+* K') : 𝓞 K →+* 𝓞 K' where
  toFun x := ⟨φ x.1, x.2.map φ.toIntAlgHom⟩
  map_one' := Subtype.ext (map_one φ)
  map_mul' _ _ := Subtype.ext (map_mul φ _ _)
  map_zero' := Subtype.ext (map_zero φ)
  map_add' _ _ := Subtype.ext (map_add φ _ _)

/-- The scheme morphism `Spec (𝓞 K') ⟶ Spec (𝓞 K)` induced by any ring homomorphism `φ : K →+* K'`
(covering field embeddings, Galois automorphisms `K ≃+* K`, and arbitrary field isomorphisms
`K ≃+* K'`). -/
abbrev intBaseOfRingHom (φ : K →+* K') : Spec (of (𝓞 K')) ⟶ Spec (of (𝓞 K)) :=
  Spec.map (ofHom (ringOfIntegersMap φ))

private lemma isGroupBaseChange_cast {S S' : Scheme.{0}} {b₁ b₂ : S' ⟶ S} (hb : b₁ = b₂)
    {A : Over S} [AddObj A] {A' : Over S'} [AddObj A']
    {p : (Over.map b₁).obj A' ⟶ A} (h : IsGroupBaseChange b₁ (R := ℤ) p) :
    ∃ p' : (Over.map b₂).obj A' ⟶ A, IsGroupBaseChange b₂ (R := ℤ) p' := by
  subst hb
  exact ⟨p, h⟩

/-- **Full functorial / Galois-conjugation invariance of `New.Arakelov.faltingsHeight`:**
for ANY ring homomorphism `φ : K →+* K'` between number fields (embedding, Galois automorphism
`γ : K ≃+* K`, or arbitrary isomorphism `e : K ≃+* K'`), ANY smooth projectively embedded abelian
scheme `A / Spec (𝓞 K)`, and ANY base change `A' / Spec (𝓞 K')` along `intBaseOfRingHom φ`:
`faltingsHeight A' = faltingsHeight A` unconditionally. -/
theorem faltingsHeight_ringHom (φ : K →+* K')
    {A : Over (Spec (of (𝓞 K)))} [IsAbelianScheme A]
    {A' : Over (Spec (of (𝓞 K')))} [AddObj A']
    {p : (Over.map (intBaseOfRingHom φ)).obj A' ⟶ A}
    {κ : Type} [Finite κ] {N : LineBundle A.left κ} (hN : N.IsProjEmbedding A.hom)
    {d : ℕ} (hsm : SmoothOfRelativeDimension d A.hom)
    (h : IsGroupBaseChange (intBaseOfRingHom φ) (R := ℤ) p) :
    faltingsHeight A' = faltingsHeight A := by
  let : Algebra K K' := φ.toAlgebra
  have hmap : ringOfIntegersMap φ = algebraMap (𝓞 K) (𝓞 K') := by
    ext x
    rfl
  have hbase : intBaseOfRingHom φ = intBase K K' := by
    simp only [intBaseOfRingHom, intBase, hmap]
  obtain ⟨p', hp'⟩ := isGroupBaseChange_cast hbase h
  exact faltingsHeight_baseChange hN hsm hp'

/-- **Galois-conjugation invariance of `New.Arakelov.faltingsHeight`:** for ANY field isomorphism
`e : K ≃+* K'` (in particular any `γ : Gal(K/ℚ)`), the `e`-conjugate of a smooth projectively
embedded abelian scheme `A / Spec (𝓞 K)` has the exact same Faltings height as `A`. -/
theorem faltingsHeight_ringEquiv (e : K ≃+* K')
    {A : Over (Spec (of (𝓞 K)))} [IsAbelianScheme A]
    {A' : Over (Spec (of (𝓞 K')))} [AddObj A']
    {p : (Over.map (intBaseOfRingHom e.toRingHom)).obj A' ⟶ A}
    {κ : Type} [Finite κ] {N : LineBundle A.left κ} (hN : N.IsProjEmbedding A.hom)
    {d : ℕ} (hsm : SmoothOfRelativeDimension d A.hom)
    (h : IsGroupBaseChange (intBaseOfRingHom e.toRingHom) (R := ℤ) p) :
    faltingsHeight A' = faltingsHeight A :=
  faltingsHeight_ringHom e.toRingHom hN hsm h

/-- **Isomorphism invariance of `New.Arakelov.faltingsHeight` over `Spec (𝓞 K)`:** any group-scheme
base change along `𝟙 (Spec (of (𝓞 K)))` (in particular any group-scheme isomorphism `A' ≅ A` over
`Spec (𝓞 K)`) preserves `faltingsHeight` identically. -/
theorem faltingsHeight_of_groupBaseChange_id
    {A : Over (Spec (of (𝓞 K)))} [IsAbelianScheme A]
    {A' : Over (Spec (of (𝓞 K)))} [AddObj A']
    {p : (Over.map (𝟙 (Spec (of (𝓞 K))))).obj A' ⟶ A}
    {κ : Type} [Finite κ] {N : LineBundle A.left κ} (hN : N.IsProjEmbedding A.hom)
    {d : ℕ} (hsm : SmoothOfRelativeDimension d A.hom)
    (h : IsGroupBaseChange (𝟙 (Spec (of (𝓞 K)))) (R := ℤ) p) :
    faltingsHeight A' = faltingsHeight A := by
  have hid : 𝟙 (Spec (of (𝓞 K))) = intBaseOfRingHom (RingHom.id K) := by
    have hrm : ringOfIntegersMap (RingHom.id K) = RingHom.id (𝓞 K) := by
      ext x
      rfl
    rw [intBaseOfRingHom, hrm]
    exact (Spec.map_id _).symm
  obtain ⟨p', hp'⟩ := isGroupBaseChange_cast hid h
  exact faltingsHeight_ringHom (RingHom.id K) hN hsm hp'

end RingHomInvariance

/-- **Restriction of a Lie chart from an endomorphism ring `O` to `ℤ`:** any `O`-Lie chart
`IsLieChart A s V z m` restricts to a `ℤ`-Lie chart with matrices `n ↦ m (n : O)`, since
`ModuleObj ℤ A` is `zsmul` and `(n : O) • y = n • y` on every `O`-module `Hom(T, A)`. -/
theorem _root_.New.IsLieChart.restrictInt {S : Scheme.{0}} {A : Over S} [New.AddObj A]
    {O : Type} [Ring O] (hO : New.ModuleObj O A) {ι : Type} [Fintype ι] [DecidableEq ι]
    {B : CommRingCat} {s : Spec B ⟶ S} {V : A.left.Opens} {z : ι → Γ(A.left, V)}
    {m : O → Matrix ι ι B}
    (hz : letI := hO; New.IsLieChart A s V z m) :
    letI : New.ModuleObj ℤ A := New.instModuleObjInt
    New.IsLieChart A s V z (fun n : ℤ ↦ m (n : O)) :=
  letI : New.ModuleObj ℤ A := New.instModuleObjInt
  ⟨hz.1, fun _ _ t ht ↦ ⟨(hz.2 ht).1, fun _ _ _ y hy ↦
    ⟨fun n ↦ by
      let : Module O (Over.mk t ⟶ A) := hO.homModule (Over.mk t)
      have hsmul : (n • y : Over.mk t ⟶ A) = (n : O) • y :=
        (Int.cast_smul_eq_zsmul O n y).symm
      rw [hsmul]
      exact ((hz.2 ht).2 hy).1 (n : O),
    ((hz.2 ht).2 hy).2⟩⟩⟩

end New.Arakelov

/-! ## §2. Unified Team C Bottom-CM Faltings Height -/

namespace ERH

open New
open scoped Classical

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- **Unified geometric model family for the bottom CM host `P.F = k(√−δ)` (`STEER-1902`, `#1859`,
`erh-31` check record 66, `erh-14` embedding-free repair):** for each bottom CM type
`Φ : P.BottomCMType`, provides an integral abelian-scheme model `A Φ` over `Spec (𝓞 (K Φ))` of
relative dimension `[k : ℚ]` equipped with:
* a chosen complex embedding `embK Φ : K Φ →+* ℂ`,
* an actual `𝓞 P.F`-action `moduleF Φ : New.ModuleObj (𝓞 P.F) (A Φ)`,
* existence of a Faltings height in some Lie chart `hasHeight Φ` (NO projective embedding of the
  integral model over `Spec (𝓞 (K Φ))` is required — a projective embedding of ONE complex fibre
  or complex uniformisations suffice via `New.Arakelov.hasHeight_of_complexFibre_isProjEmbedding`),
* the exact CM-type Lie condition `cmLieType Φ`: in a Lie chart at the origin of the generic fibre,
  every `a : 𝓞 P.F` acts on `Lie((A Φ)_{embK Φ})` with characteristic polynomial
  `∏ ψ ∈ Φ, (X - ψ(a))` (chart-independent and valid over the minimal reflex field of definition).

Carries ZERO free real height parameters: its Faltings height `M.height Φ` is uniquely determined
as `New.Arakelov.faltingsHeight (M.A Φ)`. -/
structure BottomCMModelFamily (P : New.Parameters k) where
  K : P.BottomCMType → Type
  [fieldK : ∀ Φ, Field (K Φ)]
  [nfK : ∀ Φ, NumberField (K Φ)]
  embK : ∀ Φ, K Φ →+* ℂ
  A : ∀ Φ : P.BottomCMType, Over (Spec (of (𝓞 (K Φ))))
  [isAbelian : ∀ Φ, New.IsAbelianScheme (A Φ)]
  smooth : ∀ Φ, SmoothOfRelativeDimension (Module.finrank ℚ k) (A Φ).hom
  hasHeight : ∀ Φ, ∃ (n : ℕ) (V : (A Φ).left.Opens) (z : Fin n → Γ((A Φ).left, V))
    (m : ℤ → Matrix (Fin n) (Fin n) (of (K Φ))) (x : ℝ),
    New.IsLieChart (A Φ) (New.Arakelov.genericBase (K Φ)) V z m ∧
    New.Arakelov.IsFaltingsHeight (A Φ) z x
  moduleF : ∀ Φ, New.ModuleObj (𝓞 P.F) (A Φ)
  cmLieType : ∀ Φ, letI := moduleF Φ
    ∃ (V : (A Φ).left.Opens) (z : ↥Φ.1 → Γ((A Φ).left, V))
      (m : 𝓞 P.F → Matrix ↥Φ.1 ↥Φ.1 (of (K Φ))),
      New.IsLieChart (A Φ) (New.Arakelov.genericBase (K Φ)) V z m ∧
      ∀ a : 𝓞 P.F, ((m a).map (embK Φ)).charpoly =
        ∏ ψ : ↥Φ.1, (Polynomial.X - Polynomial.C (ψ.1 (a : P.F)))

attribute [instance] BottomCMModelFamily.fieldK BottomCMModelFamily.nfK
  BottomCMModelFamily.isAbelian

namespace BottomCMModelFamily

/-- Any diagonal `𝓞 P.F`-eigen-chart at `embK` satisfies the characteristic-polynomial `cmLieType`
condition immediately via `Matrix.charpoly_diagonal`. -/
lemma cmLieType_of_diagonal {P : New.Parameters k} {Φ : P.BottomCMType}
    {K : Type} [Field K] [NumberField K] (embK : K →+* ℂ)
    {A : Over (Spec (of (𝓞 K)))} [New.AddObj A] [New.ModuleObj (𝓞 P.F) A]
    {V : A.left.Opens} {z : ↥Φ.1 → Γ(A.left, V)}
    {m : 𝓞 P.F → Matrix ↥Φ.1 ↥Φ.1 (of K)}
    (hz : New.IsLieChart A (New.Arakelov.genericBase K) V z m)
    (hdiag : ∀ a : 𝓞 P.F, (m a).map embK = Matrix.diagonal (fun ψ : ↥Φ.1 ↦ ψ.1 (a : P.F))) :
    ∃ (V' : A.left.Opens) (z' : ↥Φ.1 → Γ(A.left, V'))
      (m' : 𝓞 P.F → Matrix ↥Φ.1 ↥Φ.1 (of K)),
      New.IsLieChart A (New.Arakelov.genericBase K) V' z' m' ∧
      ∀ a : 𝓞 P.F, ((m' a).map embK).charpoly =
        ∏ ψ : ↥Φ.1, (Polynomial.X - Polynomial.C (ψ.1 (a : P.F))) :=
  ⟨V, z, m, hz, fun a ↦ by rw [hdiag a, Matrix.charpoly_diagonal]⟩

variable {P : New.Parameters k} (M : BottomCMModelFamily P)

/-- **The ONE canonical Faltings height of the bottom CM model `M.A Φ`:**
defined directly as `New.Arakelov.faltingsHeight (M.A Φ)` (Yuan–Zhang Deligne normalisation). -/
def height (Φ : P.BottomCMType) : ℝ :=
  New.Arakelov.faltingsHeight (M.A Φ)

/-- In EVERY Lie chart `z` at the origin of the generic fibre of `M.A Φ`, `M.height Φ` is the
Faltings height of `M.A Φ` computed in `z`. -/
theorem isFaltingsHeight_height (Φ : P.BottomCMType) {n : ℕ}
    {V : (M.A Φ).left.Opens} {z : Fin n → Γ((M.A Φ).left, V)}
    {m : ℤ → Matrix (Fin n) (Fin n) (of (M.K Φ))}
    (hz : New.IsLieChart (M.A Φ) (New.Arakelov.genericBase (M.K Φ)) V z m) :
    New.Arakelov.IsFaltingsHeight (M.A Φ) z (M.height Φ) := by
  obtain ⟨n₀, V₀, z₀, m₀, x₀, hz₀, hx₀⟩ := M.hasHeight Φ
  obtain rfl := New.Arakelov.eq_of_isLieChart hz₀ hz
  exact (New.Arakelov.isFaltingsHeight_faltingsHeight (M.smooth Φ) hz₀ hx₀).of_chart_of_smooth
    (M.smooth Φ) hz₀ hz

/-- Any Faltings height computed in any Lie chart `z` of `M.A Φ` equals `M.height Φ`. -/
theorem height_eq_of_isFaltingsHeight (Φ : P.BottomCMType) {n : ℕ}
    {V : (M.A Φ).left.Opens} {z : Fin n → Γ((M.A Φ).left, V)}
    {m : ℤ → Matrix (Fin n) (Fin n) (of (M.K Φ))}
    (hz : New.IsLieChart (M.A Φ) (New.Arakelov.genericBase (M.K Φ)) V z m)
    {x : ℝ} (hx : New.Arakelov.IsFaltingsHeight (M.A Φ) z x) :
    M.height Φ = x :=
  New.Arakelov.faltingsHeight_eq (M.smooth Φ) hz hx

/-- **Base-change invariance of `M.height Φ`:** pulling `M.A Φ` back to any larger number field
`K' ⊇ M.K Φ` preserves its Faltings height identically. -/
theorem height_eq_of_baseChange (Φ : P.BottomCMType)
    {K' : Type} [Field K'] [NumberField K'] [Algebra (M.K Φ) K']
    {A' : Over (Spec (of (𝓞 K')))} [New.AddObj A']
    {p : (Over.map (New.Arakelov.intBase (M.K Φ) K')).obj A' ⟶ M.A Φ}
    (h : New.IsGroupBaseChange (New.Arakelov.intBase (M.K Φ) K') (R := ℤ) p) :
    New.Arakelov.faltingsHeight A' = M.height Φ := by
  obtain ⟨n₀, V₀, z₀, m₀, x₀, hz₀, hx₀⟩ := M.hasHeight Φ
  have hsm' : SmoothOfRelativeDimension (Module.finrank ℚ k) A'.hom :=
    MorphismProperty.of_isPullback h.isPullback (M.smooth Φ)
  have hz' : New.IsLieChart A' (New.Arakelov.genericBase K') (p.left ⁻¹ᵁ V₀)
      (New.pullChart p z₀) (fun a ↦ (m₀ a).map (ofHom (algebraMap (M.K Φ) K'))) :=
    New.Arakelov.isLieChart_pullChart h hz₀
  have hx' : New.Arakelov.IsFaltingsHeight A' (New.pullChart p z₀) x₀ :=
    hx₀.baseChange h (M.smooth Φ) hz₀
  change New.Arakelov.faltingsHeight A' = New.Arakelov.faltingsHeight (M.A Φ)
  rw [New.Arakelov.faltingsHeight_eq hsm' hz' hx',
    New.Arakelov.faltingsHeight_eq (M.smooth Φ) hz₀ hx₀]

/-- **Averaged Colmez (`ERH.YuanZhangAveraged`) on `M.height` from `(Λ'/Λ)(0, P.quadChar)`:**
discharges `ERH.YuanZhangAveraged P M.height` from Galois invariance of `New.Arakelov.faltingsHeight`
and the completed L-function derivative identity at `s = 0` (Yuan–Zhang Thm. 1.1). -/
theorem yuanZhangAveraged_of_completedLogDeriv_zero
    (h_gal : ∀ (γ : Gal(New.galoisClosureC P.F / ℚ)) (Φ : P.BottomCMType),
      M.height (P.galActCMType γ Φ) = M.height Φ)
    (h_avg : (∑ Φ : P.BottomCMType, M.height Φ) / (Fintype.card P.BottomCMType : ℝ) =
      -(1 / 2 : ℝ) * (logDeriv P.completedQuadL 0).re -
        (Module.finrank ℚ k : ℝ) / 4 * (Real.eulerMascheroniConstant + Real.log (4 * Real.pi))) :
    ERH.YuanZhangAveraged P M.height :=
  ERH.yuanZhangAveraged_of_completedLogDeriv_zero P h_gal h_avg

/-- **Averaged Colmez (`ERH.YuanZhangAveraged`) on `M.height` from `(Λ'/Λ)(1, P.quadChar)`:**
discharges `ERH.YuanZhangAveraged P M.height` from Galois invariance and the completed L-function
derivative identity at `s = 1`. -/
theorem yuanZhangAveraged_of_completedLogDeriv_one
    (h_gal : ∀ (γ : Gal(New.galoisClosureC P.F / ℚ)) (Φ : P.BottomCMType),
      M.height (P.galActCMType γ Φ) = M.height Φ)
    (h_avg : (∑ Φ : P.BottomCMType, M.height Φ) / (Fintype.card P.BottomCMType : ℝ) =
      (1 / 2 : ℝ) * (logDeriv P.completedQuadL 1).re -
        (Module.finrank ℚ k : ℝ) / 4 * (Real.eulerMascheroniConstant + Real.log (4 * Real.pi))) :
    ERH.YuanZhangAveraged P M.height :=
  ERH.yuanZhangAveraged_of_completedLogDeriv_one P h_gal h_avg

/-- **Averaged Colmez (`ERH.YuanZhangAveraged`) on `M.height` from the Dedekind zeta logarithmic
derivative difference `(ζ_{P.F}*'/ζ_{P.F}*)(1) - (ζ_k*'/ζ_k*)(1)`.** -/
theorem yuanZhangAveraged_of_zeta_logDeriv_sub
    (h_gal : ∀ (γ : Gal(New.galoisClosureC P.F / ℚ)) (Φ : P.BottomCMType),
      M.height (P.galActCMType γ Φ) = M.height Φ)
    (h_avg : (∑ Φ : P.BottomCMType, M.height Φ) / (Fintype.card P.BottomCMType : ℝ) =
      (1 / 4 : ℝ) * Real.log (((NumberField.discr k).natAbs : ℝ) * (P.d : ℝ)) +
        (1 / 2 : ℝ) *
          ((logDeriv (New.entireRayHeckeL P.F (New.normRayClassChar P.F (1 : DirichletCharacter ℂ 1))) 1).re -
           (logDeriv (New.entireRayHeckeL k (New.normRayClassChar k (1 : DirichletCharacter ℂ 1))) 1).re) -
        (Module.finrank ℚ k : ℝ) / 2 * (Real.eulerMascheroniConstant + Real.log (2 * Real.pi))) :
    ERH.YuanZhangAveraged P M.height :=
  ERH.yuanZhangAveraged_of_zeta_logDeriv_sub P h_gal h_avg

/-- **Automatic Galois invariance (`ERH.YuanZhangAveraged.gal_invariant`) from geometric Galois
conjugation:** if for every `γ : Gal(galoisClosureC P.F / ℚ)` and `Φ : P.BottomCMType`, the models
`M.A Φ` and `M.A (P.galActCMType γ Φ)` admit a common base change `B / Spec (𝓞 L)` along ring
homomorphisms `φ₁ : M.K Φ →+* L` and `φ₂ : M.K (P.galActCMType γ Φ) →+* L` (e.g., `B = (M.A Φ)_L`
conjugated by `γ`), then `M.height (P.galActCMType γ Φ) = M.height Φ` unconditionally! -/
theorem gal_invariant_of_galConj
    (h_conj : ∀ (γ : Gal(New.galoisClosureC P.F / ℚ)) (Φ : P.BottomCMType),
      ∃ (L : Type) (_ : Field L) (_ : NumberField L)
        (φ₁ : M.K Φ →+* L) (φ₂ : M.K (P.galActCMType γ Φ) →+* L)
        (B : Over (Spec (of (𝓞 L)))) (_ : New.AddObj B)
        (p₁ : (Over.map (New.Arakelov.intBaseOfRingHom φ₁)).obj B ⟶ M.A Φ)
        (p₂ : (Over.map (New.Arakelov.intBaseOfRingHom φ₂)).obj B ⟶ M.A (P.galActCMType γ Φ)),
        New.IsGroupBaseChange (New.Arakelov.intBaseOfRingHom φ₁) (R := ℤ) p₁ ∧
        New.IsGroupBaseChange (New.Arakelov.intBaseOfRingHom φ₂) (R := ℤ) p₂) :
    ∀ (γ : Gal(New.galoisClosureC P.F / ℚ)) (Φ : P.BottomCMType),
      M.height (P.galActCMType γ Φ) = M.height Φ := by
  intro γ Φ
  obtain ⟨L, _, _, φ₁, φ₂, B, _, p₁, p₂, h₁, h₂⟩ := h_conj γ Φ
  have hring (Φ' : P.BottomCMType) (φ : M.K Φ' →+* L)
      (p : (Over.map (New.Arakelov.intBaseOfRingHom φ)).obj B ⟶ M.A Φ')
      (h : New.IsGroupBaseChange (New.Arakelov.intBaseOfRingHom φ) (R := ℤ) p) :
      New.Arakelov.faltingsHeight B = M.height Φ' := by
    let : Algebra (M.K Φ') L := φ.toAlgebra
    have hmap : New.Arakelov.ringOfIntegersMap φ = algebraMap (𝓞 (M.K Φ')) (𝓞 L) := by
      ext x; rfl
    have hbase : New.Arakelov.intBaseOfRingHom φ = New.Arakelov.intBase (M.K Φ') L := by
      simp only [New.Arakelov.intBaseOfRingHom, New.Arakelov.intBase, hmap]
    have hcast : ∃ p' : (Over.map (New.Arakelov.intBase (M.K Φ') L)).obj B ⟶ M.A Φ',
        New.IsGroupBaseChange (New.Arakelov.intBase (M.K Φ') L) (R := ℤ) p' := by
      rw [← hbase]; exact ⟨p, h⟩
    obtain ⟨p', hp'⟩ := hcast
    exact M.height_eq_of_baseChange Φ' hp'
  exact (hring (P.galActCMType γ Φ) φ₂ p₂ h₂).symm.trans (hring Φ φ₁ p₁ h₁)

/-- **Discharges BOTH `gal_invariant` AND `avg_eq` of `ERH.YuanZhangAveraged P M.height`:**
from geometric Galois conjugation of the integral models `M.A Φ` and the single completed
L-function derivative identity at `s = 0` (Yuan–Zhang Thm. 1.1). -/
theorem yuanZhangAveraged_of_galConj_and_completedLogDeriv_zero
    (h_conj : ∀ (γ : Gal(New.galoisClosureC P.F / ℚ)) (Φ : P.BottomCMType),
      ∃ (L : Type) (_ : Field L) (_ : NumberField L)
        (φ₁ : M.K Φ →+* L) (φ₂ : M.K (P.galActCMType γ Φ) →+* L)
        (B : Over (Spec (of (𝓞 L)))) (_ : New.AddObj B)
        (p₁ : (Over.map (New.Arakelov.intBaseOfRingHom φ₁)).obj B ⟶ M.A Φ)
        (p₂ : (Over.map (New.Arakelov.intBaseOfRingHom φ₂)).obj B ⟶ M.A (P.galActCMType γ Φ)),
        New.IsGroupBaseChange (New.Arakelov.intBaseOfRingHom φ₁) (R := ℤ) p₁ ∧
        New.IsGroupBaseChange (New.Arakelov.intBaseOfRingHom φ₂) (R := ℤ) p₂)
    (h_avg : (∑ Φ : P.BottomCMType, M.height Φ) / (Fintype.card P.BottomCMType : ℝ) =
      -(1 / 2 : ℝ) * (logDeriv P.completedQuadL 0).re -
        (Module.finrank ℚ k : ℝ) / 4 * (Real.eulerMascheroniConstant + Real.log (4 * Real.pi))) :
    ERH.YuanZhangAveraged P M.height :=
  M.yuanZhangAveraged_of_completedLogDeriv_zero (M.gal_invariant_of_galConj h_conj) h_avg

/-- **Discharges BOTH `gal_invariant` AND `avg_eq` of `ERH.YuanZhangAveraged P M.height`** from
geometric Galois conjugation and the completed L-function derivative identity at `s = 1`. -/
theorem yuanZhangAveraged_of_galConj_and_completedLogDeriv_one
    (h_conj : ∀ (γ : Gal(New.galoisClosureC P.F / ℚ)) (Φ : P.BottomCMType),
      ∃ (L : Type) (_ : Field L) (_ : NumberField L)
        (φ₁ : M.K Φ →+* L) (φ₂ : M.K (P.galActCMType γ Φ) →+* L)
        (B : Over (Spec (of (𝓞 L)))) (_ : New.AddObj B)
        (p₁ : (Over.map (New.Arakelov.intBaseOfRingHom φ₁)).obj B ⟶ M.A Φ)
        (p₂ : (Over.map (New.Arakelov.intBaseOfRingHom φ₂)).obj B ⟶ M.A (P.galActCMType γ Φ)),
        New.IsGroupBaseChange (New.Arakelov.intBaseOfRingHom φ₁) (R := ℤ) p₁ ∧
        New.IsGroupBaseChange (New.Arakelov.intBaseOfRingHom φ₂) (R := ℤ) p₂)
    (h_avg : (∑ Φ : P.BottomCMType, M.height Φ) / (Fintype.card P.BottomCMType : ℝ) =
      (1 / 2 : ℝ) * (logDeriv P.completedQuadL 1).re -
        (Module.finrank ℚ k : ℝ) / 4 * (Real.eulerMascheroniConstant + Real.log (4 * Real.pi))) :
    ERH.YuanZhangAveraged P M.height :=
  M.yuanZhangAveraged_of_completedLogDeriv_one (M.gal_invariant_of_galConj h_conj) h_avg

end BottomCMModelFamily

end ERH

end
