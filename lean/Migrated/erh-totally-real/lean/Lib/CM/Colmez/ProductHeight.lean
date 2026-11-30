import Lib.CM.Colmez.ProductLieLattice
import Lib.General.Geometry.SerreTheorem
import Lib.CM.Colmez.PeriodDatumProd

/-!
# The Faltings height is additive on products

For abelian schemes `A`, `B` over `Spec 𝓞 K` (smooth, proper, projectively embedded),
`faltingsHeight (A ⊗ B) = faltingsHeight A + faltingsHeight B` (`faltingsHeight_prod`):

* the product chart is a chart of `A ⊗ B` (`IsLieChart.prod`);
* the Lie lattice of `A ⊗ B` is the product of the Lie lattices (`lieLattice_prod`);
* period data of `A` and `B` give a period datum of `A ⊗ B` with block-diagonal period matrix
  and `κ ^ (g_A + g_B) = κ_A ^ g_A * κ_B ^ g_B` (`IsPeriodDatum.prod`, erh-15);
* the degree of a product lattice for such data is the sum of the degrees
  (`deg_ofPeriods_prodLattice`).
-/

noncomputable section

namespace New.Arakelov

open CategoryTheory AlgebraicGeometry CommRingCat MonoidalCategory CartesianMonoidalCategory
  NumberField Limits

/-- The product of two projectively embedded schemes over `S` is projectively embedded. -/
instance hasProjEmbedding_prod {S : Scheme.{0}} {A B : Over S} [Variety.HasProjEmbedding A.hom]
    [hB : Variety.HasProjEmbedding B.hom] : Variety.HasProjEmbedding (A ⊗ B).hom := by
  obtain ⟨hB'⟩ := hB
  have h_sq : IsPullback (pullback.snd A.hom B.hom) (pullback.fst A.hom B.hom) B.hom A.hom :=
    (IsPullback.of_hasPullback A.hom B.hom).flip
  have h_fst : Variety.HasProjEmbedding (Over.mk (pullback.fst A.hom B.hom)).hom :=
    ⟨hB'.of_isPullback h_sq⟩
  exact inferInstanceAs (Variety.HasProjEmbedding
    ((Over.map A.hom).obj (Over.mk (pullback.fst A.hom B.hom))).hom)

variable {K : Type} [Field K] [NumberField K] {A B : Over (Spec (of (𝓞 K)))} [AddObj A]
  [AddObj B] {ιA ιB : Type} [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]
  {VA : A.left.Opens} {VB : B.left.Opens} {zA : ιA → Γ(A.left, VA)} {zB : ιB → Γ(B.left, VB)}
  {mA : ℤ → Matrix ιA ιA (of K)} {mB : ℤ → Matrix ιB ιB (of K)}

/-- The Lie lattice of a smooth commutative group scheme contains `d e_i` for some non-zero
integer `d` of `K`. -/
lemma exists_single_mem_lieLattice {n : ℕ} (hsm : SmoothOfRelativeDimension n A.hom)
    (hz : IsLieChart A (genericBase K) VA zA mA) :
    ∃ d : 𝓞 K, d ≠ 0 ∧ ∀ i, (Pi.single i (d : K) : ιA → K) ∈ lieLattice A zA := by
  obtain ⟨J, _, g, ρ, W, w, m', hc⟩ := exists_isChartCover (O := ℤ) hsm
  obtain ⟨d, hd, hd₁, -⟩ := hc.exists_denominator hz
  refine ⟨d, hd, fun i ↦ ?_⟩
  rw [mem_lieLattice_iff_of_isChartCover hc hz]
  intro j k
  obtain ⟨a, ha⟩ := hd₁ j i k
  have h_lin : chartChange (w j) hz (genDualBase_eq K) (Pi.single i (d : K)) =
      (d : K) • chartChangeEquiv (w j) hz (hc.isLieChart j) (genDualBase_eq K)
        (Pi.single i 1) := by
    rw [← map_smul]
    congr 1
    funext l
    by_cases hl : l = i
    · subst hl
      simp
    · simp [hl]
  refine ⟨algebraMap (𝓞 K) (Localization.Away (g j)) a, ?_⟩
  rw [h_lin, Pi.smul_apply, smul_eq_mul, ← ha]
  exact congrFun (congrArg DFunLike.coe (hc.comp_algebraMap j)) a

variable [IsProper A.hom] [IsProper B.hom] [Variety.HasProjEmbedding A.hom]
  [Variety.HasProjEmbedding B.hom]

/-- **Faltings heights add on products**, in the product chart. -/
theorem IsFaltingsHeight.prod {dA dB : ℕ} (hsmA : SmoothOfRelativeDimension dA A.hom)
    (hsmB : SmoothOfRelativeDimension dB B.hom) (hzA : IsLieChart A (genericBase K) VA zA mA)
    (hzB : IsLieChart B (genericBase K) VB zB mB) {xA xB : ℝ} (hA : IsFaltingsHeight A zA xA)
    (hB : IsFaltingsHeight B zB xB) :
    IsFaltingsHeight (A ⊗ B) (prodChart zA zB) (xA + xB) := by
  obtain ⟨PA, hPA, κA, hκA, h_perA, rfl⟩ := hA
  obtain ⟨PB, hPB, κB, hκB, h_perB, rfl⟩ := hB
  choose κ hκ hκ_pow h_per using fun σ ↦
    IsPeriodDatum.prod hzA hzB inferInstance inferInstance (h_perA σ) (h_perB σ) (hκA σ) (hκB σ)
  have hP (σ : K →+* ℂ) : (Matrix.fromBlocks (PA σ) 0 0 (PB σ)).det ≠ 0 := by
    rw [Matrix.det_fromBlocks_zero₁₂]
    exact mul_ne_zero (hPA σ) (hPB σ)
  refine ⟨fun σ ↦ Matrix.fromBlocks (PA σ) 0 0 (PB σ), hP, κ, hκ, h_per, ?_⟩
  obtain ⟨d₁, hd₁, h₁⟩ := exists_single_mem_lieLattice hsmA hzA
  obtain ⟨d₂, hd₂, h₂⟩ := exists_single_mem_lieLattice hsmB hzB
  have hdA (i : ιA) : (Pi.single i ((d₁ * d₂ : 𝓞 K) : K) : ιA → K) ∈ lieLattice A zA := by
    have h := Submodule.smul_mem _ d₂ (h₁ i)
    have h_eq : d₂ • (Pi.single i (d₁ : K) : ιA → K) = Pi.single i ((d₁ * d₂ : 𝓞 K) : K) := by
      funext k
      by_cases hk : k = i
      · subst hk
        simp [Algebra.smul_def, mul_comm]
      · simp [hk]
    rwa [h_eq] at h
  have hdB (j : ιB) : (Pi.single j ((d₁ * d₂ : 𝓞 K) : K) : ιB → K) ∈ lieLattice B zB := by
    have h := Submodule.smul_mem _ d₁ (h₂ j)
    have h_eq : d₁ • (Pi.single j (d₂ : K) : ιB → K) = Pi.single j ((d₁ * d₂ : 𝓞 K) : K) := by
      funext k
      by_cases hk : k = j
      · subst hk
        simp [Algebra.smul_def]
      · simp [hk]
    rwa [h_eq] at h
  simp only [faltingsHeightInChart]
  rw [lieLattice_prod hzA hzB,
    deg_ofPeriods_prodLattice PA hPA κA hκA PB hPB κB hκB κ hκ hκ_pow hP (lieLattice_fg hsmA hzA)
      (lieLattice_fg hsmB hzB) (mul_ne_zero hd₁ hd₂) hdA hdB]
  ring

/-- **The Faltings height is additive on products**: for `A`, `B` smooth, proper and
projectively embedded over `Spec 𝓞 K`, each with a Faltings height,
`faltingsHeight (A ⊗ B) = faltingsHeight A + faltingsHeight B`. -/
theorem faltingsHeight_prod {dA dB : ℕ} (hsmA : SmoothOfRelativeDimension dA A.hom)
    (hsmB : SmoothOfRelativeDimension dB B.hom) (hzA : IsLieChart A (genericBase K) VA zA mA)
    (hzB : IsLieChart B (genericBase K) VB zB mB) {xA xB : ℝ} (hA : IsFaltingsHeight A zA xA)
    (hB : IsFaltingsHeight B zB xB) :
    faltingsHeight (A ⊗ B) = faltingsHeight A + faltingsHeight B := by
  rw [faltingsHeight_eq_of_fintype (smoothOfRelativeDimension_prod hsmA hsmB) (hzA.prod hzB)
      (IsFaltingsHeight.prod hsmA hsmB hzA hzB hA hB),
    faltingsHeight_eq_of_fintype hsmA hzA hA, faltingsHeight_eq_of_fintype hsmB hzB hB]

/-! ### A predicate closed under products -/

/-- `A` is a smooth, projectively embedded commutative group scheme over `Spec 𝓞 K` that has a
Faltings height (in some chart indexed by some `Fin n`, with the action of `ℤ`). Every abelian
scheme over `Spec 𝓞 K` with a projective embedding has these properties
(`exists_isLieChart_isFaltingsHeight`); the predicate is closed under products
(`HasFaltingsHeight.prod`), and `faltingsHeight` is additive on it (`faltingsHeight_tensor`). -/
structure HasFaltingsHeight (A : Over (Spec (of (𝓞 K)))) [AddObj A] : Prop where
  /-- `A` is smooth of some relative dimension. -/
  smooth : ∃ d : ℕ, SmoothOfRelativeDimension d A.hom
  /-- `A` has a projective embedding. -/
  embedding : Variety.HasProjEmbedding A.hom
  /-- `A` has a Faltings height in some chart. -/
  height : ∃ (n : ℕ) (V : A.left.Opens) (z : Fin n → Γ(A.left, V))
    (m : ℤ → Matrix (Fin n) (Fin n) (of K)) (x : ℝ),
    IsLieChart A (genericBase K) V z m ∧ IsFaltingsHeight A z x

omit [IsProper A.hom] [IsProper B.hom] [Variety.HasProjEmbedding A.hom]
  [Variety.HasProjEmbedding B.hom] [Fintype ιA] [Fintype ιB] [DecidableEq ιA]
  [DecidableEq ιB] in
/-- **The Faltings height is additive on products.** -/
theorem faltingsHeight_tensor (hA : HasFaltingsHeight A) (hB : HasFaltingsHeight B) :
    faltingsHeight (A ⊗ B) = faltingsHeight A + faltingsHeight B := by
  obtain ⟨⟨dA, hsmA⟩, hembA, nA, VA, zA, mA, xA, hzA, hxA⟩ := hA
  obtain ⟨⟨dB, hsmB⟩, hembB, nB, VB, zB, mB, xB, hzB, hxB⟩ := hB
  exact faltingsHeight_prod hsmA hsmB hzA hzB hxA hxB

omit [IsProper A.hom] [IsProper B.hom] [Variety.HasProjEmbedding A.hom]
  [Variety.HasProjEmbedding B.hom] [Fintype ιA] [Fintype ιB] [DecidableEq ιA]
  [DecidableEq ιB] in
/-- The product of two group schemes with a Faltings height has one. -/
theorem HasFaltingsHeight.prod (hA : HasFaltingsHeight A) (hB : HasFaltingsHeight B) :
    HasFaltingsHeight (A ⊗ B) := by
  obtain ⟨⟨dA, hsmA⟩, hembA, nA, VA, zA, mA, xA, hzA, hxA⟩ := hA
  obtain ⟨⟨dB, hsmB⟩, hembB, nB, VB, zB, mB, xB, hzB, hxB⟩ := hB
  have hsm := smoothOfRelativeDimension_prod hsmA hsmB
  have hz := hzA.prod hzB
  have hx := IsFaltingsHeight.prod hsmA hsmB hzA hzB hxA hxB
  refine ⟨⟨_, hsm⟩, inferInstance, Fintype.card (Fin nA ⊕ Fin nB), _, _, _, xA + xB,
    hz.reindex (Fintype.equivFin (Fin nA ⊕ Fin nB)).symm,
    hx.reindex (lieLattice_fg hsm hz) (Fintype.equivFin (Fin nA ⊕ Fin nB)).symm⟩

end New.Arakelov
