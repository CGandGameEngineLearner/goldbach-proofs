module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.AdaptedBases.ToNNRealHG
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.FiltrationSystems.WittVectorLow
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.AdaptedBases.FinsuppEqAdd
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.AdaptedBases.GamLeMatrix
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.SpanIdentity

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ResidueGeometry
variable {p m : ℕ} [Fact p.Prime]

theorem SubfieldSubringMassModulesData.univBound_2 {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} {ζ : subringInProof_5 p m → M.F} (h : SubfieldSubringMassModulesData m κ ζ) (g : stableGLModPow p m) :
    radius (submoduleInProof_34 p (onePointZMod_3 p) (onePointZMod_8 (ζ (.span _ {ResidueGeometry.column g 0})) (ζ (subringInProof_63 g 1)) (ζ (.span _ {ResidueGeometry.column g 1})))) ^ 2 ≤
      (8 * m + 5) * κ ∧
    radius (submoduleInProof_34 p (onePointZMod_3 p) (onePointZMod_8 (ζ (subringInProof_63 g 0)) (ζ (.span _ {ResidueGeometry.column g 0 + ResidueGeometry.column g 1})) (ζ (.span _ {ResidueGeometry.column g 1})))) ^ 2 ≤
      (8 * m + 5) * κ ∧
    ∀ s, radius (ζ (.span _ {ResidueGeometry.column g 0, ResidueGeometry.column g 1}) ⊞₂ ζ (subringInProof_63 g s)) ^ 2 = (8 * m + 5) * κ :=
  ⟨IncludeFinTwoArrowEquivTheory.submoduleLeAdd_5 g h, IncludeFinTwoArrowEquivTheory.submoduleLeAdd_4 g h, IncludeFinTwoArrowEquivTheory.subringEqAdd g h⟩

variable {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W} [W.IsDense] (S : PrimePowerFiltrationSystem D) {U : Set ℝ} (hU : IsOpen U) (hI : U ⊆ windowRange p)
include hU hI

theorem PrimePowerFiltrationSystem.gamMid {X Y : MixedSampleSpace → ZMod (p ^ (m + 1))} (hE : IsUniformLocal (pairVariables X Y)) (s : ZMod p) :
    let x := S.G (gam U) (m + 1) (m + 1)
    let y := S.G (gam U) (m + 1) m
    let h := submoduleInProof_34 p (onePointZMod_3 p) (onePointSubfield_7 x y X Y)
    let h' := submoduleInProof_34 p (onePointZMod_3 p) (onePointSubfield_6 x y X Y)
    ∀ ξ, ξ = h ∨ ξ = h' ∨ ξ = IsCompleteCAT0.mid h h' →
      (8 * m + 5) * weightInner p (gam U) (gam U) ≤ conePairing (BinaryForms.submonoidEnd.ringHomBound ξ (onePointEmbedding p s)) (zMod_38 x y X Y s) := by
  intro x y h h' ξ hξ
  refine IncludeFinTwoArrowEquivTheory.gamLeMatrix_2 hE S s hU hI fun η l par sub => ?_
  obtain ⟨first, second⟩ := IncludeFinTwoArrowEquivTheory.powLeMatrix_12 S hE ((filterIndicatorBase (sub.trans hI)).smul _) (filterGam hU.measurableSet hI)
    (IncludeFinTwoArrowEquivTheory.gamBound sub)
  rw [← (IncludeFinTwoArrowEquivTheory.onePointIdentity_17 hE S par (sub.trans hI)).1] at second
  rcases hξ with rfl | rfl | rfl
  exacts [first, second, IncludeFinTwoArrowEquivTheory.rLeMatrix_3 first second]

omit hU hI in
private theorem PrimePowerFiltrationSystem.lamEqAdd_2 {γ : ℝ → ℝ≥0} (hγ : IsWindowRangeWeight p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) {a : VectorModPow p m} (ha : SubgroupZModFinrankIdentityCondition a) :
    S.wittVectorLow γ lam ι (.span _ {a}) = S.G γ (m + 1) (m + 1) (isHomogeneousIdentity ι a) := by
  rw [← addEqSpan, S.lamEqWittVector (submoduleFgSpanSingleton _ _), S.wittVectorEqAdd hγ ha le_rfl]

omit hU hI in
private theorem PrimePowerFiltrationSystem.lamEqFinrankIdentity_3 {γ : ℝ → ℝ≥0} (hγ : IsWindowRangeWeight p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) (g : stableGLModPow p m) {j : ℕ}
    (hj : j ≤ m + 1) : S.wittVectorLow γ lam ι (wittVector_3 g ![m + 1, j]) =
      S.G γ (m + 1) (m + 1) (isHomogeneousIdentity ι (ResidueGeometry.column g 0)) ⊞₂ S.G γ (m + 1) j (isHomogeneousIdentity ι (ResidueGeometry.column g 1)) := by
  rw [S.lamEqWittVector (submoduleFgISup _ _), S.wittVectorIdentity_6 hγ (Fin.forall_fin_two.2 ⟨le_rfl, hj⟩), PrimePowerFiltrationSystem.fderivEqZero_2, spanIdentity_23]
  rfl

omit hU hI in
private theorem PrimePowerFiltrationSystem.lamEqFinrankIdentity_2 {γ : ℝ → ℝ≥0} (hγ : IsWindowRangeWeight p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) (g : stableGLModPow p m)
    (s : ZMod (p ^ (m + 1))) :
    S.wittVectorLow γ lam ι (subringInProof_63 g s) = S.G γ (m + 1) (m + 1) (fun ω => isHomogeneousIdentity ι (ResidueGeometry.column g 0) ω + s * isHomogeneousIdentity ι (ResidueGeometry.column g 1) ω) ⊞₂
      S.G γ (m + 1) m (isHomogeneousIdentity ι (ResidueGeometry.column g 1)) ∧
    S.wittVectorLow γ lam ι (.span _ {ResidueGeometry.column g 0 + s • ResidueGeometry.column g 1}) =
      S.G γ (m + 1) (m + 1) fun ω => isHomogeneousIdentity ι (ResidueGeometry.column g 0) ω + s * isHomogeneousIdentity ι (ResidueGeometry.column g 1) ω := by
  obtain ⟨g', e₀, e, diag⟩ := addIdentity_117 g s
  have form : isHomogeneousIdentity ι (ResidueGeometry.column g 0 + s • ResidueGeometry.column g 1) = fun ω => isHomogeneousIdentity ι (ResidueGeometry.column g 0) ω + s * isHomogeneousIdentity ι (ResidueGeometry.column g 1) ω := by
    rw [isHomogeneousIdentity, formEqSym, mulEqMvPolynomial]
  exact ⟨by rw [diag, S.lamEqFinrankIdentity_3 hγ lam ι g' m.le_succ, e₀, e 1 one_ne_zero, form],
    by rw [S.lamEqAdd_2 hγ lam ι ⟨g', e₀⟩, form]⟩

theorem PrimePowerFiltrationSystem.algebraMapIdentity {lam : ℝ≥0} {ι : ℕ ↪ ℕ} (ok : SubringLamCondition p (gam U) lam) (g : stableGLModPow p m) :
    let ζ := S.wittVectorLow (m := m) (gam U) lam ι
    submoduleInProof_34 p (onePointZMod_3 p) (onePointZMod_8 (ζ (.span _ {ResidueGeometry.column g 0})) (ζ (subringInProof_63 g 1)) (ζ (.span _ {ResidueGeometry.column g 1}))) =
      submoduleInProof_34 p (onePointZMod_3 p) (onePointZMod_8 (ζ (subringInProof_63 g 0)) (ζ (.span _ {ResidueGeometry.column g 0 + ResidueGeometry.column g 1})) (ζ (.span _ {ResidueGeometry.column g 1}))) ∧
    ∀ s : ZMod p,
      frobeniusLimit p (onePointZMod_3 p) (onePointZMod_8 (ζ (.span _ {ResidueGeometry.column g 0})) (ζ (subringInProof_63 g 1)) (ζ (.span _ {ResidueGeometry.column g 1}))) (onePointEmbedding p s) =
        ζ (.span _ {ResidueGeometry.column g 0, ResidueGeometry.column g 1}) ⊞₂ ζ (subringInProof_63 g s.val) := by
  intro ζ
  obtain ⟨first, second, norm⟩ := (S.lamInProof_23 (m := m) (ι := ι) ok).univBound_2 g
  have hE : IsUniformLocal (pairVariables (isHomogeneousIdentity ι (ResidueGeometry.column g 0)) (isHomogeneousIdentity ι (ResidueGeometry.column g 1))) :=
    (matrixZModZModGt g 2).comp (uniqueApplySymmApply (finTwoArrowEquiv _))
  have test := S.gamMid hU hI hE
  have one := S.lamEqFinrankIdentity_2 ok.pf lam ι g 1
  have zero := (S.lamEqFinrankIdentity_2 ok.pf lam ι g 0).1
  simp only [one_mul, one_smul] at one
  simp only [zero_mul, add_zero] at zero
  have eA : onePointZMod_8 (ζ (.span _ {ResidueGeometry.column g 0})) (ζ (subringInProof_63 g 1)) (ζ (.span _ {ResidueGeometry.column g 1})) =
      IncludeFinTwoArrowEquivTheory.onePointSubfield S (gam U) (isHomogeneousIdentity ι (ResidueGeometry.column g 0)) (isHomogeneousIdentity ι (ResidueGeometry.column g 1)) := by
    simp only [ζ, S.lamEqAdd_2 ok.pf lam ι (finrankIdentity_4 g _), one.1, IncludeFinTwoArrowEquivTheory.onePointSubfield, onePointSubfield_7]
  have eB : onePointZMod_8 (ζ (subringInProof_63 g 0)) (ζ (.span _ {ResidueGeometry.column g 0 + ResidueGeometry.column g 1})) (ζ (.span _ {ResidueGeometry.column g 1})) =
      IncludeFinTwoArrowEquivTheory.onePoint_3 S (gam U) (isHomogeneousIdentity ι (ResidueGeometry.column g 0)) (isHomogeneousIdentity ι (ResidueGeometry.column g 1)) := by
    simp only [ζ, S.lamEqAdd_2 ok.pf lam ι (finrankIdentity_4 g _), one.2, zero, IncludeFinTwoArrowEquivTheory.onePoint_3, onePointSubfield_6]
  have eVImpl : ∀ s : ZMod p, ζ (.span _ {ResidueGeometry.column g 0, ResidueGeometry.column g 1}) ⊞₂ ζ (subringInProof_63 g s.val) =
      IncludeFinTwoArrowEquivTheory.zMod_25 S (gam U) (isHomogeneousIdentity ι (ResidueGeometry.column g 0)) (isHomogeneousIdentity ι (ResidueGeometry.column g 1)) s := fun s => by
    simp only [ζ, submoduleIdentity_29, S.lamEqFinrankIdentity_3 ok.pf lam ι g le_rfl, (S.lamEqFinrankIdentity_2 ok.pf lam ι g _).1, IncludeFinTwoArrowEquivTheory.zMod_25, zMod_38]
  rw [eA] at first ⊢
  rw [eB] at second ⊢
  have fib : ∀ {ξ : MonotoneCharZeroCondition p W.M} (s : ZMod p), radius ξ ^ 2 ≤ (8 * m + 5) * weightInner p (gam U) (gam U) →
      (8 * m + 5) * weightInner p (gam U) (gam U) ≤
        conePairing (ξ.ringHomBound (onePointEmbedding p s)) (IncludeFinTwoArrowEquivTheory.zMod_25 S (gam U) (isHomogeneousIdentity ι (ResidueGeometry.column g 0)) (isHomogeneousIdentity ι (ResidueGeometry.column g 1)) s) →
      ξ.ringHomBound (onePointEmbedding p s) = IncludeFinTwoArrowEquivTheory.zMod_25 S (gam U) (isHomogeneousIdentity ι (ResidueGeometry.column g 0)) (isHomogeneousIdentity ι (ResidueGeometry.column g 1)) s := fun s short le =>
    IncludeFinTwoArrowEquivTheory.uEqW (by rwa [BinaryForms.submonoidEnd.matrixIdentityMatrixEq, IncludeFinTwoArrowEquivTheory.zModEqAdd S hE ok.pf]) (by rwa [IncludeFinTwoArrowEquivTheory.zModEqAdd S hE ok.pf])
  refine ⟨IncludeFinTwoArrowEquivTheory.xEqY_26 first second ?_, fun s => ?_⟩
  · rw [← BinaryForms.submonoidEnd.matrixIdentityMatrixEq _ (onePointEmbedding p (0 : ZMod p)),
      fib 0 (IncludeFinTwoArrowEquivTheory.midLeR first second) (test 0 _ (.inr (.inr rfl))), IncludeFinTwoArrowEquivTheory.zModEqAdd S hE ok.pf]
  · rw [eVImpl, ← submoduleIdentity_2, fib s first (test s _ (.inl rfl))]

end ArithmeticProofFramework.PrimePowerModules
