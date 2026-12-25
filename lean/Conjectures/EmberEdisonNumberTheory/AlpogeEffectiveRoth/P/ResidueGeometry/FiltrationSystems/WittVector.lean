module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.FiltrationSystems.PolynomialIdentityIdentity
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.FiltrationSystems.SubmoduleZMod
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.FiltrationSystems.MulLeMatrix
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.FiltrationSystems.AddEqWittVector

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ResidueGeometry
variable {p m : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W}
namespace PrimePowerFiltrationSystem
variable (S : PrimePowerFiltrationSystem D) (γ : ℝ → ℝ≥0) (ι : ℕ ↪ ℕ)

def fderivEqZero_2 (g : stableGLModPow p m) {d : ℕ} (j : Fin d → ℕ) : W.M.F :=
  boxSum Finset.univ fun l : Fin d => S.G γ (m + 1) (j l) (isHomogeneousIdentity ι (ResidueGeometry.column g l))

open Classical in
def wittVector_4 (N : subringInProof_5 p m) : W.M.F :=
  if h : ∃ q : stableGLModPow p m × Σ d, Fin d → ℕ, (∀ l, q.2.2 l ≤ m + 1) ∧ N = wittVector_3 q.1 q.2.2 then
    S.fderivEqZero_2 γ ι h.choose.1 h.choose.2.2 else 0

variable {γ} {ι} [W.IsDense] (hγ : IsWindowRangeWeight p γ) {g : stableGLModPow p m} {d : ℕ} {j : Fin d → ℕ} {N N' : subringInProof_5 p m}
include hγ

private theorem spanIdentityCastLEEmbLt (hj : ∀ l, j l ≤ m + 1) {d' : ℕ} (h : d ≤ d') :
    S.fderivEqZero_2 γ ι g j = S.fderivEqZero_2 γ ι g fun l : Fin d' => if hl : (l : ℕ) < d then j ⟨l, hl⟩ else 0 := by
  refine Eq.symm ((InsertEraseMinSelfTheory.spanIdentity_60 S (matrixZModZModGt g d') hγ (fun l => ?_) (Fin.castLEEmb h) fun l hl => ?_).trans
    (spanIdentity fun l _ => by simp))
  · split_ifs
    exacts [hj _, Nat.zero_le _]
  · exact dite_eq_right fun lt => hl ⟨⟨l, lt⟩, rfl⟩

theorem mulLeMatrix_13 (hj : ∀ l, j l ≤ m + 1) {a : VectorModPow p m} (ha : SubgroupZModFinrankIdentityCondition a) {i : ℕ} (hi : i ≤ m + 1)
    (h : isHomogeneousMemAlgebraMap a i ≤ wittVector_3 g j) : i * weightInner p γ γ ≤ conePairing (S.G γ (m + 1) i (isHomogeneousIdentity ι a)) (S.fderivEqZero_2 γ ι g j) := by
  obtain ⟨d₀, hd₀⟩ := lowIff.1 (Submodule.fg_span_singleton (g.1.symm a))
  have low : g.1.symm a ∈ low p m (max d d₀) := InsertEraseMinSelfTheory.valueEqZero_244.2 fun l hl =>
    InsertEraseMinSelfTheory.valueEqZero_244.1 (hd₀ (Submodule.mem_span_singleton_self _)) l ((le_max_right d d₀).trans hl)
  rw [transLeLt (le_max_left d d₀)] at h
  rw [S.spanIdentityCastLEEmbLt hγ hj (le_max_left d d₀)]
  have hj' : ∀ l : Fin (max d d₀), (if hl : (l : ℕ) < d then j ⟨l, hl⟩ else 0) ≤ m + 1 := fun l => by
    split_ifs
    exacts [hj _, Nat.zero_le _]
  have valuationIdentity_2 := lowDependsOn (ι := ι) ha
  rw [InsertEraseMinSelfTheory.finrankIdentityIdentity_11 low] at valuationIdentity_2 ⊢
  exact InsertEraseMinSelfTheory.mulLeMatrix_4 S (matrixZModZModGt g _) hγ hj' hi ((zModDivisibility hj' hi).1 h).1 valuationIdentity_2
theorem powEqWittVector_2 (hj : ∀ l, j l ≤ m + 1) : radius (S.fderivEqZero_2 γ ι g j) ^ 2 = weightInner p γ γ * logbToAddSubgroup (wittVector_3 g j) ⊥ := by
  rw [← matrixEqPow, botEqSum hj, fderivEqZero_2, InsertEraseMinSelfTheory.matrixEqMin_8 S (matrixZModZModGt g d) hγ hγ hj hj]
  simp only [min_self]

private theorem wittVectorLeMatrix {g' : stableGLModPow p m} {d' : ℕ} {j' : Fin d' → ℕ} (hj : ∀ l, j l ≤ m + 1)
    (hj' : ∀ l, j' l ≤ m + 1) (le : wittVector_3 g j ≤ wittVector_3 g' j') :
    weightInner p γ γ * logbToAddSubgroup (wittVector_3 g j) ⊥ ≤ conePairing (S.fderivEqZero_2 γ ι g j) (S.fderivEqZero_2 γ ι g' j') := by
  rw [matrixIdentity, botEqSum hj, mul_comm, Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum fun l _ => ?_) (matrixBound_2 _ _ _)
  rw [matrixIdentity]
  exact S.mulLeMatrix_13 hγ hj' (finrankIdentity_4 g l) (hj l) ((le_iSup (fun l : Fin d => isHomogeneousMemAlgebraMap (ResidueGeometry.column g l) (j l)) l).trans le)

private theorem distEqZeroPowEqZeroIffEq {g' : stableGLModPow p m} {d' : ℕ} {j' : Fin d' → ℕ} (hj : ∀ l, j l ≤ m + 1)
    (hj' : ∀ l, j' l ≤ m + 1) (e : wittVector_3 g j = wittVector_3 g' j') : S.fderivEqZero_2 γ ι g j = S.fderivEqZero_2 γ ι g' j' := by
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))
  rw [integrableOnEqIoi, S.powEqWittVector_2 hγ hj, S.powEqWittVector_2 hγ hj', ← e]
  linarith [S.wittVectorLeMatrix (ι := ι) hγ hj hj' e.le]

theorem wittVectorIdentity_6 (hj : ∀ l, j l ≤ m + 1) : S.wittVector_4 γ ι (wittVector_3 g j) = S.fderivEqZero_2 γ ι g j := by
  have ex : ∃ q : stableGLModPow p m × Σ d, Fin d → ℕ, (∀ l, q.2.2 l ≤ m + 1) ∧ wittVector_3 g j = wittVector_3 q.1 q.2.2 :=
    ⟨(g, ⟨d, j⟩), hj, rfl⟩
  rw [wittVector_4, dite_eq_left ex]
  exact S.distEqZeroPowEqZeroIffEq hγ ex.choose_spec.1 hj ex.choose_spec.2.symm
theorem wittVectorEqZero : S.wittVector_4 γ ι (⊥ : subringInProof_5 p m) = 0 := by
  rw [show (⊥ : subringInProof_5 p m) = wittVector_3 1 (Fin.elim0 : Fin 0 → ℕ) from (iSup_of_empty _).symm,
    S.wittVectorIdentity_6 hγ fun l => l.elim0, fderivEqZero_2, Finset.univ_eq_empty, spanEqZero]
theorem wittVectorEqAdd {a : VectorModPow p m} (ha : SubgroupZModFinrankIdentityCondition a) {i : ℕ} (hi : i ≤ m + 1) :
    S.wittVector_4 γ ι (isHomogeneousMemAlgebraMap a i) = S.G γ (m + 1) i (isHomogeneousIdentity ι a) := by
  obtain ⟨g, rfl⟩ := ha
  have line : isHomogeneousMemAlgebraMap (ResidueGeometry.column g 0) i = wittVector_3 g fun _ : Fin 1 => i :=
    (iSup_unique (f := fun l : Fin 1 => isHomogeneousMemAlgebraMap (ResidueGeometry.column g l) i)).symm
  rw [line, S.wittVectorIdentity_6 hγ fun _ => hi, fderivEqZero_2, Finset.univ_unique, spanIdentity_8]
  rfl
theorem matrixConditionEqBot (h : N.FG) : IsPolarToInvariants (S.wittVector_4 γ ι N) ∧ IsFixedByStabilizer (submoduleZMod_58 ι N) (S.wittVector_4 γ ι N) ∧
    radius (S.wittVector_4 γ ι N) ^ 2 = weightInner p γ γ * logbToAddSubgroup N ⊥ := by
  obtain ⟨g, d, j, hj, rfl⟩ := InsertEraseMinSelfTheory.addEqWittVector_2 h
  rw [S.wittVectorIdentity_6 hγ hj]
  refine ⟨(InsertEraseMinSelfTheory.spanGtSubmoduleMatrix S (matrixZModZModGt g d) hγ hj).1, (submoduleMatrixIsClosed _).1.spanInProof fun l _ => ?_, S.powEqWittVector_2 hγ hj⟩
  exact (S.submoduleMatrixPolynomialIdentity hγ (hj l) (lowDependsOn (finrankIdentity_4 g l))).mono fun ω ω' e =>
    congrFun ((submoduleZModGtPolynomialIdentity hj).2 ω ω' e) l
theorem matrixZModEqWittVector (h : N.FG) (g : stableGLModPow p m) : stableGLToRenaming _ ι g • S.wittVector_4 γ ι N = S.wittVector_4 γ ι (valuationStrictBound g N) := by
  obtain ⟨g', d, j, hj, rfl⟩ := InsertEraseMinSelfTheory.addEqWittVector_2 h
  rw [mulIdentity_282, S.wittVectorIdentity_6 hγ hj, S.wittVectorIdentity_6 hγ hj, fderivEqZero_2, spanIdentity_2]
  refine spanIdentity fun l _ => ?_
  rw [(S.eqvReflSubmoduleMatrix hγ (hj l)).eqv _ _ (lowDependsOn (finrankIdentity_4 g' l)), locIdentity_17]
  rfl
theorem botLeMatrix (h : N'.FG) (le : N ≤ N') : weightInner p γ γ * logbToAddSubgroup N ⊥ ≤ conePairing (S.wittVector_4 γ ι N) (S.wittVector_4 γ ι N') := by
  obtain ⟨g, d, j, hj, rfl⟩ := InsertEraseMinSelfTheory.addEqWittVector_2 (leLowIff h le)
  obtain ⟨g', d', j', hj', rfl⟩ := InsertEraseMinSelfTheory.addEqWittVector_2 h
  rw [S.wittVectorIdentity_6 hγ hj, S.wittVectorIdentity_6 hγ hj']
  exact S.wittVectorLeMatrix hγ hj hj' le
theorem matrixEqBot_2 {γ' : ℝ → ℝ≥0} (hγ' : IsWindowRangeWeight p γ') (le : N ≤ low p m d) :
    conePairing (S.wittVector_4 γ ι N) (S.wittVector_4 γ' ι (low p m d)) = weightInner p γ γ' * logbToAddSubgroup N ⊥ := by
  obtain ⟨g, j, hg, hg', hj, rfl⟩ := tendstoBound_2 le
  rw [InsertEraseMinSelfTheory.lowEqAdd hg hg', S.wittVectorIdentity_6 hγ hj, S.wittVectorIdentity_6 hγ' fun _ => le_rfl, botEqSum hj, fderivEqZero_2, fderivEqZero_2,
    InsertEraseMinSelfTheory.matrixEqMin_8 S (matrixZModZModGt g d) hγ hγ' hj fun _ => le_rfl]
  simp only [min_eq_left (hj _)]
theorem matrixNonneg_23 (h : N.FG) {u : W.M.F} (hu : SubmoduleMatrixSubmoduleSize u) : 0 ≤ conePairing (S.wittVector_4 γ ι N) u := by
  obtain ⟨g, d, j, hj, rfl⟩ := InsertEraseMinSelfTheory.addEqWittVector_2 h
  rw [S.wittVectorIdentity_6 hγ hj, matrixIdentity]
  refine le_trans (Finset.sum_nonneg fun l _ => ?_) (matrixBound_2 _ _ _)
  rw [matrixIdentity]
  exact matrixNonneg (S.eqvReflSubmoduleMatrix hγ (hj l)) (S.diffHj hγ hγ le_rfl le_rfl (hj l)) (lowDependsOn (finrankIdentity_4 g l)) hu
theorem matrixEqBot_3 (h : N ≤ low p m d) :
    conePairing (entropyFiltration W (submoduleSize (coordIndices (p ^ (m + 1)) ι d))) (S.wittVector_4 γ ι N) = weightMass p γ * logbToAddSubgroup N ⊥ := by
  obtain ⟨g, j, hg, hg', hj, rfl⟩ := tendstoBound_2 h
  rw [S.wittVectorIdentity_6 hγ hj, botEqSum hj, leAntisymmSetoidBoundEq (InsertEraseMinSelfTheory.submoduleSizeGtFinrankIdentity hg hg').1 (InsertEraseMinSelfTheory.submoduleSizeGtFinrankIdentity hg hg').2, fderivEqZero_2,
    InsertEraseMinSelfTheory.matrixEqSum_7 S (matrixZModZModGt g d) hγ hj]

end PrimePowerFiltrationSystem
end ArithmeticProofFramework.PrimePowerModules
