module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.FiltrationSystems.WittVector
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.BoxInner

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ResidueGeometry
variable {p m : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W} [W.IsDense] (S : PrimePowerFiltrationSystem D) {γ : ℝ → ℝ≥0}
  {ι : ℕ ↪ ℕ} (hγ : IsWindowRangeWeight p γ) {N N' : subringInProof_5 p m}

private theorem indepElimInr (g : stableGLModPow p m) {d : ℕ} (l : Fin d) :
    Indep (fun ω (k : {k : Fin d // k ≠ l}) => isHomogeneousIdentity ι (ResidueGeometry.column g k.1) ω) (isHomogeneousIdentity ι (ResidueGeometry.column g l)) :=
  (indepIff.1 (ExportDependsOnTheory.submoduleIndep (matrixZModZModGt (ι := ι) g d) (Equiv.funSplitAt l _))).2.2.symm

namespace PrimePowerFiltrationSystem
include hγ

private theorem spanIdentity_113 {g : stableGLModPow p m} {d : ℕ} {j : Fin d → ℕ} (hj : ∀ k, j k ≤ m + 1) (l : Fin d) :
    S.fderivEqZero_2 γ ι g j = (boxSum (Finset.univ.erase l) fun k => S.G γ (m + 1) (j k) (isHomogeneousIdentity ι (ResidueGeometry.column g k))) ⊞₂
      S.G γ (m + 1) (j l) (isHomogeneousIdentity ι (ResidueGeometry.column g l)) ∧
    IsPolarToInvariants (boxSum (Finset.univ.erase l) fun k => S.G γ (m + 1) (j k) (isHomogeneousIdentity ι (ResidueGeometry.column g k))) := by
  obtain ⟨ℒ, flat, sub, topInProof_2, -⟩ := S.matrixEqZero_5 (E := fun k : Fin d => isHomogeneousIdentity ι (ResidueGeometry.column g k)) (matrixZModZModGt g d)
  have mem : ∀ k : Fin d, S.G γ (m + 1) (j k) (isHomogeneousIdentity ι (ResidueGeometry.column g k)) ∈ ℒ := fun k =>
    sub k _ (.gen (.inl ⟨γ, j k, hγ, hj k, rfl⟩))
  refine ⟨?_, (topInProof_2 _ (flat.spanMembership fun k _ => mem k)).1⟩
  rw [boxMidIdentityEq, ← spanIdentity_4 flat (Finset.notMem_erase l _) fun k _ => mem k,
    Finset.insert_erase (Finset.mem_univ l), fderivEqZero_2]

private theorem submoduleZModIdentity_22 {g : stableGLModPow p m} {d : ℕ} {j : Fin d → ℕ} (hj : ∀ k, j k ≤ m + 1) {l : Fin d} (hl : j l ≤ m) :
    projFixedByStabilizer (submoduleZMod_58 ι (wittVector_3 g j)) (S.fderivEqZero_2 γ ι g (Function.update j l (j l + 1))) = S.fderivEqZero_2 γ ι g j := by
  have valuationIdentity_2 : ∀ k : Fin d, IsUniformLocal (isHomogeneousIdentity ι (ResidueGeometry.column g k)) := fun k => lowDependsOn (finrankIdentity_4 g k)
  have hl' : j l + 1 ≤ m + 1 := Nat.succ_le_succ hl
  have hj' : ∀ k, Function.update j l (j l + 1) k ≤ m + 1 := Function.forall_update_iff j (fun _ i => i ≤ m + 1) |>.2
    ⟨hl', fun k _ => hj k⟩
  obtain ⟨split, topInProof_2⟩ := S.spanIdentity_113 (ι := ι) (g := g) hγ hj l
  let Z₁ : MixedSampleSpace → ∀ k : {k : Fin d // k ≠ l}, ZMod (p ^ j k.1) := fun ω k => lowDigits p (j k.1) (isHomogeneousIdentity ι (ResidueGeometry.column g k.1) ω)
  obtain ⟨fn, submoduleIntermediateField⟩ := submoduleZModGtPolynomialIdentity (ι := ι) (g := g) hj
  have toPair : IsDeterminedBy (submoduleZMod_58 ι (wittVector_3 g j)) (pairVariables Z₁ (lowDigits p (j l) ∘ isHomogeneousIdentity ι (ResidueGeometry.column g l))) := fun ω ω' e =>
    fn ω ω' (funext fun k => (eq_or_ne k l).elim (fun h => h ▸ congrArg Prod.snd e)
      fun h => congrFun (congrArg Prod.fst e) ⟨k, h⟩)
  have bombieriLangHeightsAbcStatement : IsDeterminedBy (pairVariables Z₁ (lowDigits p (j l) ∘ isHomogeneousIdentity ι (ResidueGeometry.column g l))) (submoduleZMod_58 ι (wittVector_3 g j)) := fun ω ω' e =>
    Prod.ext (funext fun k => congrFun (submoduleIntermediateField ω ω' e) k.1) (congrFun (submoduleIntermediateField ω ω' e) l)
  have ind : Indep Z₁ (isHomogeneousIdentity ι (ResidueGeometry.column g l)) :=
    (indepElimInr g l).mono (fun _ _ e => funext fun k => congrArg (lowDigits p (j k.1)) (congrFun e k)) fun _ _ e => e
  have fix : IsFixedByStabilizer Z₁ (boxSum (Finset.univ.erase l) fun k => S.G γ (m + 1) (j k) (isHomogeneousIdentity ι (ResidueGeometry.column g k))) :=
    (submoduleMatrixIsClosed Z₁).1.spanInProof fun k hk => (S.submoduleMatrixPolynomialIdentity hγ (hj k) (valuationIdentity_2 k)).mono
      fun _ _ e => congrFun e ⟨k, Finset.ne_of_mem_erase hk⟩
  rw [(S.spanIdentity_113 hγ hj' l).1, Function.update_self,
    spanIdentity fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)], projMonoEq toPair bombieriLangHeightsAbcStatement,
    distBoundUIdentityEq (Z := lowDigits p (j l) ∘ isHomogeneousIdentity ι (ResidueGeometry.column g l)) ind (fun _ _ e => congrArg (lowDigits p (j l)) e) topInProof_2 fix
      ((S.eqvReflSubmoduleMatrix hγ hl').eqv.aevalEqU (valuationIdentity_2 l)),
    S.polynomialIdentityIdentity_13 hγ hl' (valuationIdentity_2 l), split]

private theorem matrixBound_167 (h : N'.FG) (le : N ≤ N') {u : W.M.F} (hu : IsFixedByStabilizer (submoduleZMod_58 ι N) u) :
    conePairing (S.wittVector_4 γ ι N') u ≤ conePairing (S.wittVector_4 γ ι N) u := by
  refine chainClear h le (P := fun B => conePairing (S.wittVector_4 γ ι B) u ≤ conePairing (S.wittVector_4 γ ι N) u) le_rfl
    fun g d j l hj hl hN ih => le_trans ?_ ih
  have hj' : ∀ k, Function.update j l (j l + 1) k ≤ m + 1 := Function.forall_update_iff j (fun _ i => i ≤ m + 1) |>.2
    ⟨Nat.succ_le_succ hl, fun k _ => hj k⟩
  rw [S.wittVectorIdentity_6 hγ hj, S.wittVectorIdentity_6 hγ hj', ← S.submoduleZModIdentity_22 hγ hj hl]
  exact (projIdentity (submoduleMatrixIsClosed _).1 (submoduleMatrixIsClosed _).2 _).2.2.1 u (hu.mono (submoduleZMod_76 hN))

private theorem matrixEqMeasurePrime_4 (h : N'.FG) (le : N ≤ N') :
    conePairing (S.wittVector_4 γ ι N) (S.wittVector_4 γ ι N') = weightInner p γ γ * logbToAddSubgroup N ⊥ := by
  obtain ⟨-, fix, norm⟩ := S.matrixConditionEqBot (ι := ι) hγ (leLowIff h le)
  refine le_antisymm ?_ (S.botLeMatrix hγ h le)
  rw [matrixIdentity, ← norm, ← matrixEqPow]
  exact S.matrixBound_167 hγ h le fix

theorem submoduleZModEqWittVector (h : N'.FG) (le : N ≤ N') : projFixedByStabilizer (submoduleZMod_58 ι N) (S.wittVector_4 γ ι N') = S.wittVector_4 γ ι N := by
  obtain ⟨-, fix, norm⟩ := S.matrixConditionEqBot (ι := ι) hγ (leLowIff h le)
  obtain ⟨mem, self, -, -, isOpenMemTarget⟩ := projIdentity (submoduleMatrixIsClosed (submoduleZMod_58 ι N)).1 (submoduleMatrixIsClosed _).2 (S.wittVector_4 γ ι N')
  have close := isOpenMemTarget _ fix
  have up := S.matrixBound_167 hγ h le mem
  have dist_eq := integrableOnEqIoi (S.wittVector_4 γ ι N) (projFixedByStabilizer (submoduleZMod_58 ι N) (S.wittVector_4 γ ι N'))
  rw [matrixIdentity, S.matrixEqMeasurePrime_4 hγ h le, ← norm] at close
  rw [self] at up
  refine (eq_of_dist_eq_zero (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))).symm
  rw [projFixedByStabilizer] at dist_eq ⊢
  linarith

private theorem matrixLeMeasurePrime (h : N.FG) (h' : N'.FG) :
    conePairing (S.wittVector_4 γ ι N) (S.wittVector_4 γ ι N') ≤ weightInner p γ γ * logbToAddSubgroup (N ⊓ N') ⊥ := by
  have pr : projFixedByStabilizer (submoduleZMod_58 ι N) (S.wittVector_4 γ ι N') = S.wittVector_4 γ ι (N ⊓ N') := by
    rw [mvPolynomialNeAeval (submoduleZMod_82 h h') (submoduleZMod_76 inf_le_left) (S.matrixConditionEqBot hγ h').2.1, S.submoduleZModEqWittVector hγ h' inf_le_right]
  rw [← S.matrixEqMeasurePrime_4 (ι := ι) hγ h inf_le_left, ← pr, matrixIdentity]
  exact (projIdentity (submoduleMatrixIsClosed _).1 (submoduleMatrixIsClosed _).2 _).2.2.1 _ (S.matrixConditionEqBot hγ h).2.1

private theorem matrixEqMeasurePrime_3 (h : N.FG) (h' : N'.FG) :
    conePairing (S.wittVector_4 γ ι N) (S.wittVector_4 γ ι N') = weightInner p γ γ * logbToAddSubgroup (N ⊓ N') ⊥ ∧
    S.wittVector_4 γ ι N ⊞₂ S.wittVector_4 γ ι N' = S.wittVector_4 γ ι (N ⊔ N') ⊞₂ S.wittVector_4 γ ι (N ⊓ N') := by
  have hs : (N ⊔ N').FG := h.sup h'
  have len := congrArg (weightInner p γ γ * ·) (botIdentity_10 h h')
  have left := powEqMatrix (S.wittVector_4 γ ι N) (S.wittVector_4 γ ι N')
  have right := powEqMatrix (S.wittVector_4 γ ι (N ⊔ N')) (S.wittVector_4 γ ι (N ⊓ N'))
  rw [(S.matrixConditionEqBot hγ h).2.2, (S.matrixConditionEqBot hγ h').2.2] at left
  rw [(S.matrixConditionEqBot hγ hs).2.2, (S.matrixConditionEqBot hγ (leLowIff h inf_le_left)).2.2, matrixIdentity,
    S.matrixEqMeasurePrime_4 hγ hs inf_le_sup] at right
  have prod := matrixBound (S.wittVector_4 γ ι (N ⊔ N') ⊞₂ S.wittVector_4 γ ι (N ⊓ N')) (S.wittVector_4 γ ι N) (S.wittVector_4 γ ι N')
  have hMatrixBoundIdentity_4 := matrixBound (S.wittVector_4 γ ι N) (S.wittVector_4 γ ι (N ⊔ N')) (S.wittVector_4 γ ι (N ⊓ N'))
  have hMatrixBoundIdentity_6 := matrixBound (S.wittVector_4 γ ι N') (S.wittVector_4 γ ι (N ⊔ N')) (S.wittVector_4 γ ι (N ⊓ N'))
  rw [S.matrixEqMeasurePrime_4 hγ hs le_sup_left, matrixIdentity, S.matrixEqMeasurePrime_4 hγ h inf_le_left, matrixIdentity] at hMatrixBoundIdentity_4
  rw [S.matrixEqMeasurePrime_4 hγ hs le_sup_right, matrixIdentity, S.matrixEqMeasurePrime_4 hγ h' inf_le_right, matrixIdentity] at hMatrixBoundIdentity_6
  have le := S.matrixLeMeasurePrime (ι := ι) hγ h h'
  have dist_eq := integrableOnEqIoi (S.wittVector_4 γ ι (N ⊔ N') ⊞₂ S.wittVector_4 γ ι (N ⊓ N')) (S.wittVector_4 γ ι N ⊞₂ S.wittVector_4 γ ι N')
  have nonneg := sq_nonneg (dist (S.wittVector_4 γ ι (N ⊔ N') ⊞₂ S.wittVector_4 γ ι (N ⊓ N')) (S.wittVector_4 γ ι N ⊞₂ S.wittVector_4 γ ι N'))
  simp only [mul_add] at len
  exact ⟨by linarith,
    (eq_of_dist_eq_zero (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) nonneg))).symm⟩

theorem matrixEqMeasurePrime_2 (h : N.FG) (h' : N'.FG) : conePairing (S.wittVector_4 γ ι N) (S.wittVector_4 γ ι N') = weightInner p γ γ * logbToAddSubgroup (N ⊓ N') ⊥ :=
  (S.matrixEqMeasurePrime_3 hγ h h').1
theorem wittVectorIdentity_15 (h : N.FG) (h' : N'.FG) :
    S.wittVector_4 γ ι N ⊞₂ S.wittVector_4 γ ι N' = S.wittVector_4 γ ι (N ⊔ N') ⊞₂ S.wittVector_4 γ ι (N ⊓ N') :=
  (S.matrixEqMeasurePrime_3 hγ h h').2

end PrimePowerFiltrationSystem
end ArithmeticProofFramework.PrimePowerModules
