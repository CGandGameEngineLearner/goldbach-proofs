module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.DistLePow
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.OnePointComm
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.RationalPointApproximation.FamilyResidueBounds.FoundationsLemmas
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.Matrix
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.NatDegreeIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubHI

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits
open RadialMetricAction

def sigmaInProof (q l : ℕ) : MixedSampleSpace → ℕ := fun ω => ω (ResidueGeometry.coordIndex q l)
def filterInProof_4 {K : Type} [Field K] (W : GaussianGeometry K) (l : ℝ≥0) (q l₁ l₂ : ℕ) : Fin 3 → W.M.F :=
  ![lab W l (sigmaInProof q l₁), lab W l fun ω => (sigmaInProof q l₁ ω + sigmaInProof q l₂ ω) % q, lab W l (sigmaInProof q l₂)]
def labSigma {K : Type} [Field K] (W : GaussianGeometry K) (l : ℝ≥0) (q l₁ l₂ : ℕ) : W.M.F :=
  lab W (3 / 2 * l) (ResidueGeometry.pairVariables (sigmaInProof q l₁) (sigmaInProof q l₂))

def submoduleInProof_226 (q l₁ l₂ : ℕ) : Fin 3 → MixedSampleSpace → ℕ := ![sigmaInProof q l₁, fun ω => (sigmaInProof q l₁ ω + sigmaInProof q l₂ ω) % q, sigmaInProof q l₂]
def filterLab (q l₁ l₂ : ℕ) : Finset MixedAlphabetIndex := {ResidueGeometry.coordIndex q l₁, ResidueGeometry.coordIndex q l₂}
section NameSpanChartKindData
variable {q l₁ l₂ : ℕ} {l : ℝ≥0}
theorem filterEqLab {K : Type} [Field K] (W : GaussianGeometry K) (v : Fin 3) : filterInProof_4 W l q l₁ l₂ v = lab W l (submoduleInProof_226 q l₁ l₂ v) := by
  fin_cases v <;> rfl
theorem dependsOnInProof : DependsOn (ResidueGeometry.pairVariables (sigmaInProof q l₁) (sigmaInProof q l₂)) (filterLab q l₁ l₂ : Set MixedAlphabetIndex) := fun ω ω' h => by
  simp only [ResidueGeometry.pairVariables, sigmaInProof, h (ResidueGeometry.coordIndex q l₁) (by simp [filterLab]), h (ResidueGeometry.coordIndex q l₂) (by simp [filterLab])]
theorem dependsOnSubmodule_3 (v : Fin 3) : DependsOn (submoduleInProof_226 q l₁ l₂ v) (filterLab q l₁ l₂ : Set MixedAlphabetIndex) := fun ω ω' h => by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj (dependsOnInProof h)
  fin_cases v <;> simp [submoduleInProof_226, h₁, h₂]

theorem resEqFilter {A : ArithmeticGaussianGeometry} (P : Nat.Primes) (v : Fin 3) :
    A.reduceFiltration P (filterInProof_4 A.toGaussianGeometry l q l₁ l₂ v) = filterInProof_4 (A.res P) l q l₁ l₂ v := by
  rw [filterEqLab, filterEqLab, labIdentity_8 P ⟨_, dependsOnSubmodule_3 v⟩]
theorem resEqLabSigma {A : ArithmeticGaussianGeometry} (P : Nat.Primes) :
    A.reduceFiltration P (labSigma A.toGaussianGeometry l q l₁ l₂) = labSigma (A.res P) l q l₁ l₂ :=
  labIdentity_8 P ⟨_, dependsOnInProof⟩

private theorem sigmaEqCoord (hq : 2 ≤ q) (a : ℕ) : sigmaInProof q a = fun ω => (ResidueGeometry.coordVar q a ω).val := funext fun ω => by
  have lt : (ω (ResidueGeometry.coordIndex q a) : ℕ) < q - 2 + 2 := (ω (ResidueGeometry.coordIndex q a)).2
  exact (ZMod.val_cast_of_lt (lt.trans_eq (Nat.sub_add_cancel hq))).symm
private theorem coordInProof_6 [NeZero q] (hq : 2 ≤ q) (h : l₁ ≠ l₂) : IsUniformLocal (ResidueGeometry.pairVariables (ResidueGeometry.coordVar q l₁) (ResidueGeometry.coordVar q l₂)) :=
  PerfectRingCoprimeTwoLeftTheory.addMonoidHomMkGt (ResidueGeometry.coordGt hq ⟨![l₁, l₂], by simp [h]⟩) (fun w => (w 0, w 1)) (fun _ _ => rfl)
    fun c => ⟨![c.1, c.2], rfl⟩

variable {K : Type} [Field K] (W : GaussianGeometry K)
private theorem labIdentity_11 {Γ Δ : Type} (Z : MixedSampleSpace → Γ) {f : Γ → Δ} (hf : Function.Injective f) :
    lab W l (fun ω => f (Z ω)) = lab W l Z :=
  congrArg (l • ·) (ResidueGeometry.leAntisymmSetoidBoundEq (fun _ _ e => congrArg f e) fun _ _ e => hf e)
private theorem filterEqLab_2 [NeZero q] (hq : 2 ≤ q) : filterInProof_4 W l q l₁ l₂ =
    ![lab W l (ResidueGeometry.coordVar q l₁), lab W l (ResidueGeometry.coordVar q l₁ + ResidueGeometry.coordVar q l₂), lab W l (ResidueGeometry.coordVar q l₂)] := by
  simp only [filterInProof_4, sigmaEqCoord hq, ← ZMod.val_add, labIdentity_11 W _ (ZMod.val_injective q)]
  rfl
private theorem labSigmaEqLab [NeZero q] (hq : 2 ≤ q) :
    labSigma W l q l₁ l₂ = lab W (3 / 2 * l) (ResidueGeometry.pairVariables (ResidueGeometry.coordVar q l₁) (ResidueGeometry.coordVar q l₂)) := by
  rw [labSigma, sigmaEqCoord hq, sigmaEqCoord hq]
  exact labIdentity_11 W (ResidueGeometry.pairVariables (ResidueGeometry.coordVar q l₁) (ResidueGeometry.coordVar q l₂)) ((ZMod.val_injective q).prodMap (ZMod.val_injective q))
end NameSpanChartKindData

theorem labSigmaEqLog {K : Type} [Field K] (W : GaussianGeometry K) (l : ℝ≥0) {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (h : l₁ ≠ l₂) :
    RadialMetricAction.radius (labSigma W l q l₁ l₂) ^ 2 = 9 / 2 * (l ^ 2 * Real.log q) ∧
    ∀ v, RadialMetricAction.radius (filterInProof_4 W l q l₁ l₂ v) ^ 2 = l ^ 2 * Real.log q ∧
      RadialMetricAction.conePairing (filterInProof_4 W l q l₁ l₂ v) (labSigma W l q l₁ l₂) = 3 / 2 * (l ^ 2 * Real.log q) := by
  have : NeZero q := ⟨by omega⟩
  have valuationIdentity_2 := coordInProof_6 hq h
  have nested : ∀ {Z : MixedSampleSpace → ZMod q}, IsUniformLocal Z → ResidueGeometry.IsDeterminedBy Z (ResidueGeometry.pairVariables (ResidueGeometry.coordVar q l₁) (ResidueGeometry.coordVar q l₂)) →
      RadialMetricAction.radius (lab W l Z) ^ 2 = l ^ 2 * Real.log q ∧
        RadialMetricAction.conePairing (lab W l Z) (labSigma W l q l₁ l₂) = 3 / 2 * (l ^ 2 * Real.log q) := fun hZImpl fn => by
    rw [labSigmaEqLab W hq, RadialMetricAction.matrixIdentity, matrixEqMul_26 W _ _ valuationIdentity_2.1 fn, hZImpl.H, ZMod.card]
    exact ⟨PerfectRingCoprimeTwoLeftTheory.labEqLog W l hZImpl, by push_cast; ring⟩
  refine ⟨?_, fun v => ?_⟩
  · rw [labSigmaEqLab W hq, labEqPow W _ valuationIdentity_2.1, valuationIdentity_2.H, Fintype.card_prod, ZMod.card, Nat.cast_mul,
      Real.log_mul (NeZero.ne _) (NeZero.ne _)]
    push_cast
    ring
  · rw [filterEqLab_2 W hq]
    fin_cases v
    · exact nested (ResidueGeometry.indepIff.1 valuationIdentity_2).1 fun _ _ e => congrArg Prod.fst e
    · exact nested (PerfectRingCoprimeTwoLeftTheory.addGt_2 valuationIdentity_2) fun _ _ e => congrArg (fun a => a.1 + a.2) e
    · exact nested (ResidueGeometry.indepIff.1 valuationIdentity_2).2.1 fun _ _ e => congrArg Prod.snd e
theorem distLeLog_3 {K : Type} [Field K] (W : GaussianGeometry K) {l : ℝ≥0} {q l₁ l₂ ρ : ℕ} (hq : 2 ≤ q) (h : l₁ ≠ l₂)
    (hρ : 0 < ρ) (v : Fin 3) :
    dist (matrixInProof_12 ρ (filterInProof_4 W l q l₁ l₂ v)) (filterInProof_4 W l q l₁ l₂ v) ≤ 2 + 2 * (l ^ 2 * Real.log q) / ρ := by
  have loc : Loc (submoduleInProof_226 q l₁ l₂ v) := ⟨_, dependsOnSubmodule_3 v⟩
  rw [← ((labSigmaEqLog W l hq h).2 v).1, filterEqLab, labEqPow _ _ loc, dist_comm]
  exact distLePow_11 _ l loc hρ
theorem evalIdentityLeLog {K : Type} [Field K] [Infinite K] [CharP K 2] [PerfectRing K 2] (W : GaussianGeometry K) (l : ℝ≥0)
    {q l₁ l₂ : ℕ} (hq : 3 ≤ q) (ho : Odd q) (h : l₁ ≠ l₂) (s : OnePoint K) :
    RadialMetricAction.radius (evalIdentity_7 2 (onePoint_2 K) (filterInProof_4 W l q l₁ l₂) s) ^ 2 ≤ 9 / 2 * (l ^ 2 * Real.log q) := by
  have : NeZero q := ⟨by omega⟩
  rw [filterEqLab_2 W (by omega), PerfectRingCoprimeTwoLeftTheory.evalIdentityEqTri 2 W.mass]
  exact PerfectRingCoprimeTwoLeftTheory.triLeLog W l (by omega) ho (coordInProof_6 (by omega) h)
theorem massLeLog {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C} (hA : d.NumberFieldAlgebraMapCondition C) (l : ℝ≥0) {q l₁ l₂ ρ : ℕ} (hq : 3 ≤ q)
    (ho : Odd q) (h : l₁ ≠ l₂) (hρ : 0 < ρ) :
    RadialMetricAction.radius (supportMonomialData_3 A.mass (onePoint_2 ℚ) (fun v => matrixInProof_12 ρ (filterInProof_4 A.toGaussianGeometry l q l₁ l₂ v)) (0, 1)) ≤
      √(9 / 2 * (l ^ 2 * Real.log q)) + 3 * (2 + 2 * (l ^ 2 * Real.log q) / ρ) := by
  let P : Nat.Primes := ⟨2, Nat.prime_two⟩
  have red := massBound hA (y := fun v => matrixInProof_12 ρ (filterInProof_4 A.toGaussianGeometry l q l₁ l₂ v))
    (fun v => filterEqLab A.toGaussianGeometry v ▸ lab_5 hA ⟨_, dependsOnSubmodule_3 v⟩) (fun v => supportMonomialMatrix ρ _) P
  simp only [resEqMatrix_2, resEqFilter] at red
  have isOpenMemTarget := (distBound_22 (A.res P).mass P injectiveOnePoint (fun v => matrixInProof_12 ρ (filterInProof_4 (A.res P) l q l₁ l₂ v))
    (filterInProof_4 (A.res P) l q l₁ l₂) (0 : AlgebraicClosureZMod P)).1.trans
    (Finset.sum_le_card_nsmul _ _ _ fun v _ => distLeLog_3 (A.res P) (by omega) h hρ v)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at isOpenMemTarget
  have hLeSqrtOfSqLeIdentity_3 := Real.le_sqrt_of_sq_le (evalIdentityLeLog (K := AlgebraicClosure (ZMod 2)) (A.res P) l hq ho h (0 : AlgebraicClosureZMod P))
  exact red.trans ((dist_triangle _ _ 0).trans ((add_le_add isOpenMemTarget hLeSqrtOfSqLeIdentity_3).trans_eq (add_comm _ _)))

end ArithmeticProofFramework.Ultralimits
