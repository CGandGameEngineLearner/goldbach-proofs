module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.SatTendstoAtTopCiSup
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.ConstSubSub
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.FinCasesEq

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

namespace SaturatedFamily
variable (𝔟 limInProof_3 : SaturatedFamily M)
theorem constIdentity (S : M.Sub Unit) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q : ℕ) :
    (const S).supportMemIdeal g q = piSubspace fun _ => S := ComapEqTruncTheory.constIdentity hg S q
section
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg
theorem monotoneGtComapSubmodule (q : ℕ) : Monotone fun e => ((𝔟.b e).comap (symPowMatrix g e)).map (trunc K q e) :=
  ComapEqTruncTheory.monotoneGtTrunc (ComapEqTruncTheory.chartImpl 𝔟 hg) q
theorem mulIdentity_17 (q : ℕ) : FiniteMassSubmoduleSystem.rank (𝔟.supportMemIdeal g q) = q * 𝔟.rank := ComapEqTruncTheory.mulIdentity_17 𝔟 hg q
theorem coordIdentity : (𝔟.supportMemIdeal g 1).map (coordImpl K 1 0) = 𝔟.fiber (onePointMatrix g) := ComapEqTruncTheory.coordIdentity 𝔟 hg
theorem truncIdentity {q q' : ℕ} (h : q ≤ q') : (𝔟.supportMemIdeal g q').map (trunc K q q') = 𝔟.supportMemIdeal g q :=
  ComapEqTruncTheory.truncIdentity_6 (ComapEqTruncTheory.chartImpl 𝔟 hg) h
theorem comapSubmoduleIdentity_12 (q i : ℕ) : (𝔟.supportMemIdeal g (q + i)).comap (polyMulMatrix (X ^ i) q (q + i)) = 𝔟.supportMemIdeal g q :=
  ComapEqTruncTheory.comapSubmoduleIdentity_45 (ComapEqTruncTheory.chartImpl 𝔟 hg) q i
theorem chartMatrixLe (r : K[X]) (q : ℕ) : (𝔟.supportMemIdeal g q).map (polyMulMatrix r q q) ≤ 𝔟.supportMemIdeal g q :=
  ComapEqTruncTheory.powBoundLeReflLe (ComapEqTruncTheory.chartImpl 𝔟 hg) r q
end
theorem iSupMonoSubmoduleSystemLe_2 {𝔟 limInProof_3 : SaturatedFamily M} (h : 𝔟 ≤ limInProof_3) (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) : 𝔟.supportMemIdeal g q ≤ limInProof_3.supportMemIdeal g q :=
  iSup_mono fun e => SubmoduleSystem.Sub.monoIdentity _ (SubmoduleSystem.Sub.monotoneSetoid _ (h e))
theorem tendstoGt_5 {k : ℕ} (g : Fin k → Matrix (Fin 2) (Fin 2) K) (hg : ∀ v, (g v).det ≠ 0)
    (matrixInProof_15 : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0) (q : Fin k → ℕ)
    (Λ : ∀ v, M.Sub (Fin (q v))) :
    Tendsto (fun e => FiniteMassSubmoduleSystem.rank (M := M) (𝔟.b (e + ∑ v, q v) ⊓ ⨅ v, (Λ v).comap (matrixInProof_66 (g v) (q v) _)) -
      FiniteMassSubmoduleSystem.rank (𝔟.b e)) atTop (𝓝 (∑ v, FiniteMassSubmoduleSystem.rank (M := M) (𝔟.supportMemIdeal (g v) (q v) ⊓ Λ v))) :=
  ComapEqTruncTheory.tendstoGt_5 𝔟 q hg matrixInProof_15 Λ

section
variable {N : FiniteMassSubmoduleSystem.{0} K} (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem)
  (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A)
include hφ
theorem _root_.ArithmeticProofFramework.BinaryForms.appISupCongr (ι : Type) [Fintype ι] (A : M.Sub ι) : FiniteMassSubmoduleSystem.rank (M := N) (φ.app ι A) = FiniteMassSubmoduleSystem.rank A :=
  ComapEqTruncTheory.appISupCongr φ hφ A
theorem appIdentity_5 (p : K × K) : (𝔟.hom φ).fiber p = φ.app Unit (𝔟.fiber p) := by
  rw [fiber, fiber, ComapEqTruncTheory.appIdentity_7 φ hφ]
  exact iSup_congr fun e => (φ.app_map _ _).symm
theorem appIdentity_22 (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) : (𝔟.hom φ).supportMemIdeal g q = φ.app (Fin q) (𝔟.supportMemIdeal g q) := by
  rw [supportMemIdeal, supportMemIdeal, ComapEqTruncTheory.appIdentity_7 φ hφ]
  exact iSup_congr fun e => by rw [φ.app_map, φ.app_comap]; rfl
theorem iffAlgebraMapISupCongr : (𝔟.hom φ).rank = 𝔟.rank ∧ ((𝔟.hom φ).HasFiniteDegree ↔ 𝔟.HasFiniteDegree) ∧ (𝔟.hom φ).degree = 𝔟.degree :=
  ComapEqTruncTheory.iffAndSelf fun e => ComapEqTruncTheory.appISupCongr φ hφ (𝔟.b e)
end
theorem algebraMapEqAdd (γ : GL (Fin 2) K) (p : K × K) :
    (𝔟.algebraMapInProof_7 γ).fiber p = 𝔟.fiber (γ 0 0 * p.1 + γ 0 1 * p.2, γ 1 0 * p.1 + γ 1 1 * p.2) :=
  iSup_congr fun e => (SubmoduleSystem.Sub.hIdentity _ _ _).trans (by rw [matrixIdentity_38])
theorem algebraMapIdentity_41 (γ : GL (Fin 2) K) (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) :
    (𝔟.algebraMapInProof_7 γ).supportMemIdeal (g * γ) q = 𝔟.supportMemIdeal g q := by
  refine iSup_congr fun e => congrArg (SubmoduleSystem.Sub.map _) ?_
  rw [matrixIdentity_16, ← SubmoduleSystem.Sub.comapEqV]
  exact congrArg (SubmoduleSystem.Sub.comap _) (ComapEqTruncTheory.comapSubmoduleEqA (matrixNeZero_2 γ.det_ne_zero e) _)
theorem algebraMapIdentity_32 (γ : GL (Fin 2) K) :
    (𝔟.algebraMapInProof_7 γ).rank = 𝔟.rank ∧ ((𝔟.algebraMapInProof_7 γ).HasFiniteDegree ↔ 𝔟.HasFiniteDegree) ∧ (𝔟.algebraMapInProof_7 γ).degree = 𝔟.degree :=
  ComapEqTruncTheory.iffAndSelf fun e => ComapEqTruncTheory.subInfBotEq (ComapEqTruncTheory.comapSubmoduleEqBot_2 (matrixNeZero_2 γ.det_ne_zero e)) _
theorem pullIdentity_3 (Λ : Frobenius K) (p : K × K) (hp : p ≠ 0) : (𝔟.pull Λ).fiber p = 𝔟.fiber (Λ.φ p.1, Λ.φ p.2) :=
  ComapEqTruncTheory.pullIdentity_3 𝔟 Λ hp
theorem pullIdentity_2 (Λ : Frobenius K) :
    (𝔟.pull Λ).rank = 𝔟.rank ∧ ((𝔟.pull Λ).HasFiniteDegree ↔ 𝔟.HasFiniteDegree) ∧ (𝔟.pull Λ).degree = Λ.q * 𝔟.degree :=
  ⟨ComapEqTruncTheory.pullIdentity_11 𝔟 Λ, ComapEqTruncTheory.pullIff_2 𝔟 Λ, ComapEqTruncTheory.pullIdentity_2 𝔟 Λ⟩
theorem pullEqFam (Λ : Frobenius K) (s : OnePoint K) (n : ℕ) :
    (𝔟.pull Λ).supportMemIdeal (toZeroMatrix s) n = GradedFamily.pull Λ.q (𝔟.supportMemIdeal (toZeroMatrix (Λ.up 1 s))) n := by
  rw [ComapEqTruncTheory.finCasesEq_2, ComapEqTruncTheory.pullEqFam 𝔟 Λ (by simp [matrixEqOne_2])]
end SaturatedFamily
end BinaryForms
end ArithmeticProofFramework
