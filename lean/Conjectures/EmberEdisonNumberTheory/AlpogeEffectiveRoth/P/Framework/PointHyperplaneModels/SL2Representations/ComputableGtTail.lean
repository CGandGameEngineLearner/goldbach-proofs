module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.StabOff

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open SubmoduleSystem
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

private theorem supLeCard {J : Type} (s : Finset J) (A : J → M.Sub Unit) {c : ℝ}
    (h : ∀ j, FiniteMassSubmoduleSystem.rank (A j) ≤ c) : FiniteMassSubmoduleSystem.rank (s.sup A) ≤ s.card * c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [FiniteMassSubmoduleSystem.rank_bot]
  | insert j s hj ih =>
    rw [Finset.sup_insert, Finset.card_insert_of_notMem hj]
    push_cast
    linarith [FiniteMassSubmoduleSystem.addBound_38 (A j) (s.sup A), h j]

namespace SubalgebraEndUZeroStabData
variable (S : SubalgebraEndUZeroStabData M) (N : ℕ)

def computableGtTail : M.Sub Unit := ⨆ i, ((S.toSubalgebraEndIdemSupportIdentityData_2.oneLeFinrank N).subInProof_3 (S.u 1)).subInProof_3 (S.π i)

theorem iciIdentity_6 : S.computableGtTail N = ⨆ l ∈ Set.Ici (N : ℤ), ⨆ m, integrableGtNorm (S.U m * S.π l) := by
  rw [computableGtTail, S.toSubalgebraEndIdemSupportIdentityData_2.iciIdentity_3,
    S.signInl.mulIdentity_303]

theorem iioIdentity_5 : S.computableGtTail N = ⨆ l ∈ Set.Iio (-N : ℤ), ⨆ m, integrableGtNorm (S.V m * S.π l) := by
  rw [computableGtTail, S.join, S.toSubalgebraEndIdemSupportIdentityData_2.iioIdentity_2,
    S.signInr.mulIdentity_303]

theorem iciIdentityIioIdentity [Infinite K] : S.DerivationIntermediateFieldCondition (S.computableGtTail N) := by
  refine ⟨fun i => ?_, fun l => ⟨?_, ?_⟩⟩
  · rw [iciIdentity_6]
    exact (S.signInl.stabMemMul _).1 i
  · rw [iciIdentity_6]
    exact (S.signInl.stabMemMul _).2 l
  · rw [iioIdentity_5]
    exact (S.signInr.stabMemMul _).2 l

theorem iciIdentityISupLe : S.toSubalgebraEndIdemSupportIdentityData_2.oneLeFinrank N ≤ S.computableGtTail N := by
  rw [iciIdentity_6]
  exact iSup₂_mono fun l _ => le_iSup_of_le 0 (by rw [S.U_zero, one_mul])

theorem iioIdentityISupLe : S.toSubalgebraEndIdemSupportIdentityData_2.valuationStrictBound_2 (-N) ≤ S.computableGtTail N := by
  rw [iioIdentity_5]
  exact iSup₂_mono fun l _ => le_iSup_of_le 0 (by rw [S.valueEqZero_93, one_mul])

theorem joinEq (i : ℤ) : FiniteMassSubmoduleSystem.rank (S.toSubalgebraEndIdemSupportIdentityData_2.valuationStrictBound_2 (-i)) = FiniteMassSubmoduleSystem.rank (S.toSubalgebraEndIdemSupportIdentityData_2.oneLeFinrank i) := by
  rw [← appIdentitySubalgebraEnd (S.signInr.mvPolynomialIdentity 1), ← appIdentitySubalgebraEnd (S.signInl.mvPolynomialIdentity 1) (S.toSubalgebraEndIdemSupportIdentityData_2.oneLeFinrank i)]
  exact congrArg FiniteMassSubmoduleSystem.rank (S.join i).symm

theorem addBound_295 : FiniteMassSubmoduleSystem.rank (S.computableGtTail N) ≤ (2 * N + 2) * FiniteMassSubmoduleSystem.rank (S.toSubalgebraEndIdemSupportIdentityData_2.oneLeFinrank N) := by
  let P : ℤ → M.Sub Unit := fun i => ((S.toSubalgebraEndIdemSupportIdentityData_2.oneLeFinrank N).subInProof_3 (S.u 1)).subInProof_3 (S.π i)
  have le : S.computableGtTail N ≤ S.toSubalgebraEndIdemSupportIdentityData_2.oneLeFinrank N ⊔ S.toSubalgebraEndIdemSupportIdentityData_2.valuationStrictBound_2 (-N) ⊔ (Finset.Ico (-N : ℤ) N).sup P := by
    refine iSup_le fun i => ?_
    have im : P i ≤ integrableGtNorm (S.π i) := Sub.monotoneLLe _ le_top
    rcases le_or_gt (N : ℤ) i with h | h
    · exact le_sup_of_le_left (le_sup_of_le_left (im.trans (S.toSubalgebraEndIdemSupportIdentityData_2.leISupLe (s := Set.Ici _) h)))
    rcases lt_or_ge i (-N : ℤ) with h' | h'
    · exact le_sup_of_le_left (le_sup_of_le_right (im.trans (S.toSubalgebraEndIdemSupportIdentityData_2.leISupLe (s := Set.Iio _) h')))
    · exact le_sup_of_le_right (Finset.le_sup (f := P) (Finset.mem_Ico.2 ⟨h', h⟩))
  have h₁ := supLeCard (Finset.Ico (-N : ℤ) N) P fun i =>
    (FiniteMassSubmoduleSystem.valueNonneg_51 _ _).trans (FiniteMassSubmoduleSystem.valueNonneg_51 _ _)
  rw [Int.card_Ico, show (N - -N : ℤ).toNat = 2 * N by omega] at h₁
  push_cast at h₁
  linarith [FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe le, FiniteMassSubmoduleSystem.addBound_38 (S.toSubalgebraEndIdemSupportIdentityData_2.oneLeFinrank N ⊔ S.toSubalgebraEndIdemSupportIdentityData_2.valuationStrictBound_2 (-N)) ((Finset.Ico (-N : ℤ) N).sup P),
    FiniteMassSubmoduleSystem.addBound_38 (S.toSubalgebraEndIdemSupportIdentityData_2.oneLeFinrank N) (S.toSubalgebraEndIdemSupportIdentityData_2.valuationStrictBound_2 (-N)), S.joinEq N]

theorem existsEventuallyGeAtTopAnd {ε : ℝ} (hε : 0 < ε) : ∃ N, FiniteMassSubmoduleSystem.rank (S.computableGtTail N) ≤ ε := by
  obtain ⟨N, h₁, h₂⟩ := ((eventually_ge_atTop 1).and
    (S.toSubalgebraEndIdemSupportIdentityData_2.tendstoGtAtTop_44.eventually (eventually_le_nhds (show (0 : ℝ) < ε / 4 by positivity)))).exists
  have h₃ : (1 : ℝ) ≤ N := by exact_mod_cast h₁
  have h₄ := FiniteMassSubmoduleSystem.valueNonneg_5 (S.toSubalgebraEndIdemSupportIdentityData_2.oneLeFinrank N)
  exact ⟨N, by nlinarith [S.addBound_295 N]⟩
end SubalgebraEndUZeroStabData
end ArithmeticProofFramework.ResidueGeometry
