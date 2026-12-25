module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.StabImC

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.IdemStabTheory
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (G : SubalgebraEndIdemSupportIdentityData_2 M) {f g : M.toSubmoduleSystem.subalgebraEnd}

theorem fEqG_3 (h : ∀ a b, G.π a * f * G.π b = G.π a * g * G.π b) : f = g :=
  G.fEqG_2 fun a => G.fEqG (h a)

theorem mulEqSupport (s : Finset ℤ) (h : ∀ c ∉ s, f * G.π c * g = 0) : f * g = ∑ c ∈ s, f * G.π c * g := by
  refine sub_eq_zero.1 (fEqZero_3 G.tendstoGtAtTop_14 ((eventually_ge_atTop s).mono fun t ht => ?_))
  rw [Finset.sum_subset ht fun c _ => h c, ← Finset.sum_mul, ← Finset.mul_sum, ← sub_mul, ← mul_one_sub]
  exact (FiniteMassSubmoduleSystem.mulBoundInProof_19 _ _).1.trans (FiniteMassSubmoduleSystem.mulBoundInProof_19 _ _).2

theorem mulIdentity_167 (c : ℤ) (h : ∀ d ≠ c, f * G.π d * g = 0) : f * g = f * G.π c * g := by
  rw [mulEqSupport G {c} fun d hd => h d (Finset.notMem_singleton.1 hd), Finset.sum_singleton]

theorem mulEqZero_7 (h : ∀ d, f * G.π d * g = 0) : f * g = 0 := mulEqSupport G ∅ fun d _ => h d

theorem mulEqZero_46 {s : Set ℤ} (h : integrableGtNorm f ≤ integrableGtNorm (G.degreeOfEqMinpoly s)) {a : ℤ} (ha : a ∉ s) : G.π a * f = 0 := by
  rw [← (mulIff (G.mulIdentity_67 s)).1 h, ← mul_assoc, SubalgebraEndIdemSupportIdentityData_2.degreeOfEqMinpoly, G.mulIdentity_78, Set.indicator_of_notMem ha, zero_smul,
    zero_mul]

theorem mulEqZero_42 {c a : ℤ} (h : integrableGtNorm f ≤ G.valuationStrictBound_2 c) (ha : c ≤ a) : G.π a * f = 0 :=
  mulEqZero_46 G (h.trans (G.iioIdentity c).le) (by simpa using ha)

theorem mulEqZero_14 {c a : ℤ} (h : integrableGtNorm f ≤ G.oneLeFinrank c) (ha : a < c) : G.π a * f = 0 :=
  mulEqZero_46 G (h.trans (G.iciIdentity c).le) (by simpa using ha)

theorem mulIdentity_164 (φ ψ : ℤ → K) (f : M.toSubmoduleSystem.subalgebraEnd) (a b : ℤ) :
    G.π a * (G.instMulIdentityCard φ * f * G.instMulIdentityCard ψ) * G.π b = (φ a * ψ b) • (G.π a * f * G.π b) := by
  calc G.π a * (G.instMulIdentityCard φ * f * G.instMulIdentityCard ψ) * G.π b = G.π a * G.instMulIdentityCard φ * f * (G.instMulIdentityCard ψ * G.π b) := by noncomm_ring
    _ = _ := by rw [G.mulIdentity_78, G.mulIdentity_39, smul_mul_assoc, smul_mul_smul_comm]

theorem stabInProof_8 (φ : ℤ → K) (j : ℤ) : Stab (G.instMulIdentityCard φ) (G.oneLeFinrank j) :=
  (G.mulIdentity_142 _ j).trans_le (iSup₂_le fun l hl => by
    rw [G.mulIdentity_39]
    exact (SubmoduleSystem.Sub.smulMemLe _ _ _).trans (G.leISupOfLeLe hl))

theorem leAntisymmISupEq_2 (i : ℤ) : G.evalEqZero_8.valuationStrictBound_2 i = G.oneLeFinrank (-i) :=
  le_antisymm (iSup₂_le fun l hl => G.leISupOfLeLe (by omega))
    (iSup₂_le fun l hl => le_iSup₂_of_le (-l - 1) (by omega) (by simp [SubalgebraEndIdemSupportIdentityData_2.evalEqZero_8]))

theorem subIdentity_104 (i : ℤ) : G.evalEqZero_8.π (-i - 1) = G.π i := by simp [SubalgebraEndIdemSupportIdentityData_2.evalEqZero_8]

theorem subIdentity_64 (φ : ℤ → K) : G.evalEqZero_8.instMulIdentityCard φ = G.instMulIdentityCard fun i => φ (-i - 1) := G.fEqG fun i => by
  rw [G.mulIdentity_39, ← subIdentity_104, G.evalEqZero_8.mulIdentity_39]

theorem addIdentity_554 (i : ℤ) : FiniteMassSubmoduleSystem.rank (G.oneLeFinrank i) - FiniteMassSubmoduleSystem.rank (G.oneLeFinrank (i + 1)) = FiniteMassSubmoduleSystem.rank (integrableGtNorm (G.π i)) := by
  have := FiniteMassSubmoduleSystem.addIdentity_145 (G.idem i) (G.mulIdentity_67 (Set.Ici (i + 1)))
    (mulEqZero_46 G le_rfl (by simp)) (by rw [G.mulIdentity_88, ite_eq_right (by simp)])
  rw [← eq_add_of_sub_eq (G.iciIdentity_2 i)] at this
  rw [G.iciIdentity, G.iciIdentity, stabEq, stabEq, stabEq, this, add_sub_cancel_right]

theorem algebraMapMemCardIdentity {P : ℤ → M.Sub Unit} (anti : Antitone P) (c : ∀ i, IsCompl (P i) (G.valuationStrictBound_2 i)) :
    ∃ G' : SubalgebraEndIdemSupportIdentityData_2 M, (∀ i, G'.oneLeFinrank i = P i) ∧ ∀ i, G'.valuationStrictBound_2 i = G.valuationStrictBound_2 i := by
  have hLim : ∀ i, FiniteMassSubmoduleSystem.rank (P i) = FiniteMassSubmoduleSystem.rank (G.oneLeFinrank i) := fun i => by
    linarith [FiniteMassSubmoduleSystem.addIdentity_64 (c i), FiniteMassSubmoduleSystem.addIdentity_64 (G.isComplLinearMap i)]
  refine SubalgebraEndIdemSupportIdentityData_2.existsImCIdem anti G.monotoneInProof_21 c ?_ ?_ (by simpa only [hLim, addIdentity_554] using G.sq)
  · have lim := CompleteRankLattice.tendstoGtAtTop_7 (a := fun i => G.oneLeFinrank (-i)) fun i j h => G.antitoneInProof_7 (neg_le_neg h)
    rw [neg_surjective.iSup_comp G.oneLeFinrank, G.topIdentity_18] at lim
    exact FiniteMassSubmoduleSystem.aEqB_4 le_top
      (le_of_tendsto' lim fun i => (hLim (-i)).ge.trans (FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe (le_iSup P (-i))))
  · have lim := CompleteRankLattice.tendstoGtAtTop_6 G.antitoneInProof_7
    rw [G.botIdentity_15, CompleteRankLattice.val_bot] at lim
    exact CompleteRankLattice.aEqBot (ge_of_tendsto' lim fun i => (FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe (iInf_le P i)).trans (hLim i).le)

section Pair
variable {G} {G' : SubalgebraEndIdemSupportIdentityData_2 M} (h : ∀ i, G'.valuationStrictBound_2 i = G.valuationStrictBound_2 i)
include h

theorem mulEqZero_18 {a b : ℤ} (hab : b < a) : G.π a * G'.π b = 0 :=
  mulEqZero_42 G ((G'.leISupOfLeLe_2 hab).trans (h a).le) le_rfl

theorem mulIdentity_297 (i : ℤ) : G.π i * G'.π i * G.π i = G.π i := by
  rw [← mulIdentity_167 G' i fun d hd => ?_, G.idem]
  rcases lt_or_gt_of_ne hd with hd | hd
  · rw [mulEqZero_18 h hd, zero_mul]
  · rw [mul_assoc, mulEqZero_18 (fun i => (h i).symm) hd, mul_zero]

variable {u w : M.toSubmoduleSystem.subalgebraEnd} (hu : ∀ i, u * G.π i = G'.π i * G.π i)
include hu

theorem mulEqOne_43 (hw : ∀ i, w * G'.π i = G.π i * G'.π i) : w * u = 1 := G.fEqG fun i => by
  rw [mul_assoc, hu, ← mul_assoc, hw, mulIdentity_297 h, one_mul]

theorem mulIdentityISupCongrEq (i : ℤ) : (G.oneLeFinrank i).subInProof_3 u = G'.oneLeFinrank i := by
  rw [G.mulIdentity_142]
  refine iSup_congr fun l => iSup_congr fun _ => le_antisymm (hu l ▸ mulBoundInProof_24 _ _) ?_
  rw [hu]
  exact (congrArg integrableGtNorm (mulIdentity_297 (fun i => (h i).symm) l)).ge.trans (mulBoundInProof_24 _ _)

theorem mulEqZero_20 {a b : ℤ} (hab : b < a) : G.π a * u * G.π b = 0 := by
  rw [mul_assoc, hu, ← mul_assoc, mulEqZero_18 h hab, zero_mul]

theorem mulIdentity_269 (a : ℤ) : G.π a * u * G.π a = G.π a := by rw [mul_assoc, hu, ← mul_assoc, mulIdentity_297 h]

omit hu in
theorem mulEqZero_16 (hw : ∀ i, w * G'.π i = G.π i * G'.π i) {a b : ℤ} (hab : b < a) :
    G.π a * w * G.π b = 0 := mulEqZero_7 G' fun d => by
  rw [mul_assoc _ w, hw, ← mul_assoc]
  rcases eq_or_ne a d with rfl | hd
  · rw [mul_assoc, mulEqZero_18 (fun i => (h i).symm) hab, mul_zero]
  · rw [G.supportIdentity a d hd, zero_mul, zero_mul]
end Pair

end ArithmeticProofFramework.ResidueGeometry.IdemStabTheory
