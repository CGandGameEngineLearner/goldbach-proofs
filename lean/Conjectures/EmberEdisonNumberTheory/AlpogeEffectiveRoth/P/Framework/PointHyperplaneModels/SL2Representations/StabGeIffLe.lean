module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.StabImC

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open SubmoduleSystem
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem subLe_2 (c : K) (f : M.toSubmoduleSystem.subalgebraEnd) : integrableGtNorm (c • f) ≤ integrableGtNorm f := Sub.smulMemLe c f ⊤

theorem subalgebraEndEqBot : integrableGtNorm (0 : M.toSubmoduleSystem.subalgebraEnd) = ⊥ := Sub.botIdentity ⊤

namespace Stab
variable {S : M.Sub Unit}

theorem top (f : M.toSubmoduleSystem.subalgebraEnd) : Stab f ⊤ := le_top

theorem numberFieldEqOne (f : M.toSubmoduleSystem.subalgebraEnd) : Stab f ⊥ := (Sub.subEqBot_5 f).le

theorem sIdentity_19 {u : M.toSubmoduleSystem.subalgebraEndˣ} (h : Stab u.1 S) : S.subInProof_3 u.1 = S :=
  FiniteMassSubmoduleSystem.aEqB_4 h (appIdentitySubalgebraEnd u S).ge

theorem fderivIdentity {u : M.toSubmoduleSystem.subalgebraEndˣ} (h : Stab u.1 S) : Stab (u⁻¹).1 S := by
  unfold Stab
  nth_rw 1 [← h.sIdentity_19]
  rw [← Sub.mulIdentity_15, Units.inv_mul, Sub.aIdentity_4]
end Stab

def subalgebraSubalgebraEnd_2 (S : M.Sub Unit) : Subalgebra K M.toSubmoduleSystem.subalgebraEnd where
  carrier := {f | Stab f S}
  mul_mem' := Stab.mul
  add_mem' := Stab.add
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (Stab.ackMembership S).smul c

namespace SubalgebraEndIdemSupportIdentityData_2
variable (G : SubalgebraEndIdemSupportIdentityData_2 M) {f g : M.toSubmoduleSystem.subalgebraEnd}

theorem fEqG_3 (h : ∀ a b, G.π a * f * G.π b = G.π a * g * G.π b) : f = g :=
  G.fEqG_2 fun a => G.fEqG (h a)

theorem mulIdentity_278 (φ : ℤ → K) (f : M.toSubmoduleSystem.subalgebraEnd) (a b : ℤ) :
    G.π a * (G.instMulIdentityCard φ * f) * G.π b = φ a • (G.π a * f * G.π b) := by
  rw [← mul_assoc, G.mulIdentity_78, smul_mul_assoc, smul_mul_assoc]

theorem mulIdentity_263 (φ : ℤ → K) (f : M.toSubmoduleSystem.subalgebraEnd) (a b : ℤ) :
    G.π a * (f * G.instMulIdentityCard φ) * G.π b = φ b • (G.π a * f * G.π b) := by
  rw [mul_assoc, mul_assoc, G.mulIdentity_39, mul_smul_comm, mul_smul_comm, mul_assoc]

theorem mulEqSupport (s : Finset ℤ) (h : ∀ m ∉ s, f * G.π m = 0 ∨ G.π m * g = 0) :
    f * g = ∑ m ∈ s, f * G.π m * g := by
  classical
  let χ : ℤ → K := fun m => if f * G.π m = 0 then 0 else 1
  have hχ : ∀ m, χ m • (f * G.π m) = f * G.π m := fun m => by
    by_cases hm : f * G.π m = 0 <;> simp [χ, hm]
  have h₁ : f = f * G.instMulIdentityCard χ := G.fEqG fun m => by rw [mul_assoc, G.mulIdentity_39, mul_smul_comm, hχ]
  have h₂ : G.instMulIdentityCard χ * g = ∑ m ∈ s, χ m • (G.π m * g) := G.fEqG_2 fun k => by
    simp only [← mul_assoc, G.mulIdentity_78, Finset.mul_sum, mul_smul_comm, G.mulIdentity_76, smul_mul_assoc, ite_mul,
      zero_mul, smul_ite, smul_zero, Finset.sum_ite_eq]
    split_ifs with hk
    · rfl
    · rcases h k hk with h₀ | h₀ <;> simp [χ, h₀]
  calc f * g = f * (G.instMulIdentityCard χ * g) := by rw [← mul_assoc, ← h₁]
    _ = _ := by
      rw [h₂, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m      _ => by rw [mul_smul_comm, ← mul_assoc, ← smul_mul_assoc, hχ]

theorem mulIdentity_271 {σ : ℤ → ℤ} (h : ∀ a b, a ≠ σ b → G.π a * f * G.π b = 0) (hσ : Function.Injective σ)
    (b : ℤ) : f * G.π b = G.π (σ b) * f := by
  refine G.fEqG_3 fun a c => ?_
  rw [mul_assoc, mul_assoc, G.mulIdentity_76, ← mul_assoc (G.π a) (G.π (σ b)), G.mulIdentity_76]
  by_cases hb : b = c
  · subst hb
    by_cases ha : a = σ b
    · simp [ha, mul_assoc]
    · simp [ha, ← mul_assoc, h a b ha]
  · by_cases ha : a = σ b
    · simp [ha, hb, h _ c (hσ.ne hb)]
    · simp [ha, hb]

def oneLeValuation (s : Set ℤ) : M.Sub Unit := ⨆ l ∈ s, integrableGtNorm (G.π l)

theorem iciIdentity_3 (i : ℤ) : G.oneLeFinrank i = G.oneLeValuation (Set.Ici i) := rfl

theorem iioIdentity_2 (i : ℤ) : G.valuationStrictBound_2 i = G.oneLeValuation (Set.Iio i) := rfl

theorem mulIdentity_284 (f : M.toSubmoduleSystem.subalgebraEnd) (s : Set ℤ) : (G.oneLeValuation s).subInProof_3 f = ⨆ l ∈ s, integrableGtNorm (f * G.π l) := by
  simp only [oneLeValuation, FiniteMassSubmoduleSystem.subIdentity_11, mulIdentity_48]

theorem leISupLe {s : Set ℤ} {l : ℤ} (h : l ∈ s) : integrableGtNorm (G.π l) ≤ G.oneLeValuation s :=
  le_iSup₂ (f := fun l (_ : l ∈ s) => integrableGtNorm (G.π l)) l h

theorem mulIff_40 {s : Set ℤ} : integrableGtNorm f ≤ G.oneLeValuation s ↔ ∀ a ∉ s, G.π a * f = 0 := by
  have detEqFromCols : ∀ a, G.π a * (G.degreeOfEqMinpoly s * f) = s.indicator (1 : ℤ → K) a • (G.π a * f) := fun a => by
    rw [← mul_assoc, degreeOfEqMinpoly, G.mulIdentity_78, smul_mul_assoc]
  rw [oneLeValuation, ← G.framePreIdentity_3, mulIff (G.mulIdentity_67 s)]
  refine ⟨fun h a ha => ?_, fun h => G.fEqG_2 fun a => ?_⟩
  · rw [← h, detEqFromCols, Set.indicator_of_notMem ha, zero_smul]
  · by_cases ha : a ∈ s <;> simp [detEqFromCols, ha, h a]

theorem mulIff_15 {s t : Set ℤ} :
    (G.oneLeValuation s).subInProof_3 f ≤ G.oneLeValuation t ↔ ∀ a ∉ t, ∀ b ∈ s, G.π a * f * G.π b = 0 := by
  simp only [G.mulIdentity_284, iSup_le_iff, G.mulIff_40, mul_assoc]
  exact ⟨fun h a ha b hb => h b hb a ha, fun h b hb a ha => h a ha b hb⟩

theorem mulIff_39 {i j : ℤ} :
    (G.oneLeFinrank i).subInProof_3 f ≤ G.oneLeFinrank j ↔ ∀ a < j, ∀ b ≥ i, G.π a * f * G.π b = 0 := by
  simp only [iciIdentity_3, mulIff_15, Set.mem_Ici, not_le, ge_iff_le]

theorem mulIff_18 {i j : ℤ} :
    (G.valuationStrictBound_2 i).subInProof_3 f ≤ G.valuationStrictBound_2 j ↔ ∀ a ≥ j, ∀ b < i, G.π a * f * G.π b = 0 := by
  simp only [iioIdentity_2, mulIff_15, Set.mem_Iio, not_lt, ge_iff_le]

theorem stabInProof_13 (φ : ℤ → K) (s : Set ℤ) : Stab (G.instMulIdentityCard φ) (G.oneLeValuation s) :=
  G.mulIff_15.2 fun a ha b hb => by
    rw [G.mulIdentity_78, smul_mul_assoc, G.supportIdentity a b (by rintro rfl; exact ha hb), smul_zero]

def submonoidInProof_5 (g : M.toSubmoduleSystem.subalgebraEnd) : Prop := ∀ a b, a ≤ b → G.π a * g * G.π b = G.π a * G.π b

variable {G}

theorem submonoidIffAdd : G.submonoidInProof_5 g ↔ ∀ i, (G.oneLeFinrank i).subInProof_3 (g - 1) ≤ G.oneLeFinrank (i + 1) := by
  simp only [mulIff_39, mul_sub, sub_mul, mul_one, sub_eq_zero]
  exact ⟨fun h i a ha b hb => h a b (by omega), fun h a b hab => h b a (by omega) b le_rfl⟩

theorem submonoidInProof_5.adjoinLeSubmodule (h : G.submonoidInProof_5 g) (i : ℤ) : Stab g (G.oneLeFinrank i) :=
  G.mulIff_39.2 fun a ha b hb => by rw [h a b (by omega), G.supportIdentity a b (by omega)]

theorem submonoidInProof_5.mul (hf : G.submonoidInProof_5 f) (hg : G.submonoidInProof_5 g) : G.submonoidInProof_5 (f * g) := by
  refine submonoidIffAdd.2 fun i => ?_
  rw [show f * g - 1 = (f - 1) * g + (g - 1) by noncomm_ring]
  refine (Sub.addBound_11 _ _ _).trans (sup_le ?_ (submonoidIffAdd.1 hg i))
  rw [Sub.mulIdentity_15]
  exact (Sub.monotoneLLe _ (hg.adjoinLeSubmodule i)).trans (submonoidIffAdd.1 hf i)

theorem submonoidInProof_5.cEqOne (h : G.submonoidInProof_5 g) (h' : ∀ i, Stab g (G.valuationStrictBound_2 i)) : g = 1 := by
  refine G.fEqG_3 fun a b => ?_
  rw [mul_one]
  rcases le_or_gt a b with hab | hab
  · exact h a b hab
  · rw [G.mulIff_18.1 (h' a) a le_rfl b hab, G.supportIdentity a b hab.ne']
end SubalgebraEndIdemSupportIdentityData_2
end ArithmeticProofFramework.ResidueGeometry
