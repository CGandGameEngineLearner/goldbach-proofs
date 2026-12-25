module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.StabSpecialLinearGroup
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.StabGeIffLe

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open SubmoduleSystem
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem valueEqZero_606 [Infinite K] {V : Type*} [AddCommGroup V] [Module K V] {n : ℕ} {c : ℕ → V}
    (h : ∀ α : K, ∑ l ∈ Finset.range n, α ^ l • c l = 0) {l : ℕ} (hl : l < n) : c l = 0 := by
  refine (Module.forall_dual_apply_eq_zero_iff K (c l)).1 fun φ => ?_
  have hp : ∑ k ∈ Finset.range n, Polynomial.C (φ (c k)) * Polynomial.X ^ k = 0 := Polynomial.funext fun α => by
    have := congrArg φ (h α)
    simp only [map_sum, map_smul, smul_eq_mul, map_zero] at this
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_zero]
    rw [← this]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have := congrArg (fun p : Polynomial K => p.coeff l) hp
  simpa [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, hl] using this

structure SubalgebraEndSignDegStabData (G : SubalgebraEndIdemSupportIdentityData_2 M) (ε : ℤ) (U : ℕ → M.toSubmoduleSystem.subalgebraEnd) (u : K → M.toSubmoduleSystem.subalgebraEnd) : Prop where
  sign : ε = 1 ∨ ε = -1
  zero : U 0 = 1
  deg : ∀ i (l : ℕ), G.π i * U l = U l * G.π (i + ε * l)
  detEqFromCols : ∀ α i (l : ℕ), G.π i * u α * G.π (i + ε * l) = α ^ l • (U l * G.π (i + ε * l))
  off : ∀ α i j, ε * (j - i) < 0 → G.π i * u α * G.π j = 0
  add : ∀ α β, u (α + β) = u α * u β

theorem SubalgebraEndUZeroStabData.signInl (S : SubalgebraEndUZeroStabData M) : SubalgebraEndSignDegStabData S.toSubalgebraEndIdemSupportIdentityData_2 1 S.U S.u where
  sign := .inl rfl
  zero := S.U_zero
  deg i l := by rw [one_mul, S.natDegreeLeD]
  detEqFromCols α i l := by rw [one_mul, S.hAddEqPow]
  off α i j h := S.updateMembership α i j (by omega)
  add := S.addEqMul_3

theorem SubalgebraEndUZeroStabData.signInr (S : SubalgebraEndUZeroStabData M) : SubalgebraEndSignDegStabData S.toSubalgebraEndIdemSupportIdentityData_2 (-1) S.V S.v where
  sign := .inr rfl
  zero := S.valueEqZero_93
  deg i l := by simpa using S.hAddEqMul (i + -1 * l) l
  detEqFromCols α i l := by simpa using S.hAddEqPow_2 α (i + -1 * l) l
  off α i j h := S.hMulEqZero α i j (by omega)
  add := S.hAddEqMul_2

namespace SubalgebraEndSignDegStabData
variable {G : SubalgebraEndIdemSupportIdentityData_2 M} {ε : ℤ} {U : ℕ → M.toSubmoduleSystem.subalgebraEnd} {u : K → M.toSubmoduleSystem.subalgebraEnd} (h : SubalgebraEndSignDegStabData G ε U u)
include h

theorem cases (i j : ℤ) : ε * (j - i) < 0 ∨ ∃ l : ℕ, j = i + ε * l := by
  rcases lt_or_ge (ε * (j - i)) 0 with hlt | hgeImpl
  · exact .inl hlt
  · refine .inr ⟨(ε * (j - i)).toNat, ?_⟩
    rw [Int.toNat_of_nonneg hgeImpl]
    rcases h.sign with rfl | rfl <;> ring

theorem wittVector_3 (α : K) (i : ℤ) : G.π i * u α * G.π i = G.π i := by
  simpa [h.zero] using h.detEqFromCols α i 0

theorem valuationLeGam : u 0 = 1 := by
  refine G.fEqG_3 fun i j => ?_
  rw [mul_one]
  rcases h.cases i j with hlt | ⟨l, rfl⟩
  · rw [h.off _ _ _ hlt, G.supportIdentity i j (by rintro rfl; simp at hlt)]
  · rcases l with _ | l
    · simp [h.wittVector_3, G.idem]
    · rw [h.detEqFromCols, zero_pow l.succ_ne_zero, zero_smul, G.supportIdentity]
      rcases h.sign with rfl | rfl <;> omega

def mvPolynomialIdentity (α : K) : M.toSubmoduleSystem.subalgebraEndˣ where
  val := u α
  inv := u (-α)
  val_inv := by rw [← h.add, add_neg_cancel, h.valuationLeGam]
  inv_val := by rw [← h.add, neg_add_cancel, h.valuationLeGam]

theorem isUnitInProof_6 (α β : K) : h.mvPolynomialIdentity (α + β) = h.mvPolynomialIdentity α * h.mvPolynomialIdentity β := Units.ext (h.add α β)

theorem oneIdentity_79 : h.mvPolynomialIdentity 0 = 1 := Units.ext h.valuationLeGam

theorem unitsEq (α : K) : h.mvPolynomialIdentity (-α) = (h.mvPolynomialIdentity α)⁻¹ := Units.ext rfl

theorem mulIdentity_306 {τ : ℤ → K} {t : K} (hτ : ∀ i (l : ℕ), τ (i + ε * l) = τ i * t ^ l) (α : K) :
    G.instMulIdentityCard τ * u (α * t) = u α * G.instMulIdentityCard τ := by
  refine G.fEqG_3 fun i j => ?_
  rw [G.mulIdentity_278, G.mulIdentity_263]
  rcases h.cases i j with hlt | ⟨l, rfl⟩
  · rw [h.off _ _ _ hlt, h.off _ _ _ hlt, smul_zero, smul_zero]
  · rw [h.detEqFromCols, h.detEqFromCols, smul_smul, smul_smul, hτ, mul_pow]
    congr 1
    ring

theorem adjoinLeSubmodule {T : M.Sub Unit} (hπ : ∀ i, Stab (G.π i) T) (hU : ∀ l, Stab (U l) T) (α : K) : Stab (u α) T := by
  refine G.stabInProof_21 (fun i j => ?_) hπ
  rcases h.cases i j with hlt | ⟨l, rfl⟩
  · rw [h.off _ _ _ hlt]
    exact Stab.aevalIff T
  · rw [h.detEqFromCols]
    exact ((hU l).mul (hπ _)).smul _

theorem fromBlocksIdentity_2 (α β : K) (i : ℤ) (n : ℕ) : G.π i * (u α * u β) * G.π (i + ε * n) =
    ∑ l ∈ Finset.range (n + 1), (α ^ l * β ^ (n - l)) • (U l * U (n - l) * G.π (i + ε * n)) := by
  have inj : Function.Injective fun l : ℕ => i + ε * l := fun a b e => by
    rcases h.sign with rfl | rfl <;> simp only at e <;> omega
  rw [← mul_assoc, mul_assoc, G.mulEqSupport ((Finset.range (n + 1)).map ⟨_, inj⟩), Finset.sum_map]
  · refine Finset.sum_congr rfl fun l hl => ?_
    have e : i + ε * n = i + ε * l + ε * (n - l : ℕ) := by
      rw [Nat.cast_sub (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))]
      ring
    calc G.π i * u α * G.π (i + ε * l) * (u β * G.π (i + ε * n))
        = α ^ l • (U l * (G.π (i + ε * l) * u β * G.π (i + ε * n))) := by
          rw [h.detEqFromCols, smul_mul_assoc, mul_assoc, mul_assoc]
      _ = _ := by rw [e, h.detEqFromCols, mul_smul_comm, smul_smul, mul_assoc]
  · intro m hm
    rcases h.cases i m with hlt | ⟨l, rfl⟩
    · exact .inl (h.off _ _ _ hlt)
    · have hl : n < l := by
        by_contra hl
        exact hm (Finset.mem_map.2 ⟨l, Finset.mem_range.2 (by omega), rfl⟩)
      refine .inr ((mul_assoc _ _ _).symm.trans (h.off _ _ _ ?_))
      rcases h.sign with rfl | rfl <;> omega

theorem mul [Infinite K] (l m : ℕ) : U l * U m = ((l + m).choose m : K) • U (l + m) := by
  refine G.fEqG fun j => ?_
  obtain ⟨i, rfl⟩ : ∃ i, j = i + ε * (l + m : ℕ) := ⟨j - ε * (l + m : ℕ), by ring⟩
  have key := valueEqZero_606 (K := K) (n := l + m + 1) (l := l)
    (c := fun k => U k * U (l + m - k) * G.π (i + ε * (l + m : ℕ)) -
      ((l + m).choose k : K) • (U (l + m) * G.π (i + ε * (l + m : ℕ)))) (fun α => ?_) (by omega)
  · rw [sub_eq_zero, Nat.add_sub_cancel_left, Nat.choose_symm_add] at key
    rw [key, smul_mul_assoc]
  · have e := h.fromBlocksIdentity_2 α 1 i (l + m)
    rw [← h.add, h.detEqFromCols, add_pow, Finset.sum_smul] at e
    simp only [one_pow, mul_one] at e
    simp only [smul_sub, Finset.sum_sub_distrib, smul_smul]
    exact sub_eq_zero.2 e.symm

theorem mulIdentity_303 (s : Set ℤ) :
    ⨆ i, ((G.oneLeValuation s).subInProof_3 (u 1)).subInProof_3 (G.π i) = ⨆ l ∈ s, ⨆ m, integrableGtNorm (U m * G.π l) := by
  simp only [← Sub.mulIdentity_15]
  simp only [G.mulIdentity_284]
  refine le_antisymm (iSup_le fun i => iSup₂_le fun l hl => ?_) (iSup₂_le fun l hl => iSup_le fun m => ?_)
  · rcases h.cases i l with hlt | ⟨m, rfl⟩
    · rw [h.off _ _ _ hlt, subalgebraEndEqBot]
      exact bot_le
    · rw [h.detEqFromCols]
      exact (subLe_2 _ _).trans (le_iSup₂_of_le _ hl (le_iSup (fun k => integrableGtNorm (U k * G.π (i + ε * m))) m))
  · obtain ⟨i, rfl⟩ : ∃ i, l = i + ε * m := ⟨l - ε * m, by ring⟩
    refine le_iSup_of_le i (le_iSup₂_of_le _ hl (le_of_eq ?_))
    rw [h.detEqFromCols, one_pow, one_smul]

theorem stabMemMul [Infinite K] (s : Set ℤ) :
    (∀ i, Stab (G.π i) (⨆ l ∈ s, ⨆ m, integrableGtNorm (U m * G.π l))) ∧ ∀ k, Stab (U k) (⨆ l ∈ s, ⨆ m, integrableGtNorm (U m * G.π l)) := by
  have le : ∀ l ∈ s, ∀ m, integrableGtNorm (U m * G.π l) ≤ ⨆ l ∈ s, ⨆ m, integrableGtNorm (U m * G.π l) := fun l hl m =>
    le_iSup₂_of_le l hl (le_iSup (fun m => integrableGtNorm (U m * G.π l)) m)
  simp only [Stab, FiniteMassSubmoduleSystem.subIdentity_11, ← mulIdentity_48]
  refine ⟨fun i => iSup₂_le fun l hl => iSup_le fun m => ?_, fun k => iSup₂_le fun l hl => iSup_le fun m => ?_⟩
  · rw [← mul_assoc, h.deg, mul_assoc, G.mulIdentity_76]
    split_ifs with e
    · rw [e]
      exact le l hl m
    · rw [mul_zero, subalgebraEndEqBot]
      exact bot_le
  · rw [← mul_assoc, h.mul, smul_mul_assoc]
    exact (subLe_2 _ _).trans (le l hl _)
end SubalgebraEndSignDegStabData
end ArithmeticProofFramework.ResidueGeometry
