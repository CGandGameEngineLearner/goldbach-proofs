module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.HgMatrixEq

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 SubmoduleSystem SubmoduleSystem.Sub
namespace BinaryForms.IntSubTheory
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

variable {g : Matrix (Fin 2) (Fin 2) K}

section Hom
variable {N : FiniteMassSubmoduleSystem.{0} K} (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem)

private theorem appIdentity_25 {J : Type} [Fintype J] (A : J → M.Sub Unit) :
    φ.app J (piSubspace A) = piSubspace (M := N) fun j => φ.app Unit (A j) := by
  rw [piSubspace, piSubspace, ← Finset.inf_univ_eq_iInf, ← Finset.inf_univ_eq_iInf]
  exact (φ.appEqInf _ _).trans (congrArg _ (funext fun _ => φ.app_comap _ _))

private theorem appIdentity_7 {J : Type} [Fintype J] (A : J → M.Sub Unit) :
    φ.app Unit (⨆ j, A j) = ⨆ j, (φ.app Unit (A j) : N.Sub Unit) := by
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  exact φ.appEqSup _ _

theorem appHz (hg : g.det ≠ 0) (𝔟 : SaturatedFamily M) (c : TopIntSmulSubData M)
    (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A) (c' : TopIntSmulSubData N)
    (hz : c'.z = FiniteMassSubmoduleSystem.mapFiltration φ hφ c.z) (hz' : c'.z' = FiniteMassSubmoduleSystem.mapFiltration φ hφ c.z') :
    (𝔟.hom φ).subInProof_12 g c' = φ.app Unit (𝔟.subInProof_12 g c) := by
  have step : ∀ a, c'.z.step a = φ.app Unit (c.z.step a) := fun a => by rw [hz]; rfl
  have stepIdentity_8 : ∀ a, c'.z'.step a = φ.app Unit (c.z'.step a) := fun a => by rw [hz']; rfl
  have int : IsIntegerStepWithin c'.z c.R :=
    ⟨c'.int.1, by rw [step, c.int.2.1, φ.appEqTop], by rw [step, c.int.2.2, φ.appEqBot]⟩
  rw [← hzEq_2 hg _ (c := c') (c' := ⟨c'.z, c'.z', c.R, c'.topInProof, int⟩) rfl rfl, SaturatedFamily.subInProof_12, SaturatedFamily.subInProof_12, appIdentity_7]
  simp only [SaturatedFamily.oneLeValuation, step, stepIdentity_8, φ.appIdentity, φ.appIdentity_3, φ.app_map, appIdentity_25, 𝔟.appIdentity_22 φ hφ]
end Hom

private theorem hqCastPosLe {z : M.F} {R : ℕ} (hz : IsIntegerStepWithin z R) {q : ℕ} (hq : 0 < q) {k a : ℤ}
    (h : q * (a - 1) < k) : mulEqDiagonal ((q : ℝ≥0) • z) k ≤ mulEqDiagonal z a := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq
  rw [mulEqDiagonal, L2Filtration.stepBoundInProof (Nat.cast_ne_zero.2 hq.ne'), hz.1]
  refine antitoneInProof_2 z (Int.lt_add_one_iff.1 (sub_lt_iff_lt_add.1 (Int.lt_ceil.2 ?_)))
  rw [NNReal.coe_natCast, lt_div_iff₀ hq', mul_comm]
  exact_mod_cast h

private theorem arithmeticActionIdentity_83 {q r e : ℕ} (x : Fin e → M.W) (j : Fin ((e + q - 1 - r) / q)) (k : Fin e)
    (h : (k : ℕ) = q * j + r) : arithmeticAction M.W (comapEqValuation K q r e) x j = x k := by
  rw [arithmeticActionEqSum, Finset.sum_eq_single k (fun i _ hi => ?_) (by simp), comapEqValuation, ite_eq_left h, one_smul]
  rw [comapEqValuation, ite_eq_right fun e => hi (Fin.ext (e.trans h.symm)), zero_smul]

private theorem addMembership_25 (hg : g.det ≠ 0) (𝔟 : SaturatedFamily M) {q : ℕ} (hq : 0 < q) {R : ℕ}
    {x : Fin (2 * (q * R) + 1) → M.W} (hx : x ∈ (GradedFamily.pull q (𝔟.supportMemIdeal g) _).1)
    (f : Fin (2 * R + 1) → Fin (2 * (q * R) + 1)) (hf : ∀ i, (f i : ℕ) = q * i) :
    (fun i => x (f i)) ∈ (𝔟.supportMemIdeal g (2 * R + 1)).1 := by
  have le : 2 * R + 1 ≤ (2 * (q * R) + 1 + q - 1 - 0) / q := by
    rw [Nat.le_div_iff_mul_le hq]
    exact le_of_eq (by simp only [add_mul, Nat.sub_zero, Nat.add_right_comm _ 1 q, Nat.add_sub_cancel]; ring)
  rw [← 𝔟.truncIdentity hg le]
  refine ⟨_, iInf_le (fun r : Fin q => (𝔟.supportMemIdeal g _).comap (comapEqValuation K q r (2 * (q * R) + 1))) ⟨0, hq⟩ hx, ?_⟩
  rw [arithmeticActionEqCastLE le]
  exact funext fun i => arithmeticActionIdentity_83 x _ _ (hf i)

theorem pullIdentity_4 (𝔟 : SaturatedFamily M) (c : TopIntSmulSubData M) (Λ : Frobenius K) (s : OnePoint K) :
    (𝔟.pull Λ).subInProof_12 (toZeroMatrix s) (c.smul Λ.q) = 𝔟.subInProof_12 (toZeroMatrix (Λ.up 1 s)) c := by
  have hg : ∀ s : OnePoint K, (toZeroMatrix s).det ≠ 0 := fun s => by rw [matrixEqOne_2]; exact one_ne_zero
  refine FiniteMassSubmoduleSystem.aEqB_4 ?_ (by rw [swapIdentityEq (hg _), swapIdentityEq (hg _), (𝔟.pullIdentity_2 Λ).1])
  have hq : (0 : ℤ) < Λ.q := Nat.cast_pos.2 Λ.q_pos
  have hR : ((c.smul Λ.q).R : ℤ) = Λ.q * c.R := Nat.cast_mul _ _
  rw [addIdentity_133, addIdentity_133]
  refine iSup_le fun j' => uLeV fun w hw => ?_
  by_cases hj : Λ.q ∣ j'
  · have hf : ∀ i : Fin (2 * c.R + 1), Λ.q * i < 2 * (Λ.q * c.R) + 1 := fun i => by
      have := Nat.mul_le_mul_left Λ.q (Nat.lt_succ_iff.1 i.2)
      linarith
    obtain ⟨j, hj⟩ := hj
    have hjR : j < 2 * c.R + 1 := by
      have : Λ.q * j ≤ Λ.q * (2 * c.R) := by
        linarith [Nat.lt_succ_iff.1 (show (j' : ℕ) < 2 * (Λ.q * c.R) + 1 from j'.2)]
      exact Nat.lt_succ_iff.2 (Nat.le_of_mul_le_mul_left this Λ.q_pos)
    obtain rfl : j' = ⟨Λ.q * j, hf ⟨j, hjR⟩⟩ := Fin.ext hj
    obtain ⟨x, hx, hx', h⟩ := stepIffAdd.1 hw.1
    rw [𝔟.pullEqFam] at hx
    refine hALe (le_iSup (fun j : Fin (2 * c.R + 1) =>
      𝔟.oneLeValuation (toZeroMatrix (Λ.up 1 s)) c.z c.R j ⊓ mulEqDiagonal c.z' (-(c.R - j))) ⟨j, hjR⟩) (iffIffAddIff.2 ⟨stepIffAdd.2
        ⟨_, addMembership_25 (hg _) 𝔟 Λ.q_pos hx (fun i => ⟨_, hf i⟩) fun _ => rfl, fun i => ?_, ?_⟩, ?_⟩)
    · refine hALe (hqCastPosLe c.int Λ.q_pos ?_) (hx' ⟨_, hf i⟩)
      simp only [hR, Fin.lt_def, Nat.mul_lt_mul_left Λ.q_pos, Nat.cast_mul]
      split_ifs <;> linarith
    · refine hALe (hqCastPosLe c.int Λ.q_pos ?_) h
      simp only [hR, Nat.cast_mul]
      linarith
    · refine hALe (hqCastPosLe c.isIntegralIff Λ.q_pos ?_) hw.2
      simp only [hR, Nat.cast_mul]
      linarith
  · have h₀ : (Λ.q : ℤ) * (j' / Λ.q : ℕ) + (j' % Λ.q : ℕ) = j' := by exact_mod_cast Nat.div_add_mod j' Λ.q
    have h₁ : (0 : ℤ) < (j' % Λ.q : ℕ) := Nat.cast_pos.2 (Nat.emod_pos_of_not_dvd hj)
    have h₂ : ((j' % Λ.q : ℕ) : ℤ) < Λ.q := Nat.cast_lt.2 (Nat.mod_lt _ Λ.q_pos)
    rw [valueEqZero_134 (c := c) (m := c.R - (j' / Λ.q : ℕ) - 1)
      (hALe (hqCastPosLe c.int Λ.q_pos (by linarith)) (hALe (expLeRange _ _ _ j') hw.1))
      (hALe (hqCastPosLe c.isIntegralIff Λ.q_pos (by linarith)) hw.2)]
    exact Submodule.zero_mem _

end BinaryForms.IntSubTheory
end ArithmeticProofFramework
