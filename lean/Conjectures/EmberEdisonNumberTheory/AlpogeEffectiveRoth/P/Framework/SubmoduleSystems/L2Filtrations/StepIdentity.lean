module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.LeadInit

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 SubmoduleSystem SubmoduleSystem.Sub
namespace BinaryForms.IntSubTheory
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

variable {g : Matrix (Fin 2) (Fin 2) K} {𝔟 : SaturatedFamily M}

theorem stepIffAdd {z : M.F} {R : ℕ} {j : Fin (2 * R + 1)} {w : M.W} :
    w ∈ (𝔟.oneLeValuation g z R j).analyticAtIdentity ↔ ∃ x ∈ (𝔟.supportMemIdeal g (2 * R + 1)).1,
      (∀ i : Fin (2 * R + 1), x i ∈ (mulEqDiagonal z (R - i + if i < j then 1 else 0)).analyticAtIdentity) ∧
        w - x j ∈ (mulEqDiagonal z (R - j + 1)).analyticAtIdentity := by
  have e : ∀ i : Fin (2 * R + 1), z.step (R - i + if (i : ℕ) < j then 1 else 0) =
      mulEqDiagonal z (R - i + if i < j then 1 else 0) := fun i => stepIdentity_25 z (by simp [apply_ite (Int.cast (R := ℝ))])
  rw [SaturatedFamily.oneLeValuation, stepIdentity_25 z (m := R - j + 1) (by simp), subIff_16]
  simp only [e, arithmeticActionIff_3, arithmeticActionIdentity_23]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, h⟩
    exact ⟨x, hx.1, (iffEquivIdentity _ x).1 hx.2, h⟩
  · rintro ⟨x, hx, hx', h⟩
    exact ⟨_, ⟨x, ⟨hx, (iffEquivIdentity _ x).2 hx'⟩, rfl⟩, h⟩

theorem addBound_444 (𝔟 : SaturatedFamily M) (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R j : ℕ) :
    mulEqDiagonal z (R - j + 1) ≤ 𝔟.oneLeValuation g z R j := (stepIdentity_25 z (by simp)).ge.trans le_sup_right

theorem expLeRange (𝔟 : SaturatedFamily M) (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) {R : ℕ} (j : Fin (2 * R + 1)) :
    𝔟.oneLeValuation g z R j ≤ mulEqDiagonal z (R - j) := uLeV fun w hw => by
  obtain ⟨x, -, hx, h⟩ := stepIffAdd.1 hw
  rw [← sub_add_cancel w (x j)]
  exact Submodule.add_mem _ (hALe (antitoneInProof_2 z (by omega)) h) (by simpa using hx j)

theorem addIdentity_133 (𝔟 : SaturatedFamily M) (g : Matrix (Fin 2) (Fin 2) K) (c : TopIntSmulSubData M) :
    𝔟.subInProof_12 g c = ⨆ j : Fin (2 * c.R + 1), 𝔟.oneLeValuation g c.z c.R j ⊓ mulEqDiagonal c.z' (-(c.R - j)) :=
  iSup_congr fun j => by rw [stepIdentity_25 c.z' (m := -(c.R - j)) (by simp)]

variable {c : TopIntSmulSubData M}

theorem pairIff {w : M.W} : w ∈ (detLogIff 𝔟 g c).analyticAtIdentity ↔ ∃ x ∈ (𝔟.supportMemIdeal g (2 * c.R + 1)).1,
    (∀ i : Fin (2 * c.R + 1), x i ∈ (mulEqDiagonal c.z (c.R - i)).analyticAtIdentity) ∧ supportMonomial_16 c _ c.R x = w :=
  (leadIff (infLeRightLe _ _)).trans
    ⟨fun ⟨x, hx, e⟩ => ⟨x, hx.1, primeLePow.1 hx.2, e⟩, fun ⟨x, hx, hx', e⟩ => ⟨x, ⟨hx, primeLePow.2 hx'⟩, e⟩⟩

private theorem subLeSwap_2 (j : Fin (2 * c.R + 1)) :
    𝔟.oneLeValuation g c.z c.R j ⊓ mulEqDiagonal c.z' (-(c.R - j)) ≤ (swap c).subInProof_27 Unit (detLogIff 𝔟 g c) := by
  rw [addIdentity_96]
  refine le_iSup_of_le (-(c.R - j)) (uLeV fun w hw => ?_)
  have hw₀ : w ∈ (mulEqDiagonal c.z (c.R - j)).analyticAtIdentity := hALe (expLeRange 𝔟 g c.z j) hw.1
  obtain ⟨x, hx, hx', h⟩ := stepIffAdd.1 hw.1
  have ht : supportMonomial_16 c _ c.R x ∈ (mulEqDiagonal c.z' (-(c.R - j))).analyticAtIdentity := iffSubStepIdentity.2 fun l hl => by
    rcases lt_or_ge (c.R : ℤ) l with hR | hR
    · exact valueEqZero_281 hR _
    · obtain ⟨i, rfl⟩ : ∃ i : Fin (2 * c.R + 1), l = c.R - i := ⟨⟨(c.R - l).toNat, by omega⟩, by simp; omega⟩
      rw [subIdentity_63]
      exact iffSubIccIff.1 (hx' i) _ (by rw [ite_eq_left (by omega)]; omega)
  have e : degreeOfEqMinpoly c (c.R - j) (supportMonomial_16 c _ c.R x) = w := by
    rw [subIdentity_63, ← wIdentity_6 hw₀ hw.2, eq_comm, ← sub_eq_zero, ← map_sub]
    exact iffSubIccIff.1 h _ (by omega)
  refine iffIffAddIff.2 ⟨subIff_16.2 ⟨_, iffIffAddIff.2 ⟨pairIff.2 ⟨x, hx, fun i => ?_, rfl⟩, ht⟩, ?_⟩, ?_⟩
  · exact hALe (antitoneInProof_2 _ (by split_ifs <;> omega)) (hx' i)
  · rw [← e, sub_mem_comm_iff, show -((c.R : ℤ) - j) + 1 = -(c.R - j - 1) by ring]
    exact subMembership_12 ht
  · rwa [neg_neg]

private theorem swapBound_2 : (swap c).subInProof_27 Unit (detLogIff 𝔟 g c) ≤ 𝔟.subInProof_12 g c := by
  rw [addIdentity_96, addIdentity_133]
  refine iSup_le fun m => uLeV fun w hw => ?_
  obtain ⟨m, rfl⟩ := neg_surjective m
  obtain ⟨t, ht, h⟩ := subIff_16.1 hw.1
  have hw₀ : w ∈ (mulEqDiagonal c.z m).analyticAtIdentity := neg_neg m ▸ hw.2
  have ht₀ : t ∈ (mulEqDiagonal c.z' (-m)).analyticAtIdentity := ht.2
  replace h : w - t ∈ (mulEqDiagonal c.z' (-(m - 1))).analyticAtIdentity := by rwa [neg_sub, sub_eq_neg_add]
  have hw₁ : w ∈ (mulEqDiagonal c.z' (-m)).analyticAtIdentity := by
    rw [← sub_add_cancel w t]
    exact Submodule.add_mem _ (hALe (antitoneInProof_2 _ (by omega)) h) ht₀
  by_cases hm : m < -c.R ∨ c.R < m
  · rw [← wIdentity_6 hw₀ hw₁, hm.elim (valueEqZero_175 · w) (valueEqZero_281 · w)]
    exact Submodule.zero_mem _
  obtain ⟨j, rfl⟩ : ∃ j : Fin (2 * c.R + 1), m = c.R - j := ⟨⟨(c.R - m).toNat, by omega⟩, by simp; omega⟩
  obtain ⟨x, hx, hx', rfl⟩ := pairIff.1 ht.1
  refine hALe (le_iSup (fun j : Fin (2 * c.R + 1) => 𝔟.oneLeValuation g c.z c.R j ⊓ mulEqDiagonal c.z' (-(c.R - j))) j)
    (iffIffAddIff.2 ⟨stepIffAdd.2 ⟨x, hx, fun i => ?_, ?_⟩, hw₁⟩)
  · split_ifs with hi
    · have := subMemAdd (hx' i)
      rwa [← subIdentity_63, iffSubStepIdentity.1 ht₀ _ (by omega), sub_zero] at this
    · simpa using hx' i
  · have e : degreeOfEqMinpoly c (c.R - j) (x j) = w := by
      rw [← subIdentity_63, ← wIdentity_6 hw₀ hw₁, eq_comm, ← sub_eq_zero, ← map_sub]
      exact iffSubStepIdentity.1 h _ (by omega)
    rw [← e, sub_mem_comm_iff]
    exact subMemAdd (hx' j)

theorem swapIdentity (𝔟 : SaturatedFamily M) (g : Matrix (Fin 2) (Fin 2) K) (c : TopIntSmulSubData M) :
    𝔟.subInProof_12 g c = (swap c).subInProof_27 Unit (detLogIff 𝔟 g c) :=
  le_antisymm ((addIdentity_133 𝔟 g c).trans_le (iSup_le subLeSwap_2)) swapBound_2

theorem swapIdentityEq (hg : g.det ≠ 0) (𝔟 : SaturatedFamily M) (c : TopIntSmulSubData M) : FiniteMassSubmoduleSystem.rank (𝔟.subInProof_12 g c) = 𝔟.rank := by
  rw [swapIdentity, TopIntSmulSubData.topIntMatrixEq, addIdentityBotIdentityEq 𝔟 hg]

theorem submonoidEndComapBound (𝔟 : SaturatedFamily M) (g : Matrix (Fin 2) (Fin 2) K) (c : TopIntSmulSubData M) :
    L2Filtration.PairingsCancelAt c.z c.z' (𝔟.subInProof_12 g c) := by
  rw [swapIdentity]
  exact swapIff.1 ((swap c).topIntSub _)

theorem stepIdentity_29 (𝔟 : SaturatedFamily M) (g : Matrix (Fin 2) (Fin 2) K) (c : TopIntSmulSubData M) (j : Fin (2 * c.R + 1)) :
    (𝔟.subInProof_12 g c ⊓ mulEqDiagonal c.z (c.R - j)) ⊔ mulEqDiagonal c.z (c.R - j + 1) = 𝔟.oneLeValuation g c.z c.R j := by
  have part : 𝔟.subInProof_12 g c ≤ (𝔟.oneLeValuation g c.z c.R j).subInProof_18 (traceLeCard c (c.R - j)) := by
    rw [addIdentity_133]
    refine iSup_le fun i => uLeV fun w hw => iffIffSub_5.2 ?_
    rw [linearMapCongrFunEq, ← wIdentity_6 (hALe (expLeRange 𝔟 g c.z i) hw.1) hw.2]
    rcases eq_or_ne j i with rfl | h
    · rw [linearMapCongrFunEq_2, wIdentity_6 (hALe (expLeRange 𝔟 g c.z j) hw.1) hw.2]
      exact hw.1
    · rw [valueEqZero_144 c (by omega)]
      exact Submodule.zero_mem _
  refine le_antisymm (sup_le (uLeV fun w hw => ?_) (addBound_444 𝔟 g c.z c.R j)) (uLeV fun w hw => ?_)
  · rw [← sub_add_cancel w (degreeOfEqMinpoly c (c.R - j) w)]
    exact Submodule.add_mem _ (hALe (addBound_444 𝔟 g c.z c.R j) (subMemAdd hw.2)) (hALe part hw.1)
  · have h := subMemAdd (hALe (expLeRange 𝔟 g c.z j) hw)
    refine subIff_16.2 ⟨_, iffIffAddIff.2 ⟨?_, stepMembershipMem c _ w⟩, h⟩
    rw [addIdentity_133]
    refine hALe (le_iSup (fun j : Fin (2 * c.R + 1) => 𝔟.oneLeValuation g c.z c.R j ⊓ mulEqDiagonal c.z' (-(c.R - j))) j)
      (iffIffAddIff.2 ⟨?_, stepIdentityCastNegMem c _ w⟩)
    rw [← sub_sub_cancel w (degreeOfEqMinpoly c (c.R - j) w)]
    exact Submodule.sub_mem _ hw (hALe (addBound_444 𝔟 g c.z c.R j) h)

end BinaryForms.IntSubTheory
end ArithmeticProofFramework
