module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.StepIdentity

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 SubmoduleSystem SubmoduleSystem.Sub
namespace BinaryForms.IntSubTheory
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

variable {g : Matrix (Fin 2) (Fin 2) K}

theorem iSupMonoInfLeInfRightLe {𝔟 limInProof_3 : SaturatedFamily M} (h : 𝔟 ≤ limInProof_3) (g : Matrix (Fin 2) (Fin 2) K) (c : TopIntSmulSubData M) :
    𝔟.subInProof_12 g c ≤ limInProof_3.subInProof_12 g c :=
  iSup_mono fun _ => inf_le_inf_right _
    (sup_le_sup_right (monoIdentity _ (inf_le_inf_right _ (SaturatedFamily.iSupMonoSubmoduleSystemLe_2 h g _))) _)

theorem constIdentity_5 (hg : g.det ≠ 0) (c : TopIntSmulSubData M) (S : M.Sub Unit) : (SaturatedFamily.const S).subInProof_12 g c = c.subInProof_27 Unit S := by
  refine FiniteMassSubmoduleSystem.aEqB_4 ?_ (by rw [swapIdentityEq hg, SaturatedFamily.constIdentity_3, c.topIntMatrixEq])
  rw [addIdentity_133, addIdentity_96]
  refine iSup_le fun j => le_iSup_of_le (c.R - j) (inf_le_inf_right _ (uLeV fun w hw => ?_))
  obtain ⟨x, hx, hx', h⟩ := stepIffAdd.1 hw
  rw [SaturatedFamily.constIdentity S hg, iffEquivIdentity] at hx
  exact subIff_16.2 ⟨x j, iffIffAddIff.2 ⟨hx j, by simpa using hx' j⟩, h⟩

section Cells
variable {c c' : TopIntSmulSubData M} {m : ℤ} (hz : c'.z = c.z.shift m) (hz' : c'.z' = c.z'.shift (-m))
include hz hz'

omit hz' in
private theorem subIdentity_168 (k : ℤ) : mulEqDiagonal c'.z k = mulEqDiagonal c.z (k - m) := by
  rw [hz, mulEqDiagonal, L2Filtration.natAbsEqStep, stepIdentity_25 _ (Int.cast_sub k m).symm]

omit hz in
private theorem addIdentity_460 (k : ℤ) : mulEqDiagonal c'.z' k = mulEqDiagonal c.z' (k + m) := by
  rw [hz', mulEqDiagonal, L2Filtration.natAbsEqStep, stepIdentity_25 _ (m := k + m) (by simp)]

theorem subIdentityWittVectorEq (hg : g.det ≠ 0) (𝔟 : SaturatedFamily M) : detLogIff 𝔟 g c' = detLogIff 𝔟 g c := by
  have e : ∀ n N, subInProof (mulEqDiagonal c'.z) n (N + m) = subInProof (mulEqDiagonal c.z) n N := fun n N =>
    congrArg piSubspace (funext fun i => by rw [subIdentity_168 hz]; congr 1; ring)
  have e' : ∀ n N, wittVector_3 c' n (N + m) = wittVector_3 c n N := fun n N =>
    congrArg piSubspace (funext fun i => by simp only [subIdentity_168 hz, addIdentity_460 hz']; congr 2 <;> ring)
  obtain ⟨N, n, h⟩ : ∃ (N : ℤ) (n : ℕ), (c.R ≤ N ∧ N + c.R < n) ∧ c'.R ≤ N + m ∧ N + m + c'.R < n :=
    ⟨c.R + c'.R + m.natAbs, 2 * (c.R + c'.R + m.natAbs) + 1, by omega⟩
  rw [← leadIdentity_2 𝔟 hg h.1.1 h.1.2, ← leadIdentity_2 𝔟 hg h.2.1 h.2.2, lead, lead, freeAlgebraLePow, freeAlgebraLePow, add_right_comm, e, e, e']

theorem swapIdentity_4 (S : M.Sub Unit) : (swap c').subInProof_27 Unit S = (swap c).subInProof_27 Unit S := by
  rw [addIdentity_96, addIdentity_96, ← (Equiv.addRight m).iSup_comp
    (g := fun k => ((S ⊓ mulEqDiagonal (swap c).z k) ⊔ mulEqDiagonal (swap c).z (k + 1)) ⊓ mulEqDiagonal (swap c).z' (-k))]
  refine iSup_congr fun k => ?_
  simp only [swap, subIdentity_168 hz, addIdentity_460 hz', Equiv.coe_addRight, add_right_comm k 1 m, neg_add, sub_eq_add_neg]

theorem hzSwapIdentityEq (hg : g.det ≠ 0) (𝔟 : SaturatedFamily M) : 𝔟.subInProof_12 g c' = 𝔟.subInProof_12 g c := by
  rw [swapIdentity, swapIdentity, subIdentityWittVectorEq hz hz' hg, swapIdentity_4 hz hz']
end Cells

theorem hzEq_2 (hg : g.det ≠ 0) (𝔟 : SaturatedFamily M) {c c' : TopIntSmulSubData M} (hz : c'.z = c.z) (hz' : c'.z' = c.z') :
    𝔟.subInProof_12 g c' = 𝔟.subInProof_12 g c :=
  hzSwapIdentityEq (m := 0) (by simp [hz]) (by simp [hz']) hg 𝔟

theorem submonoidEndAevalIffEq (hg : g.det ≠ 0) (𝔟 : SaturatedFamily M) {c : TopIntSmulSubData M} (hz : c.z = 0) : 𝔟.subInProof_12 g c = 𝔟.fiber (onePointMatrix g) := by
  have hp : onePointMatrix g ≠ 0 := fun h => hg (by
    have h₀ : g 0 0 = 0 := congrArg Prod.snd h
    have h₁ : g 0 1 = 0 := neg_eq_zero.1 (congrArg Prod.fst h)
    simp [Matrix.det_fin_two, h₀, h₁])
  refine FiniteMassSubmoduleSystem.aEqB_4 ?_ (by rw [swapIdentityEq hg, 𝔟.tendstoNhdsUniqueEq hp])
  let c₀ : TopIntSmulSubData M := ⟨c.z, c.z', 0, c.topInProof, hz ▸ IsIntegerStepWithin.aevalIff⟩
  rw [← hzEq_2 hg 𝔟 (c := c) (c' := c₀) rfl rfl, addIdentity_133, ← 𝔟.coordIdentity hg]
  refine iSup_le fun j => inf_le_left.trans (uLeV fun w hw => ?_)
  obtain ⟨x, hx, -, h⟩ := stepIffAdd.1 hw
  obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
  rw [botIdentity_6 c₀.int (by simp), subIff_11, sub_eq_zero] at h
  exact arithmeticActionIff_3.2 ⟨x, hx, (arithmeticActionIdentity_23 (0 : Fin 1) x).trans h.symm⟩

section FromBlocksDetCondition
variable {e : ℕ} {T : Matrix (Fin e) (Fin e) K} (hT : ∀ i k, i < k → T i k = 0) {y : Fin e → M.W}
  {U : Submodule K M.W} {i : Fin e}
include hT

private theorem arithmeticActionMemU (h : ∀ k < i, y k ∈ U) : arithmeticAction M.W T y i - T i i • y i ∈ U := by
  rw [arithmeticActionEqSum, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_sub_cancel_right]
  refine U.sum_mem fun k hk => (lt_or_gt_of_ne (Finset.ne_of_mem_erase hk)).elim (fun hi => U.smul_mem _ (h k hi)) ?_
  exact fun hi => by rw [hT i k hi, zero_smul]; exact U.zero_mem

private theorem arithmeticActionMemU_2 (h : ∀ k ≤ i, y k ∈ U) : arithmeticAction M.W T y i ∈ U := by
  rw [← sub_add_cancel (arithmeticAction M.W T y i) (T i i • y i)]
  exact U.add_mem (arithmeticActionMemU hT fun k hk => h k hk.le) (U.smul_mem _ (h i le_rfl))
end FromBlocksDetCondition

private theorem coeffIdentity_171 {τ : Matrix (Fin 2) (Fin 2) K} (h : τ 0 1 = 0) (e : ℕ) (i k : Fin e) :
    symPowMatrix τ e i k = if (k : ℕ) ≤ i then τ 0 0 ^ (k : ℕ) * (rowPolynomial τ 1 ^ (e - 1 - k)).coeff (i - k) else 0 := by
  rw [symPowMatrix, rowPolynomial, h, C_0, add_zero, mul_pow, ← C_pow, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  simp

private theorem existsNeZeroLog_2 {τ : Matrix (Fin 2) (Fin 2) K} (h : τ 0 1 = 0) (hτ : τ.det ≠ 0) (hg : g.det ≠ 0)
    (𝔟 : SaturatedFamily M) (z : M.F) {R : ℕ} (j : Fin (2 * R + 1)) : 𝔟.oneLeValuation (τ * g) z R j ≤ 𝔟.oneLeValuation g z R j := by
  have mono := 𝔟.monotoneGtComapSubmodule (g := τ * g) (by simp [hτ, hg]) (2 * R + 1)
  refine sup_le (comapSubmoduleIff.2 ?_) le_sup_right
  rw [inf_comm, SaturatedFamily.supportMemIdeal, CompleteRankLattice.infLeInfLeftRelBoundEq mono.directed_le]
  refine iSup_le fun e₀ x' hx' => ?_
  obtain ⟨e, he, he₀⟩ : ∃ e, 2 * R + 1 ≤ e ∧ e₀ ≤ e := ⟨_, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨y, hy, rfl⟩ := mono he₀ hx'.2
  have hT : ∀ i k, i < k → symPowMatrix τ e i k = 0 := fun i k hi => by
    rw [coeffIdentity_171 h, ite_eq_right (by omega)]
  have hjj : symPowMatrix τ e (j.castLE he) (j.castLE he) ≠ 0 := by
    rw [Matrix.det_fin_two, h, zero_mul, sub_zero, mul_ne_zero_iff] at hτ
    simp [coeffIdentity_171 h, rowPolynomial, coeff_zero_eq_eval_zero, hτ]
  have hy' : ∀ k : Fin e, ∀ i : Fin (2 * R + 1), (k : ℕ) = i →
      y k ∈ (mulEqDiagonal z (R - i + if i < j then 1 else 0)).analyticAtIdentity := fun k i hk => by
    have := (iffEquivIdentity _ _).1 hx'.1 i
    rw [arithmeticActionEqCastLE he, stepIdentity_25 z (m := R - i + if i < j then 1 else 0)
      (by simp [apply_ite (Int.cast (R := ℝ))])] at this
    exact (Fin.ext hk : k = i.castLE he) ▸ this
  have supportMemIdeal : arithmeticAction M.W (trunc K (2 * R + 1) e) (arithmeticAction M.W (symPowMatrix τ e) y) ∈ (𝔟.supportMemIdeal g (2 * R + 1)).1 :=
    le_iSup (fun e => ((𝔟.b e).comap (symPowMatrix g e)).map (trunc K (2 * R + 1) e)) e
      ⟨_, by rwa [SetLike.mem_coe, submoduleSystemIffArithmeticAction, arithmeticActionIdentity_4, ← matrixIdentity_16], rfl⟩
  rw [submoduleSystemIffArithmeticAction, iffIffSub_3, arithmeticActionIdentity_23, arithmeticActionEqCastLE he]
  rw [arithmeticActionEqCastLE he] at supportMemIdeal
  refine stepIffAdd.2 ⟨_, Submodule.smul_mem _ (symPowMatrix τ e (j.castLE he) (j.castLE he))⁻¹ supportMemIdeal, fun i => ?_, ?_⟩
  · refine Submodule.smul_mem _ _ (arithmeticActionMemU_2 hT fun k hk => ?_)
    have hk' : (k : ℕ) ≤ i := hk
    refine hALe (antitoneInProof_2 z ?_) (hy' k ⟨k, by omega⟩ rfl)
    simp only [Fin.lt_def]
    split_ifs <;> omega
  · beta_reduce
    rw [sub_mem_comm_iff, ← inv_smul_smul₀ hjj (y (j.castLE he)), Pi.smul_apply, ← smul_sub]
    refine Submodule.smul_mem _ _ (arithmeticActionMemU hT fun k hk => ?_)
    have hk' : (k : ℕ) < j := hk
    refine hALe (antitoneInProof_2 z ?_) (hy' k ⟨k, by omega⟩ rfl)
    simp only [Fin.lt_def]
    split_ifs
    omega

theorem hgMatrixEq (hg : g.det ≠ 0) {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {a : K}
    (h : g' 0 = a • g 0) (𝔟 : SaturatedFamily M) (c : TopIntSmulSubData M) : 𝔟.subInProof_12 g' c = 𝔟.subInProof_12 g c := by
  refine FiniteMassSubmoduleSystem.aEqB_4 ?_ (by rw [swapIdentityEq hg, swapIdentityEq hg'])
  have e : g' * g⁻¹ * g = g' := Matrix.nonsing_inv_mul_cancel_right g g' hg.isUnit
  have triImpl : (g' * g⁻¹) 0 1 = 0 := by
    have one : (g * g⁻¹) 0 1 = 0 := by rw [Matrix.mul_nonsing_inv g hg.isUnit]; simp
    rw [Matrix.mul_apply] at one ⊢
    simp only [h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, one, mul_zero]
  rw [← e]
  refine iSup_mono fun j => inf_le_inf_right _ (existsNeZeroLog_2 triImpl (fun h₀ => hg' ?_) hg 𝔟 c.z j)
  rw [← e, Matrix.det_mul, h₀, zero_mul]

end BinaryForms.IntSubTheory
end ArithmeticProofFramework
