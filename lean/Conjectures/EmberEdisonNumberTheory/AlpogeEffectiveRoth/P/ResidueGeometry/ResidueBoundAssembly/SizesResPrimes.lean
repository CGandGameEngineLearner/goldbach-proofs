import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ResidueBoundAssembly.DisjointUnion

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.WidthExponentTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules
open Arithmetic.ScaleRegime (subringInProof sumIffAeval subringMembership erImpl valuationIdentity_5 iffSubIffSubring xLeSubring)
open Arithmetic.E.DenseGeometryEstimates (CoeffConditionCondition_2 combEqAdd_2)

namespace ArithmeticCondition_72

theorem depthLeMin {J t : ℝ} {n k : ℕ} (hJImpl : 1 ≤ J) (hk : k ≤ n) (h : 5 * (2 * Real.log J + 4) ^ n ≤ √t) :
    5 * (2 * Real.log J + 4) ^ k ≤ √t :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [Real.log_nonneg hJImpl]) hk) (by norm_num)).trans h

theorem tBound_3 {t : ℝ} (ht : 1 ≤ t) : √t ≤ t := by
  have h1 : 1 ≤ √t := Real.one_le_sqrt.2 ht
  nlinarith [Real.mul_self_sqrt (show 0 ≤ t by linarith)]

theorem numberFieldNonneg {t X : ℝ} (ht : 1 ≤ t) (h : 5 * X ≤ √t) : (5 * X - 4) * arithmeticInProof_22 t ≤ t⁻¹ ^ 5 := by
  have hs : 0 < √t := Real.sqrt_pos.2 (by linarith)
  have e : (5 * X - 4) * arithmeticInProof_22 t = (5 * X - 4) / √t * t⁻¹ ^ 5 := by unfold arithmeticInProof_22; ring
  rw [e]
  exact mul_le_of_le_one_left (by positivity) (div_le_one_of_le₀ (by linarith) hs.le)

theorem exceptionalLeLogHeight {t X l : ℝ} {b : ℕ} (ht : 1 ≤ t) (h : 5 * X ≤ √t) (hl : 0 ≤ l) (hl' : l ≤ t ^ b)
    (hb : 1 ≤ b) : (2 * X - 1) * l ^ 256 ≤ t ^ (b * 530) := by
  have h1 : 2 * X - 1 ≤ t := by linarith [tBound_3 ht]
  calc (2 * X - 1) * l ^ 256 ≤ t * (t ^ b) ^ 256 :=
        mul_le_mul h1 (pow_le_pow_left₀ hl hl' 256) (by positivity) (by linarith)
    _ = t ^ (b * 256 + 1) := by rw [← pow_mul, pow_succ]; ring
    _ ≤ t ^ (b * 530) := pow_le_pow_right₀ ht (by omega)

end ArithmeticCondition_72

open ArithmeticCondition_72 in
theorem sizesResPrimes : ArithmeticCondition_72 := by
  intro sizes A d h n J t hn hT hJImpl hDepPos_3
  have hb : 1 ≤ maxInProof_5 n ∧ (12 * 6 + 12) * (n + 1) + 9 ≤ maxInProof_5 n - 1 ∧
      ExplicitBounds.maxInProof_18 2000 n + 4 ≤ maxInProof_5 n - 1 ∧ 10 * ((n + 4) * 10 + 21) ≤ maxInProof_5 n * 530 := by
    unfold maxInProof_5; omega
  have m₁ : n ≤ ExplicitBounds.maxInProof_18 2000 n := le_trans (le_max_left n 10) (le_max_left _ _)
  have m₂ : 2000 ≤ ExplicitBounds.maxInProof_18 2000 n := le_max_right _ _
  have m₃ : 10 ≤ ExplicitBounds.maxInProof_18 2000 n := le_trans (le_max_right n 10) (le_max_left _ _)
  let K : subringInProof := ⟨ExplicitBounds.maxInProof_18 2000 n, maxInProof_5 n - 1, 530, t, hb.2.2.1, le_rfl⟩
  have : ScaleRegime.Bd (n : ℝ) := ⟨Nat.cast_le.2 m₁⟩
  have : ScaleRegime.Bd ((10 : ℕ) : ℝ) := ⟨Nat.cast_le.2 m₃⟩
  have : ScaleRegime.Bd (2000 : ℝ) := ⟨by exact_mod_cast m₂⟩
  have all := iffSubIffSubring.1 ((Arithmetic.ScaleRegime.mulLePow_2 n (C₀ := 10) (by omega)).and (Arithmetic.ScaleRegime.lamBound_2.and
    (Arithmetic.ScaleRegime.lamBound 2 1 (xLeSubring (by norm_num)) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)))))
  have idealLeOne : (7 : ℝ) ≤ t := (xLeSubring (by norm_num)).trans hT
  have ht : (3 : ℝ) ≤ t := by linarith
  have hPowLeJ_7 : (7 : ℝ) ≤ J :=
    idealLeOne.trans ((le_self_pow₀ (by linarith) (Nat.mul_ne_zero (by omega) (by omega))).trans hJImpl)
  have differentiableOnEqExp : Real.log J ≤ t := by
    have := depthLeMin (k := 1) (by linarith) hn hDepPos_3
    linarith [tBound_3 (show 1 ≤ t by linarith), Real.log_nonneg (show 1 ≤ J by linarith)]
  have ok : ∀ l : ℝ, t ^ maxInProof_5 n / 2 ≤ l → l ≤ t ^ maxInProof_5 n → subringInProof.SubringLamCondition ⟨J, l⟩ := fun l hl hl' => by
    have hpowImpl : t ^ (maxInProof_5 n - 1) ≤ l :=
      calc t ^ (maxInProof_5 n - 1) = t ^ (maxInProof_5 n - 1) * 2 / 2 := by ring
        _ ≤ t ^ (maxInProof_5 n - 1) * t / 2 := by gcongr; linarith
        _ = t ^ maxInProof_5 n / 2 := by rw [← pow_succ, Nat.sub_add_cancel hb.1]
        _ ≤ l := hl
    refine ⟨hT, hpowImpl, ?_, differentiableOnEqExp⟩
    calc l ^ 530 ≤ (t ^ maxInProof_5 n) ^ 530 := pow_le_pow_left₀ (le_trans (by positivity) hpowImpl) hl' 530
      _ ≤ J := by rwa [← pow_mul]
  have H := fun l hl hl' => all ⟨J, l⟩ (ok l hl hl')
  have e_t : ∀ s : Sc, sumIffAeval s = t := fun _ => rfl
  intro Λ hΛ hd
  have hη : (0 : ℝ) < t⁻¹ ^ 2 := by positivity
  have existsCongr : t⁻¹ ^ 2 < 1 / 4 := by
    rw [inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]; nlinarith
  have hJC : J ≤ J ^ 10 := le_self_pow₀ (by linarith) (by omega)
  have ex := fun (p : Nat.Primes) (h₁ : J ^ 10 ≤ (p : ℕ)) (_ : ((p : ℕ) : ℝ) ≤ 2 * J ^ 10) =>
    combEqAdd_2 (p := p) (A.res p) n _ Λ hη existsCongr (fun l hl => by
      obtain ⟨-, ⟨k₁, k₂, -⟩, k₃⟩ := H l (hΛ l hl).1 (hΛ l hl).2
      exact ⟨k₁.trans k₂, by simp only [pow_one] at k₃; linarith⟩) hd
      (by exact_mod_cast (hPowLeJ_7.trans hJC).trans h₁)
  choose 𝒥 hKN S hL hS using ex
  refine ⟨𝒥, hKN, fun l j z L hz hz' heightLeFinrank => ?_⟩
  have hok := ok l (hΛ l l.2).1 (hΛ l l.2).2
  obtain ⟨⟨-, hD, -⟩, ⟨k₁, k₂, -⟩, -⟩ := H l (hΛ l l.2).1 (hΛ l l.2).2
  have hz₀ : 10 * Sc.logSubIff ⟨J, l⟩ n 10 ≤ z := by
    refine le_trans ?_ hz
    have : ((10 * ((n + 4) * 10 + 21) : ℕ) : ℝ) ≤ (maxInProof_5 n * 530 : ℕ) := by exact_mod_cast hb.2.2.2
    have h2 := mul_le_mul_of_nonneg_right this (show 0 ≤ t by linarith)
    simp only [e_t] at hD
    push_cast at h2 hD ⊢
    linarith
  have hj : (j : ℕ) + 1 ≤ n := j.2
  have hdj := depthLeMin (k := (j : ℕ) + 1) (by linarith) hj hDepPos_3
  have adm : DenseGeometryEstimates.NatAbsMinCondition n 6 (⟨J, l⟩ : Sc) := ⟨hn, by norm_num, hb.2.1, hok⟩
  obtain ⟨y, hy, hl⟩ := sizes (K := K) (d := d) (C := 2000) (s := ⟨J, l⟩) (fun p => S p.1 p.2.1 p.2.2 l) h adm
    (fun p => hL p.1 p.2.1 p.2.2 l) hDepPos_3 ((j : ℕ) + 1) hj z hz₀ hz' L heightLeFinrank
  have hErrBound := numberFieldNonneg (show 1 ≤ t by linarith) hdj
  obtain ⟨supportLeLog, hUnivGtGood, hgood⟩ := hl.mono (ratMono_2 := erImpl ⟨J, l⟩ 5) (e' := erImpl ⟨J, l⟩ 5) hErrBound hErrBound
  refine ⟨y, supportLeLog, hy.fin, hy.mean, hy.range.2 _ (by simp [e_t]), ?_, hy.ht.trans ?_, hUnivGtGood, ?_⟩
  · exact top_le_iff.1 (hy.range.1 ▸ y.anti (by simp [e_t]))
  · have h1 := exceptionalLeLogHeight (b := maxInProof_5 n) (show 1 ≤ t by linarith) hdj (by linarith [k₁.trans k₂])
      (hΛ l l.2).2 hb.1
    simp only [Arithmetic.ScaleRegime.valuationIdentity_5, Arithmetic.ScaleRegime.subringMembership, e_t]
    push_cast at h1 ⊢
    linarith [h1]
  · intro p h₁ h₂ hp E I hE hI hI' hpr
    have hDependsOnIdentity : DependsOn (fun ω => E ω ≠ submoduleInProof_2 _ L ω) (I : Set MixedAlphabetIndex) := fun ω ω' hω => by
      simp only [submoduleInProof_2, dependsOnIffElimInr.2 hI hω, dependsOnIffElimInr.2 hI' hω]
    have := hgood ⟨p, h₁, h₂⟩ hp E ⟨hE, (submoduleSizeUnivEq hDependsOnIdentity).trans_le hpr⟩
    rw [hS p h₁ h₂ l j E hE]
    have h5 : (0 : ℝ) ≤ t⁻¹ ^ 5 := by positivity
    exact this.trans (by simp only [Arithmetic.ScaleRegime.erImpl, e_t]; linarith)

end Arithmetic.E.WidthExponentTheory
