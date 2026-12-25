module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LiouvilleFlats.TargetLeLog
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LiouvilleFlats.ExpLen
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.DyadicCycleApproximation.OrderDualIntegral
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LiouvilleFlats.TargetPush
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LiouvilleFlats.Below
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LiouvilleFlats.EncodeBound

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

open GridTensorNetworks IntegralPushTheory

private theorem polynomialBound_31 {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {X Y₁ Y₂ : Λ → Type}
    [∀ v, Fintype (X v)] [∀ v, Fintype (Y₁ v)] [∀ v, Fintype (Y₂ v)] {S : (∀ v, X v) → ℚ} {T₁ : (∀ v, Y₁ v) → ℚ}
    {T₂ : (∀ v, Y₂ v) → ℚ} {F : TensorValuation Λ} (hF : F.MemUnivCondition) (h₁ : Integral T₁ ∧ T₁ ≠ 0) (h₂ : Integral T₂ ∧ T₂ ≠ 0)
    {a β : ℕ} (h : MemExpCondition MemConstMaxMaxData.memUniv S (tensorKroneckerProduct (tensorPower a T₁) (tensorPower β T₂))) :
    F.val (labelledTensor S id) ≤ a * F.val (labelledTensor T₁ id) + β * F.val (labelledTensor T₂ id) := by
  rw [← F.pow, ← F.pow]
  exact (TensorValuation.distLeAdd.le' hF ((h₁.1.finrankEqSubmodule _).kroneckerMapEqTrace (h₂.1.finrankEqSubmodule _)) (valueNeZero_9 (valueNeZero_8 h₁.2 _) (valueNeZero_8 h₂.2 _)) h id).trans
    (F.mulLeMax ..)

private theorem logLePolynomial_4 {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] {m q ρ β : ℕ} {ε e b c : ℝ}
    {L : Fin 3 → (weierstrassCurveSubmodule → Q) → ℚ} (hL : ArithmeticCondition L e b) (hErrBound : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2)
    (hb : PolynomialTargetCondition ε m q) (hm : 0 < m) (hε : 0 ≤ ε) (hu : Real.log 2 ≤ ε * Real.log (Fintype.card Q))
    (hβ : hkjInProof ε m q (ρ + 2) + 1 ≤ β) (F : Flat) (hF : F.MemUnivCondition)
    (hc₁ : ∀ D : (weierstrassCurveSubmodule → Q) → ℚ, (F.comapSubmodule withLpToLp).val (labelledTensor (framePre m D) id) ≤ F.val (labelledTensor D euclideanSpaceSingle_2) + c)
    (hc₂ : ∀ u : ℝ, 0 ≤ u → (F.comapSubmodule withLpToLp).val (labelledTensor (expLen (liouvilleInProof_71 m) distInProof_3 u) id) ≤ u + c) :
    (8 * m + 8 * √2 * q) * (ρ + 2 : ℕ) * Real.log (Fintype.card Q) ≤
      (2 * m + 1) * (F.val (labelledTensor (L 0) euclideanSpaceSingle_2) + c) + β * (Real.log (Fintype.card Q) + c) := by
  obtain ⟨D, hint, hD0, hD⟩ := coeffEqMvPolynomial (L 0)
  have h₁ : Integral (framePre m D) ∧ framePre m D ≠ 0 := ⟨integralFramePre hint, framePreNeZero hm hD0⟩
  have h₂ := And.intro (integralExpLen (E := liouvilleInProof_71 m) (len := distInProof_3) (ρ := Real.log (Fintype.card Q)))
    (expLenNeZero (len := distInProof_3) (ρ := Real.log (Fintype.card Q)) (injectivePos hm))
  have hle := memUniv_2 hL hErrBound (fun h k hh => logBound_92 hb hm hh hε hu L fun G y => (hD _ G y).ge) h₁ h₂ hε hm hβ
  have hvalImpl := polynomialBound_31 (F := F.comapSubmodule withLpToLp) (TensorValuation.distLeAdd.comapSubmodule hF withLpToLp) h₁ h₂ hle
  have hlowImpl := logLeComapSubmodule (A := Fin (ρ + 2) → Q) (B := Fin ((ρ + 2) * q) → Q) hm F
  have h1 := mul_le_mul_of_nonneg_left (hc₁ D) (2 * m + 1).cast_nonneg
  have h2 := mul_le_mul_of_nonneg_left (hc₂ _ (Real.log_natCast_nonneg (Fintype.card Q))) β.cast_nonneg
  rw [hD] at h1
  simp only [Fintype.card_pi, prod_const, card_univ, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at hlowImpl
  push_cast at *
  linarith

theorem cutAndInteriorCoordinatesLe (K ε : ℝ) (hε : 0 < ε) : ∃ q₀ : ℕ, ∀ (Q : Type) [Fintype Q] [DecidableEq Q],
    q₀ ≤ Fintype.card Q → ∀ F : Flat, F.MemUnivCondition → ∀ (D : (weierstrassCurveSubmodule → Q) → ℚ) (Z : (weierstrassCurveSubmodule → Q) → ℤ),
      (∀ z, |(cutAndInteriorCoordinates Q z : ℝ) / 2 - D z - Z z| ≤ 1 / (Fintype.card Q : ℝ) ^ 6) →
      (∀ z, |(D z : ℝ)| ≤ (Fintype.card Q : ℝ) ^ K) →
      (4 - ε) * Real.log (Fintype.card Q) ≤ F.val (labelledTensor D euclideanSpaceSingle_2) := by
  set ρ := 2 * (⌈K⌉₊ + 7) + 1 with hρ
  set ε' := ε / (10 * (ρ + 2 : ℕ)) with hε'
  have hε0 : 0 < ε' := by positivity
  obtain ⟨m, ⟨q, hb⟩, hm, hAndEventuallyGtAtTop⟩ := ((targetLeLog hε0).and ((eventually_gt_atTop 0).and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (7 / ε)))).exists
  obtain ⟨c, hc⟩ := valuationIdentity_23 hm
  set β := ⌈hkjInProof ε' m q (ρ + 2) + 1⌉₊
  have differentiableOnEqExp : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨q₀, hq₀⟩ := eventually_atTop.1 ((eventually_ge_atTop (2 * 3 ^ (ρ + 2))).and
    ((differentiableOnEqExp.eventually_ge_atTop (Real.log 2 / ε')).and (differentiableOnEqExp.eventually_ge_atTop ((2 * m + 1 + β) * c))))
  refine ⟨q₀, fun Q _ _ hQ F hF D Z hE hD => ?_⟩
  obtain ⟨hcard, submoduleZMod_127, hconst⟩ := hq₀ _ hQ
  have hQ2Impl : 2 ≤ Fintype.card Q := (Nat.le_mul_of_pos_right 2 (by positivity)).trans hcard
  have : Nonempty Q := Fintype.card_pos_iff.1 (by omega)
  have hD' : ∀ z, |(D z : ℝ)| ≤ (Fintype.card Q : ℝ) ^ ⌈K⌉₊ := fun z => (hD z).trans <| by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast one_le_two.trans hQ2Impl) (Nat.le_ceil K)
  have key := logLePolynomial_4 (encodeBoundCard hQ2Impl hE hD') (finsuppBound (by exact_mod_cast hcard)) hb hm hε0.le
    ((div_le_iff₀' hε0).1 submoduleZMod_127) (Nat.le_ceil _) F hF ((hc F).1 Q) (hc F).2
  have hD2Impl : F.val (labelledTensor (encodeBound D Z 0) euclideanSpaceSingle_2) = F.val (labelledTensor D euclideanSpaceSingle_2) := F.smul two_ne_zero D euclideanSpaceSingle_2
  have hTendstoGtLog : hkjInProof ε' m q (ρ + 2) = (8 * m + 8 * √2 * q) * (ρ + 2 : ℕ) - 8 * m + ε * m := by
    rw [hkjInProof, hε']
    field_simp
    ring
  have hβ : (β : ℝ) ≤ hkjInProof ε' m q (ρ + 2) + 2 :=
    (Nat.ceil_lt_add_one (add_nonneg (valueNonneg_106 hε0.le (by omega)) zero_le_one)).le.trans_eq (by ring)
  have hu : 0 ≤ Real.log (Fintype.card Q) := Real.log_natCast_nonneg _
  rw [hD2Impl, ← hρ] at key
  generalize Real.log (Fintype.card Q) = u at *
  have h1 := mul_le_mul_of_nonneg_right hβ hu
  have h2 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).1 hAndEventuallyGtAtTop) hu
  rw [hTendstoGtLog] at h1
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 * m + 1)
  linarith [mul_nonneg hε.le hu]

end ArithmeticProofFramework
