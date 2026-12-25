module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.StabSpecialLinearGroup
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.StepHz
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.MulEqZero

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.IdemStabTheory
open BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

structure SubAntiAntitoneFlagData (G : SubalgebraEndIdemSupportIdentityData_2 M) (P : ℤ → M.Sub Unit) (u w : M.toSubmoduleSystem.subalgebraEnd) : Prop where
  anti : Antitone P
  stepBoundInProof_2 : ∀ (n : ℕ) j, (P j).subInProof_3 (G.instMulIdentityCard (stabInProof_2 K (-1) 0 n)) ≤ P (j - n)
  flag : ∀ i, (G.oneLeFinrank i).subInProof_3 u = P i
  mul_inv : u * w = 1
  inv_mul : w * u = 1
  up : ∀ a b, b < a → G.π a * u * G.π b = 0
  hMulEqZero_7 : ∀ a b, b < a → G.π a * w * G.π b = 0
  diag : ∀ a, G.π a * u * G.π a = G.π a

def homogeneousComponentMemV (G : SubalgebraEndIdemSupportIdentityData_2 M) (u : M.toSubmoduleSystem.subalgebraEnd) (n : ℕ) : M.toSubmoduleSystem.subalgebraEnd :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, G.instMulIdentityCard (stabInProof_2 K (-1) 0 p.1) * u * G.instMulIdentityCard (stabInProof_2 K 1 0 p.2)

variable {G : SubalgebraEndIdemSupportIdentityData_2 M} {P : ℤ → M.Sub Unit} {u w : M.toSubmoduleSystem.subalgebraEnd}

theorem mulIdentity_624 (n : ℕ) (a b : ℤ) :
    G.π a * homogeneousComponentMemV G u n * G.π b = ((Ring.choose (b - a) n : ℤ) : K) • (G.π a * u * G.π b) := by
  rw [homogeneousComponentMemV, Finset.mul_sum, Finset.sum_mul, sub_eq_neg_add, Ring.add_choose_eq n (Commute.all _ _)]
  simp only [mulIdentity_164, stabInProof_2, Int.cast_sum, Int.cast_mul, Finset.sum_smul, neg_mul, one_mul, add_zero]

namespace SubAntiAntitoneFlagData
variable (h : SubAntiAntitoneFlagData G P u w)
include h

theorem mulEqZero_34 (n : ℕ) {a b : ℤ} (hab : b - n < a) : G.π a * homogeneousComponentMemV G u n * G.π b = 0 := by
  rw [mulIdentity_624]
  rcases lt_or_ge b a with hb | hb
  · rw [h.up a b hb, smul_zero]
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hb)
    rw [hm, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem mulLeSub (n : ℕ) (j : ℤ) : (G.oneLeFinrank j).subInProof_3 (w * homogeneousComponentMemV G u n) ≤ G.oneLeFinrank (j - n) := by
  have le : (G.oneLeFinrank j).subInProof_3 (homogeneousComponentMemV G u n) ≤ P (j - n) := SubmoduleSystem.Sub.sumLeB fun p hp => by
    rw [SubmoduleSystem.Sub.mulIdentity_15, SubmoduleSystem.Sub.mulIdentity_15]
    refine (SubmoduleSystem.Sub.monotoneLLe _ ((SubmoduleSystem.Sub.monotoneLLe _ (stabInProof_8 G _ j)).trans (h.flag j).le)).trans ?_
    exact (h.stepBoundInProof_2 p.1 j).trans (h.anti
      (by have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp; omega))
  rw [SubmoduleSystem.Sub.mulIdentity_15]
  refine (SubmoduleSystem.Sub.monotoneLLe w le).trans ?_
  rw [← h.flag, ← SubmoduleSystem.Sub.mulIdentity_15, h.inv_mul, SubmoduleSystem.Sub.aIdentity_4]

theorem mulEqZero_47 (n : ℕ) {a b : ℤ} (hab : a ≠ b - n) : G.π a * (w * homogeneousComponentMemV G u n * G.π b) = 0 := by
  rcases lt_or_gt_of_ne hab with hab | hab
  · refine mulEqZero_14 G ?_ hab
    rw [mulIdentity_48]
    exact (SubmoduleSystem.Sub.monotoneLLe _ (G.leISupOfLeLe le_rfl)).trans (h.mulLeSub n b)
  · rw [mul_assoc, ← mul_assoc]
    refine mulEqZero_7 G fun d => ?_
    rcases lt_or_ge d a with hd | hd
    · rw [h.hMulEqZero_7 a d hd, zero_mul]
    · rw [mul_assoc, ← mul_assoc (G.π d), h.mulEqZero_34 n (hab.trans_le hd), mul_zero]

theorem mulEqSupport_3 (n : ℕ) (a b : ℤ) : G.π a * u * G.π (b - n) * u * G.π b =
    ((Ring.choose (b - a) n : ℤ) : K) • (G.π a * u * G.π b) := by
  have evalIdentity_31 : ∀ c, G.π c * homogeneousComponentMemV G u n * G.π b = G.π c * u * G.π (b - n) * (w * homogeneousComponentMemV G u n * G.π b) := fun c => by
    rw [← mulIdentity_167 G (b - n) fun d hd => by rw [mul_assoc, h.mulEqZero_47 n hd, mul_zero]]
    calc G.π c * homogeneousComponentMemV G u n * G.π b = G.π c * (u * w) * homogeneousComponentMemV G u n * G.π b := by rw [h.mul_inv, mul_one]
      _ = _ := by noncomm_ring
  have lead := evalIdentity_31 (b - n)
  rw [h.diag, mulIdentity_624, sub_sub_cancel, Ring.choose_natCast, Nat.choose_self, Nat.cast_one, Int.cast_one,
    one_smul] at lead
  rw [← mulIdentity_624, evalIdentity_31, mul_assoc _ (G.π (b - n)) (w * _ * _), ← lead]
  noncomm_ring

theorem genEqAlgebraMap (α : K) : ∃ f : M.toSubmoduleSystem.subalgebraEnd,
    ∀ a b, G.π a * f * G.π b = α ^ (b - a).toNat • (G.π a * u * G.π b) := by
  rcases eq_or_ne α 0 with rfl | hα
  · refine ⟨1, fun a b => ?_⟩
    rcases lt_trichotomy a b with hab | rfl | hab
    · rw [mul_one, G.supportIdentity a b hab.ne, zero_pow (by omega), zero_smul]
    · simp [h.diag, G.idem]
    · rw [mul_one, G.supportIdentity a b hab.ne', h.up a b hab, smul_zero]
  · refine ⟨G.instMulIdentityCard (fun i => α ^ (-i)) * u * G.instMulIdentityCard fun i => α ^ i, fun a b => ?_⟩
    rw [mulIdentity_164]
    rcases lt_or_ge b a with hb | hb
    · rw [h.up a b hb, smul_zero, smul_zero]
    · rw [← zpow_add₀ hα, ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 hb), neg_add_eq_sub]

theorem addEqMul_14 {f : K → M.toSubmoduleSystem.subalgebraEnd}
    (hf : ∀ α a b, G.π a * f α * G.π b = α ^ (b - a).toNat • (G.π a * u * G.π b)) (α β : K) :
    f (α + β) = f α * f β := by
  refine fEqG_3 G fun a b => ?_
  have term : ∀ c, G.π a * f α * G.π c * (f β * G.π b) =
      (α ^ (c - a).toNat * β ^ (b - c).toNat) • (G.π a * u * G.π c * u * G.π b) := fun c => by
    calc _ = G.π a * f α * G.π c * (G.π c * f β * G.π b) := by
          rw [← mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc _ (G.π c) (G.π c), G.idem]
      _ = _ := by
          rw [hf, hf, smul_mul_smul_comm, ← mul_assoc, ← mul_assoc, mul_assoc _ (G.π c) (G.π c), G.idem]
  have out : ∀ c, c < a ∨ b < c → G.π a * f α * G.π c * (f β * G.π b) = 0 := fun c hc => by
    rw [term]
    rcases hc with hc | hc
    · rw [h.up a c hc, zero_mul, zero_mul, smul_zero]
    · rw [mul_assoc, mul_assoc, ← mul_assoc (G.π c), h.up c b hc, mul_zero, smul_zero]
  rw [hf, ← mul_assoc, mul_assoc _ (f β)]
  rcases lt_or_ge b a with hb | hb
  · rw [h.up a b hb, smul_zero, mulEqZero_7 G fun c => out c (by omega)]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, b = a + m := ⟨(b - a).toNat, by omega⟩
  rw [mulEqSupport G ((Finset.range (m + 1)).image fun l : ℕ => a + l) fun c hc => out c ?_,
    Finset.sum_image fun l _ l' _ e => by simpa using e, add_sub_cancel_left, Int.toNat_natCast, add_pow,
    Finset.sum_smul]
  · refine Finset.sum_congr rfl fun l hl => ?_
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_range_succ_iff.1 hl)
    have := h.mulEqSupport_3 n a (a + (l + n : ℕ))
    rw [show a + (l + n : ℕ) - n = a + l by omega, add_sub_cancel_left, Ring.choose_natCast] at this
    rw [term, this, smul_smul, add_sub_cancel_left, show a + (l + n : ℕ) - (a + l) = n by omega, Int.toNat_natCast,
      Int.toNat_natCast, Nat.add_sub_cancel_left, Int.cast_natCast, Nat.choose_symm_add]
  · by_contra hc'
    exact hc (Finset.mem_image.2 ⟨(c - a).toNat, Finset.mem_range.2 (by omega), by omega⟩)
end SubAntiAntitoneFlagData

structure SubDegLowFlagData (G : SubalgebraEndIdemSupportIdentityData_2 M) (P : ℤ → M.Sub Unit) (U : ℕ → M.toSubmoduleSystem.subalgebraEnd) (u : K → M.toSubmoduleSystem.subalgebraEnd) : Prop where
  zero : U 0 = 1
  deg : ∀ i (l : ℕ), G.π i * U l = U l * G.π (i + l)
  low : ∀ α i (l : ℕ), G.π i * u α * G.π (i + l) = α ^ l • (U l * G.π (i + l))
  up : ∀ α i j, j < i → G.π i * u α * G.π j = 0
  add : ∀ α β, u (α + β) = u α * u β
  flag : ∀ i, (G.oneLeFinrank i).subInProof_3 (u 1) = P i
  adjoinLeSubmodule : ∀ T, (∀ i, Stab (G.π i) T) → (∀ i, LowOrbitRangeActionData (P i) (G.valuationStrictBound_2 i) T) → ∀ l, Stab (U l) T

theorem appBound (G : SubalgebraEndIdemSupportIdentityData_2 M) {P : ℤ → M.Sub Unit} (anti : Antitone P) (c : ∀ i, IsCompl (P i) (G.valuationStrictBound_2 i))
    (k : ∀ (n : ℕ) j, (P j).subInProof_3 (G.instMulIdentityCard (stabInProof_2 K (-1) 0 n)) ≤ P (j - n)) : ∃ U u, SubDegLowFlagData G P U u := by
  obtain ⟨G', ge, lt⟩ := algebraMapMemCardIdentity G anti c
  obtain ⟨u, hu⟩ := G.existsSpanUniv G'.π
  obtain ⟨w, hw⟩ := G'.existsSpanUniv G.π
  have h : SubAntiAntitoneFlagData G P u w := ⟨anti, k, fun i => (mulIdentityISupCongrEq lt hu i).trans (ge i),
    mulEqOne_43 (fun i => (lt i).symm) hw hu, mulEqOne_43 lt hu hw, fun _ _ => mulEqZero_20 lt hu,
    fun _ _ => mulEqZero_16 lt hw, mulIdentity_269 lt hu⟩
  choose f hf using h.genEqAlgebraMap
  choose U hU using fun l : ℕ => G.existsSpanUniv fun j => G.π (j - l) * u
  refine ⟨U, f, G.fEqG fun j => ?_, fun i l => G.fEqG fun j => ?_, fun α i l => ?_, fun α i j hij => ?_,
    h.addEqMul_14 hf, fun i => ?_, fun T hT hP l => G.stabInProof_6 fun i j => ?_⟩
  · rw [hU, Nat.cast_zero, sub_zero, h.diag, one_mul]
  · rw [mul_assoc, mul_assoc, hU, ← mul_assoc, ← mul_assoc]
    rcases eq_or_ne (i + l) j with rfl | hj
    · rw [G.idem (i + l), hU, add_sub_cancel_right, G.idem]
    · rw [G.supportIdentity _ _ hj, G.supportIdentity i _ (by omega), zero_mul, zero_mul, mul_zero]
  · rw [hf, hU, add_sub_cancel_left, add_sub_cancel_right, Int.toNat_natCast]
  · rw [hf, h.up i j hij, smul_zero]
  · rw [← h.flag, fEqG_3 G (f := f 1) (g := u) fun a b => by rw [hf, one_pow, one_smul]]
  · have hT' := (G'.stabIff_2 T).2 fun i => by rw [ge, lt]; exact hP i
    rw [mul_assoc, hU, mul_assoc, hu]
    exact (hT i).mul ((hT _).mul ((hT' j).mul (hT j)))

end ArithmeticProofFramework.ResidueGeometry.IdemStabTheory
