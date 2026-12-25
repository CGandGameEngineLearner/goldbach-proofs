module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.StabOff

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open SubmoduleSystem Matrix
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

def MatrixInProof_2 (M : FiniteMassSubmoduleSystem.{0} K) : Type := ℤ → M.Sub Unit

instance : MulAction M.toSubmoduleSystem.subalgebraEndˣ (MatrixInProof_2 M) where
  smul g w i := (w i).subInProof_3 g.1
  one_smul w := funext fun i => Sub.aIdentity_4 (w i)
  mul_smul g g' w := funext fun i => Sub.mulIdentity_15 g.1 g'.1 (w i)

theorem MatrixInProof_2.mulIdentity_129 (g : M.toSubmoduleSystem.subalgebraEndˣ) (w : MatrixInProof_2 M) (i : ℤ) : (g • w) i = (w i).subInProof_3 g.1 := rfl

theorem MatrixInProof_2.smulEqMatrix {g : M.toSubmoduleSystem.subalgebraEndˣ} {w : MatrixInProof_2 M} (h : ∀ i, Stab g.1 (w i)) : g • w = w :=
  funext fun i => (h i).sIdentity_19

namespace SubalgebraEndIdemSupportIdentityData_2
variable (G : SubalgebraEndIdemSupportIdentityData_2 M)

def w₀ : MatrixInProof_2 M := G.oneLeFinrank
def matrixInProof_587 : MatrixInProof_2 M := fun i => G.valuationStrictBound_2 (-i)

def tor (c : ℤ → ℤ) (t : Kˣ) : M.toSubmoduleSystem.subalgebraEndˣ where
  val := G.instMulIdentityCard fun i => (t : K) ^ c i
  inv := G.instMulIdentityCard fun i => (t : K) ^ (-c i)
  val_inv := by
    rw [← G.mulIdentity_91, ← G.oneIdentity_22]
    congr 1
    funext i
    simp [zpow_ne_zero]
  inv_val := by
    rw [← G.mulIdentity_91, ← G.oneIdentity_22]
    congr 1
    funext i
    simp [zpow_ne_zero]

theorem torEqPow (c : ℤ → ℤ) (t : Kˣ) : (G.tor c t).1 = G.instMulIdentityCard fun i => (t : K) ^ c i := rfl

theorem torIdentity_3 (c : ℤ → ℤ) (s t : Kˣ) : G.tor c (s * t) = G.tor c s * G.tor c t := by
  refine Units.ext ?_
  rw [Units.val_mul, torEqPow, torEqPow, torEqPow, ← G.mulIdentity_91]
  congr 1
  funext i
  simp [mul_zpow]

theorem torIdentity_6 (c d : ℤ → ℤ) (t : Kˣ) : G.tor (c + d) t = G.tor c t * G.tor d t := by
  refine Units.ext ?_
  rw [Units.val_mul, torEqPow, torEqPow, torEqPow, ← G.mulIdentity_91]
  congr 1
  funext i
  simp [zpow_add₀]

theorem torIdentity_5 (c : ℤ → ℤ) (t : Kˣ) : G.tor c t • G.w₀ = G.w₀ :=
  MatrixInProof_2.smulEqMatrix fun i => by
    change Stab (G.instMulIdentityCard fun j => (t : K) ^ c j) (G.oneLeFinrank i)
    rw [G.iciIdentity_3]
    exact G.stabInProof_13 _ _

theorem torEqMatrix (c : ℤ → ℤ) (t : Kˣ) : G.tor c t • G.matrixInProof_587 = G.matrixInProof_587 :=
  MatrixInProof_2.smulEqMatrix fun i => by
    change Stab (G.instMulIdentityCard fun j => (t : K) ^ c j) (G.valuationStrictBound_2 (-i))
    rw [G.iioIdentity_2]
    exact G.stabInProof_13 _ _

variable {G} {n : M.toSubmoduleSystem.subalgebraEndˣ}

theorem mulIdentity_803 (h₀ : n • G.w₀ = G.matrixInProof_587) (h₁ : n • G.matrixInProof_587 = G.w₀) (b : ℤ) :
    n.1 * G.π b = G.π (-b - 1) * n.1 := by
  refine G.mulIdentity_271 (σ := fun b => -b - 1) (fun a b hab => ?_) (fun a b e => by simpa using e) b
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · refine (G.mulIff_15 (s := Set.Iio (-(-b - 1))) (t := Set.Ici (-b - 1))).1
      (congrFun h₁ (-b - 1)).le a (not_le.2 hlt) b ?_
    simp
  · refine (G.mulIff_15 (s := Set.Ici b) (t := Set.Iio (-b))).1 (congrFun h₀ b).le a ?_ b Set.self_mem_Ici
    simp only [Set.mem_Iio]
    omega

theorem torIdentity_7 (h₀ : n • G.w₀ = G.matrixInProof_587) (h₁ : n • G.matrixInProof_587 = G.w₀) (c : ℤ → ℤ) (t : Kˣ) :
    n * G.tor c t = G.tor (fun i => c (-i - 1)) t * n := by
  refine Units.ext (G.fEqG fun b => ?_)
  simp only [Units.val_mul, torEqPow, mul_assoc, G.mulIdentity_39, mul_smul_comm, mulIdentity_803 h₀ h₁]
  rw [← mul_assoc, G.mulIdentity_39, smul_mul_assoc]
  simp
end SubalgebraEndIdemSupportIdentityData_2

namespace SubalgebraEndUZeroStabData
variable (S : SubalgebraEndUZeroStabData M)

def mvPolynomialEqDet (α : K) : M.toSubmoduleSystem.subalgebraEndˣ := S.signInl.mvPolynomialIdentity α
def morGt (β : K) : M.toSubmoduleSystem.subalgebraEndˣ := S.signInr.mvPolynomialIdentity β

theorem addEqMul_49 (α β : K) : S.mvPolynomialEqDet (α + β) = S.mvPolynomialEqDet α * S.mvPolynomialEqDet β := S.signInl.isUnitInProof_6 α β
theorem morGtIdentity_7 (α β : K) : S.morGt (α + β) = S.morGt α * S.morGt β := S.signInr.isUnitInProof_6 α β

theorem mulEqTor_3 (α : K) (t : Kˣ) : S.mvPolynomialEqDet (α * t) = (S.toSubalgebraEndIdemSupportIdentityData_2.tor id t)⁻¹ * S.mvPolynomialEqDet α * S.toSubalgebraEndIdemSupportIdentityData_2.tor id t := by
  rw [mul_assoc, eq_inv_mul_iff_mul_eq]
  exact Units.ext (S.signInl.mulIdentity_306 (fun i l => by simp [zpow_add₀]) α)

theorem morGtEqTor (β : K) (t : Kˣ) : S.morGt (β * (t : K)⁻¹) = (S.toSubalgebraEndIdemSupportIdentityData_2.tor id t)⁻¹ * S.morGt β * S.toSubalgebraEndIdemSupportIdentityData_2.tor id t := by
  rw [mul_assoc, eq_inv_mul_iff_mul_eq]
  exact Units.ext (S.signInr.mulIdentity_306 (fun i l => by simp [zpow_add₀]) β)

theorem submonoidInProof_25 (β : K) : S.toSubalgebraEndIdemSupportIdentityData_2.submonoidInProof_5 (S.v β) := fun a b hab => by
  rcases hab.eq_or_lt with rfl | hlt
  · rw [S.signInr.wittVector_3, S.idem]
  · rw [S.hMulEqZero β a b hlt, S.supportIdentity a b hlt.ne]

theorem matrixIdentity_542 (α : K) : S.mvPolynomialEqDet α • S.toSubalgebraEndIdemSupportIdentityData_2.matrixInProof_587 = S.toSubalgebraEndIdemSupportIdentityData_2.matrixInProof_587 :=
  MatrixInProof_2.smulEqMatrix fun _ => S.toSubalgebraEndIdemSupportIdentityData_2.mulIff_18.2 fun a ha b hb => S.updateMembership α a b (hb.trans_le ha)

theorem morGtIdentity_3 (β : K) : S.morGt β • S.toSubalgebraEndIdemSupportIdentityData_2.w₀ = S.toSubalgebraEndIdemSupportIdentityData_2.w₀ := MatrixInProof_2.smulEqMatrix (S.submonoidInProof_25 β).adjoinLeSubmodule

theorem morGtIdentity_9 {s : K} (hs : s ≠ 0) : S.mvPolynomialEqDet s • S.toSubalgebraEndIdemSupportIdentityData_2.w₀ = S.morGt s⁻¹ • S.toSubalgebraEndIdemSupportIdentityData_2.matrixInProof_587 := by
  have join : S.mvPolynomialEqDet 1 • S.toSubalgebraEndIdemSupportIdentityData_2.w₀ = S.morGt 1 • S.toSubalgebraEndIdemSupportIdentityData_2.matrixInProof_587 := funext S.join
  have hu := S.mulEqTor_3 1 (Units.mk0 s hs)
  have hvImpl := S.morGtEqTor 1 (Units.mk0 s hs)
  rw [one_mul, Units.val_mk0] at hu hvImpl
  rw [hu, hvImpl, mul_smul, mul_smul, mul_smul, mul_smul, SubalgebraEndIdemSupportIdentityData_2.torIdentity_5, SubalgebraEndIdemSupportIdentityData_2.torEqMatrix, join]

theorem morGtIdentity_6 {s : K} (hs : s ≠ 0) : S.morGt s • S.toSubalgebraEndIdemSupportIdentityData_2.matrixInProof_587 = S.mvPolynomialEqDet s⁻¹ • S.toSubalgebraEndIdemSupportIdentityData_2.w₀ := by
  rw [S.morGtIdentity_9 (inv_ne_zero hs), inv_inv]

theorem addIdentity_378 (α β : K) (w : MatrixInProof_2 M) : S.mvPolynomialEqDet α • S.mvPolynomialEqDet β • w = S.mvPolynomialEqDet (α + β) • w := by rw [addEqMul_49, mul_smul]

theorem morGtIdentity_15 (α β : K) (w : MatrixInProof_2 M) : S.morGt α • S.morGt β • w = S.morGt (α + β) • w := by rw [morGtIdentity_7, mul_smul]

theorem wIdentity_24 (w : MatrixInProof_2 M) : S.mvPolynomialEqDet 0 • w = w := by rw [mvPolynomialEqDet, S.signInl.oneIdentity_79, one_smul]

theorem morGtEqW (w : MatrixInProof_2 M) : S.morGt 0 • w = w := by rw [morGt, S.signInr.oneIdentity_79, one_smul]

theorem morGtIdentity_11 (t : K) (w : MatrixInProof_2 M) : addLeMax_2 S.mvPolynomialEqDet S.morGt t • w = S.mvPolynomialEqDet t • S.morGt (-t⁻¹) • S.mvPolynomialEqDet t • w := by
  rw [addLeMax_2, mul_smul, mul_smul]

theorem morGtEqMatrix {t : K} (ht : t ≠ 0) : addLeMax_2 S.mvPolynomialEqDet S.morGt t • S.toSubalgebraEndIdemSupportIdentityData_2.w₀ = S.toSubalgebraEndIdemSupportIdentityData_2.matrixInProof_587 := by
  rw [morGtIdentity_11, S.morGtIdentity_9 ht, morGtIdentity_15, neg_add_cancel, morGtEqW, matrixIdentity_542]

theorem morGtIdentity_18 {t : K} (ht : t ≠ 0) : addLeMax_2 S.mvPolynomialEqDet S.morGt t • S.toSubalgebraEndIdemSupportIdentityData_2.matrixInProof_587 = S.toSubalgebraEndIdemSupportIdentityData_2.w₀ := by
  rw [morGtIdentity_11, matrixIdentity_542, S.morGtIdentity_6 (neg_ne_zero.2 (inv_ne_zero ht)), addIdentity_378, inv_neg, inv_inv,
    add_neg_cancel, wIdentity_24]

theorem morGtIdentity_10 {t : K} (ht : t ≠ 0) (a : K) :
    addLeMax_2 S.mvPolynomialEqDet S.morGt t • S.mvPolynomialEqDet a • S.toSubalgebraEndIdemSupportIdentityData_2.w₀ = S.morGt (-a / t ^ 2) • S.toSubalgebraEndIdemSupportIdentityData_2.matrixInProof_587 := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [wIdentity_24, S.morGtEqMatrix ht, neg_zero, zero_div, morGtEqW]
  rw [morGtIdentity_11, addIdentity_378]
  rcases eq_or_ne (t + a) 0 with h₀ | h₀
  · rw [h₀, wIdentity_24, morGtIdentity_3, S.morGtIdentity_9 ht, show a = -t by linear_combination h₀]
    congr 2
    field_simp
  · have e : -t⁻¹ + (t + a)⁻¹ = -a / (t * (t + a)) := by field_simp; ring
    rw [S.morGtIdentity_9 h₀, morGtIdentity_15, e, S.morGtIdentity_6 (by           simp [*]), addIdentity_378, S.morGtIdentity_6 (by simp [*])]
    congr 2
    field_simp
    ring

theorem mulEqTor (t : Kˣ) :
    addLeMax_2 S.mvPolynomialEqDet S.morGt t * (addLeMax_2 S.mvPolynomialEqDet S.morGt 1)⁻¹ = S.toSubalgebraEndIdemSupportIdentityData_2.tor (fun i => -2 * i - 1) t := by
  have conj : addLeMax_2 S.mvPolynomialEqDet S.morGt t = (S.toSubalgebraEndIdemSupportIdentityData_2.tor id t)⁻¹ * addLeMax_2 S.mvPolynomialEqDet S.morGt 1 * S.toSubalgebraEndIdemSupportIdentityData_2.tor id t := by
    have hu := S.mulEqTor_3 1 t
    have hvImpl := S.morGtEqTor (-1) t
    rw [one_mul] at hu
    rw [neg_one_mul] at hvImpl
    rw [addLeMax_2, addLeMax_2, hu, hvImpl, inv_one]
    group
  rw [conj, mul_assoc _ (addLeMax_2 _ _ _), SubalgebraEndIdemSupportIdentityData_2.torIdentity_7 (S.morGtEqMatrix one_ne_zero) (S.morGtIdentity_18 one_ne_zero),
    ← mul_assoc, mul_inv_cancel_right, inv_mul_eq_iff_eq_mul, ← SubalgebraEndIdemSupportIdentityData_2.torIdentity_6]
  congr 1
  funext i
  simp only [id, Pi.add_apply]
  ring

theorem submonoidInProof_26 {n : M.toSubmoduleSystem.subalgebraEndˣ} (h₀ : n • S.toSubalgebraEndIdemSupportIdentityData_2.w₀ = S.toSubalgebraEndIdemSupportIdentityData_2.matrixInProof_587) (h₁ : n • S.toSubalgebraEndIdemSupportIdentityData_2.matrixInProof_587 = S.toSubalgebraEndIdemSupportIdentityData_2.w₀)
    (a : K) : S.toSubalgebraEndIdemSupportIdentityData_2.submonoidInProof_5 (n * S.mvPolynomialEqDet a * n⁻¹).1 := by
  have conj : ∀ i, S.π i = n.1 * S.π (-i - 1) * (n⁻¹).1 := fun i => by
    rw [SubalgebraEndIdemSupportIdentityData_2.mulIdentity_803 h₀ h₁, Units.mul_inv_cancel_right]
    simp
  intro i j hij
  have detEqFromCols : S.π (-i - 1) * S.u a * S.π (-j - 1) = S.π (-i - 1) * S.π (-j - 1) := by
    rcases hij.eq_or_lt with rfl | hlt
    · rw [S.signInl.wittVector_3, S.idem]
    · rw [S.updateMembership a _ _ (by omega), S.supportIdentity _ _ (by omega)]
  calc S.π i * (n * S.mvPolynomialEqDet a * n⁻¹).1 * S.π j = n.1 * (S.π (-i - 1) * S.u a * S.π (-j - 1)) * (n⁻¹).1 := by
        rw [conj i, conj j]
        simp only [Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]
        rfl
    _ = S.π i * S.π j := by
        rw [detEqFromCols, conj i, conj j]
        simp only [mul_assoc, Units.inv_mul_cancel_left]

theorem morGtIdentity_17 {t : K} (ht : t ≠ 0) (a : K) :
    addLeMax_2 S.mvPolynomialEqDet S.morGt t * S.mvPolynomialEqDet a = S.morGt (-a / t ^ 2) * addLeMax_2 S.mvPolynomialEqDet S.morGt t := by
  set n := addLeMax_2 S.mvPolynomialEqDet S.morGt t
  have h₀ : n • S.toSubalgebraEndIdemSupportIdentityData_2.w₀ = S.toSubalgebraEndIdemSupportIdentityData_2.matrixInProof_587 := S.morGtEqMatrix ht
  have fix : ((S.morGt (-a / t ^ 2))⁻¹ * (n * S.mvPolynomialEqDet a * n⁻¹)) • S.toSubalgebraEndIdemSupportIdentityData_2.matrixInProof_587 = S.toSubalgebraEndIdemSupportIdentityData_2.matrixInProof_587 := by
    rw [mul_smul, mul_smul, mul_smul, inv_smul_eq_iff.2 h₀.symm, S.morGtIdentity_10 ht, inv_smul_smul]
  have one : (S.morGt (-a / t ^ 2))⁻¹ * (n * S.mvPolynomialEqDet a * n⁻¹) = 1 := by
    refine Units.ext (SubalgebraEndIdemSupportIdentityData_2.submonoidInProof_5.cEqOne ((S.submonoidInProof_25 _).mul (S.submonoidInProof_26 h₀ (S.morGtIdentity_18 ht) a)) fun i => ?_)
    simpa only [Stab, MatrixInProof_2.mulIdentity_129, SubalgebraEndIdemSupportIdentityData_2.matrixInProof_587, neg_neg] using (congrFun fix (-i)).le
  rw [← mul_inv_eq_iff_eq_mul, eq_comm, ← inv_mul_eq_one, one]

theorem morGtIdentity_13 {t : K} (ht : t ≠ 0) (b : K) :
    addLeMax_2 S.mvPolynomialEqDet S.morGt t * S.morGt b = S.mvPolynomialEqDet (-(t ^ 2 * b)) * addLeMax_2 S.mvPolynomialEqDet S.morGt t := by
  have inv : addLeMax_2 S.mvPolynomialEqDet S.morGt (-t) = (addLeMax_2 S.mvPolynomialEqDet S.morGt t)⁻¹ := by
    simp only [addLeMax_2, mvPolynomialEqDet, morGt, inv_neg, SubalgebraEndSignDegStabData.unitsEq]
    group
  have h := S.morGtIdentity_17 (neg_ne_zero.2 ht) (-(t ^ 2 * b))
  rw [inv, show -(-(t ^ 2 * b)) / (-t) ^ 2 = b by field_simp, inv_mul_eq_iff_eq_mul] at h
  rw [h, ← mul_assoc, inv_mul_cancel_right]

theorem idealBound_2 : ∃ ρ : SpecialLinearGroup (Fin 2) K →* M.toSubmoduleSystem.subalgebraEndˣ, (∀ α, ρ (specialLinearGroup_3 α) = S.mvPolynomialEqDet α) ∧
    (∀ β, ρ (specialLinearGroup β) = S.morGt β) ∧ ∀ t : Kˣ, ρ (specialLinearGroup_2 t) = S.toSubalgebraEndIdemSupportIdentityData_2.tor (fun i => -2 * i - 1) t := by
  obtain ⟨ρ, hu, hvImpl⟩ := existsSpecialLinearGroup S.mvPolynomialEqDet S.morGt S.addEqMul_49 S.morGtIdentity_7 (fun _ => S.morGtIdentity_17) (fun _ => S.morGtIdentity_13)
    fun s hs t ht => by
      have h := S.toSubalgebraEndIdemSupportIdentityData_2.torIdentity_3 (fun i => -2 * i - 1) (Units.mk0 s hs) (Units.mk0 t ht)
      simpa only [← S.mulEqTor, Units.val_mul, Units.val_mk0] using h.symm
  refine ⟨ρ, hu, hvImpl, fun t => ?_⟩
  rw [← S.mulEqTor, ← ResidueGeometry.mulEqTor]
  simp only [addLeMax_2, map_mul, map_inv, hu, hvImpl]
end SubalgebraEndUZeroStabData
end ArithmeticProofFramework.ResidueGeometry
