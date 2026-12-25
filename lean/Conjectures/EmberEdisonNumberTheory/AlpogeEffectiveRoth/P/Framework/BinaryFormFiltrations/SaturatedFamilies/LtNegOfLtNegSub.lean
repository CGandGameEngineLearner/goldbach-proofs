module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.PullEqMul
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.AnalyticAtIdentity

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 SubmoduleSystem SubmoduleSystem.Sub
namespace BinaryForms.IntSubTheory
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

def mulEqDiagonal (z : M.F) (m : ℤ) : M.Sub Unit := z.step m

theorem antitoneInProof_2 (z : M.F) : Antitone (mulEqDiagonal z) := fun _ _ h => z.anti (Int.cast_le.2 h)

theorem stepIdentity_25 (z : M.F) {a : ℝ} {m : ℤ} (h : a = m) : z.step a = mulEqDiagonal z m := by rw [h, mulEqDiagonal]

theorem topIdentity_8 {z : M.F} {R : ℕ} (h : IsIntegerStepWithin z R) {m : ℤ} (hm : m ≤ -R) : mulEqDiagonal z m = ⊤ :=
  top_le_iff.1 (h.2.1.ge.trans (z.anti (by exact_mod_cast hm)))

theorem botIdentity_6 {z : M.F} {R : ℕ} (h : IsIntegerStepWithin z R) {m : ℤ} (hm : (R : ℤ) < m) : mulEqDiagonal z m = ⊥ :=
  le_bot_iff.1 ((z.anti (by exact_mod_cast hm)).trans h.2.2.le)

variable (c : TopIntSmulSubData M)

def swap : TopIntSmulSubData M := ⟨c.z', c.z, c.R, (boxMidIdentityEq _ _).trans c.topInProof, c.isIntegralIff⟩

def traceLeCard (m : ℤ) : M.toSubmoduleSystem.subalgebraEnd := c.iccIff.choose m

def degreeOfEqMinpoly (m : ℤ) : M.W →ₗ[K] M.W := (traceLeCard c m).1

theorem linearMapCongrFunEq (m : ℤ) (w : M.W) : (traceLeCard c m).1 w = degreeOfEqMinpoly c m w := rfl

theorem linearMapCongrFunEq_2 (m : ℤ) (w : M.W) : degreeOfEqMinpoly c m (degreeOfEqMinpoly c m w) = degreeOfEqMinpoly c m w :=
  LinearMap.congr_fun (congrArg Subtype.val (c.iccIff.choose_spec.1 m)) w

theorem valueEqZero_144 {l m : ℤ} (h : l ≠ m) (w : M.W) : degreeOfEqMinpoly c l (degreeOfEqMinpoly c m w) = 0 :=
  LinearMap.congr_fun (congrArg Subtype.val (c.iccIff.choose_spec.2.1 l m h)) w

theorem iccEqW (w : M.W) : ∑ m ∈ Finset.Icc (-(c.R : ℤ)) c.R, degreeOfEqMinpoly c m w = w := by
  have h := LinearMap.congr_fun (congrArg Subtype.val c.iccIff.choose_spec.2.2.1) w
  rw [AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply] at h
  exact h

private theorem stepMembership_6 (m : ℤ) (w : M.W) : degreeOfEqMinpoly c m w ∈ (c.z.step m ⊓ c.z'.step (-m)).analyticAtIdentity := by
  rw [← c.iccIff.choose_spec.2.2.2.1 m]
  exact iffSubalgebraEndIff.2 ⟨w, wMemSub w, rfl⟩

theorem stepMembershipMem (m : ℤ) (w : M.W) : degreeOfEqMinpoly c m w ∈ (mulEqDiagonal c.z m).analyticAtIdentity := (stepMembership_6 c m w).1

theorem stepIdentityCastNegMem (m : ℤ) (w : M.W) : degreeOfEqMinpoly c m w ∈ (mulEqDiagonal c.z' (-m)).analyticAtIdentity := by
  rw [← stepIdentity_25 _ (Int.cast_neg m).symm]
  exact (stepMembership_6 c m w).2

private theorem subBound_34 {l m : ℤ} (h : l ≠ m) :
    Sub.subInProof_3 (c.iccIff.choose m) (⊤ : M.Sub Unit) ≤ Sub.subInProof_18 (traceLeCard c l) ⊥ := uLeV fun _ hw => by
  obtain ⟨v, -, rfl⟩ := iffSubalgebraEndIff.1 hw
  exact iffIffSub_5.2 (subIff_11.2 (valueEqZero_144 c h v))

variable {c} {m : ℤ} {w : M.W}

theorem iffSubIccIff : w ∈ (mulEqDiagonal c.z m).analyticAtIdentity ↔ ∀ l < m, degreeOfEqMinpoly c l w = 0 := by
  constructor
  · intro hw l hl
    have : mulEqDiagonal c.z m ≤ Sub.subInProof_18 (traceLeCard c l) ⊥ :=
      (c.iccIff.choose_spec.2.2.2.2.1 m).trans_le (iSup₂_le fun i hi => subBound_34 c (hl.trans_le hi).ne)
    exact subIff_11.1 (iffIffSub_5.1 (hALe this hw))
  · intro h
    rw [← iccEqW c w]
    refine Submodule.sum_mem _ fun l _ => (lt_or_ge l m).elim (fun hl => ?_) fun hl => ?_
    · rw [h l hl]; exact Submodule.zero_mem _
    · exact hALe (antitoneInProof_2 _ hl) (stepMembershipMem c l w)

theorem iffSubStepIdentity : w ∈ (mulEqDiagonal c.z' (-m)).analyticAtIdentity ↔ ∀ l > m, degreeOfEqMinpoly c l w = 0 := by
  constructor
  · intro hw l hl
    have : mulEqDiagonal c.z' (-m) ≤ Sub.subInProof_18 (traceLeCard c l) ⊥ :=
      (stepIdentity_25 _ (Int.cast_neg m).symm).symm.trans_le <|
        (c.iccIff.choose_spec.2.2.2.2.2.1 m).trans_le (iSup₂_le fun i hi => subBound_34 c (hi.trans_lt hl).ne')
    exact subIff_11.1 (iffIffSub_5.1 (hALe this hw))
  · intro h
    rw [← iccEqW c w]
    refine Submodule.sum_mem _ fun l _ => (lt_or_ge m l).elim (fun hl => ?_) fun hl => ?_
    · rw [h l hl]; exact Submodule.zero_mem _
    · exact hALe (antitoneInProof_2 _ (neg_le_neg hl)) (stepIdentityCastNegMem c l w)

theorem wIdentity_36 {w' : M.W} (h : ∀ l, -(c.R : ℤ) ≤ l → l ≤ c.R → degreeOfEqMinpoly c l w = degreeOfEqMinpoly c l w') : w = w' := by
  rw [← iccEqW c w, ← iccEqW c w']
  exact Finset.sum_congr rfl fun l hl => h l (Finset.mem_Icc.1 hl).1 (Finset.mem_Icc.1 hl).2

theorem valueEqZero_281 (h : (c.R : ℤ) < m) (w : M.W) : degreeOfEqMinpoly c m w = 0 := by
  simpa only [botIdentity_6 c.int h, subIff_11] using stepMembershipMem c m w

theorem valueEqZero_175 (h : m < -(c.R : ℤ)) (w : M.W) : degreeOfEqMinpoly c m w = 0 := by
  simpa only [botIdentity_6 c.isIntegralIff (lt_neg_of_lt_neg h), subIff_11] using stepIdentityCastNegMem c m w

theorem valueEqZero_134 (h : w ∈ (mulEqDiagonal c.z (m + 1)).analyticAtIdentity) (h' : w ∈ (mulEqDiagonal c.z' (-m)).analyticAtIdentity) : w = 0 :=
  wIdentity_36 fun l _ _ => by
    rw [map_zero]
    exact (lt_or_ge m l).elim (iffSubStepIdentity.1 h' l) fun hl => iffSubIccIff.1 h l (by omega)

theorem subMemAdd (h : w ∈ (mulEqDiagonal c.z m).analyticAtIdentity) : w - degreeOfEqMinpoly c m w ∈ (mulEqDiagonal c.z (m + 1)).analyticAtIdentity :=
  iffSubIccIff.2 fun l hl => by
    rcases eq_or_ne l m with rfl | hNeInProof
    · rw [map_sub, linearMapCongrFunEq_2, sub_self]
    · rw [map_sub, valueEqZero_144 c hNeInProof, iffSubIccIff.1 h l (by omega), sub_self]

theorem subMembership_12 (h : w ∈ (mulEqDiagonal c.z' (-m)).analyticAtIdentity) : w - degreeOfEqMinpoly c m w ∈ (mulEqDiagonal c.z' (-(m - 1))).analyticAtIdentity :=
  iffSubStepIdentity.2 fun l hl => by
    rcases eq_or_ne l m with rfl | hNeInProof
    · rw [map_sub, linearMapCongrFunEq_2, sub_self]
    · rw [map_sub, valueEqZero_144 c hNeInProof, iffSubStepIdentity.1 h l (by omega), sub_self]

theorem wIdentity_6 (h : w ∈ (mulEqDiagonal c.z m).analyticAtIdentity) (h' : w ∈ (mulEqDiagonal c.z' (-m)).analyticAtIdentity) : degreeOfEqMinpoly c m w = w :=
  (sub_eq_zero.1 (valueEqZero_134 (subMemAdd h) (Submodule.sub_mem _ h' (stepIdentityCastNegMem c m w)))).symm

theorem swapIff {S : M.Sub Unit} : L2Filtration.PairingsCancelAt (swap c).z (swap c).z' S ↔ L2Filtration.PairingsCancelAt c.z c.z' S := by
  rw [L2Filtration.PairingsCancelAt, L2Filtration.PairingsCancelAt, add_comm]; rfl

theorem addIdentity_96 (c : TopIntSmulSubData M) (S : M.Sub Unit) :
    c.subInProof_27 Unit S = ⨆ m : ℤ, ((S ⊓ mulEqDiagonal c.z m) ⊔ mulEqDiagonal c.z (m + 1)) ⊓ mulEqDiagonal c.z' (-m) := by
  have one : ∀ U : M.Sub Unit, (piSubspace fun _ : Unit => U) = U := fun U =>
    Sub.ext fun x => (iffEquivIdentity _ x).trans ⟨fun h => h (), fun h _ => h⟩
  simp only [TopIntSmulSubData.subInProof_27, one, mulEqDiagonal, Int.cast_add, Int.cast_one, Int.cast_neg]

theorem addIdentityLeISupMem {S : M.Sub Unit} (h : w ∈ S.analyticAtIdentity) (h' : w ∈ (mulEqDiagonal c.z m).analyticAtIdentity) : degreeOfEqMinpoly c m w ∈ (c.subInProof_27 Unit S).analyticAtIdentity := by
  rw [addIdentity_96]
  refine hALe (le_iSup (fun m => ((S ⊓ mulEqDiagonal c.z m) ⊔ mulEqDiagonal c.z (m + 1)) ⊓ mulEqDiagonal c.z' (-m)) m)
    (iffIffAddIff.2 ⟨subIff_16.2 ⟨w, iffIffAddIff.2 ⟨h, h'⟩, ?_⟩, stepIdentityCastNegMem c m w⟩)
  rw [← neg_sub]
  exact Submodule.neg_mem _ (subMemAdd h')

end BinaryForms.IntSubTheory
end ArithmeticProofFramework
