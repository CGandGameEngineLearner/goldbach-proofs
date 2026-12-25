module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.SaturatedHull
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.FreeAlgebraLePow2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubInfBotEq

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction
namespace BinaryForms
namespace SubSatTheory
open SubmoduleSystem SubmoduleSystem.Sub
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {k k' : ℕ}

def lab (D : Data M k) (v : Fin k) (j : ℕ) : M.Sub Unit := (D.z v).step (D.R v - j)

theorem monotoneLab (D : Data M k) (v : Fin k) : Monotone (lab D v) :=
  fun _ _ h => (D.z v).anti (sub_le_sub_left (Nat.cast_le.2 h) _)

theorem arithmeticActionIff_2 {D : Data M k} {e : ℕ} {x : Fin e → M.W} :
    x ∈ (D.sections e).1 ↔ ∀ v, x ∈ (freeAlgebraLePow (D.g v) (lab D v) e).1 := FiniteMassSubmoduleSystem.iffIInfLeOfFinite

def dataInProof_4 (D : Data M k) (R : Fin k → ℕ) (h : ∀ v, IsIntegerStepWithin (D.z v) (R v)) : Data M k := { D with R := R, int := h }

theorem dIdentity_8 {D D' : Data M k} (hg : D'.g = D.g) (hz : D'.z = D.z) (hR : D'.R = D.R) : D' = D := by
  cases D
  cases D'
  congr

theorem existsMaxInt {N : FiniteMassSubmoduleSystem.{0} K} (D : Data M k) (D' : Data N k) :
    ∃ R : Fin k → ℕ, (∀ v, IsIntegerStepWithin (D.z v) (R v)) ∧ ∀ v, IsIntegerStepWithin (D'.z v) (R v) :=
  ⟨fun v => max (D.R v) (D'.R v), fun v => (D.int v).mono (le_max_left _ _),
    fun v => (D'.int v).mono (le_max_right _ _)⟩

theorem addIdentity_442 {D D' : Data M k} (hg : D'.g = D.g) (hz : D'.z = D.z) {v : Fin k} (hvImpl : D'.R v = D.R v + 1)
    (hw : ∀ w ≠ v, D'.R w = D.R w) (e : ℕ) :
    D'.sections (e + 1) = (D.sections e).map (linearMulMatrix (D.g v 0 0) (D.g v 0 1) e) := by
  have node : freeAlgebraLePow (D'.g v) (lab D' v) (e + 1) =
      (freeAlgebraLePow (D.g v) (lab D v) e).map (linearMulMatrix (D.g v 0 0) (D.g v 0 1) e) := by
    rw [hg]
    refine addIdentity_199 ?_ (fun j => ?_) e
    · simpa [lab, hz, hvImpl] using (D.int v).2.2
    · simp [lab, hz, hvImpl]
  have other : ∀ w ≠ v, (freeAlgebraLePow (D'.g w) (lab D' w) (e + 1)).comap (linearMulMatrix (D.g v 0 0) (D.g v 0 1) e) =
      freeAlgebraLePow (D.g w) (lab D w) e := fun w h => by
    have : lab D' w = lab D w := funext fun j => by rw [lab, lab, hz, hw w h]
    rw [hg, this, comapSubmoduleIdentity_41 (D.det w) (D.pairwise_point_ne h) (monotoneLab D w)]
  refine Sub.ext fun x => ⟨fun hx => ?_, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := node.le (arithmeticActionIff_2.1 hx v)
    refine ⟨y, arithmeticActionIff_2.2 fun w => ?_, rfl⟩
    rcases eq_or_ne w v with rfl | h
    exacts [hy, (other w h).le (arithmeticActionIff_2.1 hx w)]
  · rintro ⟨y, hy, rfl⟩
    refine arithmeticActionIff_2.2 fun w => ?_
    rcases eq_or_ne w v with rfl | h
    exacts [node.ge ⟨y, arithmeticActionIff_2.1 hy w, rfl⟩, (other w h).ge (arithmeticActionIff_2.1 hy w)]

variable [Infinite K]

theorem iffLeRfl {D : Data M k} {e : ℕ} {𝔟 : SaturatedFamily M} : D.saturatedHull e ≤ 𝔟 ↔ D.sections e ≤ 𝔟.b e :=
  ⟨fun h => (D.leRflMonotoneLe le_rfl).trans (h e), D.isSaturatedBound⟩

theorem eqOfForallGeIffEq {D : Data M k} {D' : Data M k'} {e : ℕ} (h : D'.sections e = D.sections e) : D'.saturatedHull e = D.saturatedHull e :=
  eq_of_forall_ge_iff fun 𝔟 => by rw [iffLeRfl, iffLeRfl, h]

private theorem stepIdentity_63 {D D' : Data M k} (hg : D'.g = D.g) (hz : D'.z = D.z) {v : Fin k}
    (hvImpl : D'.R v = D.R v + 1) (hw : ∀ w ≠ v, D'.R w = D.R w) (hR : D'.sumR = D.sumR + 1) (a : ℝ) :
    D'.saturatedFiltration.step a = D.saturatedFiltration.step a := by
  have row : (D.g v 0 0, D.g v 0 1) ≠ 0 := fun h => D.det v (by
    rw [Matrix.det_fin_two, (Prod.mk_eq_zero.1 h).1, (Prod.mk_eq_zero.1 h).2, zero_mul, zero_mul, sub_zero])
  change D'.saturatedHull (D'.sectionCoeffCountAt a) = D.saturatedHull (D.sectionCoeffCountAt a)
  obtain h | ⟨h, h'⟩ : D'.sectionCoeffCountAt a = D.sectionCoeffCountAt a + 1 ∨ D'.sectionCoeffCountAt a = 0 ∧ D.sectionCoeffCountAt a = 0 := by
    simp only [Data.sectionCoeffCountAt, hR]
    omega
  · refine eq_of_forall_ge_iff fun 𝔟 => ?_
    rw [h, iffLeRfl, iffLeRfl, addIdentity_442 hg hz hvImpl hw, comapSubmoduleIff, 𝔟.sat _ _ _ row]
  · rw [h, h']
    exact eqOfForallGeIffEq (Sub.sIdentity_2 _ _)

private theorem stepIdentity_73 {D' : Data M k} (a : ℝ) (n : ℕ) : ∀ D : Data M k, D'.g = D.g → D'.z = D.z →
    D.R ≤ D'.R → D'.sumR = D.sumR + n → D'.saturatedFiltration.step a = D.saturatedFiltration.step a := by
  induction n with
  | zero =>
    intro D hg hz le hR
    have eq : D'.R = D.R := funext fun v =>
      ((Finset.sum_eq_sum_iff_of_le (s := Finset.univ) fun w _ => le w).1 (Eq.symm hR) v (Finset.mem_univ v)).symm
    rw [dIdentity_8 hg hz eq]
  | succ n ih =>
    intro D hg hz le hR
    obtain ⟨v, -, hvImpl⟩ := Finset.exists_lt_of_sum_lt (show ∑ v, D.R v < ∑ v, D'.R v from
      (Nat.lt_add_of_pos_right n.succ_pos).trans_eq hR.symm)
    have up : D.R ≤ D.R + Pi.single v 1 := le_self_add
    let D₁ := dataInProof_4 D _ fun w => (D.int w).mono (up w)
    have sum : D₁.sumR = D.sumR + 1 := by simp [D₁, dataInProof_4, Data.sumR, Finset.sum_add_distrib]
    refine (ih D₁ hg hz (fun w => ?_) (by omega)).trans (stepIdentity_63 (D := D) (D' := D₁) rfl rfl (v := v)
      (by simp [D₁, dataInProof_4]) (fun w h => by simp [D₁, dataInProof_4, h]) sum a)
    rcases eq_or_ne w v with rfl | h
    · simpa [D₁, dataInProof_4] using hvImpl
    · simpa [D₁, dataInProof_4, h] using le w

theorem dataEqStep (D : Data M k) (R : Fin k → ℕ) (h : ∀ v, IsIntegerStepWithin (D.z v) (R v)) (a : ℝ) :
    (dataInProof_4 D R h).saturatedFiltration.step a = D.saturatedFiltration.step a := by
  have up : ∀ {D D' : Data M k}, D'.g = D.g → D'.z = D.z → D.R ≤ D'.R → D'.saturatedFiltration.step a = D.saturatedFiltration.step a :=
    fun hg hz le => stepIdentity_73 a _ _ hg hz le (Nat.add_sub_cancel' (Finset.sum_le_sum fun v _ => le v)).symm
  have int : ∀ v, IsIntegerStepWithin (D.z v) ((D.R ⊔ R) v) := fun v => (D.int v).mono le_sup_left
  exact (up (D' := dataInProof_4 D _ int) (D := dataInProof_4 D R h) rfl rfl le_sup_right).symm.trans (up rfl rfl le_sup_left)

theorem dataIdentity_2 (D : Data M k) (R : Fin k → ℕ) (h : ∀ v, IsIntegerStepWithin (D.z v) (R v)) (p : K × K) :
    (dataInProof_4 D R h).saturatedFiltration.fiber p = D.saturatedFiltration.fiber p :=
  L2Filtration.ext (funext fun a => congrArg (SaturatedFamily.fiber · p) (dataEqStep D R h a))

end SubSatTheory
end BinaryForms
end ArithmeticProofFramework
