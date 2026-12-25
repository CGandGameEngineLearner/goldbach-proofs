module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.IteratedPreimage
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.MapPosPart
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.DerivationIntermediateFieldCondition

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
open BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (e : BinaryForms.TopIntSmulSubData M) {S T : M.Sub Unit}

def mulMemLinearMap (e : BinaryForms.TopIntSmulSubData M) : Finset ℤ := Finset.Icc (-(e.R : ℤ)) e.R

private theorem submoduleSystemLeT (u : M.toSubmoduleSystem.subalgebraEnd) (s : Finset ℤ) {A : ℤ → M.Sub Unit}
    (h : ∀ m ∈ s, (A m).subInProof_3 u ≤ T) : SubmoduleSystem.Sub.subInProof_3 u (s.sup A) ≤ T := by
  refine Finset.sup_induction (p := fun S : M.Sub Unit => S.subInProof_3 u ≤ T) ?_ (fun a ha b hb => ?_) h
  · rintro _ ⟨x, hx, rfl⟩
    rw [show x = 0 from hx, map_zero]
    exact T.1.zero_mem
  · exact (Submodule.map_sup _ _ _).trans_le (sup_le ha hb)

private theorem tEqPolynomial : ∃ π : ℤ → M.toSubmoduleSystem.subalgebraEnd,
    (∀ m (S : M.Sub Unit), S ⊓ iteratedPreimage e m ≤ S.subInProof_3 (π m)) ∧
    (∀ m (S : M.Sub Unit), S.subInProof_3 (π m) ≤ iteratedPreimage e m) ∧
    (∀ m (S : M.Sub Unit), S ≤ iteratedPreimage e m → S.subInProof_3 (π m) ≤ S) ∧
    (∀ m m' (S : M.Sub Unit), m ≠ m' → S ≤ iteratedPreimage e m' → S.subInProof_3 (π m) ≤ ⊥) ∧
    (∀ S : M.Sub Unit, S ≤ (mulMemLinearMap e).sup fun m => S.subInProof_3 (π m)) ∧
    ∀ S : M.Sub Unit, L2Filtration.PairingsCancelAt e.z e.z' S ↔ ∀ m, S.subInProof_3 (π m) ≤ S := by
  obtain ⟨π, idem, supportIdentity, sum, im, -, -, comapBound⟩ := e.iccIff
  have fix : ∀ m, ∀ x ∈ (iteratedPreimage e m).1, (fun i => (π m).1 (x i)) = x := fun m x hx => by
    rw [iteratedPreimage, ← im] at hx
    obtain ⟨y, -, rfl⟩ := SubmoduleSystem.Sub.iffIffSub.1 hx
    exact funext fun i => LinearMap.congr_fun (congrArg Subtype.val (idem m)) (y i)
  refine ⟨π, fun m S x hx => ⟨x, hx.1, fix m x hx.2⟩, fun m S => ?_, fun m S h y hy => ?_,
    fun m m' S ne h y hy => ?_, fun S x hx => ?_, comapBound⟩
  · rw [iteratedPreimage, ← im]
    exact SubmoduleSystem.Sub.monotoneLLe _ le_top
  · obtain ⟨x, hx, rfl⟩ := SubmoduleSystem.Sub.iffIffSub.1 hy
    rwa [fix m x (h hx)]
  · obtain ⟨x, hx, rfl⟩ := SubmoduleSystem.Sub.iffIffSub.1 hy
    rw [← fix m' x (h hx)]
    exact funext fun i => LinearMap.congr_fun (congrArg Subtype.val (supportIdentity m m' ne)) (x i)
  · have : x = ∑ m ∈ mulMemLinearMap e, fun i => (π m).1 (x i) := funext fun i => by
      have := LinearMap.congr_fun (congrArg Subtype.val sum) (x i)
      simpa [mulMemLinearMap] using this.symm
    rw [this]
    exact Submodule.sum_mem _ fun m hm => (Finset.le_sup (f := fun m => S.subInProof_3 (π m)) hm :) ⟨x, hx, rfl⟩

variable {e}
theorem sEqSup (hS : L2Filtration.PairingsCancelAt e.z e.z' S) : S = (mulMemLinearMap e).sup fun m => S ⊓ iteratedPreimage e m := by
  obtain ⟨π, -, im, -, -, sum, comapBound⟩ := tEqPolynomial e
  refine le_antisymm ((sum S).trans (Finset.sup_mono_fun fun m _ => le_inf ((comapBound S).1 hS m) (im m S))) ?_
  exact Finset.sup_le fun m _ => inf_le_left

section ClsPrimesCondition
variable (s : Finset ℤ) {A : ℤ → M.Sub Unit} (hA : ∀ m, A m ≤ iteratedPreimage e m)
include hA
theorem supEqBot (m : ℤ) : s.sup A ⊓ iteratedPreimage e m = if m ∈ s then A m else ⊥ := by
  obtain ⟨π, le, -, fix, supportIdentity, -, -⟩ := tEqPolynomial e
  refine le_antisymm ((le m _).trans (submoduleSystemLeT _ s fun m' hm' => ?_)) ?_
  · rcases eq_or_ne m m' with rfl | ne
    · rw [ite_eq_left hm']
      exact fix m _ (hA m)
    · exact (supportIdentity m m' _ ne (hA m')).trans bot_le
  · split_ifs with hm
    exacts [le_inf (Finset.le_sup hm) (hA m), bot_le]

theorem fixSupportIdentity (m : ℤ) : L2Filtration.PairingsCancelAt e.z e.z' (A m) := by
  obtain ⟨π, -, -, fix, supportIdentity, -, comapBound⟩ := tEqPolynomial e
  refine (comapBound _).2 fun m' => ?_
  rcases eq_or_ne m' m with rfl | ne
  exacts [fix _ _ (hA _), (supportIdentity m' m _ ne (hA m)).trans bot_le]

theorem supInProof_2 : L2Filtration.PairingsCancelAt e.z e.z' (s.sup A) :=
  e.topInProof.supInProof s fun m _ => fixSupportIdentity hA m

theorem supEqSum : val (s.sup A) = ∑ m ∈ s, val (A m) := by
  induction s using Finset.induction_on with
  | empty => exact CompleteRankLattice.val_bot
  | insert m s hm ih =>
    have h := RealValuedLattice.val_sup_add_val_inf (A m) (s.sup A)
    have finSuccEquivGtScalarColumnImage : A m ⊓ s.sup A = ⊥ := by
      have := supEqBot s hA m
      rw [ite_eq_right hm] at this
      rw [← le_bot_iff, inf_comm, ← this]
      exact inf_le_inf_left _ (hA m)
    rw [finSuccEquivGtScalarColumnImage, CompleteRankLattice.val_bot, add_zero] at h
    rw [Finset.sup_insert, Finset.sum_insert hm, h, ih]
end ClsPrimesCondition

theorem supEqTop (e : BinaryForms.TopIntSmulSubData M) : (mulMemLinearMap e).sup (iteratedPreimage e) = ⊤ := by
  simpa using (sEqSup e.topInProof.mapInProof).symm

theorem iteratedPreimageEqBot {m : ℤ} (hm : m ∉ mulMemLinearMap e) : iteratedPreimage e m = ⊥ := by
  have := supEqBot (mulMemLinearMap e) (fun _ => le_rfl : ∀ m, iteratedPreimage e m ≤ iteratedPreimage e m) m
  rwa [supEqTop, top_inf_eq, ite_eq_right hm] at this

theorem iteratedPreimageIdentity (hS : L2Filtration.PairingsCancelAt e.z e.z' S) : val S = ∑ m ∈ mulMemLinearMap e, val (S ⊓ iteratedPreimage e m) := by
  rw [← supEqSum _ fun m => inf_le_right, ← sEqSup hS]

theorem sEqT (hS : L2Filtration.PairingsCancelAt e.z e.z' S) (hT : L2Filtration.PairingsCancelAt e.z e.z' T)
    (h : ∀ m ∈ mulMemLinearMap e, S ⊓ iteratedPreimage e m = T ⊓ iteratedPreimage e m) : S = T := by
  rw [sEqSup hS, sEqSup hT]
  exact Finset.sup_congr rfl h

def sumMemSubmodule_2 (e : BinaryForms.TopIntSmulSubData M) (m : ℤ) : M.Sub Unit := ((mulMemLinearMap e).erase m).sup (iteratedPreimage e)

theorem iteratedPreimageEqBot_2 (e : BinaryForms.TopIntSmulSubData M) (m : ℤ) : iteratedPreimage e m ⊓ sumMemSubmodule_2 e m = ⊥ := by
  rw [inf_comm, sumMemSubmodule_2, supEqBot _ (fun _ => le_rfl), ite_eq_right (Finset.notMem_erase m _)]

theorem sEqIteratedPreimage (hS : L2Filtration.PairingsCancelAt e.z e.z' S) (m : ℤ) : S = (S ⊓ iteratedPreimage e m) ⊔ (S ⊓ sumMemSubmodule_2 e m) := by
  refine le_antisymm ((sEqSup hS).trans_le (Finset.sup_le fun m' hm' => ?_)) (sup_le inf_le_left inf_le_left)
  rcases eq_or_ne m' m with rfl | ne
  · exact le_sup_left
  · exact le_sup_of_le_right (inf_le_inf_left _ (Finset.le_sup (Finset.mem_erase.2 ⟨ne, hm'⟩)))

theorem iteratedPreimage_3 {n n' : M.F} (h : L2Filtration.IsOpposite n n') (hz : L2Filtration.PairingsCancelOnSteps n n' e.z) (hz' : L2Filtration.PairingsCancelOnSteps n n' e.z') (m : ℤ) :
    L2Filtration.PairingsCancelAt n n' (iteratedPreimage e m) := (h.unfoldMatrixNonpos (hz _) (hz' _)).2

theorem iteratedPreimageHz {n n' : M.F} (h : L2Filtration.IsOpposite n n') (hz : L2Filtration.PairingsCancelOnSteps n n' e.z) (hz' : L2Filtration.PairingsCancelOnSteps n n' e.z') (m : ℤ) :
    L2Filtration.PairingsCancelAt n n' (sumMemSubmodule_2 e m) := h.supInProof _ fun m' _ => iteratedPreimage_3 h hz hz' m'

theorem matrixIdentity_189 (hS : L2Filtration.PairingsCancelAt e.z e.z' S) {x : M.F} (hx : L2Filtration.PairingsCancelOnSteps e.z e.z' x) :
    conePairing (L2Filtration.ofLatticeElement S) x = ∑ m ∈ mulMemLinearMap e, conePairing (L2Filtration.ofLatticeElement (S ⊓ iteratedPreimage e m)) x := by
  simp only [L2Filtration.stepIdentity_3]
  rw [← integral_finsetSum _ fun m _ => L2Filtration.integrableGtStep _ x]
  congr 1
  ext a
  rw [iteratedPreimageIdentity (e.topInProof.unfoldMatrixNonpos hS (hx a)).2, iteratedPreimageIdentity hS, Finset.sum_sub_distrib]
  simp only [inf_right_comm S]
  split_ifs <;> simp

theorem matrixIdentity_393 {x y : M.F} (h : ∀ a, x.step a ⊓ S = y.step a ⊓ S) : conePairing (L2Filtration.ofLatticeElement S) x = conePairing (L2Filtration.ofLatticeElement S) y := by
  simp only [L2Filtration.stepIdentity_3, inf_comm S, h]

end ArithmeticProofFramework.ResidueGeometry
