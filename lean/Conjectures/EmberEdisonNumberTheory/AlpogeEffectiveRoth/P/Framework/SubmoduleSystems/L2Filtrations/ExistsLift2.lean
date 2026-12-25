module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.AlgebraMapIdentity
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.IsGLBPairIsLUBPair
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.SupLeIndEq

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 SubmoduleSystem SubmoduleSystem.Sub
namespace BinaryForms.OnePointHzTheory
variable {K : Type} [Field K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

theorem smulIdentity_9 (c : TopIntSmulSubData M) (a b : ℕ) : ((c.smul a).smul b).z = (c.smul (b * a)).z := by
  rw [smulIdentity_3, smulIdentity_3, smulIdentity_3, ← mul_smul, Nat.cast_mul]
theorem smulIdentity_5 (c : TopIntSmulSubData M) (a b : ℕ) : ((c.smul a).smul b).z' = (c.smul (b * a)).z' := by
  rw [smulIdentity_2, smulIdentity_2, smulIdentity_2, ← mul_smul, Nat.cast_mul]

def subInProof_82 (Λ : Frobenius K) (f : ℕ) (s : OnePoint K) (c : TopIntSmulSubData M) (𝔟 : SaturatedFamily M) : M.Sub Unit :=
  𝔟.subInProof_12 (toZeroMatrix (Λ.down f s)) c

theorem hzEq {f : ℕ} {s : OnePoint K} {c c' : TopIntSmulSubData M} (𝔟 : SaturatedFamily M) (hz : c'.z = c.z) (hz' : c'.z' = c.z') :
    subInProof_82 Λ f s c' 𝔟 = subInProof_82 Λ f s c 𝔟 := oneSmulHzEq (matrixNeZero_3 _) 𝔟 hz hz'

theorem smulIdentity_15 (f : ℕ) (s : OnePoint K) (c : TopIntSmulSubData M) (𝔟 : SaturatedFamily M) :
    subInProof_82 Λ f s (c.smul (Λ.q ^ 0)) 𝔟 = subInProof_82 Λ f s c 𝔟 :=
  hzEq 𝔟 (by simp [smulIdentity_3]) (by simp [smulIdentity_2])

theorem smulIdentity_17 (f : ℕ) (s : OnePoint K) (c : TopIntSmulSubData M) (𝔟 : SaturatedFamily M) :
    subInProof_82 Λ (f + 1) s (c.smul Λ.q) (𝔟.pull Λ) = subInProof_82 Λ f s c 𝔟 := by
  rw [subInProof_82, SaturatedFamily.pullIdentity_4, Λ.addIdentity_84, subInProof_82]

variable [Infinite K]

theorem exists_liftImpl (f k : ℕ) (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree) : ∃ limInProof_3 h', submonoidEnd_2.gen Λ (f + k) limInProof_3 h' = submonoidEnd_2.gen Λ f 𝔟 h ∧
    ∀ s c, subInProof_82 Λ (f + k) s (c.smul (Λ.q ^ k)) limInProof_3 = subInProof_82 Λ f s c 𝔟 := by
  induction k with
  | zero => exact ⟨𝔟, h, rfl, fun s c => smulIdentity_15 f s c 𝔟⟩
  | succ k ih =>
    obtain ⟨limInProof_3, h', e, e'⟩ := ih
    rw [← Nat.add_assoc]
    refine ⟨limInProof_3.pull Λ, (limInProof_3.pullIdentity_2 Λ).2.1.2 h', by rw [submonoidEnd_2.subfieldEqAlgebraMap _ h', e], fun s c => ?_⟩
    rw [← e', ← smulIdentity_17 (f + k) s]
    exact hzEq _ (by rw [smulIdentity_9, pow_succ']) (by rw [smulIdentity_5, pow_succ'])

def aevalEqZero_3 (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) (j : ℕ) : Set (submonoidEnd_2 Λ M) := {x | ∃ i 𝔟 h, x = submonoidEnd_2.gen Λ (j + i) 𝔟 h}

theorem xMembership_9 (j : ℕ) (x : submonoidEnd_2 Λ M) : x ∈ RealValuedLattice.isAlgClosedIsLocalRing (aevalEqZero_3 Λ M j) := fun ε hε => by
  obtain ⟨f, 𝔟, h, isOpenMemTarget⟩ := x.2 _ (half_pos hε)
  obtain ⟨limInProof_3, h', e, -⟩ := exists_liftImpl (Λ := Λ) f j 𝔟 h
  rw [Nat.add_comm] at e
  exact ⟨submonoidEnd_2.gen Λ f 𝔟 h, ⟨f, limInProof_3, h', e.symm⟩,
    ((submonoidEnd_2.iffSubBoundMonotone x (submonoidEnd_2.gen Λ f 𝔟 h) _).2 isOpenMemTarget).trans_lt (half_lt_self hε)⟩

private theorem relBound_68 (f : ℕ) (s : OnePoint K) (c : TopIntSmulSubData M) {𝔟 limInProof_3 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) (h' : limInProof_3.HasFiniteDegree) :
    RealValuedLattice.rel (subInProof_82 Λ f s c 𝔟) (subInProof_82 Λ f s c limInProof_3) ≤ RealValuedLattice.rel (submonoidEnd_2.gen Λ f 𝔟 h) (submonoidEnd_2.gen Λ f limInProof_3 h') := by
  have le : subInProof_82 Λ f s c (𝔟.degreeOfLeN limInProof_3) ≤ subInProof_82 Λ f s c 𝔟 ⊓ subInProof_82 Λ f s c limInProof_3 :=
    le_inf (SaturatedFamily.iSupMonoInfLeInfRightLe c (SaturatedFamily.iffIffConst.2 fun _ => inf_le_left)) (SaturatedFamily.iSupMonoInfLeInfRightLe c (SaturatedFamily.iffIffConst.2 fun _ => inf_le_right))
  have := FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe le
  rw [subInProof_82, SaturatedFamily.swapIdentityEq (matrixNeZero_3 _)] at this
  rw [RealValuedLattice.rel, RealValuedLattice.rel, ← submonoidEnd_2.genIdentity_2, submonoidEnd_2.genIdentity_7, submonoidEnd_2.genIdentity_7, FiniteMassSubmoduleSystem.subCardEq, FiniteMassSubmoduleSystem.subCardEq]
  rw [subInProof_82, SaturatedFamily.swapIdentityEq (matrixNeZero_3 _), ← subInProof_82]
  linarith

structure OnePointSubmonoidEndSubGenData (j : ℕ) (s : OnePoint K) (c : TopIntSmulSubData M) (F : submonoidEnd_2 Λ M →o M.Sub Unit) : Prop where
  val : ∀ x, val (F x) = val x
  gen : ∀ i 𝔟 h, F (submonoidEnd_2.gen Λ (j + i) 𝔟 h) = subInProof_82 Λ (j + i) s (c.smul (Λ.q ^ i)) 𝔟

theorem existsSubmonoidEndSub (j : ℕ) (s : OnePoint K) (c : TopIntSmulSubData M) : ∃ F : submonoidEnd_2 Λ M →o M.Sub Unit, OnePointSubmonoidEndSubGenData j s c F := by
  let P : submonoidEnd_2 Λ M → M.Sub Unit → Prop := fun x S =>
    ∃ i 𝔟 h, x = submonoidEnd_2.gen Λ (j + i) 𝔟 h ∧ S = subInProof_82 Λ (j + i) s (c.smul (Λ.q ^ i)) 𝔟
  have lift : ∀ {i 𝔟 h} (k : ℕ), ∃ limInProof_3 h', submonoidEnd_2.gen Λ (j + i) 𝔟 h = submonoidEnd_2.gen Λ (j + (i + k)) limInProof_3 h' ∧
      subInProof_82 Λ (j + i) s (c.smul (Λ.q ^ i)) 𝔟 = subInProof_82 Λ (j + (i + k)) s (c.smul (Λ.q ^ (i + k))) limInProof_3 := by
    intro i 𝔟 h k
    obtain ⟨limInProof_3, h', e, e'⟩ := exists_liftImpl (Λ := Λ) (j + i) k 𝔟 h
    refine ⟨limInProof_3, h', by rw [← e, Nat.add_assoc], ?_⟩
    rw [← e', Nat.add_assoc]
    exact hzEq _ (by rw [smulIdentity_9, pow_add, mul_comm]) (by rw [smulIdentity_5, pow_add, mul_comm])
  refine (RealValuedLattice.existsShortDense (P := P) ?_ ?_ ?_).imp fun F hF =>
    ⟨hF.2, fun i 𝔟 h => hF.1 _ _ ⟨i, 𝔟, h, rfl, rfl⟩⟩
  · rintro _ _ _ _ ⟨i, 𝔟, h, rfl, rfl⟩ ⟨k, limInProof_3, h', rfl, rfl⟩
    obtain ⟨𝔠, _, e₁, e₂⟩ := lift (i := i) (h := h) k
    obtain ⟨hLift_8, _, e₁', e₂'⟩ := lift (i := k) (h := h') i
    rw [e₁, e₂, e₁', e₂', Nat.add_comm k i]
    exact relBound_68 _ _ _ _ _
  · intro x ε hε
    obtain ⟨_, ⟨i, 𝔟, h, rfl⟩, isOpenMemTarget⟩ := xMembership_9 j x ε hε
    exact ⟨_, ⟨_, i, 𝔟, h, rfl, rfl⟩, isOpenMemTarget⟩
  · rintro _ _ ⟨i, 𝔟, h, rfl, rfl⟩
    rw [submonoidEnd_2.genIdentity_7, FiniteMassSubmoduleSystem.subCardEq, subInProof_82, SaturatedFamily.swapIdentityEq (matrixNeZero_3 _)]

theorem xMembershipSubBoundEq (j : ℕ) {L : Type*} [CompleteRankLattice L] {F G : submonoidEnd_2 Λ M → L} (hF : Monotone F) (hG : Monotone G)
    (zMod_25 : ∀ x, val (F x) = val x) (genInProof_25 : ∀ x, val (G x) = val x)
    (h : ∀ i 𝔟 h, F (submonoidEnd_2.gen Λ (j + i) 𝔟 h) = G (submonoidEnd_2.gen Λ (j + i) 𝔟 h)) (x : submonoidEnd_2 Λ M) : F x = G x :=
  RealValuedLattice.leAntisymmLeOfForallPosLeAddEq (xMembership_9 j) (RealValuedLattice.subBound_4 hF zMod_25) (RealValuedLattice.subBound_4 hG genInProof_25)
    (by rintro _ ⟨i, 𝔟, h', rfl⟩; exact h i 𝔟 h') x

theorem genIdentity_6 (f : ℕ) (S : M.Sub Unit) : submonoidEnd_2.coeffEqSupport Λ S = submonoidEnd_2.gen Λ f (SaturatedFamily.const S) (SaturatedFamily.constEqZero S).1 :=
  submonoidEnd_2.ext fun _ => (SaturatedFamily.constEqS S _).symm

namespace OnePointSubmonoidEndSubGenData
variable {j : ℕ} {s : OnePoint K} {c : TopIntSmulSubData M} {F : submonoidEnd_2 Λ M →o M.Sub Unit} (hF : OnePointSubmonoidEndSubGenData j s c F)
include hF

theorem rankBound (x y : submonoidEnd_2 Λ M) : RealValuedLattice.rankDistance (F x) (F y) ≤ RealValuedLattice.rankDistance x y := RealValuedLattice.subBound_4 F.mono hF.val x y

theorem top : F ⊤ = ⊤ := CompleteRankLattice.aEqTop ((hF.val ⊤).trans submonoidEnd_2.matrixEqRange).ge

theorem numberFieldEqOne : F ⊥ = ⊥ := L2Filtration.botIdentity_2 F hF.val

theorem submonoidEndIdentity_9 (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree) : F (submonoidEnd_2.gen Λ j 𝔟 h) = subInProof_82 Λ j s c 𝔟 :=
  (hF.gen 0 𝔟 h).trans (smulIdentity_15 j s c 𝔟)

theorem coeffEqSupport (S : M.Sub Unit) : F (submonoidEnd_2.coeffEqSupport Λ S) = c.subInProof_27 Unit S := by
  rw [genIdentity_6 j, hF.submonoidEndIdentity_9, subInProof_82, SaturatedFamily.constIdentity_5 (matrixNeZero_3 _)]

theorem smulIdentity_7 (i : ℕ) (S : M.Sub Unit) : (c.smul (Λ.q ^ i)).subInProof_27 Unit S = c.subInProof_27 Unit S := by
  rw [← hF.coeffEqSupport, genIdentity_6 (j + i), hF.gen, subInProof_82, SaturatedFamily.constIdentity_5 (matrixNeZero_3 _)]

theorem aBound_4 {A : M.Sub Unit} (hA : L2Filtration.PairingsCancelAt c.z c.z' A) {x : submonoidEnd_2 Λ M} (hx : x ≤ submonoidEnd_2.coeffEqSupport Λ A) : F x ≤ A :=
  (F.mono hx).trans_eq ((hF.coeffEqSupport A).trans (c.sIdentity_8 hA))
end OnePointSubmonoidEndSubGenData

end BinaryForms.OnePointHzTheory
end ArithmeticProofFramework
