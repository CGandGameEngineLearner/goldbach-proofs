module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.ExistsLift
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.AEqTop
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.MatrixIdentity

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace BinaryForms
namespace BiSupAddNonemptyIoiTheory
open RealValuedLattice submonoidEnd_2 RadialMetricAction
variable {K : Type} [Field K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

theorem subBound_37 {X I : Type*} [Nonempty I] {ρ : X → X → ℝ} (self : ∀ x, ρ x x = 0)
    (triImpl : ∀ x y w, ρ x w ≤ ρ x y + ρ y w) {g : I → X} {v : I → ℝ} (hvImpl : ∀ i j, v i - v j ≤ ρ (g i) (g j)) :
    ∃ c : X → ℝ, (∀ i, c (g i) = v i) ∧ ∀ x y, c x - c y ≤ ρ x y := by
  have bdd : ∀ x, BddBelow (Set.range fun i => v i + ρ x (g i)) := fun x => by
    obtain ⟨j⟩ := ‹Nonempty I›
    exact ⟨v j - ρ (g j) x, Set.forall_mem_range.2 fun i => by linarith [hvImpl j i, triImpl (g j) x (g i)]⟩
  refine ⟨fun x => ⨅ i, v i + ρ x (g i), fun j => le_antisymm ?_ (le_ciInf fun i => by linarith [hvImpl j i]),
    fun x y => sub_le_comm.1 (le_ciInf fun i => ?_)⟩
  · exact (ciInf_le (bdd _) j).trans_eq (by rw [self, add_zero])
  · linarith [ciInf_le (bdd x) i, triImpl x y (g i)]

theorem addBound_372 {L : Type*} [Lattice L] [RealValuedLattice L] (x y w : L) : √(rankDistance x w) ≤ √(rankDistance x y) + √(rankDistance y w) := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, (relBound_4 x y w).trans ?_⟩
  rw [add_sq, Real.sq_sqrt (valueNonneg_8 x y), Real.sq_sqrt (valueNonneg_8 y w)]
  linarith [mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg (rankDistance x y))) (Real.sqrt_nonneg (rankDistance y w))]

variable [Infinite K]

theorem subLeGen {f g : ℕ} {𝔞 𝔟 : SaturatedFamily M} (ha : 𝔞.HasFiniteDegree) (hb : 𝔟.HasFiniteDegree) (s : OnePoint K) (z : M.F) :
    𝔞.submonoidEndSupportMonomial Λ f s z - 𝔟.submonoidEndSupportMonomial Λ g s z ≤ radius z * √(rankDistance (gen Λ f 𝔞 ha) (gen Λ g 𝔟 hb)) := by
  obtain ⟨hHaSingleIdentity, ha', singleIdentity, -, caImpl⟩ := exists_liftImpl (Λ := Λ) ha (le_max_left f g)
  obtain ⟨limInProof_3, hb', evalIdentity, -, cbImpl⟩ := exists_liftImpl (Λ := Λ) hb (le_max_right f g)
  rw [← singleIdentity, ← evalIdentity, ← caImpl, ← cbImpl, addIdentity_27, ← genIdentity_2, genIdentity_7, genIdentity_7, genIdentity_7, SaturatedFamily.submonoidEndSupportMonomial, SaturatedFamily.submonoidEndSupportMonomial, ← sub_div,
    div_le_iff₀' (starPosLt Λ _), ← mul_assoc, ← valuationIdentity_3]
  exact SaturatedFamily.subLeMatrix (matrixNeZero_4 _) _ _ ha' hb' _

def GenCondition_4 (s : OnePoint K) (z : M.F) (c : submonoidEnd_2 Λ M → ℝ) : Prop :=
  (∀ f 𝔟 h, c (gen Λ f 𝔟 h) = 𝔟.submonoidEndSupportMonomial Λ f s z) ∧ ∀ x y, c x - c y ≤ radius z * √(rankDistance x y)

theorem existsSubmonoidEndGenCondition (s : OnePoint K) (z : M.F) : ∃ c : submonoidEnd_2 Λ M → ℝ, GenCondition_4 s z c := by
  have : Nonempty (ℕ × {𝔟 : SaturatedFamily M // 𝔟.HasFiniteDegree}) := ⟨0, _, (SaturatedFamily.constEqZero ⊥).1⟩
  obtain ⟨c, ext, evalBoundInProof⟩ := subBound_37 (ρ := fun x y : submonoidEnd_2 Λ M => radius z * √(rankDistance x y))
    (fun x => by rw [valueEqZero_30, Real.sqrt_zero, mul_zero])
    (fun x y w => (mul_le_mul_of_nonneg_left (addBound_372 x y w) (valueNonneg z)).trans_eq (mul_add ..))
    (g := fun i : ℕ × {𝔟 : SaturatedFamily M // 𝔟.HasFiniteDegree} => gen Λ i.1 i.2.1 i.2.2) (v := fun i => i.2.1.submonoidEndSupportMonomial Λ i.1 s z)
    fun i j => subLeGen i.2.2 j.2.2 s z
  exact ⟨c, fun f 𝔟 h => ext (f, ⟨𝔟, h⟩), evalBoundInProof⟩

theorem tendstoGtAtTop_79 {L : Type*} [Lattice L] [RealValuedLattice L] {c : L → ℝ} {C : ℝ}
    (evalBoundInProof : ∀ x y, c x - c y ≤ C * √(rankDistance x y)) {u : ℕ → L} {x : L} (h : Tendsto (fun n => rankDistance x (u n)) atTop (𝓝 0)) :
    Tendsto (fun n => c (u n)) atTop (𝓝 (c x)) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    (by simpa using h.sqrt.const_mul C))
  exact abs_sub_le_iff.2 ⟨supCommInfCommEq x (u n) ▸ evalBoundInProof _ _, evalBoundInProof _ _⟩

theorem tendstoGtAtTop_8 {L : Type*} [Lattice L] [RealValuedLattice L] {u : ℕ → L} {x : L}
    (h : Tendsto (fun n => rankDistance x (u n)) atTop (𝓝 0)) : Tendsto (fun n => val (u n)) atTop (𝓝 (val x)) :=
  tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun _ => (subBound _ _).trans_eq (supCommInfCommEq _ x)) h)

theorem tendstoBound_24 {x y : submonoidEnd_2 Λ M} (h : y ≤ x) : ∃ (f : ℕ → ℕ) (𝔞 𝔟 : ℕ → SaturatedFamily M) (ha : ∀ n, (𝔞 n).HasFiniteDegree)
    (hb : ∀ n, (𝔟 n).HasFiniteDegree), (∀ n, 𝔟 n ≤ 𝔞 n) ∧ Tendsto (fun n => rankDistance x (gen Λ (f n) (𝔞 n) (ha n))) atTop (𝓝 0) ∧
      Tendsto (fun n => rankDistance y (gen Λ (f n) (𝔟 n) (hb n))) atTop (𝓝 0) := by
  choose f 𝔞 𝔟 ha hb casesZero ny using fun n : ℕ => genBound_4 x y (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  have lim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨f, 𝔞, fun n => (𝔞 n).degreeOfLeN (𝔟 n), ha, fun n => (ha n).degreeOfLeN (hb n), fun n => SaturatedFamily.iffIffConst.2 fun _ => inf_le_left,
    squeeze_zero (fun _ => valueNonneg_8 _ _) casesZero lim,
    squeeze_zero (fun _ => valueNonneg_8 _ _) (fun n => ?_) (by simpa using lim.const_mul 2)⟩
  simpa only [inf_eq_right.2 h, one_div] using (genBound_7 (casesZero n) (ny n)).2

theorem evalEqGerm (x : submonoidEnd_2 Λ M) : ∃ (f : ℕ → ℕ) (𝔞 : ℕ → SaturatedFamily M) (ha : ∀ n, (𝔞 n).HasFiniteDegree),
    Tendsto (fun n => rankDistance x (gen Λ (f n) (𝔞 n) (ha n))) atTop (𝓝 0) := by
  obtain ⟨f, 𝔞, -, ha, -, -, lim, -⟩ := tendstoBound_24 (le_refl x)
  exact ⟨f, 𝔞, ha, lim⟩

section Level
omit [Infinite K]
variable (𝔟 : SaturatedFamily M) (f : ℕ) (s : OnePoint K)

theorem matrixIdentity_801 (z : M.F) : 𝔟.submonoidEndSupportMonomial Λ 0 s z = 𝔟.isIntegralToSubring (toZeroMatrix s) z := by
  simp [SaturatedFamily.submonoidEndSupportMonomial, Frobenius.Q]

theorem ackMembershipIdentity_5 (z : M.F) : 𝔟.submonoidEndSupportMonomial (Frobenius.ackMembership K) f s z = 𝔟.isIntegralToSubring (toZeroMatrix s) z := by
  simp [SaturatedFamily.submonoidEndSupportMonomial]

theorem valueEqZero_560 : 𝔟.submonoidEndSupportMonomial Λ f s 0 = 0 := by
  rw [SaturatedFamily.submonoidEndSupportMonomial, RadialMetricAction.valueEqZero_10, SaturatedFamily.isConstructibleMemAsIdeal (matrixNeZero_4 _), zero_div]

theorem natAbsEqAdd_4 (z : M.F) (a : ℝ) : 𝔟.submonoidEndSupportMonomial Λ f s (z.shift a) = 𝔟.submonoidEndSupportMonomial Λ f s z + a * 𝔟.rank := by
  have hQ := (starPosLt Λ f).ne'
  have e : Λ.Q f • z.shift a = (Λ.Q f • z).shift (Λ.Q f * a) := L2Filtration.ext (funext fun b => by
    rw [L2Filtration.natAbsEqStep, L2Filtration.stepBoundInProof (Λ.starPos f).ne', L2Filtration.stepBoundInProof (Λ.starPos f).ne', L2Filtration.natAbsEqStep, sub_div,
      mul_div_cancel_left₀ _ hQ])
  rw [SaturatedFamily.submonoidEndSupportMonomial, SaturatedFamily.submonoidEndSupportMonomial, e, SaturatedFamily.natAbsEqAdd_2 (matrixNeZero_4 _), add_div, mul_assoc, mul_div_cancel_left₀ _ hQ]

theorem subBound_38 {limInProof_3 : SaturatedFamily M} (h : limInProof_3 ≤ 𝔟) {z z' : M.F} (hz : ∀ a, z.step a ≤ z'.step a) :
    𝔟.submonoidEndSupportMonomial Λ f s z - limInProof_3.submonoidEndSupportMonomial Λ f s z ≤ 𝔟.submonoidEndSupportMonomial Λ f s z' - limInProof_3.submonoidEndSupportMonomial Λ f s z' := by
  simp only [SaturatedFamily.submonoidEndSupportMonomial, ← sub_div]
  refine div_le_div_of_nonneg_right (SaturatedFamily.subBound_11 (matrixNeZero_4 _) _ _ h fun a => ?_) (starPosLt Λ f).le
  rw [L2Filtration.stepBoundInProof (Λ.starPos f).ne', L2Filtration.stepBoundInProof (Λ.starPos f).ne']
  exact hz _

theorem negOneSmulNegNeZeroEq : 𝔟.fiber (onePointMatrix (toZeroMatrix s)) = 𝔟.fiber (homogeneousCoords s) := by
  rcases onePointAddNegEqZeroEq s with e | e
  · rw [e]
  · rw [e, ← neg_one_smul K, SaturatedFamily.matrixMatrixIdentityEq _ _ (neg_ne_zero.2 one_ne_zero)]

theorem ackMembershipEqMatrix {z : M.F} {a : ℝ} (h₀ : z.step a = ⊤) (h₁ : ∀ b > a + 1, z.step b = ⊥) :
    𝔟.submonoidEndSupportMonomial (Frobenius.ackMembership K) f s z = conePairing (L2Filtration.ofLatticeElement (𝔟.at (Frobenius.ackMembership K) f s)) z := by
  rw [ackMembershipIdentity_5, SaturatedFamily.matrixIdentity_154 (matrixNeZero_4 _) _ h₀ h₁, negOneSmulNegNeZeroEq, SaturatedFamily.at, Frobenius.ackMembershipEqS]
end Level

namespace GenCondition_4
variable {s : OnePoint K} {z z' : M.F} {c c' : submonoidEnd_2 Λ M → ℝ}

theorem tendstoGtAtTop_5 (h : GenCondition_4 s z c) {x : submonoidEnd_2 Λ M} {f : ℕ → ℕ} {𝔞 : ℕ → SaturatedFamily M} {ha : ∀ n, (𝔞 n).HasFiniteDegree}
    (lim : Tendsto (fun n => rankDistance x (gen Λ (f n) (𝔞 n) (ha n))) atTop (𝓝 0)) :
    Tendsto (fun n => (𝔞 n).submonoidEndSupportMonomial Λ (f n) s z) atTop (𝓝 (c x)) := by
  simpa only [h.1] using tendstoGtAtTop_79 h.2 lim

theorem coeffEqSupport (h : GenCondition_4 s z c) (S : M.Sub Unit) : c (coeffEqSupport Λ S) = conePairing (L2Filtration.ofLatticeElement S) z := by
  rw [genIdentity_6, h.1, matrixIdentity_801, SaturatedFamily.constEqMatrix_2 (matrixNeZero_4 _)]

theorem aevalIff (h : GenCondition_4 s 0 c) (x : submonoidEnd_2 Λ M) : c x = 0 := by
  obtain ⟨f, 𝔞, ha, lim⟩ := evalEqGerm x
  exact tendsto_nhds_unique (by simpa only [valueEqZero_560] using h.tendstoGtAtTop_5 lim) tendsto_const_nhds

theorem natAbsInProof {a : ℝ} (h : GenCondition_4 s z c) (h' : GenCondition_4 s (z.shift a) c') (x : submonoidEnd_2 Λ M) :
    c' x = c x + a * val x := by
  obtain ⟨f, 𝔞, ha, lim⟩ := evalEqGerm x
  refine tendsto_nhds_unique (h'.tendstoGtAtTop_5 lim) ?_
  simpa only [natAbsEqAdd_4, genIdentity_7] using (h.tendstoGtAtTop_5 lim).add ((tendstoGtAtTop_8 lim).const_mul a)

theorem monotoneGtAdd (h : GenCondition_4 s z c) (h' : GenCondition_4 s z' c') {x y : submonoidEnd_2 Λ M} (hxy : y ≤ x)
    (hz : ∀ a, z.step a ≤ z'.step a) : c x - c y ≤ c' x - c' y := by
  obtain ⟨f, 𝔞, 𝔟, ha, hb, le, lx, ly⟩ := tendstoBound_24 hxy
  exact le_of_tendsto_of_tendsto' ((h.tendstoGtAtTop_5 lx).sub (h.tendstoGtAtTop_5 ly)) ((h'.tendstoGtAtTop_5 lx).sub (h'.tendstoGtAtTop_5 ly))
    fun n => subBound_38 _ _ _ (le n) hz

theorem matrixIdentity_59 {c : submonoidEnd_2 (Frobenius.ackMembership K) M → ℝ} (h : GenCondition_4 s z c) {a : ℝ} (h₀ : z.step a = ⊤)
    (h₁ : ∀ b > a + 1, z.step b = ⊥) (x : submonoidEnd_2 (Frobenius.ackMembership K) M) : c x = conePairing (L2Filtration.ofLatticeElement (x.1 s)) z := by
  obtain ⟨f, 𝔞, ha, lim⟩ := evalEqGerm x
  have evalBoundInProof : ∀ S T : M.Sub Unit, conePairing (L2Filtration.ofLatticeElement S) z - conePairing (L2Filtration.ofLatticeElement T) z ≤ radius z * √(rankDistance S T) := fun S T => by
    rw [matrixIdentity _ z, matrixIdentity _ z, ← L2Filtration.distIdentity_19, Real.sqrt_sq dist_nonneg]
    exact matrixLeDist ..
  have fib : Tendsto (fun n => rankDistance (x.1 s) ((𝔞 n).at (Frobenius.ackMembership K) (f n) s)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => valueNonneg_8 _ _) (fun n => (iffSubBoundMonotone x (gen _ (f n) (𝔞 n) (ha n)) _).1 le_rfl s) lim
  refine tendsto_nhds_unique (h.tendstoGtAtTop_5 lim) ?_
  simpa only [ackMembershipEqMatrix _ _ _ h₀ h₁] using tendstoGtAtTop_79 (c := fun S => conePairing (L2Filtration.ofLatticeElement S) z) evalBoundInProof fib
end GenCondition_4

end BiSupAddNonemptyIoiTheory
end BinaryForms
end ArithmeticProofFramework
