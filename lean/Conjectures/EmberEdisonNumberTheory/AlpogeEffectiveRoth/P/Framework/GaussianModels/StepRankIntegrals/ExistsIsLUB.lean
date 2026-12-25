module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.MatrixZMod
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.RelInfComm

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.SubalgebraIsFractionRingCondition
open ClosedSubmoduleSystem
variable {T : ClosedSubmoduleSystem} {ι : Type} [Fintype ι] {S S' : T.Sub ι}

theorem relEqENNReal_12 (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (le : S' ≤ S) :
    T.rel S S' = ENNReal.ofReal (T.toLatticeSystem.logIndex S - T.toLatticeSystem.logIndex S') := by
  have fin : T.rel S S' ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(T.fin S hS).1, (T.fin S' hS').2⟩) (T.relBound_2 _ _ _)
  rw [← comapDistinctEqIntegralIdentity hS hS', comapDistinct, T.rel_eq_zero_of_le le, ENNReal.toReal_zero, sub_zero, ENNReal.ofReal_toReal fin]

theorem integralIdentityBound (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (le : S' ≤ S) : T.toLatticeSystem.logIndex S' ≤ T.toLatticeSystem.logIndex S :=
  (T.toLatticeSystem.strictMonoGtIntegralIdentity ι).monotone (show (⟨S', hS'⟩ : T.L ι) ≤ ⟨S, hS⟩ from le)

theorem isLUBEqV {a : ℕ → T.Sub ι} (ha : ∀ n, a n ∈ T.L ι) (mono : Monotone a) {v : ℝ}
    (lim : Tendsto (fun n => T.toLatticeSystem.logIndex (a n)) atTop (𝓝 v)) :
    ∃ b ∈ T.L ι, IsLUB (Set.range a) b ∧ T.toLatticeSystem.logIndex b = v := by
  obtain ⟨b, le, lim'⟩ := T.toLatticeSystem.tendstoBound_12 ι (fun n => ⟨a n, ha n⟩) mono lim.bddAbove_range
  refine ⟨b, b.2, ⟨Set.forall_mem_range.2 le, fun U hU => T.eRealLeDeg (l := atTop) (.tendstoOfTendstoOfTendstoOfLeOfLe
    (by simpa using ENNReal.tendsto_ofReal (lim'.const_sub (T.toLatticeSystem.logIndex b.1))) (.of_forall fun n => ?_))⟩,
    tendsto_nhds_unique lim' lim⟩
  exact (T.relBound _ (hU ⟨n, rfl⟩)).trans_eq (relEqENNReal_12 b.2 (ha n) (le n))

theorem isGLBEqV {a : ℕ → T.Sub ι} (ha : ∀ n, a n ∈ T.L ι) (anti : Antitone a) {v : ℝ}
    (lim : Tendsto (fun n => T.toLatticeSystem.logIndex (a n)) atTop (𝓝 v)) :
    ∃ b ∈ T.L ι, IsGLB (Set.range a) b ∧ T.toLatticeSystem.logIndex b = v := by
  obtain ⟨b, le, lim'⟩ := T.toLatticeSystem.tendstoBound_7 ι (fun n => ⟨a n, ha n⟩) anti lim.bddBelow_range
  refine ⟨b, b.2, ⟨Set.forall_mem_range.2 le, fun U hU => T.eRealLeDeg (l := atTop) (.tendstoOfTendstoOfTendstoOfLeOfLe
    (by simpa using ENNReal.tendsto_ofReal (lim'.sub_const (T.toLatticeSystem.logIndex b.1))) (.of_forall fun n => ?_))⟩,
    tendsto_nhds_unique lim' lim⟩
  exact (T.relBound_3 (hU ⟨n, rfl⟩) _).trans_eq (relEqENNReal_12 (ha n) b.2 (le n))

theorem existsIsLUB {G : Set (T.Sub ι)} (hG : ∀ g ∈ G, g ∈ T.C ι) {φ : ℝ} (hφ : T.scale φ (T.o.pow ι) ∈ G)
    (hS : S ∈ T.L ι) (le : S ∈ upperBounds G) : ∃ N ∈ T.L ι, IsLUB G N := by
  let s : Set (T.L ι) := {J | J.1 ∈ lowerBounds (upperBounds G)}
  have subInProof : ∀ g (hg : g ∈ G), (⟨_, T.sup_scale_mem_L φ g (hG g hg)⟩ : T.L ι) ∈ s :=
    fun g hg U hU => sup_le (hU hg) (hU hφ)
  obtain ⟨N, hN, hvImpl⟩ := RealValuedLattice.existsIsLUB (s := s)
    (fun J hJImpl J' hJ' => ⟨J ⊔ J', fun U hU => sup_le (hJImpl hU) (hJ' hU), le_sup_left, le_sup_right⟩)
    ⟨_, subInProof _ hφ⟩ ⟨_, Set.forall_mem_image.2 fun J hJImpl => integralIdentityBound hS J.2 (hJImpl le)⟩
  refine ⟨N, N.2, fun g hg => le_sup_left.trans (show _ ≤ N.1 from hN.1 (subInProof g hg)),
    fun U hU => T.aLeB_3 fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hMvPolynomialEqMul⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  have hδ₀ : 0 < δ := ENNReal.ofReal_pos.1 hMvPolynomialEqMul.1
  obtain ⟨_, ⟨J, hJImpl, rfl⟩, lt, -⟩ := hvImpl.exists_between (sub_lt_self _ hδ₀)
  refine (T.relBound _ (hJImpl hU)).trans ((relEqENNReal_12 N.2 J.2 (hN.1 hJImpl)).trans_le ?_)
  exact (ENNReal.ofReal_le_ofReal (sub_le_comm.1 lt.le)).trans hMvPolynomialEqMul.2.le

end ArithmeticProofFramework.SubalgebraIsFractionRingCondition
