module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.Factorization
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.MvPolynomialLog

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework
open RadialMetricAction

theorem ArakelovDegree.logBound_292 {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {ι : Type} [Fintype ι] {s : ι → Finset Nat.Primes}
    (hs : Pairwise fun a a' => Disjoint (s a) (s a')) (n : ι → ∀ ℓ, A.X ℓ) (hn : ∀ a ℓ, (A.pl ℓ).integralIdentity (n a ℓ) = 0)
    {y z : A.M.F} {ρ : ℕ} (xEqZero : A.IsFiniteStepGenerated y) (subringInProof_8 : A.IsFiniteStepGenerated z) (hy : BinaryForms.IsIntegerStepWithin y ρ) (hz : BinaryForms.IsIntegerStepWithin z ρ) :
    d.primesLog y z ≤ d.D y + d.D z - d.D (y ⊞₂ z) - ∑ a,
      (∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b y (n a ℓ) + ∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b z (n a ℓ) -
        ∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b (y ⊞₂ z) (n a ℓ)) := by
  classical
  have my := supportMonomialIff.2 hy
  have idealMvPolynomial := supportMonomialIff.2 hz
  have part := (d.summableGtLog_2 one_pos xEqZero subringInProof_8 my idealMvPolynomial).sum_le_tsum (Finset.univ.biUnion s) fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (ArithmeticGaussianGeometry.scalarColumnImageNonneg ℓ y z)
  rw [Finset.sum_biUnion fun a _ a' _ ne => hs ne] at part
  refine sub_le_sub_left (le_trans (Finset.sum_le_sum fun a _ => ?_) part) _
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  rw [← mul_add, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (by linarith [d.scalarColumnImageBound_3 one_pos xEqZero subringInProof_8 my idealMvPolynomial ℓ (n a ℓ) (hn a ℓ)])
    (Real.log_natCast_nonneg _)

namespace Ultralimits

def valuationSubringInProof.idealNeZero : valuationSubringInProof → ℕ → Finset Nat.Primes
  | .fin u, i => IndepCondition.valueEqZero_7 (u i)
  | .inf _, _ => ∅
def valuationSubringInProof.finInf_6 : valuationSubringInProof → ℝ
  | .fin _ => 1
  | .inf _ => 0

theorem valuationSubringInProof.LinearIndependentCondition_2.filterDisjoint {R : UltrafilterFilterAtTopUniformOnData} : ∀ {𝔭 𝔮 : valuationSubringInProof}, 𝔭.LinearIndependentCondition_2 R 𝔮 →
    ∀ᶠ i in (R.U : Filter ℕ), Disjoint (𝔭.idealNeZero i) (𝔮.idealNeZero i)
  | .fin _, .fin _, h => Filter.Eventually.mono h fun _ hi => Finset.disjoint_left.2 fun _ h₁ h₂ =>
      Finset.disjoint_left.1 hi.disjoint_primeFactors (IndepCondition.primeFactorsIff_2.1 h₁) (IndepCondition.primeFactorsIff_2.1 h₂)
  | .fin _, .inf _, _ => .of_forall fun _ => Finset.disjoint_empty_right _
  | .inf _, .fin _, _ => .of_forall fun _ => Finset.disjoint_empty_left _
  | .inf _, .inf _, h => h.elim

namespace IndepCondition
variable {R : UltrafilterFilterAtTopUniformOnData} (S : IndepCondition R)

theorem tendstoGtLog_23 : ∀ {𝔭 : valuationSubringInProof}, 𝔭.SubringLamCondition R → ∀ p : (S.surjectiveIffValuation 𝔭).B, ∃ n : S.MvPolynomialAevalCondition,
    (∀ i ℓ, (S.A.pl ℓ).integralIdentity (n i ℓ) = 0) ∧ ∀ (x : S.X) y, S.InlCondition y x.1 → Tendsto (fun i =>
      (∑ ℓ ∈ 𝔭.idealNeZero i, Real.log ℓ * (S.A.pl ℓ).b (y i) (n i ℓ)) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (𝔭.finInf_6 * (𝔭.depth R * (S.surjectiveIffValuation 𝔭).limUnderAtTop x p)))
  | .fin u, h, p => by
    obtain ⟨n, hn, rfl⟩ := (S.finInProof_3 h).surj p
    refine ⟨n, hn.1, fun x y hy => ?_⟩
    rw [valuationSubringInProof.finInf_6, one_mul]
    exact S.tendstoGtLam_14 h ((S.finInProof_3 h).hTendstoGt x y n hy hn)
  | .inf u, _, p => ⟨fun _ _ => L2Point.o, fun _ ℓ => (S.A.pl ℓ).integralIdentityEqZero, fun x y _ => by simp [valuationSubringInProof.idealNeZero, valuationSubringInProof.finInf_6]⟩

variable {S} {x z : S.X} {y y' : ℕ → S.A.M.F} {c : ℕ} {E : ℕ → ℝ} {e : ℝ}

theorem eNonneg_3 (hy : S.InlCondition y x.1) (hy' : S.InlCondition y' z.1) (hc : 1 ≤ c)
    (int : ∀ i, BinaryForms.IsIntegerStepWithin (y i) (c * S.lam i)) (isIntegralIff : ∀ i, BinaryForms.IsIntegerStepWithin (y' i) (c * S.lam i))
    (hE : ∀ᶠ i in (R.U : Filter ℕ), S.d.primesLog (y i) (y' i) ≤ E i)
    (he : Tendsto (fun i => E i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 e)) : 0 ≤ e := by
  have small : Tendsto (fun i => -(2 * S.c₀ * c ^ 2) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
    tendsto_const_nhds.div_atTop R.tendstoFilter
  refine le_of_tendsto_of_tendsto small he ?_
  filter_upwards [hE, S.lamBound_22] with i hi ⟨h₁, h₂⟩
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hρ : (1 : ℝ) ≤ (c * S.lam i : ℕ) := by push_cast; nlinarith
  have box := S.hA.box _ _ 1 _ one_pos hρ (hy.1.fin i) (hy'.1.fin i) (supportMonomialIff.2 (int i))
    (supportMonomialIff.2 (isIntegralIff i))
  push_cast at box hρ
  have log : Real.log (2 * (c * S.lam i) / 1) ≤ 2 * (c * S.lam i) := by
    rw [div_one]; exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have powLeAdd := mul_le_mul_of_nonneg_left log (mul_nonneg S.hA.nonneg (zero_le_one.trans hρ))
  rw [← mul_div_mul_left _ (R.J i) (by positivity : (S.lam i : ℝ) ^ 2 ≠ 0)]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem depthLeE {𝔭 : valuationSubringInProof} (h : 𝔭.SubringLamCondition R) {u} (hu : 𝔭 = .inf u) (p : (S.surjectiveIffValuation 𝔭).B)
    (hy : S.InlCondition y x.1) (hy' : S.InlCondition y' z.1)
    (int : ∀ i, BinaryForms.IsIntegerStepWithin (y i) (c * S.lam i)) (isIntegralIff : ∀ i, BinaryForms.IsIntegerStepWithin (y' i) (c * S.lam i))
    (hE : ∀ᶠ i in (R.U : Filter ℕ), S.d.primesLog (y i) (y' i) ≤ E i)
    (he : Tendsto (fun i => E i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 e)) :
    𝔭.depth R * ((S.surjectiveIffValuation 𝔭).limUnderAtTop x p + (S.surjectiveIffValuation 𝔭).limUnderAtTop z p - (S.surjectiveIffValuation 𝔭).limUnderAtTop (x ⊞ z) p) ≤ e := by
  have hd := h.2.2 u hu
  rw [← le_div_iff₀' hd]
  refine le_of_forall_gt_imp_ge_of_dense fun e' heImpl => ?_
  have ev := (S.tendstoGtLam_17 h hd he).eventually_lt_const heImpl
  subst hu
  have col := (S.infInProof_3 h).col x z y y' c e' hy hy' ?_ p
  · linarith
  filter_upwards [hE, ev, h.logPos_7, S.lamBound_22] with i hi lt pos ⟨h₁, _⟩
  exact ⟨int i, isIntegralIff i, hi.trans ((div_lt_iff₀ (by positivity)).1 lt).le⟩

theorem sumLeFinInf {ι : Type} [Fintype ι] {𝔭 : ι → valuationSubringInProof} (hd : Pairwise fun a a' => (𝔭 a).LinearIndependentCondition_2 R (𝔭 a'))
    (f : ι → ℝ) {e : ℝ} (h₀ : 0 ≤ e) (h₁ : ∀ a u, 𝔭 a = .inf u → f a ≤ e) :
    ∑ a, f a ≤ e + ∑ a, (𝔭 a).finInf_6 * f a := by
  rw [← sub_le_iff_le_add, ← Finset.sum_sub_distrib]
  by_cases real : ∃ a u, 𝔭 a = .inf u
  · obtain ⟨a, u, ha⟩ := real
    rw [Finset.sum_eq_single a (fun a' _ ne => ?_) (by simp), ha, valuationSubringInProof.finInf_6, zero_mul, sub_zero]
    · exact h₁ a u ha
    have : (𝔭 a').LinearIndependentCondition_2 R (𝔭 a) := hd ne
    rw [ha] at this
    cases e' : 𝔭 a' with
    | fin _ => rw [valuationSubringInProof.finInf_6, one_mul, sub_self]
    | inf _ => rw [e'] at this; exact this.elim
  · refine (Finset.sum_eq_zero fun a _ => ?_).trans_le h₀
    cases e' : 𝔭 a with
    | fin _ => rw [valuationSubringInProof.finInf_6, one_mul, sub_self]
    | inf u => exact absurd ⟨a, u, e'⟩ real

variable {ι : Type} [Fintype ι] {𝔭 : ι → valuationSubringInProof} (h : ∀ a, (𝔭 a).SubringLamCondition R)
  (hd : Pairwise fun a a' => (𝔭 a).LinearIndependentCondition_2 R (𝔭 a')) (p : ∀ a, (S.surjectiveIffValuation (𝔭 a)).B)
include h hd

theorem depthLeAdd_2 {a₀ : ℝ≥0} (hx : x ∈ S.isBoundedAtImInftyGtModularForm a₀) (hz : z ∈ S.isBoundedAtImInftyGtModularForm a₀) :
    ∑ a, (𝔭 a).depth R * ((S.surjectiveIffValuation _).limUnderAtTop x (p a) + (S.surjectiveIffValuation _).limUnderAtTop z (p a) - (S.surjectiveIffValuation _).limUnderAtTop (x ⊞ z) (p a)) ≤
      S.D x + S.D z - S.D (x ⊞ z) := by
  have hc : a₀ ≤ (⌈a₀⌉₊ + 1 : ℕ) := (Nat.le_ceil a₀).trans (Nat.cast_le.2 (Nat.le_succ _))
  obtain ⟨y, hy, ht, int⟩ := inlConditionEqSupportMonomial_2 hx hc
  obtain ⟨y', hy', ht', isIntegralIff⟩ := inlConditionEqSupportMonomial_2 hz hc
  have hw : S.InlCondition (fun i => y i ⊞₂ y' i) (x ⊞ z).1 := (hy.box hy').1
  choose n integralIdentity lim using fun a => S.tendstoGtLog_23 (h a) (p a)
  have disjointSpan : ∀ᶠ i in (R.U : Filter ℕ), Pairwise fun a a' => Disjoint ((𝔭 a).idealNeZero i) ((𝔭 a').idealNeZero i) :=
    eventually_all.2 fun a => eventually_all.2 fun a' => eventually_all.2 fun ne => (hd ne).filterDisjoint
  have hE := disjointSpan.mono fun i hi =>
    S.d.logBound_292 hi (fun a => n a i) (fun a => integralIdentity a i) (hy.1.fin i) (hy'.1.fin i) (int i) (isIntegralIff i)
  have he := ((((IntegralIdentityLogCondition.tendstoBound_3 hy.1).1.add (IntegralIdentityLogCondition.tendstoBound_3 hy'.1).1).sub (IntegralIdentityLogCondition.tendstoBound_3 hw.1).1).sub
    (tendsto_finsetSum Finset.univ fun a _ => ((lim a x y hy).add (lim a z y' hy')).sub (lim a _ _ hw)))
  simp only [← add_div, ← sub_div, ← Finset.sum_div, ← mul_add, ← mul_sub] at he
  have main := sumLeFinInf hd _ (eNonneg_3 hy hy' (Nat.le_add_left _ _) int isIntegralIff hE he)
    fun a u ha => depthLeE (h a) ha (p a) hy hy' int isIntegralIff hE he
  linarith [S.csInfLeInlConditionLe hw]

theorem depthLeAdd (x z : S.X) :
    ∑ a, (𝔭 a).depth R * ((S.surjectiveIffValuation _).limUnderAtTop x (p a) + (S.surjectiveIffValuation _).limUnderAtTop z (p a) - (S.surjectiveIffValuation _).limUnderAtTop (x ⊞ z) (p a)) ≤
      S.D x + S.D z - S.D (x ⊞ z) := by
  have box : Tendsto (fun A => S.inlConditionLeDist A x ⊞ S.inlConditionLeDist A z) atTop (𝓝 (x ⊞ z)) :=
    (MetricSpaceZeroMulActionCombClass.continuousGt.tendsto (x, z)).comp (f := fun A => (S.inlConditionLeDist A x, S.inlConditionLeDist A z))
      ((S.tendstoGtAtTop_11 x).prodMk_nhds (S.tendstoGtAtTop_11 z))
  have lim := tendsto_finsetSum Finset.univ fun a _ =>
    ((((S.bGt (h a)).tendstoGtLam_9 (S.tendstoGtAtTop_11 x) (tendsto_const_nhds (x := p a))).add
      ((S.bGt (h a)).tendstoGtLam_9 (S.tendstoGtAtTop_11 z) (tendsto_const_nhds (x := p a)))).sub
      ((S.bGt (h a)).tendstoGtLam_9 box (tendsto_const_nhds (x := p a)))).const_mul ((𝔭 a).depth R)
  rw [le_sub_comm]
  refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
  rw [le_sub_comm]
  refine le_of_tendsto lim ?_
  filter_upwards [box.eventually (S.lowerSemicontinuousInProof _ r hr)] with A hA
  linarith [depthLeAdd_2 h hd p (mulMembership_8 A x) (mulMembership_8 A z), S.repLeastLe A x, S.repLeastLe A z]

end IndepCondition
end Ultralimits
end ArithmeticProofFramework
