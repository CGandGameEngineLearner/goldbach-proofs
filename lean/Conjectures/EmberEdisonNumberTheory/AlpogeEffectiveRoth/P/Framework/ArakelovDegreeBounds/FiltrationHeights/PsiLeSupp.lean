module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.MaxLeRange
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.MetricSpaceMemElimFixData

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace CastRingHomSeparableCondition
variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) (ν : A.CharZeroInjectiveCondition) {B : ℕ} (c : Nat.Primes → Fin B) {a : ℝ} {y z : A.M.F}

def move (g : renamingGroup MixedAlphabetIndex) : A.CharZeroInjectiveCondition :=
  ⟨ν.supp, fun ℓ => g • ν.n ℓ, fun ℓ => (A.integralIdentityIdentity_3 ℓ g _).1.trans (ν.integralIdentity ℓ)⟩
def zMemRange (s : Finset (Fin B)) : A.CharZeroInjectiveCondition := ⟨ν.supp.filter fun ℓ => c ℓ ∈ s, ν.n, ν.integralIdentity⟩
def size (i : Fin B) : ℝ := ∑ ℓ ∈ ν.supp with c ℓ = i, dist (ν.n ℓ) L2Point.o * Real.log ℓ

theorem logNonneg_38 (ℓ : Nat.Primes) : 0 ≤ Real.log ℓ := Real.log_natCast_nonneg _

theorem sizeNonneg (i : Fin B) : 0 ≤ size ν c i :=
  Finset.sum_nonneg fun ℓ _ => mul_nonneg dist_nonneg (logNonneg_38 ℓ)

theorem sizeIdentity_4 (g : renamingGroup MixedAlphabetIndex) (i : Fin B) : size (move ν g) c i = size ν c i :=
  Finset.sum_congr rfl fun ℓ _ => by
    rw [← dist_smul g (ν.n ℓ), (A.integralIdentityIdentity_3 ℓ g (ν.n ℓ)).2]; rfl

theorem univEqFinrankIdentity : zMemRange ν c .univ = ν := by simp [zMemRange]

theorem suppLogIdentity (g : renamingGroup MixedAlphabetIndex) (hy : A.IsFiniteStepGenerated y) : d.suppLog (move ν g) (A.toGaussianGeometry.actFiltration g y) = d.suppLog ν y := by
  rw [ArakelovDegree.suppLog, ArakelovDegree.suppLog, d.actNatAbsEq g hy]
  exact congrArg _ (Finset.sum_congr rfl fun ℓ _ => congrArg _ (A.placeEq ℓ g y y _).2)

theorem suppLogIdentity_6 {g : renamingGroup MixedAlphabetIndex} (h : ∀ ℓ ∈ ν.supp, g • ν.n ℓ = ν.n ℓ) (hy : A.IsFiniteStepGenerated y) :
    d.suppLog ν (A.toGaussianGeometry.actFiltration g y) = d.suppLog ν y := by
  rw [← suppLogIdentity d ν g hy]
  exact congrArg _ (Finset.sum_congr rfl fun ℓ hℓ => congrArg _ (congrArg _ (h ℓ hℓ).symm))

theorem actApp_2 (g : renamingGroup MixedAlphabetIndex) {δ R : ℝ} (h : StepLogCondition y δ R) : StepLogCondition (A.toGaussianGeometry.actFiltration g y) δ R :=
  ⟨fun a => congrArg ((A.act.hom g).app Unit) (h.1 a),
    (congrArg ((A.act.hom g).app Unit) h.2.1).trans (map_top _),
    fun a ha => (congrArg ((A.act.hom g).app Unit) (h.2.2 a ha)).trans (map_bot _)⟩

theorem psiLeEq (g : renamingGroup MixedAlphabetIndex) (y : A.M.F) : (A.toGaussianGeometry.actFiltration g y).shiftByNegFirstMoment = A.toGaussianGeometry.actFiltration g y.shiftByNegFirstMoment := by
  rw [L2Filtration.shiftByNegFirstMoment, A.toGaussianGeometry.subgroupEquivMatrixEq]; rfl

theorem isometryDistEqEq_3 (g : renamingGroup MixedAlphabetIndex) (y : A.M.F) : radius (A.toGaussianGeometry.actFiltration g y).shiftByNegFirstMoment = radius y.shiftByNegFirstMoment := by
  rw [psiLeEq, radius, radius, ← (A.toGaussianGeometry.isometryInProof_2 g).dist_eq y.shiftByNegFirstMoment 0, A.toGaussianGeometry.existsFilter]

theorem subLeDist_27 (ℓ : Nat.Primes) (y z : A.M.F) :
    (A.pl ℓ).b y (ν.n ℓ) - (A.pl ℓ).b z (ν.n ℓ) ≤ dist y.shiftByNegFirstMoment z.shiftByNegFirstMoment * dist (ν.n ℓ) L2Point.o := by
  have := ((A.pl ℓ).integralIdentityIdentity y z).2.2.2.2 _ _ (ν.integralIdentity ℓ) (A.pl ℓ).integralIdentityEqZero
  rw [(A.pl ℓ).valueEqZero_16, (A.pl ℓ).valueEqZero_16, sub_zero, sub_zero] at this
  exact (le_abs_self _).trans this

theorem suppLogLeMul (ha : ∀ i, size ν c i ≤ a) (s : Finset (Fin B)) (hy : A.IsFiniteStepGenerated y) :
    -d.suppLog (zMemRange ν c s) y ≤ B * a * radius y.shiftByNegFirstMoment := by
  have total : ∑ ℓ ∈ ν.supp, dist (ν.n ℓ) L2Point.o * Real.log ℓ ≤ B * a := by
    rw [← Finset.sum_fiberwise ν.supp c]
    exact (Finset.sum_le_card_nsmul .univ (size ν c) a fun i _ => ha i).trans_eq (by simp)
  have algebraMapIff : ∑ ℓ ∈ ν.supp with c ℓ ∈ s, Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ) ≤
      (∑ ℓ ∈ ν.supp, dist (ν.n ℓ) L2Point.o * Real.log ℓ) * radius y.shiftByNegFirstMoment := by
    rw [Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum fun ℓ _ => ?_) (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) fun ℓ _ _ =>
        mul_nonneg (mul_nonneg dist_nonneg (logNonneg_38 ℓ)) (valueNonneg _))
    have := mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((A.pl ℓ).distBound_13 y (ν.n ℓ))) (logNonneg_38 ℓ)
    linarith
  have := mul_le_mul_of_nonneg_right total (valueNonneg y.shiftByNegFirstMoment)
  rw [ArakelovDegree.suppLog]
  simp only [zMemRange]
  linarith [d.valueNonneg_4 hy]

theorem univEqSupp (Λ : ℝ) (i : Fin B) (y : A.M.F) :
    maxLeRange d (zMemRange ν c .univ) Λ y - maxLeRange d (zMemRange ν c (Finset.univ.erase i)) Λ y =
      ∑ ℓ ∈ ν.supp with c ℓ = i, Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ) := by
  have := Finset.sum_filter_add_sum_filter_not ν.supp (fun ℓ => c ℓ = i)
    fun ℓ => Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ)
  simp only [maxLeRange, ArakelovDegree.suppLog, zMemRange, Finset.mem_univ, Finset.filter_true, Finset.mem_erase, and_true, ne_eq]
  linarith

theorem univLeDist (ha : ∀ i, size ν c i ≤ a) (Λ : ℝ) (i : Fin B) (y z : A.M.F) :
    (maxLeRange d (zMemRange ν c .univ) Λ y - maxLeRange d (zMemRange ν c (Finset.univ.erase i)) Λ y) -
      (maxLeRange d (zMemRange ν c .univ) Λ z - maxLeRange d (zMemRange ν c (Finset.univ.erase i)) Λ z) ≤ a * dist y.shiftByNegFirstMoment z.shiftByNegFirstMoment := by
  rw [univEqSupp, univEqSupp, ← Finset.sum_sub_distrib]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (ha i) dist_nonneg)
  rw [size, Finset.sum_mul]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  have := mul_le_mul_of_nonneg_left (subLeDist_27 ν ℓ y z) (logNonneg_38 ℓ)
  linarith

theorem valuationBoundBound_8 {I J : Finset MixedAlphabetIndex} (h : I ⊆ J) : adjoinLeSubmodule (coordinatePartition J) ≤ adjoinLeSubmodule (coordinatePartition I) :=
  fun _ hg ω => funext fun n => congrFun (hg ω) ⟨n, h n.2⟩

theorem memMemFilterEq {I : Fin B → Finset MixedAlphabetIndex} (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ adjoinLeSubmodule (coordinatePartition (I (c ℓ))), h • ν.n ℓ = ν.n ℓ)
    (Λ : ℝ) (s : Finset (Fin B)) {g : renamingGroup MixedAlphabetIndex} (hg : g ∈ adjoinLeSubmodule (coordinatePartition (s.biUnion I))) (hy : A.IsFiniteStepGenerated y) :
    maxLeRange d (zMemRange ν c s) Λ (A.toGaussianGeometry.actFiltration g y) = maxLeRange d (zMemRange ν c s) Λ y := by
  rw [maxLeRange, maxLeRange, isometryDistEqEq_3, suppLogIdentity_6 d _ (fun ℓ hℓ => ?_) hy]
  obtain ⟨mem, hs⟩ := Finset.mem_filter.1 hℓ
  exact fixed ℓ mem g (valuationBoundBound_8 (Finset.subset_biUnion_of_mem I hs) hg)

theorem ptsLeEval [NeZero B] {I : Fin B → Finset MixedAlphabetIndex} (hI : Pairwise fun i j => Disjoint (I i) (I j))
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ adjoinLeSubmodule (coordinatePartition (I (c ℓ))), h • ν.n ℓ = ν.n ℓ) (ha : ∀ i, size ν c i ≤ a)
    {C δ Λ ε : ℝ} (hC : d.LogPrimesLogCondition C) (hδ : 0 < δ) (hΛ : 0 < Λ) (hε : 0 < ε) {r : ℕ} (hr : δ ≤ r * δ)
    (err : C * (r * δ) * Real.log (2 * (r * δ) / δ) / 2 + 3 / 2 * Λ * (r * δ) * δ ≤ ε)
    (hz : z ∈ TendstoFinsetSumCondition A δ (r * δ)) :
    ∃ t, t ^ 2 ≤ B * (2 * a / Λ + 8 * √(ε / Λ)) ^ 2 ∧ -d.suppLog ν z ≤ Λ / 2 * radius z.shiftByNegFirstMoment ^ 2 + ε + B * a * t := by
  have a0 : 0 ≤ a := (sizeNonneg ν c 0).trans (ha 0)
  have psi_le : ∀ s, ∀ y ∈ TendstoFinsetSumCondition A δ (r * δ), maxLeRange d (zMemRange ν c s) Λ y ≤ B * a * radius y.shiftByNegFirstMoment := fun s y hy =>
    (sub_le_self _ (by positivity)).trans (suppLogLeMul d ν c ha s hy.1)
  have matrixInProof_170 : ∀ s, MetricSpaceBddBddAboveFixData (TendstoFinsetSumCondition A δ (r * δ)) L2Filtration.shiftByNegFirstMoment Λ ε (maxLeRange d (zMemRange ν c s) Λ) := fun s =>
    { bdd := ⟨B * a * (r * δ), Set.forall_mem_image.2 fun y hy => (psi_le s y hy).trans
        (mul_le_mul_of_nonneg_left (rBound_7 (matrixIdentity_7 A) (hδ.le.trans hr) hy.2) (by positivity))⟩
      mid := fun y hy z hz => by
        obtain ⟨u, hu, le⟩ := distBound_152 d (zMemRange ν c s) hC hδ hΛ.le hr hy hz
        exact ⟨u, hu, by linarith⟩ }
  obtain ⟨y, hy, max, q, hq, isOpenMemTarget⟩ := univLeCard_6 (X := A.M.F) ⟨0, A.toGaussianGeometry.existsFilter⟩ hI
    ⟨z, hz⟩ (fun g y hy => ⟨hy.1.valuationStrictBound g, actApp_2 g hy.2⟩) psiLeEq hΛ hε a0 matrixInProof_170
    (fun s g hg y hy => memMemFilterEq d ν c fixed Λ s hg hy.1) fun i y _ z _ => univLeDist d ν c ha Λ i y z
  have small : radius y.shiftByNegFirstMoment ≤ dist y.shiftByNegFirstMoment q := by
    have := L2Filtration.distBound_2 (matrixIdentity_7 A) y.shiftByNegFirstMoment q
    rwa [L2Filtration.midEq (matrixIdentity_7 A), A.valueEqZero_97 q hq] at this
  refine ⟨radius y.shiftByNegFirstMoment, (pow_le_pow_left₀ (valueNonneg _) small 2).trans (by simpa using isOpenMemTarget), ?_⟩
  have := (max z hz).trans (add_le_add (psi_le _ y hy) le_rfl)
  rw [univEqFinrankIdentity, maxLeRange] at this
  linarith

end CastRingHomSeparableCondition
end ArithmeticProofFramework
