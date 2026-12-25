module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.IsClosed
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.MapPosPart

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework
namespace L2Filtration
open RadialMetricAction RealValuedLattice
variable {L : Type*} [CompleteRankLattice L]

theorem stepBoundInProof_52 (x y : L2Filtration L) (a : ℝ) {r : ℝ} (hr : 0 < r) :
    val (x.step a) ≤ val (y.step (a - r)) + dist x y ^ 2 / r ^ 2 := by
  have h : rel (x.step a) (y.step (a - r)) ≤ dist x y ^ 2 / r ^ 2 :=
    (le_div_iff₀' (by positivity)).2 (relLeDist x y a hr)
  have := strictMonotoneLe (inf_le_right : x.step a ⊓ y.step (a - r) ≤ _)
  rw [rel] at h
  linarith

theorem stepBoundInProof_40 {L' : Type*} [CompleteRankLattice L'] {α : Type*} {l : Filter α} [l.NeBot] {x : α → L2Filtration L}
    {y : α → L2Filtration L'} {x₀ : L2Filtration L} {y₀ : L2Filtration L'} (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀))
    (h : ∀ n a, val ((x n).step a) ≤ val ((y n).step a)) (a : ℝ) : val (x₀.step a) ≤ val (y₀.step a) := by
  refine ge_of_tendsto (tendstoGtStep y₀ a) (eventually_nhdsWithin_of_forall fun b (hb : b < a) => ?_)
  have hr : 0 < (a - b) / 2 := by linarith
  set r := (a - b) / 2 with hrd
  have lim : Tendsto (fun n => val (y₀.step b) + dist (y n) y₀ ^ 2 / r ^ 2 + dist x₀ (x n) ^ 2 / r ^ 2) l
      (𝓝 (val (y₀.step b) + dist y₀ y₀ ^ 2 / r ^ 2 + dist x₀ x₀ ^ 2 / r ^ 2)) :=
    ((((hy.dist tendsto_const_nhds).pow 2).div_const _).const_add _).add
      (((tendsto_const_nhds.dist hx).pow 2).div_const _)
  simp only [dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero] at lim
  refine ge_of_tendsto' lim fun n => ?_
  have h₁ := stepBoundInProof_52 x₀ (x n) a hr
  have h₂ := stepBoundInProof_52 (y n) y₀ (a - r) hr
  rw [show a - r - r = b by rw [hrd]; ring] at h₂
  linarith [h n (a - r)]

theorem leAntisymmStepBoundEq {L' : Type*} [CompleteRankLattice L'] {α : Type*} {l : Filter α} [l.NeBot] {x : α → L2Filtration L}
    {y : α → L2Filtration L'} {x₀ : L2Filtration L} {y₀ : L2Filtration L'} (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀))
    (h : ∀ n a, val ((x n).step a) = val ((y n).step a)) : x₀.rankMeasure = y₀.rankMeasure :=
  measureExtOfIciEq _ fun a => by
    rw [rankMeasure_Ici_eq_val_step]
    exact le_antisymm (stepBoundInProof_40 hy hx (fun n b => (h n b).ge) a)
      (stepBoundInProof_40 hx hy (fun n b => (h n b).le) a)

theorem exactsLeRflLe (t : ℝ≥0) {x y : L2Filtration L} (h : x ≤ y) : t • x ≤ t • y := fun a => by
  rw [arithmeticActionLeftMulMatrix, arithmeticActionLeftMulMatrix, zModEqCone, zModEqCone]
  split_ifs
  exacts [le_rfl, h _]

theorem exactsLeRflLe_3 (A : ℝ≥0) {x y : L2Filtration L} (h : x ≤ y) : x.truncate A ≤ y.truncate A := fun a => by
  rw [stepIdentity, stepIdentity]
  split_ifs
  exacts [le_rfl, h _, le_rfl]

theorem natAbsIdentity_15 {t : ℝ≥0} (ht : t ≠ 0) (x : L2Filtration L) (c : ℝ) :
    t • x.shift c = (t • x).shift (t * c) := by
  refine L2Filtration.ext (funext fun a => ?_)
  rw [stepBoundInProof ht, natAbsEqStep, natAbsEqStep, stepBoundInProof ht, sub_div,
    mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 ht)]

theorem tendstoGtNatAbs {α : Type*} {l : Filter α} {x : α → L2Filtration L} {c : α → ℝ} {x₀ : L2Filtration L} {c₀ : ℝ}
    (hx : Tendsto x l (𝓝 x₀)) (hc : Tendsto c l (𝓝 c₀)) :
    Tendsto (fun n => (x n).shift (c n)) l (𝓝 (x₀.shift c₀)) := by
  have bound : ∀ n, dist ((x n).shift (c n)) (x₀.shift c₀) ≤ dist (x n) x₀ + |c n - c₀| * √(totalRank L) :=
    fun n => (dist_triangle _ (x₀.shift (c n)) _).trans (add_le_add (distIdentity_17 _ _ _).le
      (distLeMul_4 (abs_nonneg _) (fun a => x₀.anti (by linarith [le_abs_self (c n - c₀)]))
        fun a => x₀.anti (by linarith [neg_abs_le (c n - c₀)])))
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) bound ?_)
  simpa using (tendsto_iff_dist_tendsto_zero.1 hx).add ((hc.sub_const c₀).abs.mul_const √(totalRank L))

end L2Filtration
end ArithmeticProofFramework
