module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.WittLinearExtension.WittFrames.DepthClip
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.RandomIntegerVariables.OfDiscreteIndepFun
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.WittLinearExtension.WittFrames.DistLePow

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits

namespace ConeActMulActionDepthData
variable {R : UltrafilterFilterAtTopUniformOnData} (W : ConeActMulActionDepthData R)
private theorem depthNonneg_3 {𝔭 : valuationSubringInProof} (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) : 0 ≤ 𝔭.depth R := hWeightedHomogeneousComponent.2.1.filterGtLog.2
theorem valueNonneg_101 {𝔭 : valuationSubringInProof} (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) (z x : W.X) : 0 ≤ W.contDiffAtEqFderiv 𝔭 z x := by
  rw [contDiffAtEqFderiv, MetricSpaceZeroMulActionCombClass.matrixIdentity]
  exact sub_nonneg.2 (W.matrixBound_9 𝔭 z x hWeightedHomogeneousComponent)
theorem subgroupEquivMatrixIdentityEq {𝔭 : valuationSubringInProof} (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) (g : ProjectiveVarietiesImpl) (z x : W.X) : W.contDiffAtEqFderiv 𝔭 (g • z) (g • x) = W.contDiffAtEqFderiv 𝔭 z x := by
  rw [contDiffAtEqFderiv, contDiffAtEqFderiv, W.subgroupEquiv_5 𝔭 g x hWeightedHomogeneousComponent, W.subgroupEquiv_6 𝔭 g z _ hWeightedHomogeneousComponent, W.matrixIdentity_11]
private theorem valueEqZero_242 {𝔭 : valuationSubringInProof} (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) (p) : W.limUnderAtTop 𝔭 0 p = 0 := by
  rw [← MetricSpaceZeroMulActionCombClass.zero_smul' (0 : W.X), W.natAbsEqMul 𝔭 0 0 p hWeightedHomogeneousComponent, NNReal.coe_zero, zero_mul]
theorem lamLeDist {𝔭 : valuationSubringInProof} (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) (x : W.X) (p q) : W.limUnderAtTop 𝔭 x p - W.limUnderAtTop 𝔭 x q ≤ idealEqLog x * dist p q := by
  simpa only [W.valueEqZero_242 hWeightedHomogeneousComponent, sub_zero] using W.subLeDist_3 𝔭 x 0 p q hWeightedHomogeneousComponent
theorem subLeDist_12 {𝔭 : valuationSubringInProof} (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) (x y : W.X) (p) :
    W.limUnderAtTop 𝔭 x p - W.limUnderAtTop 𝔭 y p ≤ dist x y * dist p (W.ν 𝔭 0) := by
  simpa only [W.valueEqZero_54 𝔭 _ hWeightedHomogeneousComponent, sub_zero] using W.subLeDist_3 𝔭 x y p (W.ν 𝔭 0) hWeightedHomogeneousComponent
theorem continuousGt_3 {𝔭 : valuationSubringInProof} (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) : Continuous fun q : W.X × W.B 𝔭 => W.limUnderAtTop 𝔭 q.1 q.2 := by
  refine continuous_iff_continuousAt.2 fun p => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (g := fun q => dist q.1 p.1 * dist q.2 (W.ν 𝔭 0) + idealEqLog p.1 * dist q.2 p.2)
    (fun _ => dist_nonneg) (fun q => ?_) ?_
  · have h₁ := W.subLeDist_12 hWeightedHomogeneousComponent q.1 p.1 q.2
    have h₂ := W.subLeDist_12 hWeightedHomogeneousComponent p.1 q.1 q.2
    have h₃ := W.lamLeDist hWeightedHomogeneousComponent p.1 q.2 p.2
    have h₄ := W.lamLeDist hWeightedHomogeneousComponent p.1 p.2 q.2
    rw [dist_comm p.1 q.1] at h₂
    rw [dist_comm p.2 q.2] at h₄
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  · exact (by fun_prop : Continuous fun q : W.X × W.B 𝔭 =>
      dist q.1 p.1 * dist q.2 (W.ν 𝔭 0) + idealEqLog p.1 * dist q.2 p.2).tendsto' p 0 (by simp)
private theorem mulBoundInProof_256 {𝔭 : valuationSubringInProof} (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) (x z : W.X) : W.limUnderAtTop 𝔭 x (W.ν 𝔭 z) ≤ idealEqLog x * idealEqLog z := by
  simpa only [W.valueEqZero_54 𝔭 x hWeightedHomogeneousComponent, sub_zero, W.hDistIdentity_3 𝔭 z hWeightedHomogeneousComponent] using W.lamLeDist hWeightedHomogeneousComponent x (W.ν 𝔭 z) (W.ν 𝔭 0)
theorem powIdentity_77 {𝔭 : valuationSubringInProof} (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) (t : ℝ≥0) (x : W.X) : W.limUnderAtTop 𝔭 x (W.ν 𝔭 (t • x)) = t * idealEqLog x ^ 2 := by
  refine le_antisymm ((W.mulBoundInProof_256 hWeightedHomogeneousComponent x _).trans_eq ?_) (le_of_eq_of_le ?_ (W.matrixBound_9 𝔭 x _ hWeightedHomogeneousComponent))
  · rw [MetricSpaceZeroMulActionCombClass.valuationIdentity_3]
    ring
  · rw [MetricSpaceZeroMulActionCombClass.matrixIdentity_90, MetricSpaceZeroMulActionCombClass.powEqFinrank]
theorem distLeAntisymmEq {𝔭 : valuationSubringInProof} (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) {x z : W.X} (hn : idealEqLog x = idealEqLog z)
    (h : idealEqLog z ^ 2 ≤ W.limUnderAtTop 𝔭 x (W.ν 𝔭 z)) : W.ν 𝔭 x = W.ν 𝔭 z := by
  have hd := W.hDistBound_4 𝔭 x (W.ν 𝔭 z) hWeightedHomogeneousComponent
  rw [W.hDistIdentity_3 𝔭 z hWeightedHomogeneousComponent, hn] at hd
  have zero : dist (W.ν 𝔭 z) (W.ν 𝔭 x) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 zero)).symm
private theorem distLeMul_8 {𝔭 : valuationSubringInProof} (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) (x z : W.X) (t ς : ℝ≥0) :
    ς * W.contDiffAtEqFderiv 𝔭 z (t • x) - ς ^ 2 * (t * idealEqLog z ^ 2 / 2) ≤ W.limUnderAtTop 𝔭 x (W.ν 𝔭 (t • x)) +
      W.limUnderAtTop 𝔭 (ς • z) (W.ν 𝔭 (t • x)) - W.limUnderAtTop 𝔭 (x ⊞ ς • z) (W.ν 𝔭 (t • x)) := by
  have upper := W.mulBoundInProof_256 hWeightedHomogeneousComponent (x ⊞ ς • z) (t • x)
  have box : idealEqLog (x ⊞ ς • z) ^ 2 = idealEqLog x ^ 2 + ς ^ 2 * idealEqLog z ^ 2 + 2 * (ς * matrixInProof x z) := by
    rw [MetricSpaceZeroMulActionCombClass.powEqFinrank, MetricSpaceZeroMulActionCombClass.hMatrixIdentity, ← MetricSpaceZeroMulActionCombClass.powEqFinrank, ← MetricSpaceZeroMulActionCombClass.powEqFinrank, MetricSpaceZeroMulActionCombClass.valuationIdentity_3, MetricSpaceZeroMulActionCombClass.matrixIdentity_90,
      mul_pow]
  have mean : idealEqLog (x ⊞ ς • z) * idealEqLog x ≤ idealEqLog x ^ 2 + ς * matrixInProof x z + ς ^ 2 * idealEqLog z ^ 2 / 2 := by
    nlinarith [sq_nonneg (idealEqLog (x ⊞ ς • z) - idealEqLog x)]
  have mean' := mul_le_mul_of_nonneg_left mean t.coe_nonneg
  rw [MetricSpaceZeroMulActionCombClass.valuationIdentity_3] at upper
  rw [W.powIdentity_77 hWeightedHomogeneousComponent, W.natAbsEqMul 𝔭 ς z _ hWeightedHomogeneousComponent, contDiffAtEqFderiv, MetricSpaceZeroMulActionCombClass.matrixIdentity_9]
  linarith
theorem depthLeD {ι : Type} [Fintype ι] (𝔭 : ι → valuationSubringInProof) (hWeightedHomogeneousComponent : ∀ a, (𝔭 a).SubringLamCondition R)
    (hd : Pairwise fun a a' => (𝔭 a).LinearIndependentCondition_2 R (𝔭 a')) (x z : W.X) (d : ℝ)
    (h : ∀ᶠ ς : ℝ≥0 in 𝓝[>] 0, W.D x + W.D (ς • z) - W.D (x ⊞ ς • z) ≤ ς * d) (t : ι → ℝ≥0) :
    ∑ a, (𝔭 a).depth R * W.contDiffAtEqFderiv (𝔭 a) z (t a • x) ≤ d := by
  set C : ℝ := ∑ a, (𝔭 a).depth R * (t a * idealEqLog z ^ 2 / 2) with hC
  have lim : Tendsto (fun ς : ℝ≥0 => d + ς * C) (𝓝[>] 0) (𝓝 d) :=
    ((by fun_prop : Continuous fun ς : ℝ≥0 => d + ς * C).tendsto' 0 d (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim ?_
  filter_upwards [h, self_mem_nhdsWithin] with ς renamingInProof_10 pos
  have col := W.col 𝔭 (fun a => W.ν (𝔭 a) (t a • x)) x (ς • z) hWeightedHomogeneousComponent hd
  have powNeZero := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (W.distLeMul_8 (hWeightedHomogeneousComponent a) x z (t a) ς) (depthNonneg_3 (hWeightedHomogeneousComponent a))
  have left : ∑ a, (𝔭 a).depth R * (ς * W.contDiffAtEqFderiv (𝔭 a) z (t a • x) - ς ^ 2 * (t a * idealEqLog z ^ 2 / 2)) =
      ς * ∑ a, (𝔭 a).depth R * W.contDiffAtEqFderiv (𝔭 a) z (t a • x) - ς ^ 2 * C := by
    rw [hC, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [left] at powNeZero
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at powNeZero
  exact le_of_mul_le_mul_left (by linarith) (NNReal.coe_pos.2 pos)
theorem distIdentity_95 {𝔭 : valuationSubringInProof} (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) {S : Set W.X} (h : W.ScalarColumnImageDepCondition 𝔭 S) {x y : W.X} (hx : x ∈ S) (hy : y ∈ S) :
    dist (W.ν 𝔭 x) (W.ν 𝔭 y) = dist x y := by
  have h1 := W.subLeDist_3 𝔭 x y (W.ν 𝔭 x) (W.ν 𝔭 y) hWeightedHomogeneousComponent
  have hxx := h x hx x hx
  have hxy := h x hx y hy
  have hyx := h y hy x hx
  have hyyImpl := h y hy y hy
  unfold contDiffAtEqFderiv at hxx hxy hyx hyyImpl
  have hd := MetricSpaceZeroMulActionCombClass.distEqSubmodule x y
  have hc := MetricSpaceZeroMulActionCombClass.matrixIdentity x y
  refine le_antisymm (W.hDistBound 𝔭 x y hWeightedHomogeneousComponent) ?_
  rcases (dist_nonneg : 0 ≤ dist x y).eq_or_lt with h0 | h0
  · rw [← h0]; exact dist_nonneg
  · exact le_of_mul_le_mul_left (by nlinarith) h0
theorem midIdentity_14 {𝔭 : valuationSubringInProof} (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) {S : Set W.X} (h : W.ScalarColumnImageDepCondition 𝔭 S) {x y : W.X} (hx : x ∈ S) (hy : y ∈ S)
    (hm : (1 / 2 : ℝ≥0) • (x ⊞ y) ∈ S) :
    W.ν 𝔭 ((1 / 2 : ℝ≥0) • (x ⊞ y)) = IsCompleteCAT0.mid (W.ν 𝔭 x) (W.ν 𝔭 y) := by
  have left := MetricSpaceZeroMulActionCombClass.distBound_5 x x y
  have right := MetricSpaceZeroMulActionCombClass.distBound_5 y x y
  rw [dist_self] at left
  rw [dist_self, dist_comm y x, dist_comm y] at right
  refine IsCompleteCAT0.pIdentity (by norm_num) ?_ ?_
  · rw [W.distIdentity_95 hWeightedHomogeneousComponent h hx hm, W.distIdentity_95 hWeightedHomogeneousComponent h hx hy]
    exact le_of_sq_le_sq (by linarith) (by positivity)
  · rw [W.distIdentity_95 hWeightedHomogeneousComponent h hm hy, W.distIdentity_95 hWeightedHomogeneousComponent h hx hy]
    exact le_of_sq_le_sq (by linarith) (by positivity)
theorem boundSubsingleton {𝔭 : valuationSubringInProof} (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) (hd : 0 < 𝔭.depth R) {S : Set W.X}
    (h : ∀ x ∈ S, ∀ z ∈ S, ∀ t : ℝ≥0, W.D (x ⊞ t • z) = W.D x + W.D (t • z)) : W.ScalarColumnImageDepCondition 𝔭 S := by
  intro x hx z hz
  have bound := W.depthLeD (fun _ : Unit => 𝔭) (fun _ => hWeightedHomogeneousComponent) Subsingleton.pairwise x z 0
    (Eventually.of_forall fun ς => by rw [h x hx z hz ς, sub_self, mul_zero]) fun _ => 1
  rw [Fintype.sum_unique, one_smul] at bound
  exact le_antisymm (nonpos_of_mul_nonpos_right bound hd) (W.valueNonneg_101 hWeightedHomogeneousComponent z x)
private theorem combEqMid {𝔭 : valuationSubringInProof} (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) {S : Set W.X} (h : W.ScalarColumnImageDepCondition 𝔭 S) {ι : Type} [Fintype ι]
    {Γ : ι → ι → ℝ} (c : CombAddIdentityMatrixCombData W.X ι Γ) (hc : Set.range c.comb ⊆ S) (a b : ι → ℝ≥0) :
    W.ν 𝔭 (c.comb ((1 / 2 : ℝ≥0) • (a + b))) = IsCompleteCAT0.mid (W.ν 𝔭 (c.comb a)) (W.ν 𝔭 (c.comb b)) := by
  have eq : c.comb ((1 / 2 : ℝ≥0) • (a + b)) = (1 / 2 : ℝ≥0) • (c.comb a ⊞ c.comb b) := by
    rw [c.spanIdentityEq, c.addIdentity_7]
  rw [eq]
  exact W.midIdentity_14 hWeightedHomogeneousComponent h (hc ⟨a, rfl⟩) (hc ⟨b, rfl⟩) (hc ⟨_, eq⟩)
theorem distLeE_3 {𝔭 : valuationSubringInProof} (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) (x x' : W.X) (e N : ℝ)
    (h : ∀ m : ℕ, ∃ (y : Fin m → W.X) (S S' : Set W.X), W.ScalarColumnImageDepCondition 𝔭 S ∧ W.ScalarColumnImageDepCondition 𝔭 S' ∧
      (∀ l, idealEqLog (y l) ≤ N) ∧ Pairwise (fun l l' => matrixInProof (y l) (y l') = 0) ∧
      (∃ (Γ Γ' : Option (Fin m) → Option (Fin m) → ℝ) (c : CombAddIdentityMatrixCombData W.X _ Γ) (c' : CombAddIdentityMatrixCombData W.X _ Γ'),
        Set.range c.comb ⊆ S ∧ Set.range c'.comb ⊆ S' ∧ c.comb (Pi.single none 1) = x ∧
        c'.comb (Pi.single none 1) = x' ∧
        ∀ l, c.comb (Pi.single (some l) 1) = y l ∧ c'.comb (Pi.single (some l) 1) = y l) ∧
      ∀ l, dist (W.ν 𝔭 (x ⊞ y l)) (W.ν 𝔭 (x' ⊞ y l)) ≤ e) :
    dist (W.ν 𝔭 x) (W.ν 𝔭 x') ≤ e := by
  have small : Tendsto (fun j : ℕ => √((1 / 2) ^ j * N ^ 2)) atTop (𝓝 0) := by
    simpa only [zero_mul, Real.sqrt_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_const (N ^ 2)).sqrt
  have lim := (small.add_const e).add small
  rw [zero_add, add_zero] at lim
  refine ge_of_tendsto' lim fun j => ?_
  obtain ⟨y, S, S', hS, hS', hN, supportIdentity, ⟨Γ, Γ', c, c', hc, hc', rfl, rfl, hy⟩, he⟩ := h (2 ^ j)
  have isOpenMemTarget := SumRangeAddCombTheory.distLePow_18 c j (Pi.single none 1) (fun l => Pi.single (some l) 1) (N := N)
    (by simpa only [(hy _).1] using hN) (by simpa only [(hy _).1] using supportIdentity)
  have valuationIff_2 := SumRangeAddCombTheory.distLePow_18 c' j (Pi.single none 1) (fun l => Pi.single (some l) 1) (N := N)
    (by simpa only [(hy _).2] using hN) (by simpa only [(hy _).2] using supportIdentity)
  have meanInProof := SumRangeAddCombTheory.distLeE_4 (f := fun a => W.ν 𝔭 (c.comb a)) (f' := fun a => W.ν 𝔭 (c'.comb a)) (e := e)
    (W.combEqMid hWeightedHomogeneousComponent hS c hc) (W.combEqMid hWeightedHomogeneousComponent hS' c' hc') j
    (fun l => Pi.single none 1 + Pi.single (some l) 1) (fun l => Pi.single none 1 + Pi.single (some l) 1)
    (by simpa only [c.addIdentity_7, c'.addIdentity_7, (hy _).1, (hy _).2] using he)
  refine (dist_triangle4 _ _ _ _).trans (add_le_add (add_le_add ((W.hDistBound 𝔭 _ _ hWeightedHomogeneousComponent).trans isOpenMemTarget) meanInProof) ?_)
  rw [dist_comm]
  exact (W.hDistBound 𝔭 _ _ hWeightedHomogeneousComponent).trans valuationIff_2
theorem distBound_112 {𝔭 : valuationSubringInProof} (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) (x' x'' ω : W.X) (h : matrixInProof x' ω ≤ matrixInProof x'' ω) :
    dist (W.ν 𝔭 (x' ⊞ ω)) (W.ν 𝔭 (x'' ⊞ ω)) ^ 2 ≤ 8 * dist (W.ν 𝔭 x') (W.ν 𝔭 x'') * idealEqLog ω +
      4 * dist (W.ν 𝔭 x') (W.ν 𝔭 x'') ^ 2 + 8 * W.contDiffAtEqFderiv 𝔭 ω x' := by
  set p := W.ν 𝔭 x' with hp
  set q' := W.ν 𝔭 (x' ⊞ ω) with hq'
  set q'' := W.ν 𝔭 (x'' ⊞ ω) with hq''
  set δ := dist p (W.ν 𝔭 x'') with hδ
  have δ0 : 0 ≤ δ := dist_nonneg
  have valuationIff_2 : dist p q' ≤ idealEqLog ω + δ := by
    linarith [W.hDistBound 𝔭 x' (x' ⊞ ω) hWeightedHomogeneousComponent, MetricSpaceZeroMulActionCombClass.distBound_71 x' ω]
  have hDistEqBy_20 : dist p q'' ≤ idealEqLog ω + δ := by
    linarith [W.hDistBound 𝔭 x'' (x'' ⊞ ω) hWeightedHomogeneousComponent, MetricSpaceZeroMulActionCombClass.distBound_71 x'' ω, dist_triangle p (W.ν 𝔭 x'') q'']
  have low : ∀ x, matrixInProof x ω + idealEqLog ω ^ 2 ≤ W.limUnderAtTop 𝔭 ω (W.ν 𝔭 (x ⊞ ω)) := fun x => by
    rw [MetricSpaceZeroMulActionCombClass.powEqFinrank, MetricSpaceZeroMulActionCombClass.matrixIdentity]
    exact (MetricSpaceZeroMulActionCombClass.hMatrixBound_8 ω x ω).trans (W.matrixBound_9 𝔭 ω _ hWeightedHomogeneousComponent)
  have hMatrixEqBy_45 : matrixInProof x' ω + idealEqLog ω ^ 2 ≤ W.limUnderAtTop 𝔭 ω (IsCompleteCAT0.mid q' q'') := by
    refine le_trans ?_ (W.distSubZero 𝔭 ω hWeightedHomogeneousComponent q' q'' (1 / 2) (by norm_num))
    linarith [low x', low x'']
  have signIdentity : idealEqLog ω ^ 2 - dist p (IsCompleteCAT0.mid q' q'') ^ 2 ≤ 2 * W.contDiffAtEqFderiv 𝔭 ω x' := by
    have evalBoundInProof := W.lamLeDist hWeightedHomogeneousComponent ω (IsCompleteCAT0.mid q' q'') p
    rw [dist_comm _ p] at evalBoundInProof
    rw [contDiffAtEqFderiv, ← hp]
    nlinarith [sq_nonneg (idealEqLog ω - dist p (IsCompleteCAT0.mid q' q''))]
  have cn := IsCompleteCAT0.distBound_20 q' q'' p
  have sq' := pow_le_pow_left₀ dist_nonneg valuationIff_2 2
  have hPowLePowLeftIdentity_4 := pow_le_pow_left₀ dist_nonneg hDistEqBy_20 2
  linarith

end ConeActMulActionDepthData

end ArithmeticProofFramework.Ultralimits
