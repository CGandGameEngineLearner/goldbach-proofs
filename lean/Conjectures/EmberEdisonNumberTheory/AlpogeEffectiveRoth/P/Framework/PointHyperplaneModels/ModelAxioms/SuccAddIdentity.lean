module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Action

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0

section Cone
variable {X Y : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] [MetricSpace Y] [RadialMetricAction Y] [IsCompleteCAT0 Y]
def IsometryEquivCondition (x : ℕ → X) : Prop :=
  ∀ i j, ∃ f : X → X, Isometry f ∧ (∀ (c : ℝ≥0) y, f (c • y) = c • f y) ∧ ∀ n, f (x n) = x (Equiv.swap i j n)
def trdegEqCardinal (x : ℕ → X) : X := haveI : Nonempty X := ⟨0⟩; limUnder atTop (distLimUnder x)
def succAddIdentity (x : ℕ → X) : ℕ → X
  | 0 => 0
  | n + 1 => succAddIdentity x n ⊞₂ x n
theorem succAddIdentityEq (x : ℕ → X) (n : ℕ) : succAddIdentity x n = succBoxMem x n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [succAddIdentity, succBoxMem, ih]
theorem addIdentity_294 (x : ℕ → X) (n : ℕ) : succAddIdentity x (n + 1) = ((n : ℝ≥0) + 1) • distLimUnder x n := by
  rw [addIdentity_52, succAddIdentityEq, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
theorem rangeLeMatrix_3 (x : ℕ → X) (n : ℕ) (ξ : X) : ∑ i ∈ Finset.range n, conePairing (x i) ξ ≤ conePairing (succAddIdentity x n) ξ := by
  simpa only [succAddIdentityEq, matrixIdentity ξ] using rangeLeMatrix ξ x n
variable {x : ℕ → X}

private structure DistEqDistVarVarData (x : ℕ → X) (p : X) : Prop where
  dist_eq : ∀ i, dist p (x i) = dist p (x 0)
  var : ∀ y r, (∀ᶠ i in atTop, dist y (x i) ≤ r) → dist y p ^ 2 + dist p (x 0) ^ 2 ≤ r ^ 2

omit [IsCompleteCAT0 X] in
private theorem valueEqZero_691 {f : X → X} (hs : ∀ (c : ℝ≥0) y, f (c • y) = c • f y) : f 0 = 0 := by
  simpa using hs 0 0

omit [IsCompleteCAT0 X] in
theorem IsometryEquivCondition.addMonoidAlgebraEqSupport (h : IsometryEquivCondition x) (i : ℕ) : radius (x i) = radius (x 0) := by
  obtain ⟨f, hf, hs, hx⟩ := h 0 i
  rw [radius, radius, ← hf.dist_eq (x 0), hx, valueEqZero_691 hs, Equiv.swap_apply_left]

omit [RadialMetricAction X] [IsCompleteCAT0 X] in
private theorem distIdentity_115 {f : X → X} (hf : Isometry f) {i j : ℕ} (hx : ∀ n, f (x n) = x (Equiv.swap i j n))
    {y : X} (hy : f y = y) : dist y (x i) = dist y (x j) := by
  rw [← hf.dist_eq y, hy, hx, Equiv.swap_apply_left]

private def grpOver (x : ℕ → X) (n : ℕ) : X :=
  haveI : Nonempty X := ⟨0⟩; distBoundInter (Finset.range (n + 1)) (fun _ => 1 / ((n : ℝ) + 1)) x

private theorem rangeEqOne_3 (n : ℕ) : ∑ _i ∈ Finset.range (n + 1), 1 / ((n : ℝ) + 1) = 1 := by
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_succ, mul_one_div_cancel (by positivity)]

private theorem IsometryEquivCondition.distIdentity_129 (h : IsometryEquivCondition x) {n i : ℕ} (hi : i ≤ n) :
    dist (grpOver x n) (x i) = dist (grpOver x n) (x 0) := by
  have : Nonempty X := ⟨0⟩
  obtain ⟨f, hf, -, hx⟩ := h i 0
  refine distIdentity_115 hf hx ?_
  have pos : ∀ k ∈ Finset.range (n + 1), 0 ≤ 1 / ((n : ℝ) + 1) := fun _ _ => by positivity
  rw [grpOver, kMembershipRangeGt _ _ _ pos (rangeEqOne_3 n) hf]
  simp only [hx]
  refine sumEquivBIdentityGt _ _ _ pos (rangeEqOne_3 n) _ (Equiv.swap i 0) fun k => ?_
  rw [Equiv.swap_apply_def]
  split_ifs <;> simp only [Finset.mem_range] <;> omega

private theorem IsometryEquivCondition.distLeRange_4 (h : IsometryEquivCondition x) (n : ℕ) (y : X) : dist y (grpOver x n) ^ 2 + dist (grpOver x n) (x 0) ^ 2 ≤
    1 / ((n : ℝ) + 1) * ∑ i ∈ Finset.range (n + 1), dist y (x i) ^ 2 := by
  have : Nonempty X := ⟨0⟩
  have var : dist y (grpOver x n) ^ 2 + ∑ i ∈ Finset.range (n + 1), 1 / ((n : ℝ) + 1) * dist (grpOver x n) (x i) ^ 2 ≤ _ :=
    distBound_36 _ _ x (fun _ _ => by positivity) (rangeEqOne_3 n) y
  rw [Finset.sum_congr rfl fun i hi => by rw [h.distIdentity_129 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))],
    ← Finset.sum_mul, rangeEqOne_3, one_mul, ← Finset.mul_sum] at var
  exact var

private theorem IsometryEquivCondition.distLePow_49 (h : IsometryEquivCondition x) (n : ℕ) {y : X} {r : ℝ} (hy : ∀ i ≤ n, dist y (x i) = r) :
    dist y (grpOver x n) ^ 2 + dist (grpOver x n) (x 0) ^ 2 ≤ r ^ 2 := by
  have var := h.distLeRange_4 n y
  rwa [Finset.sum_congr rfl fun i hi => by rw [hy i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))], Finset.mul_sum,
    ← Finset.sum_mul, rangeEqOne_3, one_mul] at var

private theorem IsometryEquivCondition.cauchySeqGrpOver (h : IsometryEquivCondition x) : CauchySeq (grpOver x) := by
  have step : ∀ {n m}, n ≤ m →
      dist (grpOver x m) (grpOver x n) ^ 2 + dist (grpOver x n) (x 0) ^ 2 ≤ dist (grpOver x m) (x 0) ^ 2 :=
    fun hnm => h.distLePow_49 _ fun i hi => h.distIdentity_129 (hi.trans hnm)
  have mono : Monotone fun n => dist (grpOver x n) (x 0) ^ 2 := fun n m hnm => by
    linarith [step hnm, sq_nonneg (dist (grpOver x m) (grpOver x n))]
  have bdd : BddAbove (Set.range fun n => dist (grpOver x n) (x 0) ^ 2) := by
    refine ⟨radius (x 0) ^ 2, Set.forall_mem_range.2 fun n => ?_⟩
    have := h.distLePow_49 n (y := 0) fun i _ => (dist_comm _ _).trans (h.addMonoidAlgebraEqSupport i)
    linarith [sq_nonneg (dist 0 (grpOver x n))]
  have rangeBound_2 := (tendsto_atTop_ciSup mono bdd).cauchySeq
  rw [Metric.cauchySeq_iff'] at rangeBound_2 ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := rangeBound_2 (ε ^ 2) (by positivity)
  refine ⟨N, fun n hn => lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
  linarith [step hn, (abs_lt.1 (hN n hn)).2]

private theorem IsometryEquivCondition.aevalEqMvPolynomial (h : IsometryEquivCondition x) : ∃ p, DistEqDistVarVarData x p := by
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete h.cauchySeqGrpOver
  refine ⟨p, fun i => ?_, fun y r hy => ?_⟩
  · refine tendsto_nhds_unique_of_eventuallyEq (hp.dist tendsto_const_nhds) (hp.dist tendsto_const_nhds) ?_
    filter_upwards [eventually_ge_atTop i] with n hn using h.distIdentity_129 hn
  · have integralIdentityCoeffIdentity : Tendsto (fun i => max (dist y (x i) ^ 2) (r ^ 2)) atTop (𝓝 (r ^ 2)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hy] with i hi using (max_eq_right (pow_le_pow_left₀ dist_nonneg hi 2)).symm
    refine le_of_tendsto_of_tendsto' (((tendsto_const_nhds.dist hp).pow 2).add ((hp.dist tendsto_const_nhds).pow 2))
      (integralIdentityCoeffIdentity.cesaro.comp (tendsto_add_atTop_nat 1)) fun n => (h.distLeRange_4 n y).trans ?_
    rw [Function.comp_apply, Nat.cast_succ, one_div]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => le_max_left _ _) (by positivity)

omit [RadialMetricAction X] [IsCompleteCAT0 X] in
private theorem DistEqDistVarVarData.yEqP {p y : X} (hp : DistEqDistVarVarData x p)
    (hy : ∀ᶠ i in atTop, dist y (x i) ≤ dist p (x 0)) : y = p := by
  have := hp.var y _ hy
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))

omit [RadialMetricAction X] [IsCompleteCAT0 X] in
private theorem DistEqDistVarVarData.isLocalRingIdentity {p : X} (hp : DistEqDistVarVarData x p) {f : X → X} (hf : Isometry f)
    (hx : ∀ᶠ i in atTop, f (x i) = x i) : f p = p := by
  refine hp.yEqP ?_
  filter_upwards [hx] with i hi
  rw [← hi, hf.dist_eq, hp.dist_eq]

private theorem equivEqN_2 (i j : ℕ) : ∀ᶠ n in atTop, Equiv.swap i j n = n := by
  filter_upwards [eventually_gt_atTop i, eventually_gt_atTop j] with n hi hj
  exact Equiv.swap_apply_of_ne_of_ne hi.ne' hj.ne'

omit [IsCompleteCAT0 X] in
private theorem DistEqDistVarVarData.distBound_274 {p y : X} (hp : DistEqDistVarVarData x p) (h : IsometryEquivCondition x) {i : ℕ}
    (hy : ∀ᶠ j in atTop, ∀ f : X → X, Isometry f → (∀ (c : ℝ≥0) y, f (c • y) = c • f y) →
      (∀ n, f (x n) = x (Equiv.swap j i n)) → f y = y) :
    dist y p ^ 2 + dist p (x i) ^ 2 ≤ dist y (x i) ^ 2 := by
  rw [hp.dist_eq i]
  refine hp.var y _ (hy.mono fun j hj => ?_)
  obtain ⟨f, hf, hs, hx⟩ := h j i
  exact (distIdentity_115 hf hx (hj f hf hs hx)).le

private theorem DistEqDistVarVarData.distBound_148 {p : X} (hp : DistEqDistVarVarData x p) (h : IsometryEquivCondition x) (n : ℕ) :
    dist (distLimUnder x n) p ^ 2 ≤ dist p (x 0) ^ 2 / (n + 1) := by
  refine distLePow_9 n (fun i _ => ((dist_comm _ _).trans (hp.dist_eq i)).le) fun i _ => hp.distBound_274 h ?_
  filter_upwards [eventually_gt_atTop i] with j hj f hf _ hx
  refine eq_of_dist_eq_zero (le_antisymm ?_ dist_nonneg)
  rw [succDistGt hf]
  refine distLeR_3 i fun k hk => ?_
  rw [hx, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), dist_self]

private theorem DistEqDistVarVarData.tendstoGtAtTop_5 {p : X} (hp : DistEqDistVarVarData x p) (h : IsometryEquivCondition x) : Tendsto (distLimUnder x) atTop (𝓝 p) := by
  have hkjInProof : Tendsto (fun n : ℕ => √(dist p (x 0) ^ 2 / (n + 1))) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero, Real.sqrt_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (dist p (x 0) ^ 2)).sqrt
  exact tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => Real.le_sqrt_of_sq_le (hp.distBound_148 h n)) hkjInProof)

private theorem IsometryEquivCondition.limUnderEq (h : IsometryEquivCondition x) : DistEqDistVarVarData x (trdegEqCardinal x) := by
  obtain ⟨p, hp⟩ := h.aevalEqMvPolynomial
  rwa [trdegEqCardinal, (hp.tendstoGtAtTop_5 h).limUnder_eq]

theorem IsometryEquivCondition.distBound_148 (h : IsometryEquivCondition x) (n : ℕ) :
    dist (distLimUnder x n) (trdegEqCardinal x) ^ 2 ≤ dist (x 0) (trdegEqCardinal x) ^ 2 / (n + 1) := by
  rw [dist_comm (x 0)]
  exact h.limUnderEq.distBound_148 h n
theorem IsometryEquivCondition.tendstoGtAtTop_5 (h : IsometryEquivCondition x) : Tendsto (distLimUnder x) atTop (𝓝 (trdegEqCardinal x)) := h.limUnderEq.tendstoGtAtTop_5 h
theorem IsometryEquivCondition.isometryEquivEq (h : IsometryEquivCondition x) {f : X → X} (hf : Isometry f) (hx : ∀ᶠ i in atTop, f (x i) = x i) :
    f (trdegEqCardinal x) = trdegEqCardinal x := h.limUnderEq.isLocalRingIdentity hf hx
theorem IsometryEquivCondition.monoMatrixEq (h : IsometryEquivCondition x) {f : X → X} (hf : Isometry f) {i j : ℕ}
    (hx : ∀ n, f (x n) = x (Equiv.swap i j n)) : f (trdegEqCardinal x) = trdegEqCardinal x :=
  h.isometryEquivEq hf ((equivEqN_2 i j).mono fun n hn => by rw [hx, hn])
theorem IsometryEquivCondition.matrixEqPow_11 (h : IsometryEquivCondition x) (i : ℕ) : conePairing (x i) (trdegEqCardinal x) = radius (trdegEqCardinal x) ^ 2 := by
  have mvPolynomialEqLam : ∀ t : ℝ≥0, dist (t • trdegEqCardinal x) (trdegEqCardinal x) ^ 2 + dist (trdegEqCardinal x) (x i) ^ 2 ≤ dist (t • trdegEqCardinal x) (x i) ^ 2 := fun t =>
    h.limUnderEq.distBound_274 h (.of_forall fun j f hf hs hx => by rw [hs, h.monoMatrixEq hf hx])
  have h₀ := mvPolynomialEqLam 0
  have h₂ := mvPolynomialEqLam 2
  simp only [integrableOnEqIoi, valuationIdentity_3, matrixIdentity_4, matrixEqPow, matrixIdentity (trdegEqCardinal x), NNReal.coe_zero, NNReal.coe_ofNat] at h₀ h₂
  linarith
theorem IsometryEquivCondition.distEqPow_5 (h : IsometryEquivCondition x) (i : ℕ) : dist (x i) (trdegEqCardinal x) ^ 2 = radius (x 0) ^ 2 - radius (trdegEqCardinal x) ^ 2 := by
  rw [integrableOnEqIoi, h.matrixEqPow_11, h.addMonoidAlgebraEqSupport]; ring
theorem IsometryEquivCondition.leOfSqLeSqSqNonnegLe (h : IsometryEquivCondition x) : radius (trdegEqCardinal x) ≤ radius (x 0) :=
  le_of_sq_le_sq (by linarith [h.distEqPow_5 0, sq_nonneg (dist (x 0) (trdegEqCardinal x))]) (valueNonneg _)
theorem IsometryEquivCondition.cMembership_2 (h : IsometryEquivCondition x) {C : Set X} (hC : IsClosedConvexNonempty C) (hx : ∀ᶠ i in atTop, x i ∈ C) : trdegEqCardinal x ∈ C := by
  have : proj C (trdegEqCardinal x) = trdegEqCardinal x := by
    refine h.limUnderEq.yEqP (hx.mono fun i hi => ?_)
    have := (lipschitzWithProj hC).dist_le_mul (trdegEqCardinal x) (x i)
    rwa [projEqX hC hi, NNReal.coe_one, one_mul, h.limUnderEq.dist_eq] at this
  exact this ▸ projMembership hC _
theorem matrixBound_179 {ξ : X} {t : ℝ} (ne : ∃ z, t ≤ conePairing z ξ) : IsClosedConvexNonempty {z | t ≤ conePairing z ξ} := by
  refine ⟨isClosed_le continuous_const (continuousGtMatrix.comp (Continuous.prodMk_left ξ)), fun y hy z hz s hs => ?_, ne⟩
  have := matrixInProof_147 ξ y z s hs
  simp only [Set.mem_ofPred_eq, matrixIdentity _ ξ] at hy hz ⊢
  nlinarith [hs.1, hs.2]
theorem IsometryEquivCondition.tLeMatrix (h : IsometryEquivCondition x) {ξ : X} {t : ℝ} (ht : ∀ᶠ i in atTop, t ≤ conePairing (x i) ξ) : t ≤ conePairing (trdegEqCardinal x) ξ :=
  h.cMembership_2 (matrixBound_179 (ht.exists.elim fun i hi => ⟨x i, hi⟩)) ht
theorem IsometryEquivCondition.impCompApplyEq (h : IsometryEquivCondition x) (ι : ℕ ↪ ℕ) : IsometryEquivCondition (x ∘ ι) ∧ trdegEqCardinal (x ∘ ι) = trdegEqCardinal x := by
  have h' : IsometryEquivCondition (x ∘ ι) := fun i j => (h (ι i) (ι j)).imp fun f ⟨hf, hs, hx⟩ =>
    ⟨hf, hs, fun n => by rw [Function.comp_apply, hx, ι.injective.swap_apply, Function.comp_apply]⟩
  have const : ∀ i, dist (trdegEqCardinal (x ∘ ι)) (x i) = dist (trdegEqCardinal (x ∘ ι)) (x (ι 0)) := fun i => by
    obtain ⟨f, hf, -, hx⟩ := h i (ι 0)
    refine distIdentity_115 hf hx (h'.isometryEquivEq hf ?_)
    filter_upwards [ι.injective.nat_tendsto_atTop.eventually (equivEqN_2 i (ι 0))] with n hn
    rw [Function.comp_apply, hx, hn]
  refine ⟨h', h.limUnderEq.yEqP (.of_forall fun i => ?_)⟩
  have := h'.limUnderEq.var (trdegEqCardinal x) _ (.of_forall fun k => (h.limUnderEq.dist_eq (ι k)).le)
  rw [const]
  exact le_of_sq_le_sq (le_trans (le_add_of_nonneg_left (sq_nonneg _)) this) dist_nonneg
theorem IsometryEquivCondition.limTendstoEq (h : IsometryEquivCondition x) {f : X → Y} (hf : Isometry f) : f (trdegEqCardinal x) = trdegEqCardinal (f ∘ x) := by
  have lim : Tendsto (distLimUnder (f ∘ x)) atTop (𝓝 (f (trdegEqCardinal x))) :=
    ((hf.continuous.tendsto _).comp h.tendstoGtAtTop_5).congr fun n => succDistGt hf x n
  exact lim.limUnder_eq.symm
theorem tNonpos {ξ : X} {C t : ℝ} (h : ∀ n, radius (succAddIdentity x n) ^ 2 ≤ C * n) (ht : ∀ i, t ≤ conePairing (x i) ξ) :
    t ≤ 0 := by
  refine le_of_not_gt fun pos => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (max (C * radius ξ ^ 2 / t ^ 2) 0)
  have n0 : (0 : ℝ) < n := (le_max_right _ _).trans_lt hn
  have factorialBound : C * radius ξ ^ 2 < n * t ^ 2 := (div_lt_iff₀ (by positivity)).1 ((le_max_left _ _).trans_lt hn)
  have low : n * t ≤ radius (succAddIdentity x n) * radius ξ := by
    have := Finset.card_nsmul_le_sum (Finset.range n) _ t fun i _ => ht i
    rw [Finset.card_range, nsmul_eq_mul] at this
    exact this.trans ((rangeLeMatrix_3 x n ξ).trans ((le_abs_self _).trans (matrixLeMul _ _)))
  have sq := pow_le_pow_left₀ (by positivity) low 2
  have := mul_le_mul_of_nonneg_right (h n) (sq_nonneg (radius ξ))
  nlinarith [mul_lt_mul_of_pos_left factorialBound n0]

private theorem IsometryEquivCondition.addIdentity_445 (h : IsometryEquivCondition x) (r : ℝ≥0) :
    IsometryEquivCondition (fun i => r • trdegEqCardinal x ⊞₂ x i) ∧ trdegEqCardinal (fun i => r • trdegEqCardinal x ⊞₂ x i) = (r + 1) • trdegEqCardinal x := by
  have h' : IsometryEquivCondition fun i => r • trdegEqCardinal x ⊞₂ x i := fun i j => (h i j).imp fun f ⟨hf, hs, hx⟩ =>
    ⟨hf, hs, fun n => by rw [boxMidEq hf.lipschitzWith hs (hf.dist_eq _ _), hs, h.monoMatrixEq hf hx, hx]⟩
  refine ⟨h', ?_⟩
  obtain ⟨q, hq⟩ : ∃ q, q = trdegEqCardinal fun i => r • trdegEqCardinal x ⊞₂ x i := ⟨_, rfl⟩
  have split : ∀ y : X, (r + 1) • y = r • y ⊞₂ y := fun y => by rw [← addIdentity_5, one_smul]
  have isOpenMemTarget : ∀ i, dist q (r • trdegEqCardinal x ⊞₂ x i) ≤ dist (trdegEqCardinal x) (x 0) := fun i => by
    have := h'.limUnderEq.var ((r + 1) • trdegEqCardinal x) (dist (trdegEqCardinal x) (x 0)) (.of_forall fun k => by
      simpa only [split, dist_self, zero_add, h.limUnderEq.dist_eq k] using distBound (r • trdegEqCardinal x) (trdegEqCardinal x) (r • trdegEqCardinal x) (x k))
    rw [← h'.limUnderEq.dist_eq i, ← hq] at this
    exact le_of_sq_le_sq (le_trans (le_add_of_nonneg_left (sq_nonneg _)) this) dist_nonneg
  have ne : r + 1 ≠ 0 := by positivity
  have back : (r + 1)⁻¹ • q = trdegEqCardinal x := by
    refine h.limUnderEq.yEqP (.of_forall fun i => ?_)
    refine le_of_mul_le_mul_left (a := ((r + 1 : ℝ≥0) : ℝ)) ?_ (by positivity)
    have h₁ := distBound (r • trdegEqCardinal x) (x i) (r • x i) (x i)
    rw [dist_self, RadialMetricAction.distIdentity, h.limUnderEq.dist_eq i, ← split] at h₁
    have h₂ := dist_triangle q (r • trdegEqCardinal x ⊞₂ x i) ((r + 1) • x i)
    rw [← RadialMetricAction.distIdentity, smul_inv_smul₀ ne]
    push_cast
    linarith [isOpenMemTarget i]
  rw [← hq, ← back, smul_inv_smul₀ ne]

private theorem matrixIdentity_121 (b y : X) (r : ℝ≥0) : conePairing b (r • b ⊞₂ y) = r * radius b ^ 2 + conePairing b y := by
  obtain rfl | ne := eq_or_ne r 0
  · simp
  have e : conePairing (r • b) (r • b ⊞₂ y) = radius (r • b) ^ 2 + conePairing (r • b) y := by
    rw [conePairing, powEqMatrix, distIdentity_4]; ring
  rw [matrixIdentity_4, matrixIdentity_4, valuationIdentity_3] at e
  exact mul_left_cancel₀ (NNReal.coe_ne_zero.2 ne) (by linarith)

private theorem IsometryEquivCondition.matrixLeDist_8 (h : IsometryEquivCondition x) {n : ℕ} {y : X}
    (hy : ∀ᶠ j in atTop, ∀ f : X → X, Isometry f → (∀ (c : ℝ≥0) y, f (c • y) = c • f y) →
      (∀ k, f (x k) = x (Equiv.swap j n k)) → f y = y) (r : ℝ≥0) :
    radius (x n) ^ 2 + radius y ^ 2 - 2 * conePairing y (trdegEqCardinal x) ≤ dist (r • trdegEqCardinal x ⊞₂ x n) (r • trdegEqCardinal x ⊞₂ y) ^ 2 := by
  obtain ⟨h', e⟩ := h.addIdentity_445 r
  have le : conePairing (r • trdegEqCardinal x ⊞₂ x n) (r • trdegEqCardinal x ⊞₂ y) ≤ conePairing ((r + 1) • trdegEqCardinal x) (r • trdegEqCardinal x ⊞₂ y) := by
    refine e ▸ h'.tLeMatrix (hy.mono fun j hj => ?_)
    obtain ⟨f, hf, hs, hx⟩ := h j n
    have box : ∀ z, f (r • trdegEqCardinal x ⊞₂ z) = r • trdegEqCardinal x ⊞₂ f z := fun z => by
      rw [boxMidEq hf.lipschitzWith hs (hf.dist_eq _ _), hs, h.monoMatrixEq hf hx]
    rw [← matrixIdentity_120 hf (valueEqZero_691 hs) (r • trdegEqCardinal x ⊞₂ x j), box, box, hj f hf hs hx, hx, Equiv.swap_apply_left]
  rw [matrixIdentity_4, matrixIdentity_121] at le
  rw [integrableOnEqIoi, powEqMatrix, powEqMatrix, matrixIdentity_4, matrixIdentity_4, valuationIdentity_3, matrixIdentity _ (x n), h.matrixEqPow_11, matrixIdentity y]
  push_cast at le
  linarith

omit [RadialMetricAction X] [RadialMetricAction Y] in
private theorem distBound_232 {c : X → Y} (hc : LipschitzWith 1 c) (u v : X) :
    dist (c (mid u v)) (mid (c u) (c v)) ^ 2 ≤ (dist u v ^ 2 - dist (c u) (c v) ^ 2) / 4 := by
  have mulMemOfReal : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have h₁ := hc.dist_le_mul (mid u v) u
  have h₂ := hc.dist_le_mul (mid u v) v
  rw [NNReal.coe_one, one_mul, dist_comm (mid u v), mid, distIdentity_13 u v mulMemOfReal] at h₁
  rw [NNReal.coe_one, one_mul, mid, distIdentity_16 u v mulMemOfReal] at h₂
  have h₃ := pow_le_pow_left₀ dist_nonneg h₁ 2
  have h₄ := pow_le_pow_left₀ dist_nonneg h₂ 2
  have := distBound_20 (c u) (c v) (c (geodesicPoint u v (1 / 2)))
  rw [mid] at ⊢
  linarith

section IsAdmissibleWindow
variable {n n' y z : X} (o : n ⊞₂ n' = 0) (hy : IdealIndRenameBindData n n' y) (hz : IdealIndRenameBindData n n' z)
include o hy
private theorem boxSmul (a : ℝ≥0) : IdealIndRenameBindData n n' (y ⊞₂ a • n) := hy.box o ((matrixIdentitySmul o).smul a)
private theorem addIdentity_598 (a t : ℝ≥0) : y ⊞₂ a • n ⊞₂ (a + t) • n' = y ⊞₂ t • n' := by
  have o' : n' ⊞₂ n = 0 := (boxMidIdentityEq _ _).trans o
  rw [← (IdealIndRenameBindData.addIdentity_25 o' (boxSmul o hy a).symm a t).1, IdealIndRenameBindData.equivEqZero (valueEqZero_12 o a) (hy.stepCondition a)]
include hz
private theorem addIdentity_483 (a t : ℝ≥0) : (y ⊞₂ a • n) ⊞₂ (z ⊞₂ t • n) = (y ⊞₂ z) ⊞₂ (a + t) • n := by
  rw [← IdealIndRenameBindData.elimInProof (valueEqZero_12 o t) ((boxSmul o hy a).stepCondition t) (hz.stepCondition t), boxMidIdentityEq _ z,
    ← IdealIndRenameBindData.elimInProof (valueEqZero_12 o a) (hz.stepCondition a) (hy.stepCondition a), boxMidIdentityEq z, (IdealIndRenameBindData.addIdentity_25 o (hy.box o hz) a t).1]
end IsAdmissibleWindow

private structure EqnCondition (c : X → Y) (b : X) (b' : Y) : Prop where
  evalBoundInProof : LipschitzWith 1 c
  smul : ∀ (a : ℝ≥0) y, c (a • y) = a • c y
  addMonoidAlgebraEqSupport : ∀ y, radius (c y) = radius y
  topInProof : c b ⊞₂ b' = 0
  par : ∀ y, IdealIndRenameBindData (c b) b' (c y)
  lowIdentity : ∀ y, conePairing (c y) (c b) = conePairing y b
  dist_eq : ∀ y z, Tendsto (fun r : ℝ≥0 => dist (r • b ⊞₂ y) (r • b ⊞₂ z)) atTop (𝓝 (dist (c y) (c z)))

namespace EqnCondition
variable {c : X → Y} {b : X} {b' : Y}
private theorem valueEqZero_32 (hc : EqnCondition c b b') : b' ⊞₂ c b = 0 := (boxMidIdentityEq _ _).trans hc.topInProof
private theorem evalBoundSmulEq (hc : EqnCondition c b b') (y : X) (r : ℝ≥0) : c (y ⊞₂ r • b) = c y ⊞₂ r • c b := by
  rw [boxMidEq hc.evalBoundInProof hc.smul, hc.smul]
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, integrableOnEqIoi, integrableOnEqIoi, hc.addMonoidAlgebraEqSupport, hc.addMonoidAlgebraEqSupport, hc.smul, matrixIdentity_2,
    matrixIdentity_2, hc.lowIdentity]
private theorem tendstoGeDist (hc : EqnCondition c b b') (y z : X) : Tendsto (fun r : ℝ≥0 =>
    dist (c ((y ⊞₂ r • b) ⊞₂ (z ⊞₂ r • b))) ((c y ⊞₂ c z) ⊞₂ (r + r) • c b)) atTop (𝓝 0) := by
  have lim : Tendsto (fun r : ℝ≥0 => √(dist (r • b ⊞₂ y) (r • b ⊞₂ z) ^ 2 - dist (c y) (c z) ^ 2)) atTop (𝓝 0) := by
    have := (((hc.dist_eq y z).pow 2).sub_const (dist (c y) (c z) ^ 2)).sqrt
    rwa [_root_.sub_self, Real.sqrt_zero] at this
  refine squeeze_zero (fun _ => dist_nonneg) (fun r => Real.le_sqrt_of_sq_le ?_) lim
  have := distBound_232 hc.evalBoundInProof (y ⊞₂ r • b) (z ⊞₂ r • b)
  rw [hc.evalBoundSmulEq, hc.evalBoundSmulEq, IdealIndRenameBindData.distBound (valueEqZero_12 hc.topInProof r) ((hc.par y).stepCondition r) ((hc.par z).stepCondition r)]
    at this
  rw [← addIdentity_483 hc.topInProof (hc.par y) (hc.par z), boxMidIdentityEq _ y, boxMidIdentityEq _ z]
  change dist (c ((2 : ℝ≥0) • mid _ _)) ((2 : ℝ≥0) • mid _ _) ^ 2 ≤ _
  rw [hc.smul, RadialMetricAction.distIdentity, mul_pow, NNReal.coe_ofNat]
  linarith
private theorem closureMembership_5 (hc : EqnCondition c b b') {𝒦 : Set X} (hb : ∀ r : ℝ≥0, r • b ∈ 𝒦)
    (box : ∀ y ∈ 𝒦, ∀ z ∈ 𝒦, y ⊞₂ z ∈ 𝒦) {u v : Y}
    (hu : u ∈ closure {w | ∃ y ∈ 𝒦, ∃ t : ℝ≥0, w = c y ⊞₂ t • b'})
    (hvImpl : v ∈ closure {w | ∃ y ∈ 𝒦, ∃ t : ℝ≥0, w = c y ⊞₂ t • b'}) :
    u ⊞₂ v ∈ closure {w | ∃ y ∈ 𝒦, ∃ t : ℝ≥0, w = c y ⊞₂ t • b'} := by
  rw [← closure_closure]
  refine map_mem_closure₂ (f := RadialMetricAction.box) continuousGt hu hvImpl ?_
  rintro _ ⟨y, hy, s, rfl⟩ _ ⟨z, hz, t, rfl⟩
  have lim : Tendsto (fun r : ℝ≥0 => c ((y ⊞₂ r • b) ⊞₂ (z ⊞₂ r • b)) ⊞₂ (r + r + (s + t)) • b') atTop
      (𝓝 ((c y ⊞₂ s • b') ⊞₂ (c z ⊞₂ t • b'))) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun r => ?_) (hc.tendstoGeDist y z))
    rw [addIdentity_483 hc.valueEqZero_32 (hc.par y).symm (hc.par z).symm,
      ← addIdentity_598 hc.topInProof ((hc.par y).box hc.topInProof (hc.par z)) (r + r)]
    exact (distBound _ _ _ _).trans_eq (by rw [dist_self, add_zero])
  exact mem_closure_of_tendsto lim
    (.of_forall fun r => ⟨_, box _ (box _ hy _ (hb r)) _ (box _ hz _ (hb r)), _, rfl⟩)
end EqnCondition

private theorem IsometryEquivCondition.matrixNonpos_10 (h : IsometryEquivCondition x) {c : X → Y} {b' : Y} (hc : EqnCondition c (trdegEqCardinal x) b') (n : ℕ) :
    conePairing (succAddIdentity (fun i => c (x i) ⊞₂ b') n) (c (x n) ⊞₂ b') ≤ 0 := by
  let 𝒦 : Set X := {y | ∀ f : X → X, Isometry f → (∀ (c : ℝ≥0) y, f (c • y) = c • f y) → f (trdegEqCardinal x) = trdegEqCardinal x →
    (∀ i < n, f (x i) = x i) → f y = y}
  have mvPolynomialEqLam : ∀ r : ℝ≥0, r • trdegEqCardinal x ∈ 𝒦 := fun r f _ hs hb _ => by rw [hs, hb]
  have box : ∀ y ∈ 𝒦, ∀ z ∈ 𝒦, y ⊞₂ z ∈ 𝒦 := fun y hy z hz f hf hs hb hx => by
    rw [boxMidEq hf.lipschitzWith hs (hf.dist_eq _ _), hy f hf hs hb hx, hz f hf hs hb hx]
  have mem : ∀ m ≤ n, succAddIdentity (fun i => c (x i) ⊞₂ b') m ∈ closure {w | ∃ y ∈ 𝒦, ∃ t : ℝ≥0, w = c y ⊞₂ t • b'} := by
    intro m hm
    induction m with
    | zero => exact subset_closure ⟨_, mvPolynomialEqLam 0, 0, by rw [hc.smul]; simp [succAddIdentity]⟩
    | succ m ih =>
      exact hc.closureMembership_5 mvPolynomialEqLam box (ih (by omega))
        (subset_closure ⟨x m, fun f _ _ _ hx => hx m hm, 1, by rw [one_smul]⟩)
  refine closure_minimal (t := {w | conePairing w (c (x n) ⊞₂ b') ≤ 0}) ?_
    (isClosed_le (continuousGtMatrix.comp (Continuous.prodMk_left _)) continuous_const) (mem n le_rfl)
  rintro _ ⟨y, hy, t, rfl⟩
  have var : radius (x n) ^ 2 + radius y ^ 2 - 2 * conePairing y (trdegEqCardinal x) ≤ dist (c (x n)) (c y) ^ 2 := by
    refine ge_of_tendsto' ((hc.dist_eq (x n) y).pow 2) (h.matrixLeDist_8 ?_)
    filter_upwards [eventually_ge_atTop n] with j hj f hf hs hx
    refine hy f hf hs (h.monoMatrixEq hf hx) fun i hi => ?_
    rw [hx, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
  have next : IdealIndRenameBindData b' (c (trdegEqCardinal x)) (c (x n) ⊞₂ b') := (hc.par _).symm.box hc.valueEqZero_32 (matrixIdentitySmul hc.valueEqZero_32)
  have level : conePairing (c (x n) ⊞₂ b') b' = 0 := by
    have h₁ := hc.par (x n)
    rw [IdealIndRenameBindData, hc.lowIdentity, h.matrixEqPow_11] at h₁
    rw [matrixIdentity, IdealIndRenameBindData.matrixIdentity_15 hc.valueEqZero_32 (hc.par _).symm (matrixIdentitySmul hc.valueEqZero_32), matrixEqPow, (matrixIdentity_21 hc.topInProof).1, hc.addMonoidAlgebraEqSupport,
      matrixIdentity]
    linarith
  have h₂ := hc.par y
  rw [IdealIndRenameBindData, hc.lowIdentity] at h₂
  rw [integrableOnEqIoi, hc.addMonoidAlgebraEqSupport, hc.addMonoidAlgebraEqSupport, matrixIdentity (c _)] at var
  rw [Set.mem_ofPred_eq, matrixIdentity, IdealIndRenameBindData.matrixBound (valueEqZero_12 hc.valueEqZero_32 t) ((hc.par y).symm.stepCondition t) (next.stepCondition t),
    matrixIdentity_2, level, matrixIdentity, IdealIndRenameBindData.matrixBound hc.valueEqZero_32 (hc.par _).symm (hc.par y).symm]
  linarith

private theorem IsometryEquivCondition.powLeDist_9 (h : IsometryEquivCondition x) {c : X → Y} {b' : Y} (hc : EqnCondition c (trdegEqCardinal x) b') (n : ℕ) :
    radius (succAddIdentity (fun i => c (x i) ⊞₂ b') n) ^ 2 ≤ n * dist (x 0) (trdegEqCardinal x) ^ 2 := by
  induction n with
  | zero => simp [succAddIdentity]
  | succ n ih =>
    have one : radius (c (x n) ⊞₂ b') ^ 2 = dist (x 0) (trdegEqCardinal x) ^ 2 := by
      have h₁ := hc.par (x n)
      rw [IdealIndRenameBindData, hc.lowIdentity, h.matrixEqPow_11] at h₁
      rw [powEqMatrix, (matrixIdentity_21 hc.topInProof).1, hc.addMonoidAlgebraEqSupport, hc.addMonoidAlgebraEqSupport, h.addMonoidAlgebraEqSupport, h.distEqPow_5]
      linarith
    rw [succAddIdentity, powEqMatrix, one]
    push_cast
    linarith [h.matrixNonpos_10 hc n]
end Cone
variable {K : Type} [Field K] {M N : FiniteMassSubmoduleSystem.{0} K}
theorem smulStepCondition_2 {n n' : M.F} (h : L2Filtration.IsOpposite n n') : IsClosedConvexNonempty {z | L2Filtration.PairingsCancelOnSteps n n' z} := by
  simpa only [h.sEqStep, IdealIndRenameBindData] using isClosedProjIdentity h
theorem matrixBound_55 (u : M.F) : IsClosedConvexNonempty {z | 0 ≤ conePairing z u} := matrixBound_179 ⟨0, (matrixEqZero_2 u).ge⟩
theorem IsometryEquivCondition.powLeDist_6 {H : ℕ → M.F} (h : IsometryEquivCondition H) {c : FiniteMassSubmoduleSystem.LaxHom M N} {b' : N.F} (hc : FiniteMassSubmoduleSystem.TopComapBoundLowIdentityCastSuccLe c (trdegEqCardinal H) b')
    (n : ℕ) : radius (succAddIdentity (fun i => c.mapFiltration (H i) ⊞₂ b') n) ^ 2 ≤ n * dist (H 0) (trdegEqCardinal H) ^ 2 :=
  h.powLeDist_9 ⟨lipschitzWithInProof_3 c, matrixEq c, matrixIdentityLipschitzWithEq c, hc.topInProof, fun y => (hc.topInProof.sEqStep _).1 (hc.comapBound y),
    hc.lowIdentity, hc.dist_eq⟩ n

end ArithmeticProofFramework.ResidueGeometry
