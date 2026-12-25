module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.UnivIdentity
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.OnePointCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.ToNatIdentity

@[expose] public section

open Filter Topology Polynomial
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.MatrixNumberFieldCondition
open RadialMetricAction BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem distBound_18 (x y y' : OneCoordFiltration M) : dist (x ⊞₂ y) (x ⊞₂ y') ≤ dist y y' := by simpa using distBound x y x y'

theorem stepInProof_15 {S : SubalgebraEndUZeroStabData M} {y : OneCoordFiltration M} (hy : ∀ a, S.DerivationIntermediateFieldCondition (y.step a)) {c : ℝ≥0} (hc : c ≠ 0) (R : ℕ)
    (a : ℝ) : S.DerivationIntermediateFieldCondition ((roundedTruncation R (c • y)).step a) := by
  rw [roundedTruncation, L2Filtration.inlBoundEqStep, L2Filtration.stepIdentity, L2Filtration.stepBoundInProof hc]
  split_ifs
  · exact ⟨fun _ => le_top, fun _ => ⟨le_top, le_top⟩⟩
  · exact hy _
  · exact ⟨fun _ => (SubmoduleSystem.Sub.subEqBot_5 _).le, fun _ => ⟨(SubmoduleSystem.Sub.subEqBot_5 _).le, (SubmoduleSystem.Sub.subEqBot_5 _).le⟩⟩

theorem distLeAdd_19 (z : OneCoordFiltration M) : ∀ᶠ R : ℕ in atTop, dist z (roundedTruncation R z) ≤ 1 + √M.mass := by
  have lim := (z.tendstoGeAtTop.comp tendsto_natCast_atTop_atTop).eventually (Metric.closedBall_mem_nhds z one_pos)
  filter_upwards [lim] with R hR
  refine (dist_triangle _ (z.truncate R) _).trans (add_le_add (dist_comm z _ ▸ hR) ?_)
  exact (L2Filtration.distLeMul one_pos _).trans_eq (one_mul _)

variable (p : ℕ) [Fact p.Prime]

omit [Fact p.Prime] in
theorem nNRealCoeLeCoe (ω : OnePoint (ZMod p) → ℝ≥0) (e : ℕ) (v : OnePoint (ZMod p)) :
    |(((p : ℝ≥0) ^ e * ω v : ℝ≥0) : ℝ) - (wt p ω e v : ℝ≥0)| ≤ 2 := by
  obtain ⟨t, ht⟩ : ∃ t, t = (p : ℝ≥0) ^ e * ω v := ⟨_, rfl⟩
  have h₁ : ((⌊t / 2⌋₊ : ℝ≥0) : ℝ) ≤ (t / 2 : ℝ≥0) := NNReal.coe_le_coe.2 (Nat.floor_le zero_le)
  have h₂ : ((t / 2 : ℝ≥0) : ℝ) < (⌊t / 2⌋₊ + 1 : ℝ≥0) := NNReal.coe_lt_coe.2 (Nat.lt_floor_add_one _)
  rw [wt, ← ht, abs_le]
  push_cast at h₁ h₂ ⊢
  constructor <;> linarith

theorem tendstoGtToNat {X : Type*} [MetricSpace X] [RadialMetricAction X] (x : OnePoint (ZMod p) → X) {r : ℝ}
    (hx : ∀ l, radius (x l) = r) (C : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0)
    {f g : ℕ → (ZMod p)[X]} (powMemO : ∀ e, IsMaxOrderIndexSet (wt p ω e) C (f e) (g e)) (s : OnePoint (ZMod p)) :
    Tendsto (fun e => (((p : ℝ≥0) ^ e)⁻¹ * ((matrixIdentityOnePoint (wt p ω e) C (f e) (g e)).toNat : ℝ≥0)) •
      x (onePoint_4 (f e) (g e) s)) atTop (𝓝 (onePointZMod_7 C ω • x (onePointZMod_14 C ω s))) := by
  obtain ⟨completionIdentity, val⟩ := tendstoAtTop_3 C ω f g powMemO
  have coef : Tendsto (fun e => ((p : ℝ≥0) ^ e)⁻¹ * ((matrixIdentityOnePoint (wt p ω e) C (f e) (g e)).toNat : ℝ≥0)) atTop
      (𝓝 (onePointZMod_7 C ω)) := by
    refine NNReal.tendsto_coe.1 (completionIdentity.congr fun e => ?_)
    obtain ⟨f₀, g₀, hEvenTwoMul, nonneg⟩ := isMaxOrderIndexSetBound (wt p ω e) (fun v => even_two_mul _) C
    have cast : ((matrixIdentityOnePoint (wt p ω e) C (f e) (g e)).toNat : ℝ) = matrixIdentityOnePoint (wt p ω e) C (f e) (g e) := by
      exact_mod_cast Int.toNat_of_nonneg (nonneg.trans ((powMemO e).2 f₀ g₀ hEvenTwoMul.1))
    push_cast
    rw [cast, div_eq_inv_mul]
  rcases (zero_le (a := onePointZMod_7 C ω)).eq_or_lt with zero | pos
  · rw [← zero, RadialMetricAction.valueEqZero_3, tendsto_iff_dist_tendsto_zero]
    have := (NNReal.tendsto_coe.2 coef).mul_const r
    rw [← zero, NNReal.coe_zero, zero_mul] at this
    exact this.congr fun e => by rw [← hx (onePoint_4 (f e) (g e) s), ← valuationIdentity_3, radius]
  · have := (RadialMetricAction.continuousGe.tendsto (onePointZMod_7 C ω, x (onePointZMod_14 C ω s))).comp (coef.prodMk_nhds tendsto_const_nhds)
    exact this.congr' ((val pos).mono fun e he => by simp only [he, Function.comp_apply])

variable [CharP K p] [Algebra (ZMod p) K] [IsAlgClosed K] {S : SpecialLinearGroupSubalgebraEndOne M} {m : ℕ} (hS : S.toSubalgebraEndIdemSupportIdentityData_2.lamInProof_5 m)
  (C : Finset (OnePoint (ZMod p))) {y : OnePoint K → OneCoordFiltration M} (hy : ∀ v ∈ C, ∀ a, S.DerivationIntermediateFieldCondition ((y (onePointEmbedding p v)).step a))
  {ω : OnePoint (ZMod p) → ℝ≥0} {w : OnePoint K → ℝ≥0} (hw : ∀ v ∈ C, w (onePointEmbedding p v) = ω v) (s : OnePoint (ZMod p))
include hS hy hw

theorem distLeCard_36 (e : ℕ) {f g : (ZMod p)[X]} (powMemO : IsMaxOrderIndexSet (wt p ω e) C f g) :
    dist ((p : ℝ≥0) ^ e • frobeniusLimit p (C.map (onePointEmbedding p)) (fun v => w v • S.isWeightedHomogeneousIffFilter v ⊞₂ y v) (onePointEmbedding p s))
      (((matrixIdentityOnePoint (wt p ω e) C f g).toNat : ℝ≥0) • S.isWeightedHomogeneousIffFilter (onePointEmbedding p (onePoint_4 f g s)) ⊞₂
        (p : ℝ≥0) ^ e • frobeniusLimit p (C.map (onePointEmbedding p)) y (onePointEmbedding p s)) ≤
      C.card * (2 * radius S.toSubalgebraEndIdemSupportIdentityData_2.valuationInProof_2 + 2 * (1 + √M.mass)) := by
  have LatticeSubmoduleCondition : (p : ℝ≥0) ^ e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  obtain ⟨R, hR⟩ := (((C.map (onePointEmbedding p)).eventually_all).2 fun v _ =>
    distLeAdd_19 ((p : ℝ≥0) ^ e • y v)).exists
  obtain ⟨z, hz⟩ : ∃ z : OnePoint K → OneCoordFiltration M, z = fun v => roundedTruncation R ((p : ℝ≥0) ^ e • y v) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : OnePoint K → ℕ, ∀ v, a (onePointEmbedding p v) = wt p ω e v :=
    ⟨Function.extend (onePointEmbedding p) (wt p ω e) 0, (onePointEmbedding p).injective.extend_apply _ _⟩
  have exact := toNatIdentity p hS C powMemO (z := z) (z' := fun v => (a v : ℝ≥0) • S.isWeightedHomogeneousIffFilter v ⊞₂ z v)
    (fun v _ => ⟨R, hz ▸ rangeStepIdentity R _⟩) (fun v hvImpl => hz ▸ stepInProof_15 (hy v hvImpl) LatticeSubmoduleCondition R)
    (fun v _ => by rw [ha, wt]) s
  have scale : ∀ x : OnePoint K → OneCoordFiltration M, (p : ℝ≥0) ^ e • frobeniusLimit p (C.map (onePointEmbedding p)) x (onePointEmbedding p s) =
      frobeniusLimit p (C.map (onePointEmbedding p)) (fun v => (p : ℝ≥0) ^ e • x v) (onePointEmbedding p s) := fun x => by
    rw [← powIdentity_16, (inftyMapPow p e s).1]
  have isOpenMemTarget : ∀ v ∈ C, dist ((p : ℝ≥0) ^ e • y (onePointEmbedding p v)) (z (onePointEmbedding p v)) ≤ 1 + √M.mass := fun v hvImpl =>
    hz ▸ hR _ (Finset.mem_map_of_mem _ hvImpl)
  have h₁ := distBound_8 p (C.map (onePointEmbedding p)) (fun v => (p : ℝ≥0) ^ e • (w v • S.isWeightedHomogeneousIffFilter v ⊞₂ y v))
    (fun v => (a v : ℝ≥0) • S.isWeightedHomogeneousIffFilter v ⊞₂ z v) (onePointEmbedding p s)
  have h₂ := distBound_8 p (C.map (onePointEmbedding p)) (fun v => (p : ℝ≥0) ^ e • y v) z (onePointEmbedding p s)
  rw [Finset.sum_map] at h₁ h₂
  replace h₂ := h₂.trans (Finset.sum_le_card_nsmul C _ _ isOpenMemTarget)
  replace h₁ := h₁.trans (Finset.sum_le_card_nsmul C _ (2 * radius S.toSubalgebraEndIdemSupportIdentityData_2.valuationInProof_2 + (1 + √M.mass)) fun v hvImpl => by
    rw [boxIdentity, ← mul_smul, hw v hvImpl, ha]
    refine (distBound _ _ _ _).trans (add_le_add ?_ (isOpenMemTarget v hvImpl))
    rw [dist_smul_smul_eq_abs_sub, ← radius, valuationIdentity_52]
    exact mul_le_mul_of_nonneg_right (nNRealCoeLeCoe p ω e v) (valueNonneg _))
  rw [exact, nsmul_eq_mul] at h₁
  rw [scale, scale]
  refine (dist_triangle _ _ _).trans ((add_le_add h₁ (distBound_18 _ _ _)).trans ?_)
  rw [nsmul_eq_mul, dist_comm] at h₂
  linarith

theorem evenTwoMulStarGt : frobeniusLimit p (C.map (onePointEmbedding p)) (fun v => w v • S.isWeightedHomogeneousIffFilter v ⊞₂ y v) (onePointEmbedding p s) =
    onePointZMod_7 C ω • S.isWeightedHomogeneousIffFilter (onePointEmbedding p (onePointZMod_14 C ω s)) ⊞₂ frobeniusLimit p (C.map (onePointEmbedding p)) y (onePointEmbedding p s) := by
  choose f g powMemO _ using fun e => isMaxOrderIndexSetBound (wt p ω e) (fun v => even_two_mul _) C
  have star := tendstoGtToNat p (fun l => S.isWeightedHomogeneousIffFilter (onePointEmbedding p l)) (fun l => valuationIdentity_52 S _) C ω powMemO s
  have sum := (continuousGt.tendsto (_, frobeniusLimit p (C.map (onePointEmbedding p)) y (onePointEmbedding p s))).comp
    (star.prodMk_nhds tendsto_const_nhds)
  have small : Tendsto (fun e : ℕ => ((p : ℝ) ^ e)⁻¹ * (C.card * (2 * radius S.toSubalgebraEndIdemSupportIdentityData_2.valuationInProof_2 + 2 * (1 + √M.mass)))) atTop
      (𝓝 0) := by
    have one : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    simpa using (tendsto_pow_atTop_atTop_of_one_lt one).inv_tendsto_atTop.mul_const _
  refine tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun e => ?_) small))
    sum
  have LatticeSubmoduleCondition : (p : ℝ≥0) ^ e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have := mul_le_mul_of_nonneg_left (distLeCard_36 p hS C hy hw s e (powMemO e)) (((p : ℝ≥0) ^ e)⁻¹).coe_nonneg
  rw [← RadialMetricAction.distIdentity, boxIdentity, inv_smul_smul₀ LatticeSubmoduleCondition, inv_smul_smul₀ LatticeSubmoduleCondition, ← mul_smul, dist_comm] at this
  simpa using this

end ArithmeticProofFramework.ResidueGeometry.MatrixNumberFieldCondition
