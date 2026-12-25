module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.OnePointCondition

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.OnePointFlagTheory
open RadialMetricAction IsCompleteCAT0 BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

structure OnePointFibreZModFibreData (L : OnePoint K → OneCoordFiltration M) (Y : Set (OneCoordFiltration M)) : Prop where
  fibre : ∀ (C : Finset (OnePoint (ZMod p))) (y : OnePoint K → OneCoordFiltration M), (∀ v ∈ C, y (onePointEmbedding p v) ∈ Y) →
    ∀ (ω : OnePoint (ZMod p) → ℝ≥0) (w : OnePoint K → ℝ≥0), (∀ v ∈ C, w (onePointEmbedding p v) = ω v) → ∀ s,
      frobeniusLimit p (C.map (onePointEmbedding p)) (fun v => w v • L v ⊞₂ y v) (onePointEmbedding p s) =
        onePointZMod_7 C ω • L (onePointEmbedding p (onePointZMod_14 C ω s)) ⊞₂ frobeniusLimit p (C.map (onePointEmbedding p)) y (onePointEmbedding p s)
  par : ∀ y ∈ Y, ∀ s s', s ≠ s' → IdealIndRenameBindData (L (onePointEmbedding p s)) (L (onePointEmbedding p s')) y

structure IsHomogeneousSubalgebraCondition (L : OnePoint K → OneCoordFiltration M) (Y : Set (OneCoordFiltration M)) (ε : ℝ) : Prop where
  fibre : ∀ (C : Finset (OnePoint (ZMod p))) (y : OnePoint K → OneCoordFiltration M), (∀ v ∈ C, y (onePointEmbedding p v) ∈ Y) →
    ∀ (ω : OnePoint (ZMod p) → ℝ≥0) (w : OnePoint K → ℝ≥0), (∀ v ∈ C, w (onePointEmbedding p v) = ω v) → ∀ s,
      dist (frobeniusLimit p (C.map (onePointEmbedding p)) (fun v => w v • L v ⊞₂ y v) (onePointEmbedding p s))
        (onePointZMod_7 C ω • L (onePointEmbedding p (onePointZMod_14 C ω s)) ⊞₂ frobeniusLimit p (C.map (onePointEmbedding p)) y (onePointEmbedding p s)) ≤
        (∑ v ∈ C, (ω v : ℝ) + onePointZMod_7 C ω) * ε
  par : ∀ y ∈ Y, ∀ s s', s ≠ s' → |conePairing y (L (onePointEmbedding p s)) + conePairing y (L (onePointEmbedding p s'))| ≤ 2 * radius y * ε

private theorem rNonpos_2 {x c : ℝ} (h : ∀ ε > 0, x ≤ c * ε) : x ≤ 0 := by
  have lim : Tendsto (fun ε : ℝ => c * ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_const_mul c).tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto lim (eventually_nhdsWithin_of_forall h)

variable {p}
theorem OnePointFibreZModFibreData.algebraMapIdentity_20 {L : OnePoint K → OneCoordFiltration M} {Y : Set (OneCoordFiltration M)} (h : ∀ ε > 0, IsHomogeneousSubalgebraCondition p L Y ε) : OnePointFibreZModFibreData p L Y :=
  ⟨fun C y hy ω w hw s => dist_le_zero.1 (rNonpos_2 fun ε hε => (h ε hε).fibre C y hy ω w hw s),
    fun y hy s s' ne => abs_nonpos_iff.1 (rNonpos_2 fun ε hε => (h ε hε).par y hy s s' ne)⟩

theorem OnePointFibreZModFibreData.approx {L L' : OnePoint K → OneCoordFiltration M} {Y : Set (OneCoordFiltration M)} {ε : ℝ} (h : OnePointFibreZModFibreData p L' Y)
    (isOpenMemTarget : ∀ s, dist (L' (onePointEmbedding p s)) (L (onePointEmbedding p s)) ≤ ε) : IsHomogeneousSubalgebraCondition p L Y ε where
  fibre C y hy ω w hw s := by
    have box : ∀ (a : ℝ≥0) v z, dist (a • L' (onePointEmbedding p v) ⊞₂ z) (a • L (onePointEmbedding p v) ⊞₂ z) ≤ a * ε := fun a v z =>
      (distBound _ _ _ _).trans (by rw [dist_self, add_zero, RadialMetricAction.distIdentity]; gcongr; exact isOpenMemTarget v)
    have evalBoundInProof := distBound_8 p (C.map (onePointEmbedding p)) (fun v => w v • L' v ⊞₂ y v) (fun v => w v • L v ⊞₂ y v) (onePointEmbedding p s)
    rw [Finset.sum_map, h.fibre C y hy ω w hw s] at evalBoundInProof
    refine (dist_triangle_left _ _ _).trans (add_le_add (evalBoundInProof.trans ?_) (box _ _ _) |>.trans_eq (add_mul _ _ _).symm)
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun v hvImpl => hw v hvImpl ▸ box _ _ _
  par y hy s s' ne := by
    have evalBoundInProof : ∀ v, |conePairing y (L' (onePointEmbedding p v)) - conePairing y (L (onePointEmbedding p v))| ≤ radius y * ε := fun v =>
      (matrixLeDist_2 _ _ _).trans (mul_le_mul_of_nonneg_left (isOpenMemTarget v) (valueNonneg y))
    have zero : conePairing y (L' (onePointEmbedding p s)) + conePairing y (L' (onePointEmbedding p s')) = 0 := h.par y hy s s' ne
    rw [abs_le]
    constructor <;> linarith [abs_le.1 (evalBoundInProof s), abs_le.1 (evalBoundInProof s')]

theorem IsHomogeneousSubalgebraCondition.appOnePoint_2 {M' : FiniteMassSubmoduleSystem.{0} K} {φ : M.toSubmoduleSystem.Hom M'.toSubmoduleSystem}
    {hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := M') (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A} {L : OnePoint K → OneCoordFiltration M} {Y : Set (OneCoordFiltration M)}
    {ε : ℝ} (h : IsHomogeneousSubalgebraCondition p (fun v => FiniteMassSubmoduleSystem.mapFiltration φ hφ (L v)) (FiniteMassSubmoduleSystem.mapFiltration φ hφ '' Y) ε) : IsHomogeneousSubalgebraCondition p L Y ε where
  fibre C y hy ω w hw s := by
    rw [← (FiniteMassSubmoduleSystem.isometryCone φ hφ).dist_eq]
    simp only [← appRangeCondition, FiniteMassSubmoduleSystem.coneIdentity, FiniteMassSubmoduleSystem.coneIdentity_2]
    exact h.fibre C _ (fun v hvImpl => ⟨_, hy v hvImpl, rfl⟩) ω w hw s
  par y hy s s' ne := by
    have := h.par _ ⟨y, hy, rfl⟩ s s' ne
    rwa [FiniteMassSubmoduleSystem.matrixIdentity_43, FiniteMassSubmoduleSystem.matrixIdentity_43, radius, ← FiniteMassSubmoduleSystem.coneEqZero φ hφ, (FiniteMassSubmoduleSystem.isometryCone φ hφ).dist_eq] at this

theorem OnePointFibreZModFibreData.mono {L : OnePoint K → OneCoordFiltration M} {Y Y' : Set (OneCoordFiltration M)} (h : OnePointFibreZModFibreData p L Y) (le : Y' ⊆ Y) : OnePointFibreZModFibreData p L Y' :=
  ⟨fun C y hy => h.fibre C y fun v hvImpl => le (hy v hvImpl), fun y hy => h.par y (le hy)⟩

omit [Algebra (ZMod p) K] [CharP K p] [IsAlgClosed K] in
theorem powIdentity_286 (C : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) (j : ℕ) :
    onePointZMod_7 C (fun v => p ^ j * ω v) = p ^ j * onePointZMod_7 C ω ∧
      (0 < onePointZMod_7 C ω → onePointZMod_14 C (fun v => p ^ j * ω v) = onePointZMod_14 C ω) := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨completionIdentity, line⟩ := mulIdentity_116 C fun v => p ^ j * ω v
    simp only [pow_succ', mul_assoc]
    refine ⟨by rw [completionIdentity, ih.1], fun pos => (line ?_).trans (ih.2 pos)⟩
    rw [ih.1]
    exact mul_pos (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) j) pos

theorem OnePointFibreZModFibreData.smulSmulMulInv {L : OnePoint K → OneCoordFiltration M} {Y : Set (OneCoordFiltration M)} (h : OnePointFibreZModFibreData p L Y) (j : ℕ) :
    OnePointFibreZModFibreData p (fun v => ((p : ℝ≥0) ^ j)⁻¹ • L v) Y where
  fibre C y hy ω w hw s := by
    have ne : (p : ℝ≥0) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    obtain ⟨completionIdentity, line⟩ := powIdentity_286 C (fun v => ω v * ((p : ℝ≥0) ^ j)⁻¹) j
    simp only [mul_comm (ω _), mul_inv_cancel_left₀ ne] at completionIdentity line
    simp only [smul_smul, mul_comm (w _)]
    rw [h.fibre C y hy (fun v => ((p : ℝ≥0) ^ j)⁻¹ * ω v) _ (fun v hvImpl => by rw [hw v hvImpl]) s, completionIdentity, mul_comm (_ ^ j),
      mul_inv_cancel_right₀ ne]
    rcases eq_zero_or_pos (onePointZMod_7 C fun v => ((p : ℝ≥0) ^ j)⁻¹ * ω v) with zero | pos
    · rw [zero, RadialMetricAction.valueEqZero_3, RadialMetricAction.valueEqZero_3]
    · rw [line pos]
  par y hy s s' ne := (h.par y hy s s' ne).stepCondition _
end ArithmeticProofFramework.ResidueGeometry.OnePointFlagTheory
