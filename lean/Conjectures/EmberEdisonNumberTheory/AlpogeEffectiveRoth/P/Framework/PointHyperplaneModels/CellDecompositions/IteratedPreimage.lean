module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.CellDecompositions.SupportMonomial
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.CellDecompositions.SubringInProof10Congr

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
open BinaryForms
open Set L2Filtration.Flat

def maxMin_11 (R : ℕ) (x : ℝ) : ℤ := ⌊max (-(R : ℝ)) (min R x)⌋

theorem maxMinIff {R : ℕ} {x : ℝ} {k : ℤ} : k ≤ maxMin_11 R x ↔ (k : ℝ) ≤ -R ∨ (k : ℝ) ≤ R ∧ k ≤ x := by
  rw [maxMin_11, Int.le_floor, le_max_iff, le_min_iff]

theorem maxMinMemIcc (R : ℕ) (x : ℝ) : maxMin_11 R x ∈ Finset.Icc (-(R : ℤ)) R := by
  refine Finset.mem_Icc.2 ⟨maxMinIff.2 (.inl (by simp)), ?_⟩
  rw [maxMin_11, ← Int.floor_natCast (R := ℝ) R]
  exact Int.floor_mono (max_le (neg_le_self R.cast_nonneg) (min_le_left _ _))

theorem maxMinIdentity_3 {R : ℕ} {x : ℝ} (h : |x| ≤ R) : maxMin_11 R x = ⌊x⌋ := by
  rw [maxMin_11, min_eq_right (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]

theorem measurableGtMaxMin (R : ℕ) : Measurable fun x => (maxMin_11 R x : ℝ) :=
  (measurable_of_countable (Int.cast : ℤ → ℝ)).comp (Int.measurable_floor.comp (by fun_prop))

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
  {Φ : L2Filtration.Flat (M.Sub Unit) ν} {f : Ω → ℝ}

private theorem memLpGtMaxMin (hf : Measurable f) (R : ℕ) : MemLp (fun ω => (maxMin_11 R (f ω) : ℝ)) 2 ν := by
  refine MemLp.of_bound ((measurableGtMaxMin R).comp hf).aestronglyMeasurable R (ae_of_all _ fun ω => ?_)
  have := Finset.mem_Icc.1 (maxMinMemIcc R (f ω))
  rw [Real.norm_eq_abs, abs_le]
  exact_mod_cast this

theorem repGtMaxMin {x : M.F} (hx : Φ.Rep f x) (R : ℕ) : Φ.Rep (fun ω => maxMin_11 R (f ω)) (roundedTruncation R x) := by
  refine repInProof_2 ((measurableGtMaxMin R).comp (Φ.measurableGtENNReal hx)) (memLpGtMaxMin (Φ.measurableGtENNReal hx) R) fun a => ?_
  have mem : ∀ ω, ω ∈ (fun ω => (maxMin_11 R (f ω) : ℝ)) ⁻¹' Ici a ↔
      (⌈a⌉ : ℝ) ≤ -R ∨ (⌈a⌉ : ℝ) ≤ R ∧ ⌈a⌉ ≤ f ω := fun ω => by
    rw [mem_preimage, mem_Ici, ← Int.ceil_le, maxMinIff]
  rw [roundedTruncation, L2Filtration.inlBoundEqStep, L2Filtration.stepIdentity]
  simp only [sub_zero, div_one, one_mul, zero_add, NNReal.coe_natCast]
  split_ifs with h₁ h₂
  · exact Φ.subringUniv.congr (eq_univ_of_forall fun ω => (mem ω).2 (.inl h₁)).symm
  · exact (subringIci hx _).congr (Set.ext fun ω => by simp only [mem, h₁, h₂]; simp)
  · exact Φ.subringInProof_166.congr (Set.ext fun ω => by simp only [mem, h₁, h₂]; simp)

structure MatrixZModCondition (Φ : L2Filtration.Flat (M.Sub Unit) ν) (c : BinaryForms.TopIntSmulSubData M) (μ : Ω → ℤ) : Prop where
  z : ∀ t : ℝ, Φ.subringInProof_10 {ω | t ≤ μ ω} (c.z.step t)
  z' : ∀ t : ℝ, Φ.subringInProof_10 {ω | t ≤ -μ ω} (c.z'.step t)

theorem SupportMonomialTopRangeKyData.maxIdentity {n n' : M.F} {κ : ℝ≥0} {θ : ℝ} {R : ℕ} {c : BinaryForms.TopIntSmulSubData M} (h : SupportMonomialTopRangeKyData n n' κ θ R c) (hn : Φ.Rep f n)
    (hn' : Φ.Rep (fun ω => -f ω) n') : MatrixZModCondition Φ c fun ω => maxMin_11 R (κ * f ω + θ) := by
  have hz : Φ.Rep (fun ω => maxMin_11 R (κ * f ω + θ)) c.z := h.z ▸ repGtMaxMin (natAbsInProof (Φ.smul κ hn) θ) R
  obtain ⟨y, hy⟩ := Φ.ex (Φ.measurableGtENNReal hz).neg (Φ.memLp hz).neg
  exact ⟨subringIci hz, h.yIdentity_9 (L2Filtration.Flat.topInProof hz hy) (L2Filtration.Flat.comapBound hn hn' hy) ▸ subringIci hy⟩

variable {e c c' : BinaryForms.TopIntSmulSubData M} {μ φ ψ : Ω → ℤ}
theorem MatrixZModCondition.iteratedPreimage (h : MatrixZModCondition Φ e μ) (m : ℤ) : Φ.subringInProof_10 {ω | μ ω = m} (iteratedPreimage e m) :=
  ((h.z m).degreeOfLeN (h.z' (-m))).congr (Set.ext fun ω => by simp [le_antisymm_iff, and_comm])

omit [IsFiniteMeasure ν] in
theorem MatrixZModCondition.shift (h : MatrixZModCondition Φ c φ) (k : ℤ) : MatrixZModCondition Φ (supportMonomial_11 c k) fun ω => φ ω + k :=
  ⟨fun t => (h.z (t - k)).congr (Set.ext fun ω => by simp),
    fun t => (h.z' (t - -k)).congr (Set.ext fun ω => by simp only [mem_ofPred_eq, Int.cast_add]; constructor <;>
      (intro; linarith))⟩

theorem SupportMonomialComapBoundStepStep.maxIdentity {cs : ℤ → BinaryForms.TopIntSmulSubData M} (h : SupportMonomialComapBoundStepStep e c cs) (he : MatrixZModCondition Φ e μ) (hμ : ∀ ω, μ ω ∈ mulMemLinearMap e) {φ : ℤ → Ω → ℤ}
    (hcs : ∀ m, MatrixZModCondition Φ (cs m) (φ m)) : MatrixZModCondition Φ c fun ω => φ (μ ω) ω := by
  have glue : ∀ {S : M.Sub Unit} {T : ℤ → M.Sub Unit} {E : ℤ → Set Ω}, L2Filtration.PairingsCancelAt e.z e.z' S →
      (∀ m, S ⊓ iteratedPreimage e m = T m ⊓ iteratedPreimage e m) → (∀ m, Φ.subringInProof_10 (E m) (T m)) → Φ.subringInProof_10 {ω | ω ∈ E (μ ω)} S :=
    fun {S T E} hS eq hE => by
      rw [sEqSup hS]
      simp only [eq]
      refine (subringInProof_10.subringMemSup _ fun m _ => (hE m).degreeOfLeN (he.iteratedPreimage m)).congr (Set.ext fun ω => ?_)
      simp [hμ]
  exact ⟨fun t => glue (h.comapBound.1 t) (fun m => (h.eq m t).1) fun m => (hcs m).z t,
    fun t => glue (h.comapBound.2 t) (fun m => (h.eq m t).2) fun m => (hcs m).z' t⟩

theorem MatrixZModCondition.stepLeReal [Infinite K] {Λ : Frobenius K} (h : MatrixZModCondition Φ c φ) (h' : MatrixZModCondition Φ c' ψ) {B : Set Ω} (hB : MeasurableSet B)
    (eq : ∀ ω ∉ B, φ ω = ψ ω) (ξ : submonoidEnd Λ M) (j : ℕ) (s : OnePoint K) (a : ℝ) :
    RealValuedLattice.rankDistance ((ξ.subInProof_12 j s c).step a) ((ξ.subInProof_12 j s c').step a) ≤ 4 * ν.real B := by
  obtain ⟨S, hS⟩ := Φ.existsMvPowerSeries hB
  obtain ⟨T, hT⟩ := Φ.existsMvPowerSeries hB.compl
  have split : ∀ {E U}, Φ.subringInProof_10 E U → LowOrbitRangeActionData T S U := fun hU => (hS.split hT hU).trans (sup_comm _ _)
  rw [← hS.aevalEqC]
  refine ξ.stepLeMul j s c c' (hS.isComplLinearMap hT).symm
    (fun a => ⟨split (h.z a), split (h.z' a), split (h'.z a), split (h'.z' a)⟩) (fun a => ⟨?_, ?_⟩) a
  · refine ((h.z a).degreeOfLeN hT).isomorphicImpl (((h'.z a).degreeOfLeN hT).congr (Set.ext fun ω => and_congr_left fun hω => ?_))
    simp only [mem_ofPred_eq, eq ω hω]
  · refine ((h.z' a).degreeOfLeN hT).isomorphicImpl (((h'.z' a).degreeOfLeN hT).congr (Set.ext fun ω => and_congr_left fun hω => ?_))
    simp only [mem_ofPred_eq, eq ω hω]

end ArithmeticProofFramework.ResidueGeometry
