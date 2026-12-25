module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Submodule

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.CosSinDistCondition
open RadialMetricAction IsCompleteCAT0 BinaryForms
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
variable {M : FiniteMassSubmoduleSystem.{0} K}

theorem xEqY {X : Type*} [MetricSpace X] [RadialMetricAction X] {x y : X} (h : radius x ^ 2 + radius y ^ 2 ≤ 2 * conePairing x y) :
    x = y := by
  have h₁ := integrableOnEqIoi x y
  have h₂ : dist x y ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h₂)

theorem matrixLePow_27 {X : Type*} [MetricSpace X] [RadialMetricAction X] (x y : X) : 2 * conePairing x y ≤ radius x ^ 2 + radius y ^ 2 := by
  have h₁ := integrableOnEqIoi x y
  nlinarith [sq_nonneg (dist x y)]

theorem hnOnePointEq [DecidableEq (OnePoint K)] {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {y : OnePoint K → OneCoordFiltration M} (hn : L2Filtration.IsOpposite (y a) (y b)) (hz : L2Filtration.PairingsCancelOnSteps (y a) (y b) (y c)) (s : OnePoint K) :
    frobeniusLimit p {a, b, c} y s = y c := by
  have hparImpl : IdealIndRenameBindData (y a) (y b) (y c) := (hn.sEqStep _).1 hz
  have hn' : y b ⊞₂ y a = 0 := by rw [boxMidIdentityEq]; exact hn
  let y₀ : OnePoint K → OneCoordFiltration M := fun v => if v = a then 0 else y v
  let α : OnePoint K → ℝ≥0 := fun v => if v = a then 1 else 0
  have hy : ∀ v, y v = y₀ v ⊞₂ α v • y a := fun v => by
    by_cases hvImpl : v = a <;> simp [y₀, α, hvImpl]
  have hk : ∀ v ∈ ({a, b, c} : Finset (OnePoint K)), L2Filtration.PairingsCancelOnSteps (y a) (y b) (y₀ v) := fun v hvImpl => by
    rw [hn.sEqStep]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvImpl
    rcases hvImpl with rfl | rfl | rfl
    · simp [y₀]
    · simpa [y₀, hab.symm, IdealIndRenameBindData] using (matrixIdentitySmul hn').symm
    · simpa [y₀, hac.symm, IdealIndRenameBindData] using hparImpl
  have hsum : ∑ v ∈ ({a, b, c} : Finset (OnePoint K)), α v = 1 := by simp [α]
  have hsub : frobeniusLimit p {a, b, c} y₀ s = frobeniusLimit p {b, c} y₀ s :=
    offRangeConditionEq p y₀ s (Finset.subset_insert _ _) fun v hvImpl hv' => by
      rcases Finset.mem_insert.1 hvImpl with rfl | hvImpl
      · simp [y₀]
      · exact absurd hvImpl hv'
  rw [rangeConditionOnePointEq p _ y _ s fun v _ => hy v, sumIdentity_6 p _ y₀ s hn hk α, hsum, one_smul, hsub,
    injInjectiveEq p y₀ s hbc]
  simp only [y₀, hab.symm, hac.symm, ite_false]
  rw [boxMidIdentityEq (y b)]
  exact IdealIndRenameBindData.equivEqZero hn' hparImpl.symm

theorem logPos_3 [DecidableEq (OnePoint K)] {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (x y z : OneCoordFiltration M) : ∃ l : OnePoint K → OneCoordFiltration M, l a = x ∧ l b = y ∧ l c = z ∧ ∀ ξ : MonotoneCharZeroCondition p M,
      submonoidEnd.TotalDegreeTopCondition {a, b, c} l ξ = submonoidEnd.isIntegralToSubring a x ξ + submonoidEnd.isIntegralToSubring b y ξ + submonoidEnd.isIntegralToSubring c z ξ - ξ.ringHomEqSupport := by
  let l : OnePoint K → OneCoordFiltration M := fun v => if v = a then x else if v = b then y else z
  have la : l a = x := by simp [l]
  have lb : l b = y := by simp [l, hab.symm]
  have lc : l c = z := by simp [l, hac.symm, hbc.symm]
  refine ⟨l, la, lb, lc, fun ξ => ?_⟩
  rw [submonoidEnd.TotalDegreeTopCondition, Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, la, lb, lc, add_assoc]

theorem powLeMatrix_8 {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {n n' z : OneCoordFiltration M}
    (hn : L2Filtration.IsOpposite n n') (hz : IdealIndRenameBindData n n' z) {ξ : MonotoneCharZeroCondition p M} (hξ : ξ.MatrixSubmonoidEndCondition) :
    submonoidEnd.isIntegralToSubring a n ξ + submonoidEnd.isIntegralToSubring b n' ξ + submonoidEnd.isIntegralToSubring c z ξ - ξ.ringHomEqSupport ≤ conePairing ξ (submonoidEnd.coeffEqSupport _ z) := by
  classical
  obtain ⟨l, la, lb, lc, hl⟩ := logPos_3 (p := p) hab hac hbc n n' z
  have hh : submoduleInProof_34 p {a, b, c} l = submonoidEnd.coeffEqSupport _ z := submonoidEnd.submonoidEndStepEq _ _ fun s => by
    rw [submoduleIdentity_2, submonoidEnd.zIdentity_3, hnOnePointEq hab hac hbc (by rwa [la, lb]) (by rwa [la, lb, lc, hn.sEqStep]), lc]
  have h := (submoduleInProof_52 p {a, b, c} l).le ξ hξ
  rwa [hh, hl] at h

theorem submonoidEndValuationBound (u : OneCoordFiltration M) : (submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing K p) u).MatrixSubmonoidEndCondition := by simp [submonoidEnd.MatrixSubmonoidEndCondition, submonoidEnd.matrixEqZero_9]

theorem submonoidEndBound_6 {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x y z u : OneCoordFiltration M) {ξ : MonotoneCharZeroCondition p M}
    (hξ : ξ.MatrixSubmonoidEndCondition) : submonoidEnd.isIntegralToSubring a x ξ + submonoidEnd.isIntegralToSubring b y ξ + submonoidEnd.isIntegralToSubring c z ξ - ξ.ringHomEqSupport + (conePairing x u + conePairing y u + conePairing z u) ≤
      submonoidEnd.isIntegralToSubring a x (ξ ⊞₂ submonoidEnd.coeffEqSupport _ u) + submonoidEnd.isIntegralToSubring b y (ξ ⊞₂ submonoidEnd.coeffEqSupport _ u) + submonoidEnd.isIntegralToSubring c z (ξ ⊞₂ submonoidEnd.coeffEqSupport _ u) -
        submonoidEnd.ringHomEqSupport (ξ ⊞₂ submonoidEnd.coeffEqSupport _ u) := by
  classical
  obtain ⟨l, -, -, -, hl⟩ := logPos_3 (p := p) hab hac hbc x y z
  have h := submonoidEnd.addBound_18 {a, b, c} l hξ (submonoidEndValuationBound u)
  simpa only [hl, submonoidEnd.matrixIdentity_50, submonoidEnd.ringHomEqSupport, submonoidEnd.matrixEqZero_9, ENNReal.toReal_zero, sub_zero] using h

theorem submonoidEndBound_10 {a b : OnePoint K} (hab : a ≠ b) {n n' : OneCoordFiltration M} (hn : L2Filtration.IsOpposite n n') {ξ : MonotoneCharZeroCondition p M}
    (hξ : ξ.MatrixSubmonoidEndCondition) : submonoidEnd.isIntegralToSubring a n ξ + submonoidEnd.isIntegralToSubring b n' ξ ≤ ξ.ringHomEqSupport := by
  have h := addLeMatrix p hab n n' hξ
  rw [show n ⊞₂ n' = 0 from hn, ← RadialMetricAction.valueEqZero_3 (0 : OneCoordFiltration M), submonoidEnd.matrixLintegralCongrEq, RadialMetricAction.valueEqZero_3, matrixEqZero] at h
  linarith

theorem submonoidEndLePow (s : OnePoint K) (z : OneCoordFiltration M) (ξ : MonotoneCharZeroCondition p M) : 2 * submonoidEnd.isIntegralToSubring s z ξ ≤ radius z ^ 2 + radius ξ ^ 2 := by
  have h₁ := submonoidEnd.matrixBound_3 ξ s z
  have h₂ := matrixLePow_27 z (ξ.ringHomBound s)
  rw [submonoidEnd.matrixIdentityMatrixEq] at h₂
  linarith

theorem zIdentity_19 {s : OnePoint K} {z : OneCoordFiltration M} {ξ : MonotoneCharZeroCondition p M} (h : radius z ^ 2 + radius ξ ^ 2 ≤ 2 * submonoidEnd.isIntegralToSubring s z ξ) :
    ξ.ringHomBound s = z := by
  have h₁ := submonoidEnd.matrixBound_3 ξ s z
  exact (xEqY (by rw [submonoidEnd.matrixIdentityMatrixEq]; linarith)).symm

structure Frame (η : MonotoneCharZeroCondition p M) (a b c : OnePoint K) (n n' y : OneCoordFiltration M) : Prop where
  differentiableOnIdentity : a ≠ b
  ac : a ≠ c
  toAffinePoint : b ≠ c
  topInProof : L2Filtration.IsOpposite n n'
  fin : η.MatrixSubmonoidEndCondition
  dg : η.ringHomEqSupport ≤ submonoidEnd.isIntegralToSubring a n η + submonoidEnd.isIntegralToSubring b n' η
  full : radius y ^ 2 + radius η ^ 2 ≤ 2 * submonoidEnd.isIntegralToSubring c y η

namespace Frame
variable {η : MonotoneCharZeroCondition p M} {a b c : OnePoint K} {n n' y z : OneCoordFiltration M}

theorem matrixBound_147 (h : Frame η a b c n n' y) (hz : IdealIndRenameBindData n n' z) {ε : ℝ≥0} (hε : 0 < ε) :
    conePairing y z ≤ conePairing η (submonoidEnd.coeffEqSupport _ z) + ε * radius z ^ 2 / 2 := by
  have h₁ := powLeMatrix_8 h.differentiableOnIdentity h.ac h.toAffinePoint h.topInProof (hz.smul ε) h.fin
  rw [submonoidEnd.matrixLintegralCongrEq, matrixIdentity_2] at h₁
  have h₂ := submonoidEnd.subLeDist η c y (ε • z)
  have h₃ := integrableOnEqIoi y (ε • z)
  rw [matrixIdentity_2, valuationIdentity_3] at h₃
  have h₄ : radius y = radius η := by rw [← zIdentity_19 h.full, submonoidEnd.matrixIdentityMatrixEq]
  have h₅ := sq_nonneg (dist y (ε • z) - radius η)
  have hε' : (0 : ℝ) < ε := hε
  have h₆ : ε * conePairing y z ≤ ε * (conePairing η (submonoidEnd.coeffEqSupport _ z) + ε * radius z ^ 2 / 2) := by
    have h₇ := h.full
    rw [h₄] at h₃ h₇
    nlinarith [h.dg]
  exact le_of_mul_le_mul_left h₆ hε'

theorem matrixIdentity_67 (h : Frame η a b c n n' y) (hz : IdealIndRenameBindData n n' z) : conePairing η (submonoidEnd.coeffEqSupport _ z) = conePairing y z := by
  refine le_antisymm ?_ (le_of_forall_pos_le_add fun δ hδ => ?_)
  · simpa only [submonoidEnd.zIdentity_3, zIdentity_19 h.full] using submonoidEnd.matrixBound_5 η (submonoidEnd.coeffEqSupport _ z) c
  · have hpos : 0 < δ / (radius z ^ 2 + 1) := by positivity
    have h₁ : conePairing y z ≤ conePairing η (submonoidEnd.coeffEqSupport _ z) + δ / (radius z ^ 2 + 1) * radius z ^ 2 / 2 :=
      h.matrixBound_147 hz (ε := ⟨_, hpos.le⟩) hpos
    have h₂ : δ / (radius z ^ 2 + 1) * radius z ^ 2 ≤ δ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith

theorem subIdentity_13 (h : Frame η a b c n n' y) (hz : IdealIndRenameBindData n n' z) :
    submonoidEnd.isIntegralToSubring a z η = submonoidEnd.isIntegralToSubring a n η + conePairing y (z ⊞₂ n') := by
  have hn' : n' ⊞₂ n = 0 := by rw [boxMidIdentityEq]; exact h.topInProof
  have hk : IdealIndRenameBindData n n' (z ⊞₂ n') := hz.box h.topInProof (matrixIdentitySmul hn').symm
  have h₁ := submonoidEnd.addBound_8 η a n (z ⊞₂ n')
  rw [boxMidIdentityEq n, IdealIndRenameBindData.equivEqZero hn' hz.symm, matrixIdentity, h.matrixIdentity_67 hk] at h₁
  have h₂ := addLeMatrix p h.differentiableOnIdentity z n' h.fin
  rw [h.matrixIdentity_67 hk] at h₂
  linarith [h.dg]
end Frame

end ArithmeticProofFramework.ResidueGeometry.CosSinDistCondition
