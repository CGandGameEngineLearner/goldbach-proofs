module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.HLMonoFibreGt
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Count
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.GaussianModels.GaussianGeometry
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.SumIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.CellFunctionalCalculus.ThreePointSymmetry.OnePoint

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits

section onePoint_38
open ArithmeticProofFramework.ResidueGeometry RadialMetricAction
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem distLeMatrix_3 (hM : M.mass = 1) (N N' : Finset (OnePoint K)) (hd : Disjoint N N') (h3 : 3 ≤ N'.card)
    (a r q : OnePoint K → OneCoordFiltration M) (h0 : ∀ v, (a v).firstMoment = 0 ∧ (r v).firstMoment = 0 ∧ (q v).firstMoment = 0) (ξ : ℝ≥0)
    (hξ : (N'.card : ℝ) - 2 ≤ ξ) (s : OnePoint K) :
    ∑ v ∈ N, (RadialMetricAction.radius (frobeniusLimit p N' q s) ^ 2 / ξ - dist (a v) (ξ⁻¹ • frobeniusLimit p N' q v) * RadialMetricAction.radius (frobeniusLimit p N' q s) +
        ∑ t ∈ N', RadialMetricAction.conePairing (q t) (r v)) -
      RadialMetricAction.radius (frobeniusLimit p N' q s) * (∑ t ∈ N', RadialMetricAction.radius (q t) - RadialMetricAction.radius (frobeniusLimit p N' q s)) ≤
    RadialMetricAction.conePairing (frobeniusLimit p N (fun v => a v ⊞₂ r v) s) (frobeniusLimit p N' q s) := by
  have hg := submoduleInProof_52 p N' q
  have hh := submoduleInProof_52 p N fun v => a v ⊞₂ r v
  have h3Impl : (3 : ℝ) ≤ N'.card := by exact_mod_cast h3
  have hValueNeZero_17 : ξ ≠ 0 := by rintro rfl; simp at hξ; linarith
  have h₁ := hh.le _ hg.fin
  have h₂ := BinaryForms.submonoidEnd.matrixBound_5 (submoduleInProof_34 p N' q) (submoduleInProof_34 p N fun v => a v ⊞₂ r v) s
  rw [submoduleIdentity_2, submoduleIdentity_2] at h₂
  have comm : ∀ {X : Type} [MetricSpace X] [RadialMetricAction X] (x y : X), RadialMetricAction.conePairing x y = RadialMetricAction.conePairing y x := fun x y => by
    unfold RadialMetricAction.conePairing; rw [dist_comm]; ring
  have self : ∀ x : MonotoneCharZeroCondition p M, RadialMetricAction.conePairing x x = RadialMetricAction.radius x ^ 2 := fun x => by unfold RadialMetricAction.conePairing; simp
  rw [← submoduleIdentity_7]
  have torsionPoints : (submoduleInProof_34 p N' q).ringHomEqSupport ≤ RadialMetricAction.radius (submoduleInProof_34 p N' q) * (∑ t ∈ N', RadialMetricAction.radius (q t) - RadialMetricAction.radius (submoduleInProof_34 p N' q)) := by
    have e := hg.eq
    have : ∑ t ∈ N', BinaryForms.submonoidEnd.isIntegralToSubring t (q t) (submoduleInProof_34 p N' q) ≤ ∑ t ∈ N', RadialMetricAction.radius (submoduleInProof_34 p N' q) * RadialMetricAction.radius (q t) :=
      Finset.sum_le_sum fun t _ => by
        have := BinaryForms.submonoidEnd.subLeDist (submoduleInProof_34 p N' q) t (q t) 0
        rw [BinaryForms.submonoidEnd.valueEqZero_29] at this
        unfold RadialMetricAction.radius at *
        linarith
    unfold BinaryForms.submonoidEnd.TotalDegreeTopCondition at e
    rw [← Finset.mul_sum] at this
    nlinarith
  have hvImpl : ∀ v ∈ N, RadialMetricAction.radius (submoduleInProof_34 p N' q) ^ 2 / ξ - dist (a v) (ξ⁻¹ • frobeniusLimit p N' q v) * RadialMetricAction.radius (submoduleInProof_34 p N' q) +
      ∑ t ∈ N', RadialMetricAction.conePairing (q t) (r v) ≤ BinaryForms.submonoidEnd.isIntegralToSubring v (a v ⊞₂ r v) (submoduleInProof_34 p N' q) := fun v hvImpl => by
    have c₁ := matrixBound_19 p N' q (by omega) (Finset.disjoint_left.1 hd hvImpl) ξ hξ hValueNeZero_17 (submoduleInProof_34 p N' q)
    have c₂ := BinaryForms.submonoidEnd.subLeDist (submoduleInProof_34 p N' q) v (ξ⁻¹ • frobeniusLimit p N' q v) (a v)
    have c₃ := BinaryForms.submonoidEnd.addBound_8 (submoduleInProof_34 p N' q) v (a v) (r v)
    have c₄ := hg.le (BinaryForms.submonoidEnd.coeffEqSupport _ (r v)) (by unfold BinaryForms.submonoidEnd.MatrixSubmonoidEndCondition; rw [BinaryForms.submonoidEnd.matrixEqZero_9]; simp)
    rw [BinaryForms.submonoidEnd.matrixIdentity_49] at c₄
    rw [self] at c₁
    rw [dist_comm] at c₂
    linarith
  have hs := Finset.sum_le_sum hvImpl
  unfold BinaryForms.submonoidEnd.TotalDegreeTopCondition at h₁
  rw [comm (frobeniusLimit p N _ s)]
  linarith

open Classical in
theorem powLeMatrix_8 (hM : M.mass = 1) (s t u : OnePoint K) (hst : s ≠ t) (hsuImpl : s ≠ u) (htu : t ≠ u)
    (z : OnePoint K → OneCoordFiltration M) : RadialMetricAction.radius (frobeniusLimit p {s, t, u} z s) ^ 2 ≤
      RadialMetricAction.conePairing (z s) (frobeniusLimit p {s, t, u} z s) + RadialMetricAction.conePairing (z t ⊞₂ z u) (frobeniusLimit p {s, t, u} z s) := by
  have hh := submoduleInProof_52 p {s, t, u} z
  have e := hh.eq
  unfold BinaryForms.submonoidEnd.TotalDegreeTopCondition at e
  rw [Finset.sum_insert (by simp [hst, hsuImpl]), Finset.sum_pair htu] at e
  have h₁ := BinaryForms.submonoidEnd.matrixBound_3 (submoduleInProof_34 p {s, t, u} z) s (z s)
  have h₂ := addLeMatrix p htu (z t) (z u) hh.fin
  have h₃ := BinaryForms.submonoidEnd.matrixBound_5 (submoduleInProof_34 p {s, t, u} z) (BinaryForms.submonoidEnd.coeffEqSupport _ (z t ⊞₂ z u)) s
  rw [BinaryForms.submonoidEnd.zIdentity_3, submoduleIdentity_2] at h₃
  rw [submoduleIdentity_2] at h₁
  have comm : RadialMetricAction.conePairing (frobeniusLimit p {s, t, u} z s) (z t ⊞₂ z u) = RadialMetricAction.conePairing (z t ⊞₂ z u) (frobeniusLimit p {s, t, u} z s) := by
    unfold RadialMetricAction.conePairing; rw [dist_comm]; ring
  rw [← submoduleIdentity_7]
  linarith

open Classical in
noncomputable def triImpl (x y z : OneCoordFiltration M) : OneCoordFiltration M :=
  frobeniusLimit p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty}
    (fun v => if v = (0 : K) then x else if v = (1 : K) then y else z) OnePoint.infty

theorem triIdentity_12 (x y z : OneCoordFiltration M) : RadialMetricAction.radius (triImpl p x y z) = RadialMetricAction.radius (triImpl p y x z) :=
  CoeffConditionEvalEvalCondition.onePointIdentity_21 (by simp) (by simp) (by simp) _
theorem triIdentity_11 (x y z : OneCoordFiltration M) : RadialMetricAction.radius (triImpl p x y z) = RadialMetricAction.radius (triImpl p x z y) :=
  CoeffConditionEvalEvalCondition.onePointIdentity_23 (by simp) (by simp) (by simp) _
end onePoint_38

open ArithmeticProofFramework.ResidueGeometry RadialMetricAction in
theorem triBound {K : Type} [Field K] [Infinite K] [CharP K 2] [PerfectRing K 2] {M : FiniteMassSubmoduleSystem.{0} K} (hM : M.mass = 1)
    (z : Fin 4 → Fin 4 → OneCoordFiltration M) (hz : ∀ i j, z i j = z j i) :
    RadialMetricAction.radius (triImpl 2 (z 0 1) (z 0 2) (z 0 3)) ^ 2 + RadialMetricAction.radius (triImpl 2 (z 1 0) (z 1 2) (z 1 3)) ^ 2 +
      RadialMetricAction.radius (triImpl 2 (z 2 0) (z 2 1) (z 2 3)) ^ 2 + RadialMetricAction.radius (triImpl 2 (z 3 0) (z 3 1) (z 3 2)) ^ 2 +
      (RadialMetricAction.radius (z 0 1 ⊞₂ z 2 3) ^ 2 + RadialMetricAction.radius (z 0 2 ⊞₂ z 1 3) ^ 2 + RadialMetricAction.radius (z 0 3 ⊞₂ z 1 2) ^ 2) -
      2 * (RadialMetricAction.radius (z 0 1) ^ 2 + RadialMetricAction.radius (z 0 2) ^ 2 + RadialMetricAction.radius (z 0 3) ^ 2 + RadialMetricAction.radius (z 1 2) ^ 2 +
        RadialMetricAction.radius (z 1 3) ^ 2 + RadialMetricAction.radius (z 2 3) ^ 2) ≤
    RadialMetricAction.radius (triImpl 2 (z 0 1 ⊞₂ z 2 3) (z 0 2 ⊞₂ z 1 3) (z 0 3 ⊞₂ z 1 2)) ^ 2 := by
  let _ : Algebra (ZMod 2) K := ZMod.algebra K 2
  let ℓ : OnePoint (ZMod 2) → ZMod 2 → OneCoordFiltration M := fun j a => j.elim (if a = 0 then z 0 3 else z 1 2) fun s =>
    if s = 0 then (if a = 0 then z 0 1 else z 2 3) else if a = 0 then z 0 2 else z 1 3
  have count := CoeffConditionEvalEvalCondition.zModBound_19 (triImpl 2) (fun x y u => ⟨_, by simp, by simp, by simp, rfl⟩) ℓ
  have sum : ∀ g : ZMod 2 → ℝ, ∑ a, g a = g 0 + g 1 := Fin.sum_univ_two
  have two : (1 + 1 : ZMod 2) = 0 := rfl
  simp only [CoeffConditionEvalEvalCondition.sumEqOnePoint, sum, ℓ, OnePoint.elim_infty, OnePoint.elim_some, two, add_zero, zero_add, one_ne_zero,
    ↓reduceIte] at count
  rw [hz 1 0, hz 2 0, hz 2 1, hz 3 0, hz 3 1, hz 3 2, triIdentity_11 2 (z 0 1) (z 1 2), triIdentity_11 2 (z 0 2),
    triIdentity_12 2 (z 0 2) (z 2 3), triIdentity_12 2 (z 0 3), triIdentity_11 2 (z 1 3), triIdentity_12 2 (z 1 3)]
  linarith

end ArithmeticProofFramework.Ultralimits
