module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SpectralRepresentations.InftyOnePoint
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SpectralRepresentations.OnePointSignIdentityDistAbsData
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SpectralRepresentations.ZeroNeOne

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.ZeroNeOneOnePointTheory
open RadialMetricAction IsCompleteCAT0 BinaryForms PointHyperplaneModel
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {X P L : PointHyperplaneModel a}

private abbrev rangeBound (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] : Finset (OnePoint K) :=
  Finset.univ.map (onePointEmbedding p)
private abbrev lab (X : PointHyperplaneModel a) (v : OnePoint K) : M.F := X.pointFiltration (Function.invFun (onePointEmbedding p) v)
omit [Infinite K] [CharP K p] [PerfectRing K p] in
private theorem algebraMapMembership_2 (s : OnePoint (ZMod p)) : onePointEmbedding p s ∈ rangeBound K p := Finset.mem_map_of_mem _ (Finset.mem_univ s)
omit [Infinite K] [CharP K p] [PerfectRing K p] in
private theorem rangeBoundEqAdd : ((rangeBound K p).card : ℝ) = p + 1 := by rw [univInProof_11, Nat.cast_succ]
private theorem submoduleIdentity_154 (X : PointHyperplaneModel a) : X.S = radius (submoduleInProof_34 p (rangeBound K p) (lab X)) := by rw [matrixIdentity_178, matrixEqSubmodule_2]

private theorem submoduleGtSetoid (h : L.IsStarExtremal) :
    ∃ w : MonotoneCharZeroCondition p M, submoduleInProof_80 (rangeBound K p) (lab L) (radius (L.pointFiltration OnePoint.infty)) w := by
  have star : OnePointTopNormConData (rangeBound K p) (lab L) (radius (L.pointFiltration OnePoint.infty)) := by
    refine ⟨fun u hu v hvImpl ne => L.setoidInProof_4 ?_, fun _ _ => L.setoidIdentity_4 _ _⟩
    obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 hu
    obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 hvImpl
    rw [invFunEqU, invFunEqU]
    exact fun e => ne (congrArg _ e)
  refine star.submoduleGtSetoid ?_ ?_
  · have := (Fact.out : p.Prime).two_le
    rw [univInProof_11]
    omega
  · rw [← submoduleIdentity_154, (setoidIff_3 L).1 h, rangeBoundEqAdd]
    exact le_of_eq (by ring)

variable [IsAlgClosed K] (hM : M.mass = 1)
include hM
private theorem rangeBoundGtLab (h : ExpSymCondition X P) : ∃ (d : ℝ) (φ : MonotoneCharZeroCondition p M),
    OnePointSignIdentityDistAbsData (rangeBound K p) (fun v => (2 / ((p : ℝ≥0) + 1)) • lab P v) (lab X) d φ := by
  have heightConjectureIffRoot := h.placeInProof.addEqZero_2 hM
  rw [submoduleIdentity_154] at heightConjectureIffRoot
  simp only [← smulEqSetoid]
  refine ⟨_, evalNeZero_15 (by simp [onePointIdentity]) heightConjectureIffRoot (fun _ _ => distIdentity_45 _ _ _ OnePoint.infty) ?_⟩
  have h₂ := RadialMetricAction.distIdentity ((p : ℝ≥0) + 1) (X.pointFiltration OnePoint.infty) ((2 / ((p : ℝ≥0) + 1)) • P.pointFiltration OnePoint.infty)
  rw [← mul_smul, mul_div_cancel₀ _ (by positivity), NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] at h₂
  rw [← submoduleIdentity_154, h.eq, completionIdentity, h₂, rangeBoundEqAdd, smulEqSetoid, dist_comm]

theorem matrixLeSub_2 (h : ExpSymCondition X P) {s t : OnePoint (ZMod p)} (hst : s ≠ t) (u) :
    -conePairing (X.pointFiltration u) (P.pointFiltration s ⊞₂ X.pointFiltration t) ≤ (pairing P X - pairing X X) / 2 := by
  obtain ⟨d, φ, hφ⟩ := rangeBoundGtLab hM h
  obtain ⟨w, hw⟩ := submoduleGtSetoid h.placeInProof
  have hp : (1 : ℝ≥0) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have key := hφ.logHeightLeFinrank_3 hw (fun _ _ => P.setoidIdentity_4 _ _) (fun _ _ => X.setoidEqPow _)
    (fun _ _ => h.compat.symm.matrixIdentity_115 _) (by rw [rangeBoundEqAdd]; push_cast; field_simp)
    ((div_lt_one (by positivity)).2 (by rw [← one_add_one_eq_two]; gcongr)) (algebraMapMembership_2 s) (algebraMapMembership_2 t) (algebraMapMembership_2 u)
    ((onePointEmbedding p).injective.ne hst)
  simp only [lab, invFunEqU] at key
  rw [pairing, pairing, matrixEqPow]
  linarith

theorem matrixLeSub_4 (h : ExpSymCondition X ((p : ℝ≥0) • L)) (hc : Compatible L X) {s t : OnePoint (ZMod p)} (hst : s ≠ t) (u) :
    -conePairing (L.pointFiltration u) (X.pointFiltration s ⊞₂ L.pointFiltration t) ≤ (pairing X L - pairing L L) / 2 := by
  obtain ⟨d, φ, hφ⟩ := rangeBoundGtLab hM h
  obtain ⟨w, hw⟩ := submoduleGtSetoid ((iffCastNeZeroOut hM).1 h.placeInProof)
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  simp only [smulEqSetoid, ← mul_smul] at hφ
  have key := hφ.finitePlaceLeInfinitePlace hw (fun _ _ => L.setoidIdentity_4 _ _) (fun _ _ => X.setoidEqPow _)
    (fun _ _ => hc.matrixIdentity_115 _) (by rw [rangeBoundEqAdd]; push_cast; field_simp; ring)
    (by rw [← NNReal.coe_lt_coe]; push_cast; field_simp; linarith) (algebraMapMembership_2 s) (algebraMapMembership_2 t) (algebraMapMembership_2 u)
    ((onePointEmbedding p).injective.ne hst)
  simp only [lab, invFunEqU] at key
  rw [setoidEqPow] at key
  rw [pairing, pairing, matrixEqPow, matrixIdentity (X.f 0)]
  linarith

end ArithmeticProofFramework.ResidueGeometry.ZeroNeOneOnePointTheory
