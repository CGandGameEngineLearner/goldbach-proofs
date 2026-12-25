module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.AppRangeCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.MapPosPart
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.LowStepFtopData

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.TendstoNatFloorMulDivAtTopTendstoTheory
open RadialMetricAction BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

section ComplIsComplStepRevData
variable (p : ℕ) [Fact p.Prime]

theorem algebraMapNeZero_3 (f : ℕ) : (p : ℝ≥0) ^ f ≠ 0 := pow_ne_zero f (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)

theorem tendstoGtAtTop_19 : Tendsto (fun f : ℕ => (p : ℝ) ^ f) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)

def lab (f : ℕ) (z : M.F) : M.F := ((p : ℝ≥0) ^ f)⁻¹ • roundedTruncation (p ^ f * f) ((p : ℝ≥0) ^ f • z)

theorem labEqZIdentity (f : ℕ) (z : M.F) : (p : ℝ≥0) ^ f • lab p f z = roundedTruncation (p ^ f * f) ((p : ℝ≥0) ^ f • z) :=
  smul_inv_smul₀ (algebraMapNeZero_3 p f) _

theorem labGe (f : ℕ) (z : M.F) : IsIntegerStepWithin ((p : ℝ≥0) ^ f • lab p f z) (p ^ f * f) :=
  labEqZIdentity p f z ▸ rangeStepIdentity _ _

theorem distBound_122 (f : ℕ) (z : M.F) : dist (lab p f z) z ≤ √M.mass / p ^ f + dist z (z.truncate f) := by
  have round : dist (lab p f z) (z.truncate f) ≤ √M.mass / p ^ f := by
    have isOpenMemTarget := L2Filtration.distLeMul (θ := 0) one_pos ((p : ℝ≥0) ^ f • z.truncate f)
    conv_lhs => rw [← inv_smul_smul₀ (algebraMapNeZero_3 p f) (z.truncate f)]
    rw [lab, RadialMetricAction.distIdentity, roundedTruncation, Nat.cast_mul, Nat.cast_pow, L2Filtration.mulIdentity_66 (algebraMapNeZero_3 p f), dist_comm,
      div_eq_inv_mul]
    push_cast
    gcongr
    exact isOpenMemTarget.trans_eq (one_mul _)
  linarith [dist_triangle_right (lab p f z) z (z.truncate f)]

theorem tendstoGtLab (z : M.F) : Tendsto (fun f => lab p f z) atTop (𝓝 z) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun f => distBound_122 p f z) ?_)
  simpa using ((tendstoGtAtTop_19 p).const_div_atTop √M.mass).add (L2Filtration.tendstoGtDist_2 z)

theorem labMembership {𝒟 : Set (OneCoordSub M)} (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟) {z : M.F} (hz : ∀ a, z.step a ∈ 𝒟) (f : ℕ)
    (a : ℝ) : (lab p f z).step a ∈ 𝒟 := by
  rw [lab, L2Filtration.stepBoundInProof (inv_ne_zero (algebraMapNeZero_3 p f)), roundedTruncation, L2Filtration.inlBoundEqStep, L2Filtration.stepIdentity,
    L2Filtration.stepBoundInProof (algebraMapNeZero_3 p f)]
  split_ifs
  exacts [top, hz _, bot]
end ComplIsComplStepRevData

section Node
omit [Field K]
def existsIdealMvPolynomial (N : Finset (OnePoint K)) (v : Fin N.card) : OnePoint K := N.equivFin.symm v

theorem algebraMapMemI (N : Finset (OnePoint K)) (v : Fin N.card) : existsIdealMvPolynomial N v ∈ N := (N.equivFin.symm v).2

theorem yIdentity_4 {N : Finset (OnePoint K)} {w : OnePoint K} (hw : w ∈ N) : ∃ v, existsIdealMvPolynomial N v = w :=
  ⟨N.equivFin ⟨w, hw⟩, by simp [existsIdealMvPolynomial]⟩

theorem sumIdentity_148 {A : Type*} [AddCommMonoid A] (N : Finset (OnePoint K)) (F : OnePoint K → A) :
    ∑ v, F (existsIdealMvPolynomial N v) = ∑ w ∈ N, F w :=
  (N.equivFin.symm.sum_comp fun w => F w).trans (Finset.sum_coe_sort N F)
end Node

theorem pairwiseNeEquivFin {a b : OnePoint K} (h : a ≠ b) :
    toZeroMatrix a 0 0 * toZeroMatrix b 0 1 ≠ toZeroMatrix a 0 1 * toZeroMatrix b 0 0 := by
  cases a <;> cases b <;> simp_all [toZeroMatrix, eq_comm]

variable [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] (N : Finset (OnePoint K))

structure CharZeroCondition_2 (f : ℕ) (y : OnePoint K → OneCoordFiltration M) (D : Data M N.card) : Prop where
  g : D.g = fun v => toZeroMatrix (pNeNatDegree p f (existsIdealMvPolynomial N v))
  z : ∀ v, D.z v = (p : ℝ≥0) ^ f • y (existsIdealMvPolynomial N v)
  fib : ∀ s, D.saturatedFiltration.fiber (homogeneousCoords (pNeNatDegree p f s)) = (p : ℝ≥0) ^ f • frobeniusLimit p N y s

theorem existsInjInjective (f : ℕ) {y : OnePoint K → OneCoordFiltration M} (hy : ∀ v ∈ N, ∃ R, IsIntegerStepWithin ((p : ℝ≥0) ^ f • y v) R) :
    ∃ D, CharZeroCondition_2 p N f y D := by
  classical
  choose R hR using fun v => hy _ (algebraMapMemI N v)
  have inj : Function.Injective fun v => pNeNatDegree p f (existsIdealMvPolynomial N v) := fun v w h =>
    N.equivFin.symm.injective (Subtype.ext (Function.LeftInverse.injective ((Frobenius.ofPerfectRing K p).sIdentity_5 f) h))
  let D : Data M N.card :=
    { g v := toZeroMatrix (pNeNatDegree p f (existsIdealMvPolynomial N v))
      det v := by rw [matrixEqOne_2]; exact one_ne_zero
      pairwise_point_ne _ _ h := pairwiseNeEquivFin (inj.ne h)
      z v := (p : ℝ≥0) ^ f • y (existsIdealMvPolynomial N v)
      R := R
      int := hR }
  refine ⟨D, rfl, fun _ => rfl, fun s => ?_⟩
  rw [← imageEqPow p N y s f]
  refine (singleLeSumZeroLeEq p _ _ _ D (fun v => pNeNatDegree p f (existsIdealMvPolynomial N v)) (fun w => ⟨fun hw => ?_, ?_⟩)
    (fun v => (matrixIff_5 _ _).2 rfl) fun v => by rw [Frobenius.sIdentity_5]).symm
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨v, rfl⟩ := yIdentity_4 hu
    exact ⟨v, rfl⟩
  · rintro ⟨v, rfl⟩
    exact Finset.mem_image_of_mem _ (algebraMapMemI N v)

theorem labGt (f : ℕ) (z : OnePoint K → OneCoordFiltration M) : ∃ D, CharZeroCondition_2 p N f (fun v => lab p f (z v)) D :=
  existsInjInjective p N f fun v _ => ⟨_, labGe p f (z v)⟩

theorem tendstoGtAtTop_25 {y : ℕ → OnePoint K → OneCoordFiltration M} {z : OnePoint K → OneCoordFiltration M}
    (h : ∀ v ∈ N, Tendsto (fun f => y f v) atTop (𝓝 (z v))) (s : OnePoint K) :
    Tendsto (fun f => frobeniusLimit p N (y f) s) atTop (𝓝 (frobeniusLimit p N z s)) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun f => distBound_8 p N _ z s) ?_)
  simpa using tendsto_finsetSum N fun v hvImpl => tendsto_iff_dist_tendsto_zero.1 (h v hvImpl)

theorem tendstoGtLab_2 (z : OnePoint K → OneCoordFiltration M) (s : OnePoint K) :
    Tendsto (fun f => frobeniusLimit p N (fun v => lab p f (z v)) s) atTop (𝓝 (frobeniusLimit p N z s)) :=
  tendstoGtAtTop_25 p N (fun v _ => tendstoGtLab p (z v)) s

theorem stepMembership_4 {𝒟 : Set (OneCoordSub M)} (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟) (closed : RealValuedLattice.isAlgClosedIsLocalRing 𝒟 ⊆ 𝒟)
    (fib : ∀ D : Data M N.card, (∀ v a, (D.z v).step a ∈ 𝒟) → ∀ q ≠ 0, ∀ a, (D.saturatedFiltration.fiber q).step a ∈ 𝒟)
    {z : OnePoint K → OneCoordFiltration M} (hz : ∀ v ∈ N, ∀ a, (z v).step a ∈ 𝒟) (s : OnePoint K) (a : ℝ) :
    (frobeniusLimit p N z s).step a ∈ 𝒟 := by
  refine (L2Filtration.isClosedMembership closed).mem_of_tendsto (tendstoGtLab_2 p N z s) (.of_forall fun f b => ?_) a
  obtain ⟨D, hD⟩ := labGt p N f z
  have steps : ∀ v c, (D.z v).step c ∈ 𝒟 := fun v c => by
    rw [hD.z, L2Filtration.stepBoundInProof (algebraMapNeZero_3 p f)]
    exact labMembership p top bot (hz _ (algebraMapMemI N v)) f _
  rw [← inv_smul_smul₀ (algebraMapNeZero_3 p f) (frobeniusLimit p N _ s), ← hD.fib, L2Filtration.stepBoundInProof (inv_ne_zero (algebraMapNeZero_3 p f))]
  exact fib D steps _ (valueNeZero_4 _) _
end ArithmeticProofFramework.ResidueGeometry.TendstoNatFloorMulDivAtTopTendstoTheory
