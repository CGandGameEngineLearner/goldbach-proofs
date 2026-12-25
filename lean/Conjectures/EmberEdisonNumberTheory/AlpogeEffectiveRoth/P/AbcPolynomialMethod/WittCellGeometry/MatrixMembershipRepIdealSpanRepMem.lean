module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCellGeometry.ClosedConditionDimCondition
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCellGeometry.MemLiftRepMem
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCellGeometry.ValueEqZero

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.ProbabilityTheoryRepMemTheory
open FiniteMassSubmoduleSystem SubmoduleSystem

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {M : FiniteMassSubmoduleSystem.{0} (intermediateFieldAlgebraicClosure p)} {c : ℕ}

section Values
variable {s : B → ℕ}

theorem subIdentity_275 (ξ : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p)) (x x' : submoduleInProof_39 p j s → M.toSubmoduleSystem.W) : mvPolynomialMonomial ξ (x - x') = mvPolynomialMonomial ξ x - mvPolynomialMonomial ξ x' := by
  simp only [mvPolynomialMonomial, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

theorem xIdentity_117 {x x' : submoduleInProof_39 p j s → M.toSubmoduleSystem.W} (h : ∀ ξ : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p), mvPolynomialMonomial ξ x = mvPolynomialMonomial ξ x') : x = x' :=
  sub_eq_zero.1 (xEqZero_18 fun ξ => by rw [subIdentity_275, h, sub_self])

theorem mapSumMapSmulGt (ξ : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p)) (f : M.toSubmoduleSystem.subalgebraEnd) (x : submoduleInProof_39 p j s → M.toSubmoduleSystem.W) :
    mvPolynomialMonomial ξ (fun I => f.1 (x I)) = f.1 (mvPolynomialMonomial ξ x) := by
  simp only [mvPolynomialMonomial, map_sum, map_smul]

theorem sumSumMemMem {S : M.Sub Unit} {x : submoduleInProof_39 p j s → M.toSubmoduleSystem.W} (h : ∀ I, (fun _ : Unit => x I) ∈ S.1)
    (ξ : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p)) : (fun _ : Unit => mvPolynomialMonomial ξ x) ∈ S.1 := by
  have sum := S.1.sum_mem (t := Finset.univ) fun I _ =>
    S.1.smul_mem (WittCoordinatePolynomials.ev (intermediateFieldAlgebraicClosure p) (elimInrDep j) ξ (MvPolynomial.monomial I.1 1)) (h I)
  exact Set.mem_of_eq_of_mem (funext fun _ => by simp only [mvPolynomialMonomial, Finset.sum_apply, Pi.smul_apply]) sum

theorem xIdentityValuesMem {ι : Type} (G : SubalgebraEndIdemSupportIdentityData M ι) {H : Set ι} {x : submoduleInProof_39 p j s → M.toSubmoduleSystem.W}
    (h : ∀ ξ : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p), (fun _ : Unit => mvPolynomialMonomial ξ x) ∈ (G.intermediateFieldGt H).1) (I : submoduleInProof_39 p j s) :
    (fun _ : Unit => x I) ∈ (G.intermediateFieldGt H).1 :=
  (iffInterIdentityInterSelf G).2 (congrFun (xIdentity_117 fun ξ => (mapSumMapSmulGt ξ (G.degreeOfEqMinpoly H) x).trans ((iffInterIdentityInterSelf G).1 (h ξ))) I)
end Values

section Degree
variable (w : SubReadSurjReadData M j c) {s : B → ℕ}

theorem powIdentity_518 (d : B → ℕ) (x : submoduleInProof_39 p j s → M.toSubmoduleSystem.W) (I : submoduleInProof_39 p j s) : linearMapProj (w.ringHomEqSupport s d) x I =
    (w.G.degreeOfEqMinpoly {h | ∀ β, h β * p ^ j β + s β = d β + WittCoordinatePolynomials.mapDomainEqDegree p I.1 β}).1 (x I) := by
  classical
  rw [sumIdentity_15, Finset.sum_eq_single I (fun I' _ hI => ?_) fun h => absurd (Finset.mem_univ I) h]
  · rw [SubReadSurjReadData.ringHomEqSupport, Matrix.diagonal_apply_eq]
  · rw [SubReadSurjReadData.ringHomEqSupport, Matrix.diagonal_apply_ne _ hI.symm]
    rfl

def repMem (I : submoduleInProof_39 p j s) (h : B → ℕ) : B → ℕ := fun β => h β * p ^ j β + s β - WittCoordinatePolynomials.mapDomainEqDegree p I.1 β

theorem statementEqProofTypeMemOfPredEqEq (d : B → ℕ) (x : submoduleInProof_39 p j s → M.toSubmoduleSystem.W) (I : submoduleInProof_39 p j s) :
    linearMapProj (w.ringHomEqSupport s d) x I = (w.G.degreeOfEqMinpoly {h | repMem I h = d}).1 (x I) := by
  have statement_eq_proof_type : {h : B → ℕ | ∀ β, h β * p ^ j β + s β = d β + WittCoordinatePolynomials.mapDomainEqDegree p I.1 β} = {h | repMem I h = d} := by
    ext h
    simp only [Set.mem_ofPred_eq, repMem, funext_iff]
    exact forall_congr' fun β => by have := I.2 β; omega
  rw [powIdentity_518, statement_eq_proof_type]

omit [Fintype B] [Fact p.Prime] in
theorem powLeRepMem (I : submoduleInProof_39 p j s) (h : B → ℕ) (β : B) :
    h β * p ^ j β ≤ repMem I h β ∧ repMem I h β ≤ h β * p ^ j β + s β := by
  have := I.2 β
  simp only [repMem]
  omega

variable {A : M.Sub (submoduleInProof_39 p j s)} {r : ℝ} (Z : FieldCharZeroCharZeroData A r)

theorem repIdentity_15 (hA : ∀ d, A.subInProof_34 (w.ringHomEqSupport s d) ≤ A) :
    ∃ G : SubalgebraEndIdemSupportIdentityData Z.N (B → ℕ), ∀ d y, Z.rep ((G.π d).1 y) = linearMapProj (w.ringHomEqSupport s d) (Z.rep y) := by
  classical
  choose g hg using fun d => Z.op (w.ringHomEqSupport s d) (hA d)
  let D : Finset (B → ℕ) := Finset.image₂ repMem (Finset.univ : Finset (submoduleInProof_39 p j s)) w.G.π.support
  have off : ∀ d, g d ≠ 0 → d ∈ D := fun d => Not.imp_symm fun hd => Z.gIdentity_11 fun y => funext fun I => by
    have zero : w.G.degreeOfEqMinpoly {h | repMem I h = d} = 0 := valueEqZero_213 w.G fun h hh (e : repMem I h = d) =>
      hd (e ▸ Finset.mem_image₂_of_mem (Finset.mem_univ I) hh)
    rw [hg, statementEqProofTypeMemOfPredEqEq, zero]
    exact (congrFun Z.rep.map_zero I).symm
  have mul : ∀ d d' y I, Z.rep ((g d * g d').1 y) I =
      (w.G.degreeOfEqMinpoly ({h | repMem I h = d} ∩ {h | repMem I h = d'})).1 (Z.rep y I) := fun d d' y I => by
    rw [← interIdentity_4, ← statementEqProofTypeMemOfPredEqEq, ← statementEqProofTypeMemOfPredEqEq, ← hg, ← hg]
    rfl
  refine ⟨⟨Finsupp.onFinset D g off, fun d => Z.gIdentity_11 fun y => funext fun I => ?_,
    fun d d' hd => Z.gIdentity_11 fun y => funext fun I => ?_, Z.gIdentity_11 fun y => funext fun I => ?_⟩, hg⟩
  · rw [Finsupp.onFinset_apply, mul, Set.inter_self, hg, statementEqProofTypeMemOfPredEqEq]
  · have empty : {h | repMem I h = d} ∩ {h | repMem I h = d'} = ∅ :=
      Set.eq_empty_of_forall_notMem fun h hh => hd (hh.1.symm.trans hh.2)
    rw [Finsupp.onFinset_apply, Finsupp.onFinset_apply, mul, empty, emptyEqZero]
    exact (congrFun Z.rep.map_zero I).symm
  · have total := sumEqOne_2 w.G (repMem I) (D := D) fun h hh => Finset.mem_image₂_of_mem (Finset.mem_univ I) hh
    rw [Finsupp.onFinset_sum _ fun _ => rfl, AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply, map_sum,
      Finset.sum_apply]
    simp only [hg, statementEqProofTypeMemOfPredEqEq]
    rw [← LinearMap.sum_apply, ← AddSubmonoidClass.coe_finsetSum, total]
    rfl
end Degree

variable {w : SubReadSurjReadData M j c} {s : B → ℕ} (C : ClosedConditionDimCondition_2 w s) {r : ℝ} (Z : FieldCharZeroCharZeroData C.𝕄 r)

structure MatrixMembershipRepIdealSpanRepMem (a : SubalgebraEndRepCellData Z.N j) : Prop where
  matrixMembership : ∀ d y, Z.rep ((a.G.π d).1 y) = linearMapProj (w.ringHomEqSupport _ d) (Z.rep y)
  val : ∀ (ξ ε : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p)) y,
    mvPolynomialMonomial ξ (Z.rep ((idealSpan a.T ε).1 y)) = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (mvPolynomialMonomial (ξ + ε) (Z.rep y))

theorem derivationEqAlgebraMap : ∃ T : WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j) →₀ Z.N.toSubmoduleSystem.subalgebraEnd,
    (∀ J y, Z.rep ((T J).1 y) = linearMapProj (C.τ J) (Z.rep y)) ∧ ∀ (ξ ε : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p)) y,
      mvPolynomialMonomial ξ (Z.rep ((idealSpan T ε).1 y)) = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (mvPolynomialMonomial (ξ + ε) (Z.rep y)) := by
  choose g hg using fun J => Z.op (C.τ J) (C.adjoinLeSubmodule J)
  have off : ∀ J, g J ≠ 0 → J ∈ C.τ.support := fun J => Not.imp_symm fun hJImpl => Z.gIdentity_11 fun y => by
    rw [hg, Finsupp.notMem_support_iff.1 hJImpl]
    exact funext fun I => by simp [sumIdentity_15]
  refine ⟨Finsupp.onFinset _ g off, hg, fun ξ ε y => ?_⟩
  rw [← C.val _ (Z.rep_mem y), idealSpan, WittCoordinatePolynomials.val, Finsupp.onFinset_sum _ fun _ => smul_zero _,
    AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply, map_sum, Finsupp.sum]
  refine congrArg _ (Finset.sum_congr rfl fun J _ => ?_)
  rw [← hg, ← map_smul]
  rfl

theorem existsRepIdentitySubmoduleIdentity : ∃ a : SubalgebraEndRepCellData Z.N j, MatrixMembershipRepIdealSpanRepMem C Z a := by
  obtain ⟨G, hG⟩ := repIdentity_15 w Z C.submoduleIdentity
  obtain ⟨T, hT, val⟩ := derivationEqAlgebraMap C Z
  refine ⟨⟨G, T, ⟨Z.gIdentity_11 fun y => (hT 0 y).trans (C.zero _ (Z.rep_mem y)), fun ε ε' => ?_⟩, fun J d => ?_⟩,
    hG, val⟩
  · refine Z.gIdentity_11 fun y => xIdentity_117 fun ξ => (val ξ _ y).trans (Eq.symm ?_)
    have cocycle : (w.U ξ)⁻¹ * w.U (ξ + ε) * ((w.U (ξ + ε))⁻¹ * w.U (ξ + ε + ε')) =
        (w.U ξ)⁻¹ * w.U (ξ + ε + ε') := by group
    refine (val ξ ε ((idealSpan T ε').1 y)).trans ?_
    rw [val, ← add_assoc, ← cocycle]
    rfl
  · refine Z.gIdentity_11 fun y => ((hT J _).trans ?_).trans (hG _ _).symm
    rw [hG, hT]
    exact C.hom _ (Z.rep_mem y) J d

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.ProbabilityTheoryRepMemTheory
