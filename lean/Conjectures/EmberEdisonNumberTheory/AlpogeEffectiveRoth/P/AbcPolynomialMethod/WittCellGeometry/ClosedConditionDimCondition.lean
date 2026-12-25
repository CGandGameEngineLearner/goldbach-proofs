module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCellGeometry.RealThin
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCellGeometry.ScalarColumnImage

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
open FiniteMassSubmoduleSystem SubmoduleSystem

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {M : FiniteMassSubmoduleSystem.{0} (intermediateFieldAlgebraicClosure p)} {c : ℕ}

def submoduleInProof_39 (p : ℕ) (j s : B → ℕ) : Type := {I : WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j) // ∀ β, WittCoordinatePolynomials.mapDomainEqDegree p I β ≤ s β}
instance (j s : B → ℕ) : Fintype (submoduleInProof_39 p j s) := (depIdentity_23 p (Fact.out : p.Prime).pos j s).fintype
def mvPolynomialMonomial {s : B → ℕ} (ξ : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p)) (x : submoduleInProof_39 p j s → M.toSubmoduleSystem.W) : M.toSubmoduleSystem.W :=
  ∑ I, WittCoordinatePolynomials.ev (intermediateFieldAlgebraicClosure p) (elimInrDep j) ξ (MvPolynomial.monomial I.1 1) • x I
theorem xEqZero_10 {V : Type} [AddCommGroup V] [Module (intermediateFieldAlgebraicClosure p) V] (x : WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j) →₀ V)
    (h : ∀ ξ : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p), (x.sum fun I v => WittCoordinatePolynomials.ev (intermediateFieldAlgebraicClosure p) (elimInrDep j) ξ (MvPolynomial.monomial I 1) • v) = 0) :
    x = 0 := InvEqUEqTheory.xEqY_29 (p := p) fun ξ => (h ξ).trans (map_zero _).symm
theorem submoduleMembership_62 {V : Type} [AddCommGroup V] [Module (intermediateFieldAlgebraicClosure p) V] (x : WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j) →₀ V) (J : WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j)) :
    x J ∈ Submodule.span (intermediateFieldAlgebraicClosure p) (Set.range fun ξ : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p) =>
      x.sum fun I v => WittCoordinatePolynomials.ev (intermediateFieldAlgebraicClosure p) (elimInrDep j) ξ (MvPolynomial.monomial I 1) • v) :=
  InvEqUEqTheory.rangeNonneg (p := p) LinearMap.id (fun ξ => Submodule.subset_span (Set.mem_range_self ξ)) J
private def ext {s : B → ℕ} (x : submoduleInProof_39 p j s → M.toSubmoduleSystem.W) : WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j) →₀ M.toSubmoduleSystem.W := ∑ I, Finsupp.single I.1 (x I)
private theorem mapSumFinsuppIdentityEq {s : B → ℕ} (ξ : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p)) (x : submoduleInProof_39 p j s → M.toSubmoduleSystem.W) : InvEqUEqTheory.polynomialMvPolynomial_3 ξ (ext x) = mvPolynomialMonomial ξ x := by
  simp only [ext, mvPolynomialMonomial, map_sum, InvEqUEqTheory.finsuppIdentity_33]
private theorem finsuppFinsetSumApplyEq_2 {s : B → ℕ} (x : submoduleInProof_39 p j s → M.toSubmoduleSystem.W) (I : submoduleInProof_39 p j s) : ext x I.1 = x I := by
  rw [ext, Finsupp.finsetSum_apply, Finset.sum_eq_single I, Finsupp.single_eq_same]
  · exact fun I' _ hI' => Finsupp.single_eq_of_ne fun e => hI' (Subtype.ext e.symm)
  · exact fun h => absurd (Finset.mem_univ I) h
private theorem valueEqZero_558 {s : B → ℕ} (x : submoduleInProof_39 p j s → M.toSubmoduleSystem.W) {I : WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j)}
    (hI : ¬ ∀ β, WittCoordinatePolynomials.mapDomainEqDegree p I β ≤ s β) : ext x I = 0 := by
  rw [ext, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun I' _ => Finsupp.single_eq_of_ne fun e => hI (e ▸ I'.2)
theorem xEqZero_18 {s : B → ℕ} {x : submoduleInProof_39 p j s → M.toSubmoduleSystem.W} (h : ∀ ξ : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p), mvPolynomialMonomial ξ x = 0) : x = 0 := by
  have h0 : ext x = 0 := xEqZero_10 _ fun ξ => (mapSumFinsuppIdentityEq ξ x).trans (h ξ)
  funext I
  rw [← finsuppFinsetSumApplyEq_2 x I, h0]
  rfl
open Classical in
def SubReadSurjReadData.ringHomEqSupport (w : SubReadSurjReadData M j c) (s d : B → ℕ) : Matrix (submoduleInProof_39 p j s) (submoduleInProof_39 p j s) M.toSubmoduleSystem.subalgebraEnd :=
  Matrix.diagonal fun I => w.G.degreeOfEqMinpoly {h | ∀ β, h β * p ^ j β + s β = d β + WittCoordinatePolynomials.mapDomainEqDegree p I.1 β}

structure ClosedConditionDimCondition_2 (w : SubReadSurjReadData M j c) (s : B → ℕ) where
  𝕄 : M.Sub (submoduleInProof_39 p j fun β => s β + c * p ^ j β)
  τ : WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j) →₀ Matrix (submoduleInProof_39 p j fun β => s β + c * p ^ j β) (submoduleInProof_39 p j fun β => s β + c * p ^ j β) M.toSubmoduleSystem.subalgebraEnd
  base : ∀ x, (∀ I, ¬ (∀ β, WittCoordinatePolynomials.mapDomainEqDegree p I.1 β ≤ s β) → x I = 0) → x ∈ 𝕄.1
  adjoinLeSubmodule : ∀ J, 𝕄.subInProof_34 (τ J) ≤ 𝕄
  zero : ∀ x ∈ 𝕄.1, linearMapProj (τ 0) x = x
  val : ∀ x ∈ 𝕄.1, ∀ ξ ε : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p),
    mvPolynomialMonomial ξ (τ.sum fun J t => WittCoordinatePolynomials.ev (intermediateFieldAlgebraicClosure p) (elimInrDep j) ε (MvPolynomial.monomial J 1) • linearMapProj t x) =
      ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (mvPolynomialMonomial (ξ + ε) x)
  submoduleIdentity : ∀ d, 𝕄.subInProof_34 (w.ringHomEqSupport _ d) ≤ 𝕄
  hom : ∀ x ∈ 𝕄.1, ∀ J d, linearMapProj (τ J) (linearMapProj (w.ringHomEqSupport _ d) x) = linearMapProj (w.ringHomEqSupport _ (d + WittCoordinatePolynomials.mapDomainEqDegree p J)) (linearMapProj (τ J) x)

section Proof
open InvEqUEqTheory
variable (w : SubReadSurjReadData M j c) {b : B → ℕ}

private theorem matrixIdentity_842 {_ : DecidableEq (submoduleInProof_39 p j b)} (f : submoduleInProof_39 p j b → M.toSubmoduleSystem.subalgebraEnd) (x : submoduleInProof_39 p j b → M.toSubmoduleSystem.W)
    (I : submoduleInProof_39 p j b) : linearMapProj (Matrix.diagonal f) x I = (f I).1 (x I) := by
  rw [sumIdentity_15, Finset.sum_eq_single I (fun I' _ h => by simp [Matrix.diagonal_apply_ne' _ h]) (by simp),
    Matrix.diagonal_apply_eq]
private theorem powIdentity_638 (d : B → ℕ) (x : submoduleInProof_39 p j b → M.toSubmoduleSystem.W) (I : submoduleInProof_39 p j b) : linearMapProj (w.ringHomEqSupport b d) x I =
    (w.G.degreeOfEqMinpoly {h | ∀ β, h β * p ^ j β + b β = d β + WittCoordinatePolynomials.mapDomainEqDegree p I.1 β}).1 (x I) := by
  rw [SubReadSurjReadData.ringHomEqSupport, matrixIdentity_842]

private def matrixInProof_44 (x : submoduleInProof_39 p j b → M.toSubmoduleSystem.W) :
    Matrix (submoduleInProof_39 p j b) (submoduleInProof_39 p j b) M.toSubmoduleSystem.subalgebraEnd →ₗ[intermediateFieldAlgebraicClosure p] (submoduleInProof_39 p j b → M.toSubmoduleSystem.W) where
  toFun t := linearMapProj t x
  map_add' t t' := by
    funext I
    simp [sumIdentity_15, Finset.sum_add_distrib]
  map_smul' r t := by
    funext I
    simp [sumIdentity_15, Finset.smul_sum]

variable (b) in
open Classical in
private def rankLeMinpoly : WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j) →₀ Matrix (submoduleInProof_39 p j b) (submoduleInProof_39 p j b) M.toSubmoduleSystem.subalgebraEnd :=
  Finsupp.onFinset (Finset.univ.biUnion fun I : submoduleInProof_39 p j b => (scalarColumnImage w I.1).support)
    (fun J => Matrix.of fun I' I => scalarColumnImage w I.1 J I'.1) fun J h => by
      by_contra hJImpl
      refine h (Matrix.ext fun I' I => ?_)
      have : scalarColumnImage w I.1 J = 0 := by
        by_contra hNeInProof
        exact hJImpl (Finset.mem_biUnion.2 ⟨I, Finset.mem_univ I, Finsupp.mem_support_iff.2 hNeInProof⟩)
      rw [Matrix.of_apply, this]
      rfl
private theorem scalarColumnImageIdentity_9 (J : WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j)) (I' I : submoduleInProof_39 p j b) : rankLeMinpoly w b J I' I = scalarColumnImage w I.1 J I'.1 := rfl

private def sumIffAeval (ε : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p)) : Module.End (intermediateFieldAlgebraicClosure p) (submoduleInProof_39 p j b → M.toSubmoduleSystem.W) := linearMapProj (polynomialMvPolynomial_3 ε (rankLeMinpoly w b))

private theorem sumIdentity_301 (ε : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p)) (x : submoduleInProof_39 p j b → M.toSubmoduleSystem.W) : sumIffAeval w ε x =
    (rankLeMinpoly w b).sum fun J t => WittCoordinatePolynomials.ev (intermediateFieldAlgebraicClosure p) (elimInrDep j) ε (MvPolynomial.monomial J 1) • linearMapProj t x := by
  change matrixInProof_44 x (polynomialMvPolynomial_3 ε (rankLeMinpoly w b)) = _
  rw [sumIdentity_123, map_finsuppSum]
  simp only [map_smul]
  rfl

private def subalgebraEnd_10 (v : M.toSubmoduleSystem.W) : M.toSubmoduleSystem.subalgebraEnd →ₗ[intermediateFieldAlgebraicClosure p] M.toSubmoduleSystem.W :=
  LinearMap.applyₗ v ∘ₗ M.toSubmoduleSystem.subalgebraEnd.val.toLinearMap

private def submoduleMembership_2 (ε : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p)) (y : submoduleInProof_39 p j b → M.toSubmoduleSystem.W) : WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j) →₀ M.toSubmoduleSystem.W :=
  ∑ I, Finsupp.mapRange (subalgebraEnd_10 (y I)) (map_zero _) (polynomialMvPolynomial_3 ε (scalarColumnImage w I.1))

private theorem submoduleMembershipEqScalarColumn (ε : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p)) (y : submoduleInProof_39 p j b → M.toSubmoduleSystem.W) (I' : WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j)) :
    submoduleMembership_2 w ε y I' = ∑ I, (polynomialMvPolynomial_3 ε (scalarColumnImage w I.1) I').1 (y I) := by
  rw [submoduleMembership_2, Finsupp.finsetSum_apply]
  rfl

private theorem submoduleMembershipEqAdd (ξ ε : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p)) (y : submoduleInProof_39 p j b → M.toSubmoduleSystem.W) :
    polynomialMvPolynomial_3 ξ (submoduleMembership_2 w ε y) = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (mvPolynomialMonomial (ξ + ε) y) := by
  simp only [submoduleMembership_2, mvPolynomialMonomial, map_sum, ← finsuppIdentity_28, scalarColumnImageEqAdd, map_smul]
  rfl

private theorem submoduleMembershipIdentity_2 (ε : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p)) (y : submoduleInProof_39 p j b → M.toSubmoduleSystem.W) (I' : submoduleInProof_39 p j b) :
    sumIffAeval w ε y I' = submoduleMembership_2 w ε y I'.1 := by
  rw [submoduleMembershipEqScalarColumn, sumIffAeval, sumIdentity_15]
  refine Finset.sum_congr rfl fun I _ => ?_
  have e : Matrix.entryLinearMap (intermediateFieldAlgebraicClosure p) M.toSubmoduleSystem.subalgebraEnd I' I (polynomialMvPolynomial_3 ε (rankLeMinpoly w b)) =
      Finsupp.lapply (R := intermediateFieldAlgebraicClosure p) I'.1 (polynomialMvPolynomial_3 ε (scalarColumnImage w I.1)) := by
    rw [finsuppIdentity_28, finsuppIdentity_28]
    exact congrArg (polynomialMvPolynomial_3 ε) (Finsupp.ext fun J => scalarColumnImageIdentity_9 w J I' I)
  exact congrArg (fun a : M.toSubmoduleSystem.subalgebraEnd => a.1 (y I)) e

private theorem zIdentity_39 {ε : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p)} {y z : submoduleInProof_39 p j b → M.toSubmoduleSystem.W}
    (h : ∀ ξ, mvPolynomialMonomial ξ z = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (mvPolynomialMonomial (ξ + ε) y)) : sumIffAeval w ε y = z := by
  have e : submoduleMembership_2 w ε y = ext z := xEqY_29 (p := p) fun ξ => by rw [submoduleMembershipEqAdd, mapSumFinsuppIdentityEq, h]
  funext I'
  rw [submoduleMembershipIdentity_2, e, finsuppFinsetSumApplyEq_2]

private theorem yIdentity_83 (y : submoduleInProof_39 p j b → M.toSubmoduleSystem.W) : sumIffAeval w 0 y = y :=
  zIdentity_39 w fun ξ => by rw [add_zero, inv_mul_cancel]; rfl

private theorem yIdentity_38 (y : submoduleInProof_39 p j b → M.toSubmoduleSystem.W) : linearMapProj (rankLeMinpoly w b 0) y = y := by
  rw [← sumIdentityFinsuppEq (p := p) (K := intermediateFieldAlgebraicClosure p) (rankLeMinpoly w b)]
  exact yIdentity_83 w y

private theorem addIdentity_511 (ξ : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p)) (x y : submoduleInProof_39 p j b → M.toSubmoduleSystem.W) : mvPolynomialMonomial ξ (x + y) = mvPolynomialMonomial ξ x + mvPolynomialMonomial ξ y := by
  simp only [mvPolynomialMonomial, Pi.add_apply, smul_add, Finset.sum_add_distrib]
private theorem smulApplySmulSumEq (ξ : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p)) (r : intermediateFieldAlgebraicClosure p) (x : submoduleInProof_39 p j b → M.toSubmoduleSystem.W) :
    mvPolynomialMonomial ξ (r • x) = r • mvPolynomialMonomial ξ x := by
  simp only [mvPolynomialMonomial, Pi.smul_apply, Finset.smul_sum, smul_comm r]

variable (b) in
private def mulEqCard : Submodule (intermediateFieldAlgebraicClosure p) (submoduleInProof_39 p j b → M.toSubmoduleSystem.W) where
  carrier := {y | ∀ ξ ε, mvPolynomialMonomial ξ (sumIffAeval w ε y) = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (mvPolynomialMonomial (ξ + ε) y)}
  add_mem' hx hy ξ ε := by rw [map_add, addIdentity_511, addIdentity_511, map_add, hx, hy]
  zero_mem' ξ ε := by simp [mvPolynomialMonomial]
  smul_mem' r x hx ξ ε := by rw [map_smul, smulApplySmulSumEq, smulApplySmulSumEq, map_smul, hx]

private theorem addIdentity_611 {y : submoduleInProof_39 p j b → M.toSubmoduleSystem.W} (hy : y ∈ mulEqCard w b) (ε ε' : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p)) :
    sumIffAeval w ε' (sumIffAeval w ε y) = sumIffAeval w (ε' + ε) y := by
  refine zIdentity_39 w fun ξ => ?_
  rw [hy, hy, add_assoc, ← Module.End.mul_apply, ← MulMemClass.coe_mul, ← Units.val_mul, mul_assoc,
    mul_inv_cancel_left]

private theorem addIdentityAddAssocMem {y : submoduleInProof_39 p j b → M.toSubmoduleSystem.W} (hy : y ∈ mulEqCard w b) (ε : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p)) :
    sumIffAeval w ε y ∈ mulEqCard w b := fun ξ ε' => by
  rw [addIdentity_611 w hy, hy, hy, add_assoc, ← Module.End.mul_apply, ← MulMemClass.coe_mul, ← Units.val_mul, mul_assoc,
    mul_inv_cancel_left]

private theorem nMembership_4 {N : Submodule (intermediateFieldAlgebraicClosure p) (submoduleInProof_39 p j b → M.toSubmoduleSystem.W)} {y : submoduleInProof_39 p j b → M.toSubmoduleSystem.W}
    (h : ∀ ε, sumIffAeval w ε y ∈ N) (J : WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j)) : linearMapProj (rankLeMinpoly w b J) y ∈ N := rangeNonneg (p := p) (matrixInProof_44 y) h J

private theorem nMembership_16 {N : Submodule (intermediateFieldAlgebraicClosure p) (submoduleInProof_39 p j b → M.toSubmoduleSystem.W)} {y : submoduleInProof_39 p j b → M.toSubmoduleSystem.W}
    (h : ∀ J, linearMapProj (rankLeMinpoly w b J) y ∈ N) (ε : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p)) : sumIffAeval w ε y ∈ N := nMembership_3 (matrixInProof_44 y) h ε

private theorem yMembership_12 {s : B → ℕ} (hb : ∀ β, s β + c * p ^ j β ≤ b β) {y : submoduleInProof_39 p j b → M.toSubmoduleSystem.W}
    (hy : ∀ I, ¬ (∀ β, WittCoordinatePolynomials.mapDomainEqDegree p I.1 β ≤ s β) → y I = 0) : y ∈ mulEqCard w b := fun ξ ε => by
  rw [← submoduleMembershipEqAdd, ← mapSumFinsuppIdentityEq]
  congr 1
  ext I'
  by_cases hI' : ∀ β, WittCoordinatePolynomials.mapDomainEqDegree p I' β ≤ b β
  · exact (finsuppFinsetSumApplyEq_2 _ ⟨I', hI'⟩).trans (submoduleMembershipIdentity_2 w ε y ⟨I', hI'⟩)
  rw [valueEqZero_558 _ hI', submoduleMembershipEqScalarColumn]
  refine (Finset.sum_eq_zero fun I _ => ?_).symm
  by_cases hI : ∀ β, WittCoordinatePolynomials.mapDomainEqDegree p I.1 β ≤ s β
  · obtain ⟨β, hβ⟩ := not_forall.1 hI'
    have hlt : WittCoordinatePolynomials.mapDomainEqDegree p I.1 β + c * p ^ j β < WittCoordinatePolynomials.mapDomainEqDegree p I' β := by have := hI β; have := hb β; omega
    have h0 : polynomialMvPolynomial_3 ε (scalarColumnImage w I.1) I' = 0 :=
      nMembership_3 (N := ⊥) (Finsupp.lapply (R := intermediateFieldAlgebraicClosure p) I') (fun J => scalarColumnImageEqZero w hlt J) ε
    rw [h0]
    rfl
  · rw [hy I hI, map_zero]

open Classical in
private theorem powIdentity_370 (J : WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j)) (d : B → ℕ) (x : submoduleInProof_39 p j b → M.toSubmoduleSystem.W) :
    linearMapProj (w.ringHomEqSupport b d) (linearMapProj (rankLeMinpoly w b J) x) = linearMapProj (rankLeMinpoly w b J) fun I =>
      (w.G.degreeOfEqMinpoly {h | ∀ β, h β * p ^ j β + WittCoordinatePolynomials.mapDomainEqDegree p J β + b β = d β + WittCoordinatePolynomials.mapDomainEqDegree p I.1 β}).1 (x I) := by
  funext I'
  rw [powIdentity_638, sumIdentity_15, sumIdentity_15, map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← MulMemClass.coe_mul, ← MulMemClass.coe_mul, scalarColumnImageIdentity_9]
  refine congrArg (fun a : M.toSubmoduleSystem.subalgebraEnd => a.1 (x I)) (mulIdentity_182 w.G fun h' h hNeInProof => forall_congr' fun β => ?_).symm
  have := powIdentity_104 w hNeInProof β
  omega

open Classical in
private def small (M : FiniteMassSubmoduleSystem.{0} (intermediateFieldAlgebraicClosure p)) (s b : B → ℕ) : M.Sub (submoduleInProof_39 p j b) :=
  Sub.subInProof_34 (Matrix.diagonal fun I : submoduleInProof_39 p j b => if ∀ β, WittCoordinatePolynomials.mapDomainEqDegree p I.1 β ≤ s β then 1 else 0) ⊤

private theorem valueEqZero_750 {s : B → ℕ} {x : submoduleInProof_39 p j b → M.toSubmoduleSystem.W} :
    x ∈ (small M s b).1 ↔ ∀ I, ¬ (∀ β, WittCoordinatePolynomials.mapDomainEqDegree p I.1 β ≤ s β) → x I = 0 := by
  constructor
  · rintro ⟨y, -, rfl⟩ I hI
    rw [matrixIdentity_842, ite_eq_right hI]
    rfl
  · refine fun h => ⟨x, trivial, funext fun I => ?_⟩
    rw [matrixIdentity_842]
    split_ifs with hI
    · rfl
    · exact (h I hI).symm

variable (b) in
private def existsSubmoduleAnalyticAt (s : B → ℕ) : M.Sub (submoduleInProof_39 p j b) :=
  (rankLeMinpoly w b).support.sup fun J => (small M s b).subInProof_34 (rankLeMinpoly w b J)

private theorem supportLeSupMem {s : B → ℕ} {x : submoduleInProof_39 p j b → M.toSubmoduleSystem.W} (hx : x ∈ (small M s b).1)
    (J : WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j)) : linearMapProj (rankLeMinpoly w b J) x ∈ (existsSubmoduleAnalyticAt w b s).1 := by
  by_cases hJImpl : J ∈ (rankLeMinpoly w b).support
  · exact Finset.le_sup (f := fun J => (small M s b).subInProof_34 (rankLeMinpoly w b J)) hJImpl ⟨x, hx, rfl⟩
  · change matrixInProof_44 x (rankLeMinpoly w b J) ∈ _
    rw [Finsupp.notMem_support_iff.1 hJImpl, map_zero]
    exact zero_mem _

private theorem nBound_25 {s : B → ℕ} {N : Submodule (intermediateFieldAlgebraicClosure p) (submoduleInProof_39 p j b → M.toSubmoduleSystem.W)}
    (h : ∀ x ∈ (small M s b).1, ∀ J, linearMapProj (rankLeMinpoly w b J) x ∈ N) : (existsSubmoduleAnalyticAt w b s).1 ≤ N := by
  refine Finset.sup_induction (p := fun A : M.Sub (submoduleInProof_39 p j b) => A.1 ≤ N) bot_le
    (fun _ hA _ hA' => sup_le hA hA') fun J _ => ?_
  rintro _ ⟨x, hx, rfl⟩
  exact h x hx J
end Proof

theorem algebraicNumbersEqConj (w : SubReadSurjReadData M j c) (s : B → ℕ) : Nonempty (ClosedConditionDimCondition_2 w s) := by
  have elimSym_2 : ∀ x ∈ (small M s fun β => s β + c * p ^ j β).1, x ∈ mulEqCard w _ := fun x hx =>
    yMembership_12 w (fun _ => le_rfl) (valueEqZero_750.1 hx)
  refine ⟨⟨existsSubmoduleAnalyticAt w _ s, rankLeMinpoly w _, fun x hx => ?_, fun J => ?_, fun x _ => yIdentity_38 w x, fun x hx ξ ε => ?_,
    fun d => ?_, fun x _ J d => ?_⟩⟩
  · rw [← yIdentity_38 w x]
    exact supportLeSupMem w (valueEqZero_750.2 hx) 0
  · refine Submodule.map_le_iff_le_comap.2 (nBound_25 w fun x hx => nMembership_4 w fun ε => ?_)
    refine nMembership_4 w (fun ε' => ?_) J
    rw [addIdentity_611 w (elimSym_2 x hx)]
    exact nMembership_16 w (supportLeSupMem w hx) _
  · rw [← sumIdentity_301]
    exact nBound_25 w (fun x hx => nMembership_4 w (addIdentityAddAssocMem w (elimSym_2 x hx))) hx ξ ε
  · refine Submodule.map_le_iff_le_comap.2 (nBound_25 w fun x hx J => ?_)
    rw [Submodule.mem_comap, powIdentity_370]
    exact supportLeSupMem w (valueEqZero_750.2 fun I hI => by rw [valueEqZero_750.1 hx I hI, map_zero]) J
  · rw [powIdentity_370]
    congr 1
    funext I
    rw [powIdentity_638]
    congr 3
    ext h
    refine forall_congr' fun β => ?_
    rw [Pi.add_apply]
    omega

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
