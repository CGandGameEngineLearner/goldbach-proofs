module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCellGeometry.CellGeometry
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.AdaptedBases.PrimeZModWittVectorStabData

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry

variable {B : Type} [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}

section Algebra
variable {A : Type} [Ring A] [Algebra (intermediateFieldAlgebraicClosure p) A]

variable (p j A) in
def addSubmonoidInProof (w : B → ℤ) : AddSubmonoid (WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p) → A) where
  carrier := {F | ∃ co : WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j) →₀ A, (∀ I ∈ co.support, ∀ β, (WittCoordinatePolynomials.mapDomainEqDegree p I β : ℤ) = w β) ∧ ∀ ξ, F ξ = idealSpan co ξ}
  zero_mem' := ⟨0, by simp, fun ξ => by simp [WittCoordinatePolynomials.val]⟩
  add_mem' := by
    classical
    rintro F F' ⟨co, hw, hF⟩ ⟨optionEquivLeftCoeff, hw', hF'⟩
    refine ⟨co + optionEquivLeftCoeff, fun I hI => (Finset.mem_union.1 (Finsupp.support_add hI)).elim (hw I) (hw' I), fun ξ => ?_⟩
    rw [Pi.add_apply, hF, hF']
    exact (Finsupp.sum_add_index' (fun _ => smul_zero _) fun _ _ _ => smul_add _ _ _).symm

theorem mvPolynomialMemAddSubmonoid {w : B → ℤ} {I : WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j)} (hI : ∀ β, (WittCoordinatePolynomials.mapDomainEqDegree p I β : ℤ) = w β) (a : A) :
    (fun ξ => WittCoordinatePolynomials.ev (intermediateFieldAlgebraicClosure p) (elimInrDep j) ξ (MvPolynomial.monomial I 1) • a) ∈ addSubmonoidInProof p j A w := by
  refine ⟨Finsupp.single I a, fun J hJImpl => ?_, fun ξ => ?_⟩
  · rwa [Finset.mem_singleton.1 (Finsupp.support_single_subset hJImpl)]
  · rw [idealSpan, WittCoordinatePolynomials.val, Finsupp.sum_single_index (by exact smul_zero _)]

theorem oneMemAddSubmonoid : 1 ∈ addSubmonoidInProof p j A 0 := by
  have := mvPolynomialMemAddSubmonoid (p := p) (j := j) (w := 0) (I := 0) (fun β => by simp [WittCoordinatePolynomials.mapDomainEqDegree]) (1 : A)
  simpa [Pi.one_def] using this

theorem mulMemAddSubmonoid_2 {w w' : B → ℤ} {F F' : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p) → A} (h : F ∈ addSubmonoidInProof p j A w) (h' : F' ∈ addSubmonoidInProof p j A w') :
    F * F' ∈ addSubmonoidInProof p j A (w + w') := by
  obtain ⟨co, hw, hF⟩ := h
  obtain ⟨optionEquivLeftCoeff, hw', hF'⟩ := h'
  have expand : F * F' = ∑ I ∈ co.support, ∑ J ∈ optionEquivLeftCoeff.support,
      fun ξ => WittCoordinatePolynomials.ev (intermediateFieldAlgebraicClosure p) (elimInrDep j) ξ (MvPolynomial.monomial (I + J) 1) • (co I * optionEquivLeftCoeff J) := by
    ext ξ
    simp only [Pi.mul_apply, hF, hF', WittCoordinatePolynomials.val, Finsupp.sum, Finset.sum_mul_sum, Finset.sum_apply, smul_mul_smul_comm,
      ← map_mul, MvPolynomial.monomial_mul_monomial, mul_one]
  rw [expand]
  refine sum_mem fun I hI => sum_mem fun J hJImpl => mvPolynomialMemAddSubmonoid (fun β => ?_) _
  rw [Pi.add_apply, ← hw I hI, ← hw' J hJImpl, WittCoordinatePolynomials.mapDomainEqDegree, map_add, Nat.cast_add]
  rfl

theorem prodMemAddSubmonoid {w : B → B → ℤ} {F : B → WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p) → A} (h : ∀ β, F β ∈ addSubmonoidInProof p j A (w β))
    (l : List B) : (fun ξ => (l.map fun β => F β ξ).prod) ∈ addSubmonoidInProof p j A (l.map w).sum := by
  induction l with
  | nil => exact oneMemAddSubmonoid
  | cons β l ih => exact mulMemAddSubmonoid_2 (h β) ih
end Algebra

def elimInr_50 (β : B) (i : Fin (j β + 1)) : WittCoordinatePolynomials.elimInr (elimInrDep j) := ⟨(β, i), i.2⟩

variable (p) in
def finsuppSingle_34 (β : B) (I : Fin (j β + 1) →₀ ℕ) : WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j) :=
  ∑ i, Finsupp.single (elimInr_50 β i) (p ^ (j β - i) * I i)

omit [DecidableEq B] in
theorem mvPolynomialIdentity_215 (ξ : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p)) (β : B) (I : Fin (j β + 1) →₀ ℕ) :
    WittCoordinatePolynomials.ev (intermediateFieldAlgebraicClosure p) (elimInrDep j) ξ (MvPolynomial.monomial (finsuppSingle_34 p β I) 1) = coeffInProof_9 (ξ β) I := by
  rw [finsuppSingle_34, MvPolynomial.monomial_sum_one, map_prod, coeffInProof_9]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← MvPolynomial.X_pow_eq_monomial, map_pow, WittCoordinatePolynomials.ev, MvPolynomial.aeval_X, pow_mul]
  rfl

omit [Fact p.Prime] in
theorem finsuppSingleEqSum (β β' : B) (I : Fin (j β + 1) →₀ ℕ) :
    WittCoordinatePolynomials.mapDomainEqDegree p (finsuppSingle_34 p β I) β' = if β = β' then (∑ i, I i) * p ^ j β else 0 := by
  have term : ∀ (i : Fin (j β + 1)) (m : ℕ),
      WittCoordinatePolynomials.mapDomainEqDegree p (Finsupp.single (elimInr_50 β i) m) β' = m * if β = β' then p ^ (i : ℕ) else 0 :=
    fun i m => Finsupp.weight_single _ _ _
  rw [WittCoordinatePolynomials.mapDomainEqDegree, finsuppSingle_34, map_sum]
  simp only [← WittCoordinatePolynomials.mapDomainEqDegree.eq_1, term]
  split_ifs
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ i.2), mul_comm]
  · simp

theorem _root_.ArithmeticProofFramework.PrimePowerModules.IsLocalRingIdealCondition.mulMemAddSubmonoid {M : FiniteMassSubmoduleSystem.{0} (intermediateFieldAlgebraicClosure p)} {β : B} {N : MatrixZModCondition M} {D : ℕ}
    {f : WittVector p (intermediateFieldAlgebraicClosure p) → mvPolynomialMatrix M} {co : (Fin (j β + 1) →₀ ℕ) → mvPolynomialMatrix M} (h : IsLocalRingIdealCondition N D f co) (a b : ℤ) :
    (fun ξ => N.degreeOfEqMinpoly p D a * f (ξ β) * N.degreeOfEqMinpoly p D b) ∈ addSubmonoidInProof p j (mvPolynomialMatrix M) (Pi.single β ((b - a) * p ^ j β)) := by
  rcases lt_or_ge b a with hab | hab
  · simp only [h.up _ a b hab]
    exact zero_mem _
  obtain ⟨k, rfl⟩ := Int.le.dest hab
  simp only [h.poly, ← mvPolynomialIdentity_215]
  rw [← Finset.sum_fn]
  refine sum_mem fun I hI => mvPolynomialMemAddSubmonoid (fun β' => ?_) _
  rw [finsuppSingleEqSum, (Finset.mem_finsuppAntidiag.1 hI).1]
  by_cases e : β = β'
  · subst e
    simp
  · simp [e]

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
