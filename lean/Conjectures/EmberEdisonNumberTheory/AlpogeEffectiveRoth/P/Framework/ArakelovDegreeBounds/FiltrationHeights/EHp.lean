module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.GeneralTypeAdjoin
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.MeasureLeScalarColumnImage
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubBound

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace RedDisjointEmptyLeftTheory
open RadialMetricAction ArithmeticGaussianGeometry BinaryForms SubmoduleSystem.Sub
variable {A : ArithmeticGaussianGeometry} {k : ℕ} (E : SupportMonomialDataMatrixDegData A k) {P : Nat.Primes} {E' E'' : Data (A.res P).M k}

theorem eIdentity_11 (h : E.ResCondition P E') (h' : E.ResCondition P E'') : E' = E'' := by
  obtain ⟨g, _, _, z, R, _⟩ := E'
  obtain ⟨g', _, _, z', R', _⟩ := E''
  obtain rfl : g = g' := funext fun v => (h.1 v).trans (h'.1 v).symm
  obtain rfl : z = z' := funext fun v => (h.2.1 v).trans (h'.2.1 v).symm
  obtain rfl : R = R' := h.2.2.trans h'.2.2.symm
  rfl

theorem dataEq (h : E.ResCondition P E') : E'.sumR = E.sumR := by rw [Data.sumR, h.2.2, Data.sumR]

theorem extIffInt (h : E.ResCondition P E') {p : ℤ × ℤ} (hp : E'.subalgebraMvPolynomial (p.1, p.2)) : E.subalgebraMvPolynomial (atTopElim p) := by
  refine ⟨fun h₀ => hp.1 ?_, fun v h₀ => hp.2 v ?_⟩
  · obtain ⟨h₁, h₂⟩ : p.1 = 0 ∧ p.2 = 0 := by simpa [atTopElim, Prod.ext_iff] using h₀
    simp [h₁, h₂]
  · have int : E.existsIsUnitFactorial v 0 0 * p.1 + E.existsIsUnitFactorial v 0 1 * p.2 = 0 := by
      simp only [Data.natDegreeNeEval, E.cast, atTopElim, Matrix.map_apply] at h₀
      exact_mod_cast h₀
    simpa [Data.natDegreeNeEval, h.1] using congrArg (Int.cast : ℤ → AlgebraicClosureZMod P) int

def polynomialMvPolynomial_2 (E' : Data (A.res P).M k) (e : ℕ) : ℝ := FiniteMassSubmoduleSystem.rank (E'.sections e) - FiniteMassSubmoduleSystem.rank (E.sections e)

theorem valueNonneg_28 (h : E.ResCondition P E') (e : ℕ) : 0 ≤ polynomialMvPolynomial_2 E E' e :=
  sub_nonneg.2 (A.rank_red P (E.sections e) ▸ FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe (resBound E h e))

open Classical in
def evalInProof_2 (P : Nat.Primes) : ℝ :=
  if h : ∃ E', E.ResCondition P E' then ∑ j ∈ Finset.range (2 * E.sumR), polynomialMvPolynomial_2 E h.choose (j + 1) else 0

theorem evalEqRange_7 (h : E.ResCondition P E') : evalInProof_2 E P = ∑ j ∈ Finset.range (2 * E.sumR), polynomialMvPolynomial_2 E E' (j + 1) := by
  have ex : ∃ E', E.ResCondition P E' := ⟨E', h⟩
  rw [evalInProof_2, dite_eq_left ex, eIdentity_11 E ex.choose_spec h]

theorem evalNonnegInProof (P : Nat.Primes) : 0 ≤ evalInProof_2 E P := by
  rw [evalInProof_2]
  split_ifs with h
  exacts [Finset.sum_nonneg fun j _ => valueNonneg_28 E h.choose_spec _, le_rfl]

theorem evalLeRange (d : ArakelovDegree A) (P : Nat.Primes) :
    evalInProof_2 E P ≤ ∑ j ∈ Finset.range (2 * E.sumR), A.localImageDefect P (generalTypeAdjoin E (j + 1)) (numMemSpan E (j + 1)) := by
  rw [evalInProof_2]
  split_ifs with h
  exacts [Finset.sum_le_sum fun j _ => subBound_10 E d h.choose_spec _,
    Finset.sum_nonneg fun j _ => ENNReal.toReal_nonneg]

theorem powEqEval (h : E.ResCondition P E') {p : ℚ × ℚ} {p' : AlgebraicClosureZMod P × AlgebraicClosureZMod P} (hp : p ≠ 0) (hp' : p' ≠ 0) :
    radius (E'.saturatedFiltration.fiber p') ^ 2 = radius (E.saturatedFiltration.fiber p) ^ 2 + 2 * evalInProof_2 E P := by
  have below := E.rangeEqSum hp
  have above := E'.rangeEqSum hp'
  simp only [dataEq E h, h.2.1, resIdentity_2, (A.res P).mass] at above
  rw [A.mass] at below
  simp only [evalEqRange_7 E h, polynomialMvPolynomial_2, Finset.sum_sub_distrib]
  linarith

theorem relBound_16 (h : E.ResCondition P E') (p : ℤ × ℤ) (e : ℕ) :
    RealValuedLattice.rel ((E'.sections e).map (monomialRow ((p.1 : AlgebraicClosureZMod P), (p.2 : AlgebraicClosureZMod P)) e) : (A.res P).M.Sub Unit)
      (A.red P ((E.sections e).map (monomialRow (atTopElim p) e))) ≤ polynomialMvPolynomial_2 E E' e := by
  have low := (A.map_red_le_and_rel_le P (monomialRow p e) (E.sections e)).1
  rw [show intMatrixCast ℚ (monomialRow p e) = monomialRow (atTopElim p) e from matrixIdentity_69 (Int.castRingHom ℚ) p e,
    show intMatrixCast (AlgebraicClosureZMod P) (monomialRow p e) = monomialRow ((p.1 : AlgebraicClosureZMod P), (p.2 : AlgebraicClosureZMod P)) e from
      matrixIdentity_69 (Int.castRingHom (AlgebraicClosureZMod P)) p e] at low
  refine (RealValuedLattice.relBound _ low).trans ?_
  rw [← FiniteMassSubmoduleSystem.relIdentity_4, polynomialMvPolynomial_2, ← A.rank_red P (E.sections e), ← FiniteMassSubmoduleSystem.relEqSub (resBound E h e)]
  exact ENNReal.toReal_mono (FiniteMassSubmoduleSystem.relDistinct _ _) (MeasuredSubmoduleSystem.relBound_5 _ _ _ _)

theorem stepEqAdd {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (D : Data M k) {p : K × K} (hp : D.subalgebraMvPolynomial p) (j : ℕ) :
    (D.ringHomBound p).step (D.sumR - j) = (D.sections (j + 1)).map (monomialRow p (j + 1)) := by
  have idx : D.sectionCoeffCountAt (D.sumR - j) = j + 1 := by
    rw [Data.sectionCoeffCountAt, show (D.sumR - j : ℝ) = ((D.sumR - j : ℤ) : ℝ) by push_cast; rfl, Int.ceil_intCast]
    omega
  rw [D.stepEqComapDistinct hp]
  exact congrArg (fun e => (D.sections e).map (monomialRow p e)) idx

theorem distIdentity_31 (h : E.ResCondition P E') {p : ℤ × ℤ} (hp' : E'.subalgebraMvPolynomial (p.1, p.2)) :
    dist (A.reduceFiltration P (E.ringHomBound (atTopElim p))) (E'.ringHomBound (p.1, p.2)) ^ 2 ≤ 4 * E.sumR * evalInProof_2 E P := by
  have hp := extIffInt E h hp'
  have hx : StepLogCondition (E'.ringHomBound (p.1, p.2)) 1 E.sumR :=
    supportMonomialIff.2 (dataEq E h ▸ E'.stepIdentityUnusedVariablesEq hp' ▸ E'.onePointInfty hp'.1)
  have hy : StepLogCondition (A.reduceFiltration P (E.ringHomBound (atTopElim p))) 1 E.sumR :=
    resInProof_11 P (supportMonomialIff.2 (E.stepIdentityUnusedVariablesEq hp ▸ E.onePointInfty hp.1))
  have mean : (E'.ringHomBound (p.1, p.2)).firstMoment = (A.reduceFiltration P (E.ringHomBound (atTopElim p))).firstMoment := by
    rw [resIdentity_2, ← E.stepIdentityUnusedVariablesEq hp, ← E'.stepIdentityUnusedVariablesEq hp', E.sumIdentity_3 hp.1, E'.sumIdentity_3 hp'.1]
    simp only [h.2.1, resIdentity_2]
  have l1 : ∫ a, RealValuedLattice.rel ((E'.ringHomBound (p.1, p.2)).step a) ((A.reduceFiltration P (E.ringHomBound (atTopElim p))).step a) ≤ evalInProof_2 E P := by
    rw [integralEqIoc one_pos (r := E.sumR) (fun a => by rw [← hx.1, ← hy.1])
      (fun a ha => RealValuedLattice.relEqZero (by rw [hy.existsComputableEffectiveCase.low a (mul_one (E.sumR : ℝ) ▸ ha)]; exact le_top))
      (fun a ha => RealValuedLattice.relEqZero (by rw [hx.2.2 a (mul_one (E.sumR : ℝ) ▸ ha)]; exact bot_le))]
    simp only [one_mul, mul_one]
    rw [iocEqRange _ fun a => RealValuedLattice.rel ((E'.ringHomBound (p.1, p.2)).step a) ((A.reduceFiltration P (E.ringHomBound (atTopElim p))).step a), evalEqRange_7 E h]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [resEqRed, stepEqAdd E.toData hp, ← dataEq E h, stepEqAdd E' hp']
    exact relBound_16 E h p _
  have law := (L2Filtration.distLeMeasure hx.existsComputableEffectiveCase hy.existsComputableEffectiveCase).1
  rw [L2Filtration.measureEqRel mean, dist_comm] at law
  nlinarith [mul_le_mul_of_nonneg_left l1 (E.sumR.cast_nonneg (α := ℝ))]

end RedDisjointEmptyLeftTheory
end ArithmeticProofFramework
