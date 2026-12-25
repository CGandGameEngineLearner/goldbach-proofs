module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.Isomorphic
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.TendstoGtFilterPrimes
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.Only
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.LamIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.MapPosPart

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits.IsBigOReflAsymptoticsTheory
open RadialMetricAction
variable {R : UltrafilterFilterAtTopUniformOnData} {S : IndepCondition R} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem matrixInProof_149 {w₁ w₂ v₁ v₂ : S.TorCondition} (h : S.CondSuccCondition w₁ w₂) (h' : S.CondSuccCondition v₁ v₂) :
    S.CondSuccCondition (fun p => w₁ p ⊞₂ v₁ p) fun p => w₂ p ⊞₂ v₂ p :=
  IsBigO.trans_isLittleO (.of_bound' (.of_forall fun _ =>
    (Real.norm_of_nonneg dist_nonneg).trans_le ((RadialMetricAction.distBound _ _ _ _).trans (le_abs_self _)))) (h.add h')

theorem rootFilterPrimesGt {Z : Unit → submoduleProjectiveVarieties} {E E'} (h : R.FilterPrimesPrimesCondition Z E) (h' : R.FilterPrimesPrimesCondition Z E') (a) :
    S.CondSuccCondition (fun p => S.ζ p (E p) a) fun p => S.ζ p (E' p) a := by
  have root : (fun p => √(ResidueGeometry.H fun ω => E p () ω - E' p () ω)) =o[R.filterPrimes] fun _ => (1 : ℝ) :=
    (isLittleO_one_iff ℝ).2 (by simpa using (tendstoGtFilterPrimes h h').sqrt)
  have bound := ((isBigO_refl (fun p : ℕ × Nat.Primes => (S.lam p.1 : ℝ)) R.filterPrimes).const_mul_left
    (4 * ∑ j, a ((), j) : ℝ≥0)).mul_isLittleO root
  refine IsBigO.trans_isLittleO (.of_bound' ?_) (by simpa only [mul_one] using bound)
  filter_upwards [S.lamInProof_3, h.1, h'.1] with p hζ hE hEImpl
  refine (Real.norm_of_nonneg dist_nonneg).trans_le (le_trans ?_ (le_abs_self _))
  refine (hζ.mod _ _ a (singleSumEqSingleGt hE) (singleSumEqSingleGt hEImpl)).trans_eq ?_
  push_cast
  ring

variable {E : ∀ p : ℕ × Nat.Primes, σ → MixedSampleSpace → ZMod ((p.2 : ℕ) ^ R.n)}

theorem tendstoGtMatrix_12 (hE : ∀ᶠ p in R.filterPrimes, IsUniformLocal fun ω α => E p α ω) (a b) :
    Tendsto (fun p => RadialMetricAction.conePairing (S.ζ p (E p) a) (S.ζ p (E p) b) / (S.lam p.1 : ℝ) ^ 2) R.filterPrimes
      (𝓝 (∑ x, ∑ y, (a x : ℝ) * cardEqT σ R.n S.κ x y * b y)) := by
  have factor : ∀ κ : ℝ, ∑ x, ∑ y, (a x : ℝ) * cardEqT σ R.n κ x y * b y =
      (∑ x, ∑ y, (a x : ℝ) * cardEqT σ R.n 1 x y * b y) * κ := fun κ => by
    simp only [Finset.sum_mul, ofApplyEqRange σ R.n κ]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [factor]
  refine ((S.hTendstoGtLam.comp R.tendstoFilterPrimes).const_mul _).congr' ?_
  filter_upwards [S.lamInProof_3, hE] with p hζ hp
  rw [hζ.gram _ a b hp, factor (S.mvPolynomialIff p.1), mul_div_assoc, Function.comp_apply]

theorem lamStrictBound : ∀ᶠ p in R.filterPrimes, (0 : ℝ) < S.lam p.1 :=
  (R.tendstoFilterPrimes.eventually (TransIsBigOCeilLtAddOneTheory.lamBound_3 S)).mono fun _ h => one_pos.trans_le h

theorem filterPrimesLeLam (hE : ∀ᶠ p in R.filterPrimes, IsUniformLocal fun ω α => E p α ω) (a) :
    ∃ c : ℝ, ∀ᶠ p in R.filterPrimes, RadialMetricAction.radius (S.ζ p (E p) a) ≤ c * S.lam p.1 := by
  refine ⟨√(∑ x, ∑ y, (a x : ℝ) * cardEqT σ R.n S.κ x y * a y + 1), ?_⟩
  filter_upwards [(tendstoGtMatrix_12 hE a a).eventually_le_const (lt_add_one _), lamStrictBound (S := S)] with p hp pos
  rw [RadialMetricAction.matrixEqPow, ← div_pow] at hp
  exact (div_le_iff₀ pos).1 (Real.le_sqrt_of_sq_le hp)

theorem filterIdentity_2 {y : ℕ → S.A.M.F} (adm : S.IntegralIdentityLogCondition y) (hE : ∀ᶠ p in R.filterPrimes, IsUniformLocal fun ω α => E p α ω) {a}
    (isOpenMemTarget : S.CondSuccCondition (fun p => S.A.reduceFiltration p.2 (y p.1)) fun p => S.ζ p (E p) a) : ∃ x : S.X, S.InlCondition y x.1 := by
  obtain ⟨c, hc⟩ := filterPrimesLeLam (S := S) hE a
  obtain ⟨x, rep⟩ := adm.idealBound_2 ⟨1 + c, by
    filter_upwards [primeLtOne (hc.and (isOpenMemTarget.def one_pos))] with i ⟨P, h₁, h₂⟩
    rw [Real.norm_of_nonneg dist_nonneg, Real.norm_natCast] at h₂
    rw [← ArithmeticGaussianGeometry.resIdentity_3 P, add_mul]
    exact (dist_triangle _ _ _).trans (add_le_add h₂ h₁)⟩
  refine ⟨⟨x, rep.powDvdIdeal fun ε hε => ?_⟩, rep⟩
  obtain ⟨A, hA⟩ := exists_nat_gt (2 * c ^ 2 / (ε / 3))
  have pos : (0 : ℝ) < A := lt_of_le_of_lt (by positivity) hA
  have small : 2 * c ^ 2 / A ≤ ε / 3 := by
    rw [div_lt_iff₀ (by positivity)] at hA
    rw [div_le_iff₀ pos]
    linarith
  refine ⟨A, ?_⟩
  filter_upwards [primeLtOne ((S.lamInProof_3.and hE).and
    ((hc.and (isOpenMemTarget.def (show 0 < ε / 3 by positivity))).and (lamStrictBound (S := S))))] with i ⟨P, ⟨hζ, hu⟩, ⟨h₁, h₂⟩, h₃⟩
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_natCast] at h₂
  have tail := distLePow_20 hζ hu a (A := A) (t := S.lam i) (by exact_mod_cast pos) (by exact_mod_cast h₃) h₁
  have move := distBound_109 (S.A.reduceFiltration P (y i)) (S.ζ (i, P) (E (i, P)) a) (A * S.lam i)
  rw [L2Filtration.distIdentity_58 (ArithmeticGaussianGeometry.resIdentity_20 P (y i))] at move
  have := mul_le_mul_of_nonneg_right small h₃.le
  push_cast at tail
  linarith

end ArithmeticProofFramework.Ultralimits.IsBigOReflAsymptoticsTheory
