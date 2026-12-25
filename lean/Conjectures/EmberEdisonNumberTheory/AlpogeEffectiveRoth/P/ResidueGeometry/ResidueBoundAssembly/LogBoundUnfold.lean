import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ResidueBoundAssembly.DisjointUnion
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.OnePointComm
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.MulIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LamSqLeSq

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.WidthExponentTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction
open ArithmeticProofFramework.ResidueGeometry.TranscendentalAevalCondition (existsIdealMvPolynomial)

section CoprimeCardCondition
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {k : ℕ} {c : Fin k → ℤ}

open Classical in
private def onePoint_29 (K : Type) [Field K] (c : Fin k → ℤ) : Finset (OnePoint K) :=
  Finset.univ.image fun i => ((c i : K) : OnePoint K)

open Classical in
private def onePoint_5 (c : Fin k → ℤ) (z : Fin k → M.F) (v : OnePoint K) : M.F :=
  if h : ∃ i, ((c i : K) : OnePoint K) = v then z h.choose else 0

private theorem onePointIdentity_48 [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] (z : Fin k → M.F)
    (s : ℤ) : hZImpl p c z s = frobeniusLimit p (onePoint_29 K c) (onePoint_5 c z) ((s : K) : OnePoint K) := rfl

private theorem onePointEqZero_2 {z : Fin k → M.F} (hz : ∀ i, (z i).firstMoment = 0) (v : OnePoint K) :
    (onePoint_5 c z v).firstMoment = 0 := by
  unfold onePoint_5
  split_ifs
  · exact hz _
  · exact L2Filtration.valueEqZero_6

variable (hc : Function.Injective fun i => (c i : K))
include hc

private theorem onePointIdentity_43 (z : Fin k → M.F) (i : Fin k) : onePoint_5 c z ((c i : K) : OnePoint K) = z i := by
  have h : ∃ i', ((c i' : K) : OnePoint K) = ((c i : K) : OnePoint K) := ⟨i, rfl⟩
  rw [onePoint_5, dite_eq_left h, hc (OnePoint.coe_injective h.choose_spec)]

private theorem onePointIdentity_37 {A : Type} [AddCommMonoid A] (f : OnePoint K → A) :
    ∑ v ∈ onePoint_29 K c, f v = ∑ i, f ((c i : K) : OnePoint K) := by
  classical
  exact Finset.sum_image fun _ _ _ _ e => hc (OnePoint.coe_injective e)

private theorem onePointEqK : (onePoint_29 K c).card = k := by
  classical
  rw [onePoint_29, Finset.card_image_of_injective _ fun _ _ e => hc (OnePoint.coe_injective e), Finset.card_univ,
    Fintype.card_fin]
end CoprimeCardCondition

private theorem bDistinct_2 {K : Type} [Ring K] {p : ℕ} [CharP K p] {a b : ℤ} (h0 : a < b) (hp : b - a < p) :
    (a : K) ≠ b := by
  intro e
  have h : ((b - a : ℤ) : K) = 0 := by rw [Int.cast_sub, e, sub_self]
  rw [CharP.intCast_eq_zero_iff K p] at h
  obtain ⟨m, hm⟩ := h
  rcases lt_trichotomy m 0 with hm0 | rfl | hm0
  · nlinarith
  · omega
  · nlinarith

private theorem injectiveNeAdd (K : Type) [Field K] {p k h : ℕ} [CharP K p] (hp : h + 1 + k < p) :
    (Function.Injective fun i : Fin k => ((((i : ℕ) : ℤ) + 1 : ℤ) : K)) ∧
      (Function.Injective fun v : Fin (h + 2) => ((existsIdealMvPolynomial (h + 2) v : ℤ) : K)) ∧
      ∀ (i : Fin k) (v : Fin (h + 2)), ((((i : ℕ) : ℤ) + 1 : ℤ) : K) ≠ ((existsIdealMvPolynomial (h + 2) v : ℤ) : K) := by
  refine ⟨fun i j e => ?_, TranscendentalAevalCondition.injectiveGtOnePoint K p (by omega), fun i v e => ?_⟩
  · rcases lt_trichotomy (i : ℕ) j with hij | hij | hij
    · exact absurd e (bDistinct_2 (by omega) (by omega))
    · exact Fin.ext hij
    · exact absurd e.symm (bDistinct_2 (by omega) (by omega))
  · refine bDistinct_2 (p := p) ?_ ?_ e.symm
    · simp only [existsIdealMvPolynomial]; omega
    · simp only [existsIdealMvPolynomial]; omega

theorem logBoundUnfold : PrimeNeZeroCondition_14 := by
  intro p _ _ V n t η l ν q logBound hν evalEqZero_3
  unfold SumIdentityDistCondition at evalEqZero_3
  have t0 : 0 < t := by linarith [logBound.factorialBound]
  have t1 : 1 ≤ t := by linarith [logBound.factorialBound]
  have hl : l ≤ ⌈l⌉₊ := Nat.le_ceil l
  have existsDenCast : (⌈l⌉₊ : ℝ) < l + 1 := Nat.ceil_lt_add_one (by linarith [logBound.par.two_le_l])
  have submoduleIffSubalgebra : t ^ 7 + 3 ≤ l := by
    have a : t ≤ t ^ 7 := le_self_pow₀ t1 (by norm_num)
    have b : t ≤ t ^ 13 := le_self_pow₀ t1 (by norm_num)
    have : t ^ 7 * t ≤ t ^ 7 * t ^ 13 := mul_le_mul_of_nonneg_left b (by positivity)
    nlinarith [logBound.pow, pow_add t 7 13, logBound.factorialBound]
  have hh : (sumIdentity_11 t : ℝ) < t ^ 7 + 1 := Nat.ceil_lt_add_one (by positivity)
  generalize hk : ⌈l⌉₊ = k at evalEqZero_3 hl existsDenCast
  generalize hH : sumIdentity_11 t = h at hh ⊢
  have hp : h + 1 + k < p := by
    have : (h : ℝ) + 1 + k < p := by linarith [logBound.par.lp]
    exact_mod_cast this
  have k3 : 3 ≤ k := by
    have : (3 : ℝ) ≤ k := by linarith [pow_pos t0 7]
    exact_mod_cast this
  obtain ⟨hc', hc, hd⟩ := injectiveNeAdd (AlgebraicClosure (ZMod p)) hp
  have mvPolynomialInProof : (0 : ℝ) < k := by positivity
  set c' : Fin k → ℤ := fun i => ((i : ℕ) : ℤ) + 1
  set z : Fin k → V.M.F := fun i => q (c' i)
  set g : ℤ → V.M.F := hZImpl p c' z
  have hz : ∑ i, radius (z i) = k * ν := by simp [z, fun σ => (evalEqZero_3 σ).1]
  have hTest : ∀ σ, radius (g σ) = radius (g 0) := fun σ => by
    simp only [g, onePointIdentity_48]
    exact sqEqSqValueNonnegEq p _ _ _ _
  refine ⟨fun σ => (k : ℝ≥0)⁻¹ • g σ, (k : ℝ)⁻¹ * radius (g 0), fun σ => ?_⟩
  obtain ⟨hq, -, hg⟩ := evalEqZero_3 σ
  obtain ⟨low, isOpenMemTarget⟩ := hg (g σ) rfl
  have sqrtLog_7 : radius ((k : ℝ≥0)⁻¹ • g σ) = (k : ℝ)⁻¹ * radius (g σ) := by rw [valuationIdentity_3]; simp
  have hdist : dist ((k : ℝ≥0)⁻¹ • g σ) (q σ) ≤ 3 / t := by
    have e : q σ = (k : ℝ≥0)⁻¹ • ((k : ℝ≥0) • q σ) := by
      rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    rw [e, RadialMetricAction.distIdentity]
    calc ((k : ℝ≥0)⁻¹ : ℝ) * dist (g σ) ((k : ℝ≥0) • q σ) ≤ (k : ℝ)⁻¹ * (3 * l / t) := by
          push_cast; gcongr
      _ = 3 / t * (l / k) := by ring
      _ ≤ 3 / t := mul_le_of_le_one_right (by positivity) ((div_le_one mvPolynomialInProof).2 hl)
  refine ⟨by rw [sqrtLog_7, hTest], hdist, fun a ha => ?_⟩
  set G := radius (g σ) with hG
  have EvalEvalCondition : 0 ≤ G := valueNonneg _
  rw [← hTest σ, ← hG]
  have key : k * ν - G ≤ sumIdentity_22 η l / (ν - 1) := by
    have xNeZeroIsHomogeneousXNotMem : 0 ≤ k * ν - G := by linarith [(sumBound_9 p hc' z σ).trans_eq hz]
    have valuationIff_2 : ν - (k : ℝ)⁻¹ * G ≤ 3 / t := by
      have := TranscendentalAevalCondition.subLeDist_9 (q σ) ((k : ℝ≥0)⁻¹ • g σ)
      rw [hq, sqrtLog_7, dist_comm] at this
      exact (le_abs_self _).trans (this.trans hdist)
    have t3Impl : 3 / t ≤ 2 := by rw [div_le_iff₀ t0]; linarith [logBound.factorialBound]
    have hEBound_2 : k * (ν - 2) ≤ G := by
      have : k * (ν - (k : ℝ)⁻¹ * G) ≤ k * 2 := mul_le_mul_of_nonneg_left (by linarith) mvPolynomialInProof.le
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ mvPolynomialInProof.ne', one_mul] at this
      linarith
    rw [le_div_iff₀ (by linarith)]
    have : 2 * k * ((k * ν - G) * (ν - 1)) ≤ 2 * k * sumIdentity_22 η l := by
      nlinarith [mul_le_mul_of_nonneg_left (show 2 * k * (ν - 1) ≤ k * ν + G by linarith) xNeZeroIsHomogeneousXNotMem]
    exact le_of_mul_le_mul_left this (by positivity)
  have disjointSpan : Disjoint (onePoint_29 (AlgebraicClosure (ZMod p)) (existsIdealMvPolynomial (h + 2))) (onePoint_29 _ c') := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [onePoint_29, Finset.mem_image, Finset.mem_univ, true_and] at hx hx'
    obtain ⟨v, rfl⟩ := hx
    obtain ⟨i, e⟩ := hx'
    exact hd i v (OnePoint.coe_injective e)
  have test := Ultralimits.distLeMatrix_3 p V.mass _ _ disjointSpan (by rw [onePointEqK hc']; exact k3) (onePoint_5 (existsIdealMvPolynomial (h + 2)) a)
    (fun _ => 0) (onePoint_5 c' z)
    (fun v => ⟨onePointEqZero_2 ha v, L2Filtration.valueEqZero_6, onePointEqZero_2 (fun i => (evalEqZero_3 _).2.1) v⟩) (k : ℝ≥0)
    (by rw [onePointEqK hc']; simp) ((σ : AlgebraicClosure (ZMod p)) : OnePoint _)
  have hz' : ∑ v ∈ onePoint_29 _ c', radius (onePoint_5 c' z v) = k * ν := by
    rw [onePointIdentity_37 hc', ← hz]
    exact Finset.sum_congr rfl fun i _ => congrArg radius (onePointIdentity_43 hc' z i)
  simp only [boxEqTop, matrixEqZero, Finset.sum_const_zero, add_zero, onePointIdentity_37 hc, onePointIdentity_43 hc, hz',
    ← onePointIdentity_48] at test
  change ∑ v, (G ^ 2 / ((k : ℝ≥0) : ℝ) - dist (a v) ((k : ℝ≥0)⁻¹ • g (existsIdealMvPolynomial (h + 2) v)) * G) - G * (k * ν - G) ≤
    conePairing (hZImpl p (existsIdealMvPolynomial (h + 2)) a σ) (g σ) at test
  change _ ≤ conePairing (hZImpl p (existsIdealMvPolynomial (h + 2)) a σ) ((k : ℝ≥0)⁻¹ • g σ)
  rw [matrixIdentity_2]
  have e : ∑ v, (G ^ 2 / ((k : ℝ≥0) : ℝ) - dist (a v) ((k : ℝ≥0)⁻¹ • g (existsIdealMvPolynomial (h + 2) v)) * G) =
      G * ∑ v, ((k : ℝ)⁻¹ * G - dist (a v) ((k : ℝ≥0)⁻¹ • g (existsIdealMvPolynomial (h + 2) v))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by push_cast; ring
  rw [e] at test
  have main : G * (∑ v, ((k : ℝ)⁻¹ * G - dist (a v) ((k : ℝ≥0)⁻¹ • g (existsIdealMvPolynomial (h + 2) v))) - sumIdentity_22 η l / (ν - 1))
      ≤ conePairing (hZImpl p (existsIdealMvPolynomial (h + 2)) a σ) (g σ) := by
    nlinarith [mul_le_mul_of_nonneg_left key EvalEvalCondition]
  push_cast
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left main (by positivity)

end Arithmetic.E.WidthExponentTheory
