module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SpectralRepresentations.InftyOnePoint

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.PerfectRingInfiniteTheory
open RadialMetricAction IsCompleteCAT0 BinaryForms

section Cone
variable {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {x y z : X} {n : ℝ}
theorem nLeMatrix (hx : radius x ^ 2 = n) (hxy : conePairing x y = 0) : n ≤ conePairing x (x ⊞₂ y) := by
  have := matrixBound x x y
  rwa [matrixEqPow, hx, hxy, add_zero] at this
theorem powIdentity_122 (hx : radius x ^ 2 = n) (hy : radius y ^ 2 = n) (hxy : conePairing x y = 0) :
    radius (x ⊞₂ y) ^ 2 = 2 * n := by rw [powEqMatrix, hx, hy, hxy]; ring
theorem sqEqSqValueNonnegEq_4 (hx : radius x ^ 2 = n) (hy : radius y ^ 2 = n) (hz : radius z ^ 2 = n) (hxy : conePairing x y = 0)
    (hxz : conePairing x z = 0) : radius (x ⊞₂ y) = radius (x ⊞₂ z) :=
  (sq_eq_sq₀ (valueNonneg _) (valueNonneg _)).1 (by rw [powIdentity_122 hx hy hxy, powIdentity_122 hx hz hxz])
theorem matrixLeN (hx : radius x ^ 2 = n) (hy : radius y ^ 2 = n) (hz : radius z ^ 2 = n) (hxy : conePairing x y = 0)
    (hxz : conePairing x z = 0) : conePairing (x ⊞₂ y) z ≤ n := by
  have h₁ := matrixBound (x ⊞₂ y) x z
  have h₂ := (le_abs_self _).trans (matrixLeMul (x ⊞₂ y) (x ⊞₂ z))
  rw [← sqEqSqValueNonnegEq_4 hx hy hz hxy hxz, ← pow_two, powIdentity_122 hx hy hxy] at h₂
  have h₃ := nLeMatrix hx hxy
  rw [matrixIdentity] at h₃
  linarith
theorem wIdentityMatrixIdentityEq (hx : radius x ^ 2 = n) (hy : radius y ^ 2 = n) (hz : radius z ^ 2 = n) (hxy : conePairing x y = 0)
    (hxz : conePairing x z = 0) (h : n ≤ conePairing (x ⊞₂ y) z) : x ⊞₂ y = x ⊞₂ z := by
  refine wIdentity (sqEqSqValueNonnegEq_4 hx hy hz hxy hxz).le ?_
  have h₃ := nLeMatrix hx hxy
  rw [matrixIdentity] at h₃
  rw [powIdentity_122 hx hz hxz]
  linarith
end Cone

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : FiniteMassSubmoduleSystem.{0} K}
theorem onePointIdentity : Fintype.card (OnePoint (ZMod p)) = p + 1 :=
  (Fintype.card_option (α := ZMod p)).trans (by rw [ZMod.card])

theorem isAdmissibleEqRange (z : OnePoint (ZMod p) → M.F) : ∃ h : MonotoneCharZeroCondition p M, h.MatrixSubmonoidEndCondition ∧ radius h = matrixInProof_54 z ∧
    matrixInProof_54 z ^ 2 = ∑ s, submonoidEnd.isIntegralToSubring (onePointEmbedding p s) (z s) h - h.ringHomEqSupport := by
  classical
  have H := submoduleInProof_52 p (Finset.univ.map (onePointEmbedding (K := K) p)) fun v => z (Function.invFun (onePointEmbedding p) v)
  refine ⟨_, H.fin, submoduleIdentity_7 p _ _ OnePoint.infty, ?_⟩
  rw [matrixInProof_54, frobeniusLimitFp, ← submoduleIdentity_7, ← H.eq, submonoidEnd.TotalDegreeTopCondition, Finset.sum_map]
  simp only [Function.leftInverse_invFun (onePointEmbedding (K := K) p).injective _]

theorem univNonpos [DecidableEq (OnePoint (ZMod p))] (z : OnePoint (ZMod p) → M.F) {a b : OnePoint (ZMod p)}
    (hab : a ≠ b) {c : ℝ≥0} (hc : (c : ℝ) = p - 1) : ∑ s ∈ (Finset.univ.erase a).erase b,
      (matrixInProof_54 z ^ 2 - matrixInProof_54 z * radius ((z a ⊞₂ z b) ⊞₂ c • z s)) ≤ 0 := by
  obtain ⟨h, hfin, hn, hdegImpl⟩ := isAdmissibleEqRange z
  set T := (Finset.univ.erase a).erase b with hT
  have hb : b ∈ Finset.univ.erase a := by simp [hab.symm]
  have hcard : (T.card : ℝ) = c := by
    have : T.card + 1 + 1 = p + 1 := by
      rw [hT, Finset.card_erase_add_one hb, Finset.card_erase_add_one (Finset.mem_univ a), Finset.card_univ,
        onePointIdentity]
    have : (T.card : ℝ) + 1 + 1 = p + 1 := by exact_mod_cast this
    linarith
  have two := addLeMatrix p ((onePointEmbedding (K := K) p).injective.ne hab) (z a) (z b) hfin
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ hb, ← hT] at hdegImpl
  have node : ∀ s, conePairing h (submonoidEnd.coeffEqSupport _ (z a ⊞₂ z b)) + c * submonoidEnd.isIntegralToSubring (onePointEmbedding p s) (z s) h ≤
      matrixInProof_54 z * radius ((z a ⊞₂ z b) ⊞₂ c • z s) := fun s => by
    have h₁ := submonoidEnd.matrixBound_5 h (submonoidEnd.coeffEqSupport _ (z a ⊞₂ z b)) (onePointEmbedding p s)
    have h₂ := mul_le_mul_of_nonneg_left (submonoidEnd.matrixBound_3 h (onePointEmbedding p s) (z s)) c.coe_nonneg
    have h₃ := matrixBound (h.ringHomBound (onePointEmbedding p s)) (z a ⊞₂ z b) (c • z s)
    have h₄ := (le_abs_self _).trans (matrixLeMul (h.ringHomBound (onePointEmbedding p s)) ((z a ⊞₂ z b) ⊞₂ c • z s))
    rw [submonoidEnd.zIdentity_3] at h₁
    rw [matrixIdentity_2, matrixIdentity _ (z s)] at h₃
    rw [submonoidEnd.matrixIdentityMatrixEq, hn] at h₄
    linarith
  have sum := Finset.sum_le_sum fun s (_ : s ∈ T) => node s
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hcard] at sum
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
  have := mul_le_mul_of_nonneg_left two c.coe_nonneg
  rw [hdegImpl]
  linarith

theorem outPrimeEq_2 (z : OnePoint (ZMod p) → M.F) {n : ℝ} (hn : ∀ s, radius (z s) ^ 2 = n)
    (h0 : ∀ s s', s ≠ s' → conePairing (z s) (z s') = 0) (hS : (p ^ 2 + 1) * n ≤ matrixInProof_54 z ^ 2) {a b s : OnePoint (ZMod p)}
    (hab : a ≠ b) (hasImpl : a ≠ s) (hbs : b ≠ s) : z a ⊞₂ z b = z a ⊞₂ z s := by
  classical
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, (c : ℝ) = p - 1 := ⟨⟨p - 1, by linarith⟩, rfl⟩
  have hS0 : 0 ≤ matrixInProof_54 z := valueNonneg _
  have sq : ∀ t, radius ((z a ⊞₂ z b) ⊞₂ c • z t) ^ 2 = (2 + (p - 1) ^ 2) * n + 2 * (p - 1) * conePairing (z a ⊞₂ z b) (z t) :=
    fun t => by
      rw [powEqMatrix, powIdentity_122 (hn a) (hn b) (h0 a b hab), valuationIdentity_3, mul_pow, hn, matrixIdentity_2, hc]
      ring
  have le : ∀ t ∈ (Finset.univ.erase a).erase b, 0 ≤ matrixInProof_54 z ^ 2 - matrixInProof_54 z * radius ((z a ⊞₂ z b) ⊞₂ c • z t) := by
    intro t ht
    have hat : a ≠ t := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht)).symm
    have h₁ := matrixLeN (hn a) (hn b) (hn t) (h0 a b hab) (h0 a t hat)
    have h₂ : radius ((z a ⊞₂ z b) ⊞₂ c • z t) ≤ matrixInProof_54 z := by
      refine (sq_le_sq₀ (valueNonneg _) hS0).1 ?_
      rw [sq t]
      nlinarith
    nlinarith
  have hs : s ∈ (Finset.univ.erase a).erase b := by simp [hasImpl.symm, hbs.symm]
  have h₁ := (Finset.single_le_sum le hs).trans (univNonpos z hab hc)
  have h₂ : matrixInProof_54 z ^ 2 ≤ radius ((z a ⊞₂ z b) ⊞₂ c • z s) ^ 2 := by
    nlinarith [sq_nonneg (matrixInProof_54 z - radius ((z a ⊞₂ z b) ⊞₂ c • z s))]
  refine wIdentityMatrixIdentityEq (hn a) (hn b) (hn s) (h0 a b hab) (h0 a s hasImpl) ?_
  rw [sq s] at h₂
  nlinarith

end ArithmeticProofFramework.ResidueGeometry.PerfectRingInfiniteTheory
