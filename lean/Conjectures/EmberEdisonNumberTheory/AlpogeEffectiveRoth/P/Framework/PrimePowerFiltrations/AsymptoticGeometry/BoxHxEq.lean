module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.AsymptoticGeometry.DistIdentity

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.CastLEProdNonnegTheory
open RadialMetricAction IsCompleteCAT0
variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X]

private theorem mulMemOfReal : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num

theorem midIdentity_9 {V u u' : X} (h : conePairing V (u ⊞₂ u') = conePairing V u + conePairing V u') :
    mid (u ⊞₂ V) (u' ⊞₂ V) = mid u u' ⊞₂ V := by
  refine (pIdentity mulMemOfReal ?_ ?_).symm
  · rw [distIdentity_54 h, ← distIdentity_13 u u' mulMemOfReal]
    exact (distBound u V (mid u u') V).trans_eq (by rw [dist_self, add_zero, mid])
  · rw [distIdentity_54 h, ← distIdentity_16 u u' mulMemOfReal]
    exact (distBound (mid u u') V u' V).trans_eq (by rw [dist_self, add_zero, mid])

omit [RadialMetricAction X] in
theorem midIdentity_12 {a b c d : X} (h₁ : dist c b ≤ dist (mid a b) (mid d c))
    (h₂ : dist a d ≤ dist (mid a b) (mid d c)) : mid a c = mid (mid a b) (mid d c) := by
  refine pIdentity mulMemOfReal ?_ ?_
  · have := dist_geodesicPoint_le a b a c mulMemOfReal
    rw [dist_self, dist_comm b c] at this
    change dist (geodesicPoint a b (1 / 2)) (geodesicPoint a c (1 / 2)) ≤ _
    linarith
  · have := dist_geodesicPoint_le a c d c mulMemOfReal
    rw [dist_self] at this
    change dist (geodesicPoint a c (1 / 2)) (geodesicPoint d c (1 / 2)) ≤ _
    linarith

omit [RadialMetricAction X] in
theorem distBound_161 {a b c d : X} {β : ℝ} (h₀ : dist (mid a b) (mid d c) = β) (h₁ : dist c b = β)
    (h₂ : dist a d = β) : 2 * (dist a b ^ 2 + β ^ 2) ≤ dist a c ^ 2 + dist b d ^ 2 := by
  have ac : mid a c = mid (mid a b) (mid d c) := midIdentity_12 (h₁.trans h₀.symm).le (h₂.trans h₀.symm).le
  have valuationLePow : mid b d = mid (mid a b) (mid d c) := by
    rw [midIdentity_2 a b, midIdentity_2 d c] at h₀ ⊢
    exact midIdentity_12 ((dist_comm _ _).trans (h₂.trans h₀.symm)).le ((dist_comm _ _).trans (h₁.trans h₀.symm)).le
  have cn := distBound_20 a b (mid (mid a b) (mid d c))
  have e₀ : dist (mid (mid a b) (mid d c)) (mid a b) = 1 / 2 * β := by
    rw [dist_comm, ← h₀]; exact distIdentity_13 _ _ mulMemOfReal
  have e₁ : dist (mid (mid a b) (mid d c)) a = 1 / 2 * dist a c := by
    rw [dist_comm, ← ac]; exact distIdentity_13 _ _ mulMemOfReal
  have e₂ : dist (mid (mid a b) (mid d c)) b = 1 / 2 * dist b d := by
    rw [dist_comm, ← valuationLePow]; exact distIdentity_13 _ _ mulMemOfReal
  rw [e₀, e₁, e₂] at cn
  linarith

theorem matrixBound_24 (x y x' y' : X) : conePairing x x' + conePairing x y' + (conePairing y x' + conePairing y y') ≤ conePairing (x ⊞₂ y) (x' ⊞₂ y') := by
  have h := matrixBound (x' ⊞₂ y') x y
  rw [matrixIdentity _ x, matrixIdentity _ y, matrixIdentity _ (x ⊞₂ y)] at h
  linarith [matrixBound x x' y', matrixBound y x' y']

section Prod
variable {𝒦 setInProof_5 : Set X} (spanInProof_19 : SmulBoxSpanDisjointUnionRightData 𝒦) (midInProof_3 : SmulBoxSpanDisjointUnionRightData setInProof_5) (h : ∀ x ∈ 𝒦, ∀ y ∈ setInProof_5, conePairing x y = 0)

include h in
theorem powIdentity_122 {x y : X} (hx : x ∈ 𝒦) (hy : y ∈ setInProof_5) : radius (x ⊞₂ y) ^ 2 = radius x ^ 2 + radius y ^ 2 := by
  rw [powEqMatrix, h x hx y hy, mul_zero, add_zero]

include h in
theorem distBound_191 {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ setInProof_5) (hy' : y' ∈ setInProof_5) :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 ≤ dist x x' ^ 2 + dist y y' ^ 2 := by
  have := matrixBound_24 x y x' y'
  rw [h x hx y' hy', matrixIdentity y x', h x' hx' y hy] at this
  rw [integrableOnEqIoi, integrableOnEqIoi x, integrableOnEqIoi y, powIdentity_122 h hx hy, powIdentity_122 h hx' hy']
  linarith

include midInProof_3 h in
theorem distIdentity_138 {x y y' : X} (hx : x ∈ 𝒦) (hy : y ∈ setInProof_5) (hy' : y' ∈ setInProof_5) :
    dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' := by
  rw [boxMidIdentityEq x, boxMidIdentityEq x]
  exact distIdentity_54 (by rw [h x hx _ (midInProof_3.box y hy y' hy'), h x hx y hy, h x hx y' hy', add_zero])

include spanInProof_19 midInProof_3 h
theorem distIdentity_69 {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ setInProof_5) (hy' : y' ∈ setInProof_5) :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := by
  have add : ∀ z ∈ setInProof_5, conePairing z (x ⊞₂ x') = conePairing z x + conePairing z x' := fun z hz => by
    rw [matrixIdentity z, matrixIdentity z, matrixIdentity z, h _ (spanInProof_19.box x hx x' hx') z hz, h x hx z hz, h x' hx' z hz, add_zero]
  have mem : mid x x' ∈ 𝒦 := by rw [midIdentity]; exact spanInProof_19.smul _ _ (spanInProof_19.box x hx x' hx')
  have low := distBound_161 (a := x ⊞₂ y) (b := x' ⊞₂ y) (c := x' ⊞₂ y') (d := x ⊞₂ y') (β := dist y y')
    (by rw [midIdentity_9 (add y hy), midIdentity_9 (add y' hy'), distIdentity_138 midInProof_3 h mem hy hy'])
    (by rw [distIdentity_138 midInProof_3 h hx' hy' hy, dist_comm]) (distIdentity_138 midInProof_3 h hx hy hy')
  rw [distIdentity_54 (add y hy)] at low
  have up := distBound_191 h hx' hx hy hy'
  rw [dist_comm x' x] at up
  linarith [distBound_191 h hx hx' hy hy']

theorem matrixIdentity_301 {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ setInProof_5) (hy' : y' ∈ setInProof_5) :
    conePairing (x ⊞₂ y) (x' ⊞₂ y') = conePairing x x' + conePairing y y' := by
  rw [conePairing, distIdentity_69 spanInProof_19 midInProof_3 h hx hx' hy hy', powIdentity_122 h hx hy, powIdentity_122 h hx' hy', conePairing, conePairing]
  ring

theorem boxHxEq {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ setInProof_5) (hy' : y' ∈ setInProof_5) :
    (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') := by
  have hxx := spanInProof_19.box x hx x' hx'
  have hyyImpl := midInProof_3.box y hy y' hy'
  have sq : radius ((x ⊞₂ y) ⊞₂ (x' ⊞₂ y')) ^ 2 = radius ((x ⊞₂ x') ⊞₂ (y ⊞₂ y')) ^ 2 := by
    rw [powIdentity_122 h hxx hyyImpl, powEqMatrix, powEqMatrix x x', powEqMatrix y y', powIdentity_122 h hx hy,
      powIdentity_122 h hx' hy', matrixIdentity_301 spanInProof_19 midInProof_3 h hx hx' hy hy']
    ring
  refine (wIdentity ((sq_eq_sq₀ (valueNonneg _) (valueNonneg _)).1 sq).ge ?_).symm
  rw [sq, matrixIdentity_301 spanInProof_19 midInProof_3 h hxx hx hyyImpl hy, matrixIdentity_301 spanInProof_19 midInProof_3 h hxx hx' hyyImpl hy', powIdentity_122 h hxx hyyImpl,
    powEqMatrix x x', powEqMatrix y y']
  have h₁ := matrixBound x x x'
  have h₂ := matrixBound x' x x'
  have h₃ := matrixBound y y y'
  have h₄ := matrixBound y' y y'
  rw [matrixEqPow, matrixIdentity _ (_ ⊞₂ _)] at h₁ h₂ h₃ h₄
  linarith [matrixIdentity x x', matrixIdentity y y']

end Prod

end ArithmeticProofFramework.ResidueGeometry.CastLEProdNonnegTheory
