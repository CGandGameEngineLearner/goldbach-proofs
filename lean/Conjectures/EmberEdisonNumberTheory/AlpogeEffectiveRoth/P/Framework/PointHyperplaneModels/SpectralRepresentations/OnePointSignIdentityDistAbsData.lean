module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.ConCardSdiffOfSubset

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.ZeroNeOneOnePointTheory
open RadialMetricAction IsCompleteCAT0 BinaryForms
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable {N : Finset (OnePoint K)} {x y z₀ : OnePoint K → OneCoordFiltration M} {d m : ℝ} {φ w η : MonotoneCharZeroCondition p M}

theorem matrixLeSub_5 {s : OnePoint K} {z z' : OneCoordFiltration M} {ξ : MonotoneCharZeroCondition p M}
    (h : dist z z' ^ 2 + radius ξ ^ 2 ≤ 2 * (submonoidEnd.isIntegralToSubring s z' ξ - submonoidEnd.isIntegralToSubring s z ξ)) (η : MonotoneCharZeroCondition p M) :
    conePairing ξ η ≤ submonoidEnd.isIntegralToSubring s z' η - submonoidEnd.isIntegralToSubring s z η := by
  simpa [Real.sqrt_eq_zero_of_nonpos (sub_nonpos.2 h)] using submonoidEnd.matrixLeSub ξ η s z z'

theorem submonoidEndNonpos (h₀ : radius (submoduleInProof_34 p N z₀) = 0) (hη : η.MatrixSubmonoidEndCondition) : submonoidEnd.TotalDegreeTopCondition N z₀ η ≤ 0 := by
  simpa [iffDistEqZeroDistIdentity.1 h₀] using (submoduleInProof_52 p N z₀).le η hη

theorem subEqSum_2 (N : Finset (OnePoint K)) (x y : OnePoint K → OneCoordFiltration M) (η : MonotoneCharZeroCondition p M) :
    submonoidEnd.TotalDegreeTopCondition N x η - submonoidEnd.TotalDegreeTopCondition N y η = ∑ v ∈ N, (submonoidEnd.isIntegralToSubring v (x v) η - submonoidEnd.isIntegralToSubring v (y v) η) := by
  rw [Finset.sum_sub_distrib, submonoidEnd.TotalDegreeTopCondition, submonoidEnd.TotalDegreeTopCondition]
  ring

theorem distBound_218 (hw : submoduleInProof_80 N y m w) {v} (hvImpl : v ∈ N) (z : OneCoordFiltration M) :
    m ^ 2 - dist (y v) z * m ≤ submonoidEnd.isIntegralToSubring v z w := by
  have := submonoidEnd.subLeDist w v (y v) z
  rw [hw.con v hvImpl, hw.norm] at this
  linarith
theorem matrixBound_157 (hw : submoduleInProof_80 N y m w) {v} (hvImpl : v ∈ N) (hn : radius (y v) = m) {θ : ℝ≥0} (hθ : θ ≤ 1)
    (η : MonotoneCharZeroCondition p M) : θ * conePairing w η ≤ submonoidEnd.isIntegralToSubring v (θ • y v) η := by
  have hIcoMembership : (θ : ℝ) ≤ 1 := hθ
  have hd : dist (y v) (θ • y v) = (1 - θ) * m := by
    have := dist_smul_smul_eq_abs_sub 1 θ (y v)
    rwa [one_smul, NNReal.coe_one, abs_of_nonneg (by linarith), ← radius, hn] at this
  have h₁ := mul_le_mul_of_nonneg_left (hd ▸ distBound_218 hw hvImpl (θ • y v)) θ.coe_nonneg
  have h₂ := matrixLeSub_5 (s := v) (z := 0) (z' := θ • y v) (ξ := θ • w) (by
    rw [dist_comm, ← radius, valuationIdentity_3, valuationIdentity_3, hn, hw.norm, submonoidEnd.valueEqZero_29, submonoidEnd.mulIdentity_37]
    nlinarith) η
  rwa [matrixIdentity_4, submonoidEnd.valueEqZero_29, sub_zero] at h₂

structure OnePointSignIdentityDistAbsData (N : Finset (OnePoint K)) (z₀ x : OnePoint K → OneCoordFiltration M) (d : ℝ) (φ : MonotoneCharZeroCondition p M) : Prop where
  heightConjectureIffRoot : radius (submoduleInProof_34 p N z₀) = 0
  signIdentity : ∀ v ∈ N, dist (z₀ v) (x v) = d
  fin : φ.MatrixSubmonoidEndCondition
  norm : radius φ = d
  deg : submonoidEnd.TotalDegreeTopCondition N z₀ φ = 0
  slope : ∀ v ∈ N, submonoidEnd.isIntegralToSubring v (x v) φ - submonoidEnd.isIntegralToSubring v (z₀ v) φ = d ^ 2

theorem evalNeZero_15 (hN : 0 < N.card) (h₀ : radius (submoduleInProof_34 p N z₀) = 0) (hd : ∀ v ∈ N, dist (z₀ v) (x v) = d)
    (hS : radius (submoduleInProof_34 p N x) = N.card * d) : ∃ φ : MonotoneCharZeroCondition p M, OnePointSignIdentityDistAbsData N z₀ x d φ := by
  have hk : (N.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have H := submoduleInProof_52 p N x
  set φ := (N.card : ℝ≥0)⁻¹ • submoduleInProof_34 p N x with hφ
  have fin : φ.MatrixSubmonoidEndCondition := H.fin.smul _
  have norm : radius φ = d := by
    rw [hφ, valuationIdentity_3, hS]
    push_cast
    field_simp
  have top : submonoidEnd.TotalDegreeTopCondition N x φ = N.card * d ^ 2 := by
    rw [hφ, submonoidEnd.mulIdentity_38, H.eq, hS]
    push_cast
    field_simp
  have le : ∀ v ∈ N, submonoidEnd.isIntegralToSubring v (x v) φ - submonoidEnd.isIntegralToSubring v (z₀ v) φ ≤ d ^ 2 := fun v hvImpl => by
    simpa only [dist_comm (x v), hd v hvImpl, norm, ← pow_two] using submonoidEnd.subLeDist φ v (x v) (z₀ v)
  have sum := Finset.sum_le_sum le
  have low := submonoidEndNonpos h₀ fin
  have diff := subEqSum_2 N x z₀ φ
  have const : ∑ _v ∈ N, d ^ 2 = N.card * d ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
  exact ⟨φ, h₀, hd, fin, norm, by linarith, (Finset.sum_eq_sum_iff_of_le le).1 (by linarith)⟩

namespace OnePointSignIdentityDistAbsData
variable (h : OnePointSignIdentityDistAbsData N z₀ x d φ)
include h

theorem mvPolynomialEqLam {v} (hvImpl : v ∈ N) (η : MonotoneCharZeroCondition p M) : conePairing φ η ≤ submonoidEnd.isIntegralToSubring v (x v) η - submonoidEnd.isIntegralToSubring v (z₀ v) η :=
  matrixLeSub_5 (by rw [h.signIdentity v hvImpl, h.norm, h.slope v hvImpl, two_mul]) η

theorem cardIdentity_86 {θ : ℝ≥0} (hθ : θ ≤ 1) : submoduleInProof_34 p N (fun v => geodesicPoint (z₀ v) (x v) θ) = (N.card * θ) • φ := by
  have mem : (θ : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨θ.2, hθ⟩
  have H := submoduleInProof_52 p N fun v => geodesicPoint (z₀ v) (x v) θ
  have norm := H.filterLeDist (submoduleInProof_52 p N z₀)
  rw [iffDistEqZeroDistIdentity.1 h.heightConjectureIffRoot, ← radius, Finset.sum_congr rfl (g := fun _ => θ * d) fun v hvImpl => by
    rw [dist_comm, distIdentity_13 _ _ mem, h.signIdentity v hvImpl], Finset.sum_const, nsmul_eq_mul] at norm
  have deg := subEqSum_2 N (fun v => geodesicPoint (z₀ v) (x v) θ) z₀ φ
  have subCard := Finset.sum_le_sum (s := N) (f := fun _ => θ * d ^ 2)
    (g := fun v => submonoidEnd.isIntegralToSubring v (geodesicPoint (z₀ v) (x v) θ) φ - submonoidEnd.isIntegralToSubring v (z₀ v) φ) fun v hvImpl => by
      have := submonoidEnd.leOfTendstoOfTendstoConstMul φ v (z₀ v) (x v) θ mem
      rw [← h.slope v hvImpl]
      linarith
  rw [← deg, h.deg, sub_zero, Finset.sum_const, nsmul_eq_mul] at subCard
  refine (H.sIdentity_3 (h.fin.smul _) ?_).symm
  rw [submonoidEnd.mulIdentity_38, valuationIdentity_3, h.norm]
  push_cast
  have h₁ := mul_le_mul_of_nonneg_left subCard (show 0 ≤ (N.card : ℝ) * θ by positivity)
  have h₂ := pow_le_pow_left₀ (valueNonneg _) norm 2
  nlinarith

theorem powLeMatrix_26 (hN : 0 < N.card) (hw : submoduleInProof_80 N y m w) {α r : ℝ} (hα : 0 < α) (hk : N.card * α = N.card - 2)
    (hy : ∀ v ∈ N, dist (y v) (z₀ v) = α * m) (hr : ∀ v ∈ N, dist (y v) (x v) ^ 2 = r) {θ : ℝ≥0}
    (h0 : 0 < θ) (hθ : θ ≤ 1) : α ^ 2 * m ^ 2 + d ^ 2 - r ≤ 2 * α * conePairing w φ + θ * d ^ 2 := by
  have mem : (θ : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨θ.2, hθ⟩
  have up := (submoduleInProof_52 p N fun v => geodesicPoint (z₀ v) (x v) θ).le w hw.fin
  rw [h.cardIdentity_86 hθ, matrixIdentity_2, submonoidEnd.TotalDegreeTopCondition, hw.dg] at up
  have low := Finset.sum_le_sum (s := N)
    (f := fun _ => 2 * α * m ^ 2 - 2 * α ^ 2 * m ^ 2 + θ * (α ^ 2 * m ^ 2 + d ^ 2 - r - θ * d ^ 2))
    (g := fun v => 2 * α * submonoidEnd.isIntegralToSubring v (geodesicPoint (z₀ v) (x v) θ) w) fun v hvImpl => by
      have h₁ := mul_le_mul_of_nonneg_left (distBound_218 hw hvImpl (geodesicPoint (z₀ v) (x v) θ)) hα.le
      have h₂ := dist_sq_geodesicPoint_le (z₀ v) (x v) (y v) mem
      rw [hy v hvImpl, hr v hvImpl, h.signIdentity v hvImpl] at h₂
      nlinarith [sq_nonneg (dist (y v) (geodesicPoint (z₀ v) (x v) θ) - α * m)]
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at low
  have pos : (0 : ℝ) < N.card * θ := by positivity
  refine le_of_mul_le_mul_left ?_ pos
  push_cast at up
  have up' := mul_le_mul_of_nonneg_left up (show 0 ≤ 2 * α by positivity)
  have e : N.card * (2 * α * m ^ 2 - 2 * α ^ 2 * m ^ 2) = 2 * α * (2 * m ^ 2) := by
    linear_combination (-2 * α * m ^ 2) * hk
  nlinarith

theorem finrankBound_24 (hN : 0 < N.card) (hw : submoduleInProof_80 N y m w) {α r : ℝ} (hα : 0 < α) (hk : N.card * α = N.card - 2)
    (hy : ∀ v ∈ N, dist (y v) (z₀ v) = α * m) (hr : ∀ v ∈ N, dist (y v) (x v) ^ 2 = r) :
    α ^ 2 * m ^ 2 + d ^ 2 - r ≤ 2 * α * conePairing w φ := by
  have lim : Tendsto (fun θ : ℝ≥0 => 2 * α * conePairing w φ + θ * d ^ 2) (𝓝[>] 0) (𝓝 (2 * α * conePairing w φ)) := by
    refine Tendsto.mono_left (Continuous.tendsto' (by fun_prop) _ _ (by simp)) nhdsWithin_le_nhds
  refine ge_of_tendsto lim ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one (α := ℝ≥0))] with θ hθ
  exact h.powLeMatrix_26 hN hw hα hk hy hr hθ.1 hθ.2
end OnePointSignIdentityDistAbsData

theorem addLeMatrix_9 {a b : OnePoint K} (hab : a ≠ b) (u u' : OneCoordFiltration M) (hη : η.MatrixSubmonoidEndCondition) (c : OnePoint K) :
    submonoidEnd.isIntegralToSubring a u η + submonoidEnd.isIntegralToSubring b u' η - η.ringHomEqSupport ≤ conePairing (η.ringHomBound c) (u ⊞₂ u') := by
  simpa only [submonoidEnd.zIdentity_3] using (addLeMatrix p hab u u' hη).trans (submonoidEnd.matrixBound_5 η _ c)

section Order
variable {f t : ℝ} {β : ℝ≥0} (h : OnePointSignIdentityDistAbsData N (fun v => β • y v) x d φ) (hw : submoduleInProof_80 N y m w)
  (hy : ∀ v ∈ N, radius (y v) = m) (hx : ∀ v ∈ N, radius (x v) ^ 2 = f) (ht : ∀ v ∈ N, conePairing (y v) (x v) = t)
include hy in
omit [Infinite K] in
private theorem distEqMul_8 {v} (hvImpl : v ∈ N) : dist (y v) (β • y v) = |1 - (β : ℝ)| * m := by
  have := dist_smul_smul_eq_abs_sub 1 β (y v)
  rwa [one_smul, NNReal.coe_one, ← radius, hy v hvImpl] at this
include h hy hx ht
private theorem OnePointSignIdentityDistAbsData.powIdentity_241 {v} (hvImpl : v ∈ N) : d ^ 2 = β ^ 2 * m ^ 2 + f - 2 * β * t := by
  rw [← h.signIdentity v hvImpl, integrableOnEqIoi, valuationIdentity_3, matrixIdentity_4, hy v hvImpl, hx v hvImpl, ht v hvImpl]
  ring
include hw
private theorem OnePointSignIdentityDistAbsData.powLeMatrix_19 {v} (hvImpl : v ∈ N) (hα : 0 < |1 - (β : ℝ)|) (hk : N.card * |1 - (β : ℝ)| = N.card - 2) :
    (1 - β) * (t - β * m ^ 2) ≤ |1 - (β : ℝ)| * conePairing w φ := by
  have h₁ := h.finrankBound_24 (Finset.card_pos.2 ⟨v, hvImpl⟩) hw hα hk (fun v hvImpl => distEqMul_8 hy hvImpl) (r := m ^ 2 + f - 2 * t)
    fun v hvImpl => by rw [integrableOnEqIoi, hy v hvImpl, hx v hvImpl, ht v hvImpl]
  rw [sq_abs, h.powIdentity_241 hy hx ht hvImpl] at h₁
  linarith

theorem OnePointSignIdentityDistAbsData.finitePlaceLeInfinitePlace (hk : N.card * (β : ℝ) = 2 * N.card - 2) (hβ : 1 < β) {a b c} (ha : a ∈ N) (hb : b ∈ N)
    (hc : c ∈ N) (hab : a ≠ b) : m ^ 2 - t ≤ conePairing (y c) (x a ⊞₂ y b) := by
  have pos : 0 < (β : ℝ) - 1 := sub_pos.2 hβ
  have abs : |1 - (β : ℝ)| = β - 1 := by rw [abs_sub_comm, abs_of_pos pos]
  have prod := h.powLeMatrix_19 hw hy hx ht ha (pos.trans_eq abs.symm) (by rw [abs]; linarith)
  rw [abs] at prod
  have prodMemCard : β * m ^ 2 - t ≤ conePairing w φ := le_of_mul_le_mul_left (by linarith) pos
  have existsValuationSubringAlgebraic_2 := distBound_218 hw ha (β • y a)
  rw [distEqMul_8 hy ha, abs] at existsValuationSubringAlgebraic_2
  have mvPolynomialEqLam := h.mvPolynomialEqLam ha w
  have two := addLeMatrix_9 hab (x a) (y b) hw.fin c
  rw [hw.con b hb, hw.dg, hw.ringHomBound hc (hy c hc)] at two
  rw [matrixIdentity] at mvPolynomialEqLam
  linarith

theorem OnePointSignIdentityDistAbsData.logHeightLeFinrank_3 (hk : N.card * (β : ℝ) = 2) (hβ : β < 1) {a b c} (ha : a ∈ N) (hb : b ∈ N)
    (hc : c ∈ N) (hab : a ≠ b) : f - t ≤ conePairing (x c) (y a ⊞₂ x b) := by
  have pos : 0 < 1 - (β : ℝ) := sub_pos.2 hβ
  have abs : |1 - (β : ℝ)| = 1 - β := abs_of_pos pos
  have existsValuationSubringAlgebraic_2 : ∀ v ∈ N, β * m ^ 2 ≤ submonoidEnd.isIntegralToSubring v (β • y v) w := fun v hvImpl => by
    simpa only [matrixEqPow, hw.norm] using matrixBound_157 hw hvImpl (hy v hvImpl) hβ.le w
  have prod : conePairing w φ = t - β * m ^ 2 := by
    have low := h.powLeMatrix_19 hw hy hx ht ha (pos.trans_eq abs.symm) (by rw [abs]; linarith)
    rw [abs] at low
    have up := h.mvPolynomialEqLam ha w
    have fib := submonoidEnd.matrixBound_3 w a (x a)
    rw [hw.ringHomBound ha (hy a ha), matrixIdentity, ht a ha] at fib
    rw [matrixIdentity] at up
    exact le_antisymm (by linarith [existsValuationSubringAlgebraic_2 a ha]) (le_of_mul_le_mul_left low pos)
  have sq := h.powIdentity_241 hy hx ht ha
  set Φ := φ ⊞₂ β • w
  have fin : Φ.MatrixSubmonoidEndCondition := h.fin.box (hw.fin.smul β)
  have norm : radius Φ ^ 2 = f := by
    rw [powEqMatrix, valuationIdentity_3, matrixIdentity_2, matrixIdentity, prod, h.norm, hw.norm, sq]
    ring
  have hMatrixEqBy_12 : t ≤ conePairing w Φ := by
    have := matrixBound w φ (β • w)
    rw [matrixIdentity_2, matrixEqPow, hw.norm] at this
    linarith
  have hMatrixEqBy_30 : f - β * t ≤ conePairing φ Φ := by
    have := matrixBound φ φ (β • w)
    rw [matrixIdentity_2, matrixEqPow, h.norm, matrixIdentity φ w, prod, sq] at this
    linarith
  have le : ∀ v ∈ N, 2 * conePairing (x v) (Φ.ringHomBound v) = 2 * f - dist (x v) (Φ.ringHomBound v) ^ 2 := fun v hvImpl => by
    rw [integrableOnEqIoi, submonoidEnd.matrixIdentityMatrixEq, norm, hx v hvImpl]
    ring
  have low : ∀ v ∈ N, f ≤ submonoidEnd.isIntegralToSubring v (x v) Φ := fun v hvImpl => by
    linarith [h.mvPolynomialEqLam hvImpl Φ, matrixBound_157 hw hvImpl (hy v hvImpl) hβ.le Φ, mul_le_mul_of_nonneg_left hMatrixEqBy_12 β.coe_nonneg]
  have fib : Φ.ringHomBound c = x c := by
    refine (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))).symm
    linarith [le c hc, low c hc, submonoidEnd.matrixBound_3 Φ c (x c)]
  have dg : Φ.ringHomEqSupport ≤ 2 * t := by
    have h₁ := submonoidEnd.addBound_18 N (fun v => β • y v) h.fin (hw.fin.smul β)
    have h₂ := Finset.sum_le_sum existsValuationSubringAlgebraic_2
    have h₃ := Finset.sum_le_sum (s := N) (f := fun v => submonoidEnd.isIntegralToSubring v (β • y v) Φ) (g := fun _ => β * t) fun v hvImpl => by
      linarith [h.mvPolynomialEqLam hvImpl Φ, le v hvImpl, submonoidEnd.matrixBound_3 Φ v (x v), sq_nonneg (dist (x v) (Φ.ringHomBound v))]
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, hk] at h₂ h₃
    rw [h.deg, submonoidEnd.mulIdentity_38, submonoidEnd.TotalDegreeTopCondition, submonoidEnd.TotalDegreeTopCondition, hw.dg] at h₁
    linarith [mul_nonneg β.coe_nonneg (sub_nonneg.2 h₂)]
  have top := matrixBound_157 hw ha (hy a ha) le_rfl Φ
  have two := addLeMatrix_9 hab (y a) (x b) fin c
  rw [one_smul, NNReal.coe_one, one_mul] at top
  rw [fib] at two
  linarith [low b hb]
end Order

end ArithmeticProofFramework.ResidueGeometry.ZeroNeOneOnePointTheory
