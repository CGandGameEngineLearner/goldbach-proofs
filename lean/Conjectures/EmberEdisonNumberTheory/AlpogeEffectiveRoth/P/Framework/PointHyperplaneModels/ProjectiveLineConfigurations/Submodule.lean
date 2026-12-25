module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.EnumOnePoint
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.TendstoNhdsUniqueHEGt
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.ClipTendstoIffDistTendstoZero

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0 BinaryForms
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
abbrev MonotoneCharZeroCondition (M : FiniteMassSubmoduleSystem.{0} K) := submonoidEnd (Frobenius.ofPerfectRing K p) M
def submoduleInProof_34 (N : Finset (OnePoint K)) (z : OnePoint K → OneCoordFiltration M) : MonotoneCharZeroCondition p M :=
  haveI : Nonempty (MonotoneCharZeroCondition p M) := ⟨0⟩
  limUnder atTop fun f => ((Frobenius.ofPerfectRing K p).Q f)⁻¹ • (frobeniusData (Frobenius.ofPerfectRing K p) N z f).saturatedFiltration.submonoidEnd_3 (Frobenius.ofPerfectRing K p) f
variable (N : Finset (OnePoint K)) (z z' : OnePoint K → OneCoordFiltration M)
omit [Infinite K] in
private theorem tendstoGtLab (v : OnePoint K) : Tendsto (LeOfTendstoOfTendstoSqueezeZeroTheory.lab (Frobenius.ofPerfectRing K p) · (z v)) atTop (𝓝 (z v)) :=
  LeOfTendstoOfTendstoSqueezeZeroTheory.tendstoGtLab _ (Fact.out : p.Prime).one_lt _
theorem tendstoGtValuationBound : Tendsto (fun f => ((Frobenius.ofPerfectRing K p).Q f)⁻¹ •
    (frobeniusData (Frobenius.ofPerfectRing K p) N z f).saturatedFiltration.submonoidEnd_3 (Frobenius.ofPerfectRing K p) f) atTop (𝓝 (submoduleInProof_34 p N z)) :=
  haveI := L2Filtration.completeSpace (L := submonoidEnd_2 (Frobenius.ofPerfectRing K p) M)
  haveI : Nonempty (MonotoneCharZeroCondition p M) := ⟨0⟩
  (BinaryForms.LeOfTendstoOfTendstoSqueezeZeroTheory.cauchySeqInProof (LeOfTendstoOfTendstoSqueezeZeroTheory.labGt_2 _ N z) fun v _ => tendstoGtLab p z v).tendsto_limUnder
theorem submoduleIdentity_2 (s : OnePoint K) : (submoduleInProof_34 p N z).ringHomBound s = frobeniusLimit p N z s := by
  have evalBoundInProof := L2Filtration.lipschitzWithInProof (submonoidEnd_2.ev (Λ := Frobenius.ofPerfectRing K p) (M := M) s) (submonoidEnd_2.aevalEqEval_2 s) (submonoidEnd_2.submonoidEndEqTop s)
  exact tendsto_nhds_unique (((evalBoundInProof.continuous.tendsto _).comp (tendstoGtValuationBound p N z)).congr fun f =>
    LeOfTendstoOfTendstoSqueezeZeroTheory.submonoidEndEq _ N z f s) (tendstoAtTop_5 p N z s)
theorem submoduleInProof_52 : submonoidEnd.DegMatrixCondition N z (submoduleInProof_34 p N z) :=
  BinaryForms.LeOfTendstoOfTendstoSqueezeZeroTheory.matrixLeOfTendstoOfTendsto (LeOfTendstoOfTendstoSqueezeZeroTheory.labGt_2 _ N z) (fun v _ => tendstoGtLab p z v) (tendstoGtValuationBound p N z)
theorem submoduleIdentity_7 (s : OnePoint K) : radius (submoduleInProof_34 p N z) = radius (frobeniusLimit p N z s) := by rw [← submoduleIdentity_2, submonoidEnd.matrixIdentityMatrixEq]
theorem submoduleIdentity_194 [DecidableEq (OnePoint K)] {a b : OnePoint K} (h : a ≠ b) :
    submoduleInProof_34 p {a, b} z = submonoidEnd.coeffEqSupport _ (z a ⊞₂ z b) :=
  submonoidEnd.submonoidEndStepEq _ _ fun s => by rw [submoduleIdentity_2, injInjectiveEq p z s h, submonoidEnd.zIdentity_3]
theorem addLeMatrix {a b : OnePoint K} (h : a ≠ b) (x y : OneCoordFiltration M) {ξ : MonotoneCharZeroCondition p M} (hξ : ξ.MatrixSubmonoidEndCondition) :
    submonoidEnd.isIntegralToSubring a x ξ + submonoidEnd.isIntegralToSubring b y ξ - ξ.ringHomEqSupport ≤ conePairing ξ (submonoidEnd.coeffEqSupport _ (x ⊞₂ y)) := by
  classical
  have := (submoduleInProof_52 p {a, b} fun v => if v = a then x else y).le ξ hξ
  rw [submoduleIdentity_194 p _ h, submonoidEnd.TotalDegreeTopCondition, Finset.sum_pair h] at this
  simpa only [ite_true, h.symm, ite_false] using this
theorem appSubmodule {M' : FiniteMassSubmoduleSystem.{0} K} (φ : M.toSubmoduleSystem.Hom M'.toSubmoduleSystem)
    (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := M') (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A) :
    submoduleInProof_34 p N (fun v => FiniteMassSubmoduleSystem.mapFiltration φ hφ (z v)) = (submoduleInProof_34 p N z).hom φ hφ :=
  submonoidEnd.submonoidEndStepEq _ _ fun s => by rw [submoduleIdentity_2, appRangeCondition, submonoidEnd.appIdentity_5, submoduleIdentity_2]
theorem submoduleIdentity_28 {n n' : OneCoordFiltration M} (hn : L2Filtration.IsOpposite n n') (hk : ∀ v ∈ N, L2Filtration.PairingsCancelOnSteps n n' (z v)) (a : OnePoint K → ℝ≥0) :
    submoduleInProof_34 p N (fun v => z v ⊞₂ a v • n) = submoduleInProof_34 p N z ⊞₂ submonoidEnd.coeffEqSupport _ ((∑ v ∈ N, a v) • n) := by
  set m := (∑ v ∈ N, a v) • n
  have const : ∀ s s', conePairing (frobeniusLimit p N z s) m = conePairing (frobeniusLimit p N z s') m := fun s s' => by
    have sum := sqEqSqValueNonnegEq p N (fun v => z v ⊞₂ a v • n) s s'
    rw [sumIdentity_6 p N z s hn hk, sumIdentity_6 p N z s' hn hk] at sum
    have := powEqMatrix (frobeniusLimit p N z s) m
    rw [sum, powEqMatrix, sqEqSqValueNonnegEq p N z s s'] at this
    linarith
  refine submonoidEnd.submonoidEndStepEq _ _ fun s => ?_
  have specIdentity := (submoduleInProof_34 p N z).tendstoGtMatrix (submonoidEnd.coeffEqSupport _ m)
  simp only [submoduleIdentity_2, submonoidEnd.zIdentity_3, const _ s] at specIdentity
  rw [submonoidEnd.antisymmMatrixBoundEq_2, submoduleIdentity_2, submoduleIdentity_2, submonoidEnd.zIdentity_3, sumIdentity_6 p N z s hn hk]
  rw [submoduleIdentity_2, submonoidEnd.zIdentity_3]
  exact (tendsto_nhds_unique tendsto_const_nhds specIdentity).le

theorem matrixBound_19 (h2 : 2 ≤ N.card) {s : OnePoint K} (hs : s ∉ N) (ξ : ℝ≥0) (hξ : (N.card : ℝ) - 2 ≤ ξ) (h0 : ξ ≠ 0)
    (η : MonotoneCharZeroCondition p M) : conePairing (submoduleInProof_34 p N z) η / ξ ≤ submonoidEnd.isIntegralToSubring s (ξ⁻¹ • frobeniusLimit p N z s) η :=
  LeOfTendstoOfTendstoSqueezeZeroTheory.matrixBound_86 _ N z (tendstoGtValuationBound p N z) h2 hs (tendstoAtTop_5 p N z s) hξ h0 η
private theorem matrixLeCard_17 (h3 : 3 ≤ N.card) {s : OnePoint K} (hs : s ∉ N) (η : MonotoneCharZeroCondition p M) :
    conePairing (submoduleInProof_34 p N z) η / ((N.card - 2 : ℕ) : ℝ≥0) ≤ submonoidEnd.isIntegralToSubring s (((N.card - 2 : ℕ) : ℝ≥0)⁻¹ • frobeniusLimit p N z s) η :=
  matrixBound_19 p N z (by omega) hs _ (by rw [NNReal.coe_natCast, Nat.cast_sub (by omega), Nat.cast_two])
    (Nat.cast_ne_zero.2 (by omega)) η
theorem distLeSubmodule_2 {M' : FiniteMassSubmoduleSystem.{0} K} (d : FiniteMassSubmoduleSystem.LaxHom M M') :
    dist ((submoduleInProof_34 p N z).valueNonnegPolynomialLe d) (submoduleInProof_34 p N fun v => d.mapFiltration (z v)) ^ 2 ≤
      radius (submoduleInProof_34 p N fun v => d.mapFiltration (z v)) ^ 2 - radius (submoduleInProof_34 p N z) ^ 2 := by
  have H := submoduleInProof_52 p N z
  obtain ⟨fin, deg⟩ := submonoidEnd.lowLimLe N z d H.fin
  have powLeDist := (submoduleInProof_52 p N fun v => d.mapFiltration (z v)).powLeDist fin
  rw [(submonoidEnd.matrixIdentity_322 _ (submoduleInProof_34 p N z) d).2] at powLeDist
  linarith [H.eq]
private theorem submoduleLeMatrix_2 {M' : FiniteMassSubmoduleSystem.{0} K} (d : FiniteMassSubmoduleSystem.LaxHom M M') (h3 : 3 ≤ N.card) {s : OnePoint K}
    (hs : s ∉ N) : radius (submoduleInProof_34 p N z) ^ 2 - (N.card - 2) * (radius (submoduleInProof_34 p N z) *
      (radius (submoduleInProof_34 p N fun v => d.mapFiltration (z v)) - radius (submoduleInProof_34 p N z))) ≤
        conePairing (d.mapFiltration (frobeniusLimit p N z s)) (((submoduleInProof_34 p N z).valueNonnegPolynomialLe d).ringHomBound s) := by
  classical
  have H := submoduleInProof_52 p N z
  have addBound_2 := matrixLeCard_17 p N z h3 hs (submoduleInProof_34 p N z)
  set κ : ℝ≥0 := ((N.card - 2 : ℕ) : ℝ≥0)
  have hκ : (κ : ℝ) = N.card - 2 := by rw [NNReal.coe_natCast, Nat.cast_sub (by omega), Nat.cast_two]
  have pos : (0 : ℝ) < κ := NNReal.coe_pos.2 (Nat.cast_pos.2 (by omega))
  obtain ⟨fin, deg⟩ := submonoidEnd.lowLimLe (insert s N) (Function.update z s (κ⁻¹ • frobeniusLimit p N z s)) d H.fin
  have off : ∀ v ∈ N, Function.update z s (κ⁻¹ • frobeniusLimit p N z s) v = z v := fun v hvImpl =>
    Function.update_of_ne (ne_of_mem_of_not_mem hvImpl hs) _ _
  rw [BinaryForms.LeOfTendstoOfTendstoSqueezeZeroTheory.insertEqAdd hs off, BinaryForms.LeOfTendstoOfTendstoSqueezeZeroTheory.insertEqAdd hs fun v hvImpl => congrArg d.mapFiltration (off v hvImpl), Function.update_self,
    H.eq] at deg
  have le := ((submoduleInProof_52 p N fun v => d.mapFiltration (z v)).le _ fin).trans ((le_abs_self _).trans (matrixLeMul ..))
  have fib := ((submoduleInProof_34 p N z).valueNonnegPolynomialLe d).matrixBound_3 s (d.mapFiltration (κ⁻¹ • frobeniusLimit p N z s))
  rw [(submonoidEnd.matrixIdentity_322 _ (submoduleInProof_34 p N z) d).2] at le
  rw [d.continuousContinuousEq_2, matrixIdentity_4, NNReal.coe_inv, ← div_eq_inv_mul, ← d.continuousContinuousEq_2] at fib
  rw [matrixEqPow] at addBound_2
  rw [← hκ, ← div_le_div_iff_of_pos_right pos, sub_div, mul_div_cancel_left₀ _ pos.ne']
  linarith
theorem distCard_2 {M' : FiniteMassSubmoduleSystem.{0} K} (d : FiniteMassSubmoduleSystem.LaxHom M M') (h3 : 3 ≤ N.card) {s : OnePoint K} (hs : s ∉ N) :
    let S := radius (frobeniusLimit p N z s)
    let S' := radius (frobeniusLimit p N (fun v => d.mapFiltration (z v)) s)
    dist (d.mapFiltration (frobeniusLimit p N z s)) (frobeniusLimit p N (fun v => d.mapFiltration (z v)) s) ≤
      √(2 * (N.card - 2) * (S * (S' - S))) + √(S' ^ 2 - S ^ 2) := by
  intro S S'
  have key := submoduleLeMatrix_2 p N z d h3 hs
  have aevalEqAlgebraMap := distLeSubmodule_2 p N z d
  rw [submoduleIdentity_7 p N z s, submoduleIdentity_7 p N _ s] at key aevalEqAlgebraMap
  refine (dist_triangle _ (((submoduleInProof_34 p N z).valueNonnegPolynomialLe d).ringHomBound s) _).trans
    (add_le_add (Real.le_sqrt_of_sq_le ?_) (Real.le_sqrt_of_sq_le ?_))
  · rw [integrableOnEqIoi, d.matrixIdentityEq_3, submonoidEnd.matrixIdentityMatrixEq, (submonoidEnd.matrixIdentity_322 _ (submoduleInProof_34 p N z) d).2, submoduleIdentity_7 p N z s]
    linarith
  · rw [← submoduleIdentity_2]
    exact (pow_le_pow_left₀ dist_nonneg (submonoidEnd.distBound_21 ..) 2).trans aevalEqAlgebraMap
theorem distCardLeAntisymmGt {M' : FiniteMassSubmoduleSystem.{0} K} (d : FiniteMassSubmoduleSystem.LaxHom M M') (h3 : 3 ≤ N.card) {s : OnePoint K} (hs : s ∉ N)
    (h : radius (frobeniusLimit p N (fun v => d.mapFiltration (z v)) s) ≤ radius (frobeniusLimit p N z s)) :
    d.mapFiltration (frobeniusLimit p N z s) = frobeniusLimit p N (fun v => d.mapFiltration (z v)) s := by
  have h₁ := distCard_2 p N z d h3 hs
  have h₂ := le_antisymm h (smulContLe p N z s d s)
  simp only [h₂, sub_self, mul_zero, Real.sqrt_zero, add_zero] at h₁
  exact dist_le_zero.1 h₁
end ArithmeticProofFramework.ResidueGeometry
