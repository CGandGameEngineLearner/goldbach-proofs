module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.GeneralPosition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.DropMaps

@[expose] public section
open Filter Topology
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.EqvHjTheory
open RadialMetricAction ResidueGeometry
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {n j j' : ℕ}

structure BaseFamLimHjData (D : PrimeDigitModel W) (γ : ℝ → ℝ≥0) where
  δ : ℕ → ℝ → ℝ≥0
  X : ℕ → ∀ j, PrimePowerFiltrationRule W j
  baseInProof : 7 ≤ p
  coneAckMembershipNe : IsBoundedWeight p γ
  evalEqZero_3 : ∀ k, FamImpl D (δ k) (X k)
  lim : Tendsto (fun k => hasSumGtSum p γ (δ k)) atTop (𝓝 0)

variable {D : PrimeDigitModel W} {γ γ' : ℝ → ℝ≥0}

def BaseFamLimHjData.Z (A : BaseFamLimHjData D γ) (j : ℕ) : PrimePowerFiltrationRule W j := fun E => limUnder atTop fun k => A.X k j E

theorem leAntisymmGeOfTendsto {Ξ a b : W.M.F} {x y : ℕ → W.M.F} (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b))
    (h : ∀ k, IsAsymptotic Ξ (x k) (y k)) : IsAsymptotic Ξ a b := by
  refine le_antisymm (ge_of_tendsto' (x := atTop) (f := fun k => dist a (x k) + dist b (y k)) ?_ fun k => ?_)
    (distMeasureNonneg _ _ _)
  · simpa using ((tendsto_const_nhds (x := a)).dist hx).add ((tendsto_const_nhds (x := b)).dist hy)
  · have h₁ := distMeasureBound Ξ a (x k) b
    rw [(h k).distIdentity_28] at h₁
    linarith [distMeasureLeDist Ξ a (x k), distMeasureLeDist Ξ (y k) b, dist_comm b (y k)]

section Cone
variable {Y : Type} [MetricSpace Y] [RadialMetricAction Y] [IsCompleteCAT0 Y] {a b : Y} {x y : ℕ → Y}
omit [IsCompleteCAT0 Y] in
theorem tendstoGtLim (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) :
    Tendsto (fun k => conePairing (x k) (y k)) atTop (𝓝 (conePairing a b)) := by
  have := ((RadialMetricAction.continuousGtMatrix (X := Y)).tendsto (a, b)).comp (hx.prodMk_nhds hy)
  simpa only [Function.comp_def] using this
theorem tendstoGeDist (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) :
    Tendsto (fun k => x k ⊞₂ y k) atTop (𝓝 (a ⊞₂ b)) := by
  have := ((RadialMetricAction.continuousGt (X := Y)).tendsto (a, b)).comp (hx.prodMk_nhds hy)
  simpa only [Function.comp_def] using this
end Cone

variable [W.IsDense]
variable (D) in
theorem matrixPosOneDivPosOfNat (hp : 7 ≤ p) (h : IsWindowRangeWeight p γ) : Nonempty (BaseFamLimHjData D γ) := by
  choose δ X F lt using fun k : ℕ => matrixPos D hp h (Nat.one_div_pos_of_nat (n := k))
  exact ⟨⟨δ, X, hp, h.1, F, squeeze_zero (fun _ => MeasureTheory.integral_nonneg fun _ => sq_nonneg _)
    (fun k => (lt k).le) tendsto_one_div_add_atTop_nhds_zero_nat⟩⟩

theorem distEqMul_2 (hp : 7 ≤ p) {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E) (h : IsBoundedWeight p γ) (h' : IsBoundedWeight p γ') (hj : j ≤ n) :
    dist (low D n γ j E) (low D n γ' j E) ^ 2 = j * hasSumGtSum p γ γ' := by
  rw [integrableOnEqIoi, ← matrixEqPow, ← matrixEqPow, matrixEqMin_2 hp hE h h hj, matrixEqMin_2 hp hE h' h' hj, matrixEqMin_2 hp hE h h' hj,
    measurePrimeIdentity_3 h h', min_self]
  ring

namespace BaseFamLimHjData
variable (A : BaseFamLimHjData D γ) {E : MixedSampleSpace → ZMod (p ^ n)}

theorem tendstoGtLow (hj : j ≤ n) (hE : IsUniformLocal E) :
    Tendsto (fun k => low D n (A.δ k) j E) atTop (𝓝 (low D n γ j E)) := by
  refine tendsto_iff_dist_tendsto_zero.2 ?_
  have := (A.lim.const_mul (j : ℝ)).sqrt
  simp only [← distEqMul_2 (D := D) A.baseInProof hE A.coneAckMembershipNe (A.evalEqZero_3 _).coneAckMembershipNe hj, Real.sqrt_sq dist_nonneg] at this
  simpa only [dist_comm, mul_zero, Real.sqrt_zero] using this

theorem tendstoGtAtTop_57 {E : MixedSampleSpace → ZMod (p ^ j)} (hE : IsUniformLocal E) : Tendsto (fun k => A.X k j E) atTop (𝓝 (A.Z j E)) := by
  refine CauchySeq.tendsto_limUnder (Metric.cauchySeq_iff.2 fun ε hε => ?_)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (A.tendstoGtLow (le_refl j) hE).cauchySeq ε hε
  refine ⟨N, fun a ha b hb => ?_⟩
  have := (A.evalEqZero_3 a).distIdentity_11 A.baseInProof (A.evalEqZero_3 b) le_rfl hE
  rw [xIdentity_40, xIdentity_40] at this
  exact this.trans_lt (hN a ha b hb)
theorem tendstoGtAtTop_55 (hj : j ≤ n) (hE : IsUniformLocal E) :
    Tendsto (fun k => (A.X k j).up n E) atTop (𝓝 ((A.Z j).up n E)) := A.tendstoGtAtTop_57 (PrimeCharPCondition_3.polynomialIdentity_4 hj hE)

theorem matrixLow (hj : j ≤ n) (hE : IsUniformLocal E) : IsAsymptotic (truncEntropySum W n E) ((A.Z j).up n E) (low D n γ j E) :=
  leAntisymmGeOfTendsto (A.tendstoGtAtTop_55 hj hE) (A.tendstoGtLow hj hE) fun k => (A.evalEqZero_3 k).isOpenMemTarget A.baseInProof hj hE
theorem isOpenMemTarget {E : MixedSampleSpace → ZMod (p ^ j)} (hE : IsUniformLocal E) : IsAsymptotic (truncEntropySum W j E) (A.Z j E) (digitFiltration D j (fun _ => γ) E) := by
  have := A.matrixLow le_rfl hE
  rwa [xIdentity_40, low, IsDenseHjTheory.spanIdentityMemRangeEq (γ' := fun _ => γ) fun i hi => by simp [lowInProof_3, hi]] at this

theorem cardEqT (A' : BaseFamLimHjData D γ') (hj : j ≤ n) (hj' : j' ≤ n) (hE : IsUniformLocal E) :
    conePairing ((A.Z j).up n E) ((A'.Z j').up n E) = (min j j' : ℕ) * weightInner p γ γ' := by
  rw [← matrixEqMin_2 (D := D) A.baseInProof hE A.coneAckMembershipNe A'.coneAckMembershipNe hj]
  refine tendsto_nhds_unique (tendstoGtLim (A.tendstoGtAtTop_55 hj hE) (A'.tendstoGtAtTop_55 hj' hE)) ?_
  simp only [fun k => (A.evalEqZero_3 k).lowIdentity A.baseInProof (A'.evalEqZero_3 k) hj hj' hE]
  exact tendstoGtLim (A.tendstoGtLow hj hE) (A'.tendstoGtLow hj' hE)

theorem eNNRealLeMetric {E : MixedSampleSpace → ZMod (p ^ j)} (hE : IsUniformLocal E) : conePairing (entropyFiltration W E) (A.Z j E) = j * weightMass p γ := by
  rw [← matrixEqMul_22 (D := D) A.baseInProof hE A.coneAckMembershipNe le_rfl, ← xIdentity_40 (A.Z j)]
  refine tendsto_nhds_unique (tendstoGtLim tendsto_const_nhds (A.tendstoGtAtTop_55 le_rfl hE)) ?_
  simp only [fun k => (A.evalEqZero_3 k).eNNRealLeMetric A.baseInProof le_rfl hE]
  exact tendstoGtLim tendsto_const_nhds (A.tendstoGtLow le_rfl hE)

theorem aevalIff {E : MixedSampleSpace → ZMod (p ^ 0)} (hE : IsUniformLocal E) : A.Z 0 E = 0 := by
  have := A.cardEqT A le_rfl le_rfl hE
  rw [xIdentity_40, matrixEqPow, min_self, Nat.cast_zero, zero_mul] at this
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

theorem eqvRefl (j : ℕ) : IsCenteredEquivariant (A.Z j) where
  eqv g E hE := by
    refine tendsto_nhds_unique ((A.tendstoGtAtTop_57 hE).const_smul g) ?_
    simp only [fun k => (A.evalEqZero_3 k).eqv j g E hE]
    exact A.tendstoGtAtTop_57 (hE.locInProof g)
  isCentered E hE := matrixCondition_20 A.baseInProof hE (fun _ => A.coneAckMembershipNe) (A.isOpenMemTarget hE)

omit [W.IsDense] in
theorem mvPolynomialIdentity (β : (ZMod (p ^ j))ˣ) {E : MixedSampleSpace → ZMod (p ^ j)} (hE : IsUniformLocal E) : A.Z j (fun ω => β * E ω) = A.Z j E := by
  simp only [Z, fun k => (A.evalEqZero_3 k).unit j β E hE]

theorem mvPolynomialPolynomial_2 (i : Fin 2) (hj : j ≤ n) (hj' : j' ≤ n) (hi : j ≤ j' + i) :
    IsDenseHjTheory.LeShift ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((A.Z j).up n) ((A.Z j').up n) := fun E E' hE => by
  obtain ⟨h₁, h₂, -⟩ := indepIff.1 hE
  refine tendsto_nhds_unique (tendstoGeDist (A.tendstoGtAtTop_55 hj (indepIff.1 (IsDenseHjTheory.addGt_4 hE _)).1)
    (A.tendstoGtAtTop_55 hj' h₂)) ?_
  simp only [fun k => (A.evalEqZero_3 k).sh n j j' i hj hj' hi E E' hE]
  exact tendstoGeDist (A.tendstoGtAtTop_55 hj h₁) (A.tendstoGtAtTop_55 hj' h₂)

theorem tendstoNhdsUniqueLeRflEq {X : ∀ j, PrimePowerFiltrationRule W j} (F : FamImpl D γ X) {E : MixedSampleSpace → ZMod (p ^ j)} (hE : IsUniformLocal E) : A.Z j E = X j E := by
  rw [← xIdentity_40 (A.Z j), ← xIdentity_40 (X j)]
  refine tendsto_nhds_unique (A.tendstoGtAtTop_55 le_rfl hE) (tendsto_iff_dist_tendsto_zero.2 ?_)
  simp only [fun k => (A.evalEqZero_3 k).distIdentity_11 A.baseInProof F le_rfl hE]
  exact tendsto_iff_dist_tendsto_zero.1 (A.tendstoGtLow le_rfl hE)

end BaseFamLimHjData

end ArithmeticProofFramework.PrimePowerModules.EqvHjTheory
