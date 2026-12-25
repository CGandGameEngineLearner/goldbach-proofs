module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.UltralimitSequences.DistLeMul
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.UltralimitSequences.XBelow

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits

open UltrafilterFilterAtTopUniformOnData ProbabilityTheoryMeasurableIdTheory

private theorem valueNonneg_78 (n r : ℕ) : 0 ≤ inlEqOne n r := Real.sqrt_nonneg _

private theorem powIdentity_253 (n : ℕ) {r : ℕ} (hr : 0 < r) : (inlEqOne n r * r) ^ 2 = 32 * n * r + 64 * n ^ 2 := by
  have : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [mul_pow, inlEqOne, Real.sq_sqrt (by positivity)]
  field_simp

private theorem valueNonnegLeSqrtOfSqLeLe (n r : ℕ) : inlEqOne n r ≤ depthInProof_6 n r := by
  have h0 := valueNonneg_78 n r
  have h : inlEqOne n r ≤ √(8 * inlEqOne n r + 4 * inlEqOne n r ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  rw [depthInProof_6]
  linarith

namespace ConeActMulActionDepthData
variable {R : UltrafilterFilterAtTopUniformOnData} (W : ConeActMulActionDepthData R)

private theorem valueNonneg_79 : 0 ≤ W.z2Impl := mul_nonneg R.n.cast_nonneg W.hValuePos_7.le

theorem distLePow_36 {𝔭 : valuationSubringInProof} (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) {𝔖} (hc : W.RangeValuationSubringCondition 𝔭 𝔖) {r z} (hl : W.DepLamCondition 𝔭 𝔖 r z) {X L Y V : submoduleProjectiveVarieties}
    {realInProof_2 lowOnePoint} (hX : R.MeasureUniformOnCondition X realInProof_2) (hL : R.MeasureUniformOnCondition L lowOnePoint) (hX' : realInProof_2 ∈ 𝔖) (hL' : lowOnePoint ∈ 𝔖) (hY : ∀ i, Loc (Y i))
    {β : uniformOnInProof} (hβ : R.FilterExpCondition_2 β) (filterInProof_54 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0)
    (hLe : R.RealCondition_2 L (β • X + (𝔭.finInf ^ r) • Y)) (hb : R.BelowInProof Y fun i => Real.exp (z r i) / R.J i)
    (hbig : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |β i| * Real.exp (realInProof_2 i) ≤ Real.exp (z 0 i))
    (hV : R.MeasureUniformOnCondition V (z 0)) (hi : ∀ i, ProbabilityTheory.IndepFun (V i) (fun ω => (X i ω, L i ω, Y i ω)) productUniformMeasure) :
    dist (W.ν 𝔭 (W.ζ r X)) (W.ν 𝔭 (W.ζ r L)) ^ 2 ≤
      (32 * R.n * r + 64 * R.n ^ 2) * W.z2Impl + 8 * r * W.contDiffAtEqFderiv 𝔭 (W.ζ 1 V) (W.ζ r (V + β • X)) := by
  have d : ValuationSubringLocLocXData R 𝔭 r z X L Y realInProof_2 lowOnePoint β := ⟨hX, hL, hY, hβ, filterInProof_54, hLe, hb, hbig⟩
  have hi' : R.ProdRealCondition V ![X, L, Y] := zeroGtCongr (hV.1 ()) d.detLog fun i => by
    convert (hi i).comp (ψ := fun c : ℤ × ℤ × ℤ => ![c.1, c.2.1, c.2.2]) measurable_id Measurable.of_discrete using 1
    · rfl
    · funext ω α
      fin_cases α <;> rfl
  have h0 : 0 ≤ (32 * R.n * r + 64 * R.n ^ 2) * W.z2Impl + 8 * r * W.contDiffAtEqFderiv 𝔭 (W.ζ 1 V) (W.ζ r (V + β • X)) := by
    have := W.valueNonneg_79
    have := W.valueNonneg_101 hWeightedHomogeneousComponent (W.ζ 1 V) (W.ζ r (V + β • X))
    positivity
  refine (Real.le_sqrt dist_nonneg h0).1 (distLeE_5 W hWeightedHomogeneousComponent hc hX hL hX' hL' hY (hV.2.1 ()) (hl.1 0 r.zero_le).1 r
    fun V' hV' hi'' => Real.le_sqrt_of_sq_le ?_)
  rw [← addIdentity_218 W hWeightedHomogeneousComponent (X := X) (measureRealNonneg hV d.detLog hi' 0 hX) (measureRealNonneg hV' d.detLog hi'' 0 hX)
    (d.detLogBelow hV hi').1]
  exact d.polynomialIdentity_2 W hWeightedHomogeneousComponent hc hl hV' hi''

def TowerConstantsImpl (R : UltrafilterFilterAtTopUniformOnData) (𝔖 : Set (ℕ → ℝ)) (z : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, (fun i => z i + k * Real.log (2 * R.J i ^ 2 * R.P₀ i)) ∈ 𝔖

private theorem TowerConstantsImpl.zModIff {𝔖} {z : ℕ → ℝ} (h : TowerConstantsImpl R 𝔖 z) : z ∈ 𝔖 := by simpa using h 0

private theorem finGtAdd {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subInProof i) (hg : W.ValuationCondition 𝔖 P)
    {z} (hz : TowerConstantsImpl R 𝔖 z) (hs : R.FilterLogCondition z) (r : ℕ) :
    W.DepLamCondition (.fin P) 𝔖 r fun α i => z i + (r + 1 - α : ℕ) * zModGtSub R i := by
  refine ⟨fun α _ => ⟨hz _, addGt_19 hs _⟩, fun α hα => ?_⟩
  have up : ∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i ^ 2 * R.P₀ i * Real.exp (z i + (r + 1 - (α + 1) : ℕ) * zModGtSub R i) =
      Real.exp (z i + (r + 1 - α : ℕ) * zModGtSub R i) := by
    filter_upwards [tendstoFilter.eventually_ge_atTop 1] with i hJImpl
    rw [← expEqPow_3 hJImpl, ← Real.exp_add, show r + 1 - α = r + 1 - (α + 1) + 1 by omega]
    push_cast
    ring_nf
  refine ⟨hg.2.2 _ (hz _) _ (hz _) (up.mono fun i hi => hi.le), ?_⟩
  filter_upwards [up, hP, tendstoFilter.eventually_ge_atTop 1] with i hi hPi hJImpl
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) hi.le
  have hle : (P i : ℝ) ≤ 2 * R.P₀ i := by exact_mod_cast (R.primeLePow hPi hJImpl).2.2.2
  calc R.J i * ((valuationSubringInProof.fin P).finInf i : ℝ) = R.J i * P i := by simp [valuationSubringInProof.finInf]
    _ ≤ R.J i ^ 2 * (2 * R.P₀ i) := by
      gcongr
      exact le_self_pow₀ hJImpl two_ne_zero
    _ = 2 * R.J i ^ 2 * R.P₀ i := by ring

private theorem expBound_49 (z : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i * Real.exp (z i) ≤ Real.exp (z i + k * zModGtSub R i) := by
  filter_upwards [tendstoFilter.eventually_ge_atTop 1] with i hJImpl
  rw [Real.exp_add, Real.exp_nat_mul, expEqPow_3 hJImpl, mul_comm]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_self_pow₀ (oneLePow_5 hJImpl) (by omega))) (Real.exp_pos _).le
  calc 2 * R.J i = 2 * R.J i * 1 := (mul_one _).symm
    _ ≤ 2 * R.J i ^ 2 * R.P₀ i := by
      gcongr
      exacts [le_self_pow₀ hJImpl two_ne_zero, oneLePowLeCeilLe hJImpl]

theorem distLeMul_64 {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subInProof i) (hg : W.ValuationCondition 𝔖 P) {z}
    (hz : TowerConstantsImpl R 𝔖 z) {X X₂ : submoduleProjectiveVarieties} (h : R.MeasureUniformOnCondition X z) (h₂ : R.MeasureUniformOnCondition X₂ z) {r : ℕ} (hr : 0 < r)
    (hc : R.RealZMODCondition (fun i => P i ^ r) X X₂) :
    dist (W.ν (.fin P) (W.ζ r X)) (W.ν (.fin P) (W.ζ r X₂)) ≤ inlEqOne R.n r * r * √W.z2Impl := by
  have hl := W.finGtAdd hP hg hz (h.2.1 ()) r
  set Q : ℕ → ℕ := fun i => P i ^ r
  have naturalInProof_2 := locInProof_20 Q (h.1 ()) (h₂.1 ())
  have l : ∀ α i, Loc (![X, X₂, adjoinRootMaximalIdeal Q X X₂] α i) := fun α i => by
    fin_cases α
    exacts [h.1 () i, h₂.1 () i, naturalInProof_2 i]
  obtain ⟨V, hV, hi⟩ := indepFunGt l (hl.1 0 r.zero_le).2
  have hbig : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z i) ≤ Real.exp (z i + (r + 1 - 0 : ℕ) * zModGtSub R i) := by
    filter_upwards [expBound_49 (R := R) z (k := r + 1 - 0) (by omega), IndexOfDiscreteTheory.valuePos_18] with i hi hJImpl
    linarith [mul_pos hJImpl (Real.exp_pos (z i))]
  have d : ValuationSubringLocLocXData R (.fin P) r (fun α i => z i + (r + 1 - α : ℕ) * zModGtSub R i) X X₂ (adjoinRootMaximalIdeal Q X X₂) z z 1 := by
    refine ⟨h, h₂, naturalInProof_2, cGt 1, Eventually.of_forall fun _ => one_ne_zero, ?_, belowInProof_6 Q h h₂ ?_, ?_⟩
    · have e : (valuationSubringInProof.fin P).finInf ^ r = coeffEqSupport Q := funext fun i => by simp [valuationSubringInProof.finInf, Q]
      rw [one_smul, e]
      exact realCondition hc
    · filter_upwards [expBound_49 (R := R) z (k := r + 1 - r) (by omega), IndexOfDiscreteTheory.valuePos_18] with i hi hJImpl
      rw [le_div_iff₀ hJImpl]
      linarith
    · simpa using hbig
  have h6Impl := W.distLePow_36 (finInProof_4 hP) hg.1 hl h h₂ hz.zModIff hz.zModIff naturalInProof_2 d.exp d.ne d.form d.below d.factorialBound hV fun i =>
    (hi i).comp (ψ := fun x : Fin 3 → ℤ => (x 0, x 1, x 2)) measurable_id Measurable.of_discrete
  have hi' : R.ProdRealCondition V ![X, X₂, adjoinRootMaximalIdeal Q X X₂] := zeroGtCongr (hV.1 ()) l hi
  have cVImpl : R.LocMeasureCondition_2 ![V, X] _ := measureRealNonneg hV l hi' 0 h
  have evalEqZero_3 : FamImpl R ![V + (1 : uniformOnInProof) • X, V] :=
    famInProof_17 (.famInProof_2 (finCasesInProof cVImpl)) d.exp d.ne (d.detLogBelow hV hi').1
  rw [one_smul] at evalEqZero_3 h6Impl
  have clean : W.ScalarColumnImageDepCondition (.fin P) (Set.range (W.K ![V + X, V])) :=
    hg.2.1 _ _ cVImpl (Fin.forall_fin_two.2 ⟨(hl.1 0 r.zero_le).1, hz.zModIff⟩) hbig
  have hcd : W.contDiffAtEqFderiv (.fin P) (W.ζ 1 V) (W.ζ r (V + X)) = 0 := clean _ (rangeMembership_6 W evalEqZero_3 r 0) _ (rangeMembership_6 W evalEqZero_3 1 1)
  rw [hcd, mul_zero, add_zero, ← powIdentity_253 R.n hr, ← Real.sq_sqrt W.valueNonneg_79, ← mul_pow] at h6Impl
  exact (pow_le_pow_iff_left₀ dist_nonneg
    (mul_nonneg (mul_nonneg (valueNonneg_78 _ _) r.cast_nonneg) (Real.sqrt_nonneg _)) two_ne_zero).1 h6Impl

private theorem distLePow_44 {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subInProof i) (hg : W.ValuationCondition 𝔖 P) {x y}
    (hx : TowerConstantsImpl R 𝔖 x) (hy : TowerConstantsImpl R 𝔖 y) {X X' Y : submoduleProjectiveVarieties} (h : R.LocMeasureCondition_2 ![X, Y] ![x, y])
    (h' : R.LocMeasureCondition_2 ![X', Y] ![x, y]) {r : ℕ} (hr : 0 < r) (hc : R.RealZMODCondition (fun i => P i ^ r) X X') :
    dist (W.ν (.fin P) (W.ζ r X ⊞ W.ζ r Y)) (W.ν (.fin P) (W.ζ r X' ⊞ W.ζ r Y)) ≤
      √(8 * inlEqOne R.n r + 4 * inlEqOne R.n r ^ 2) * r * √W.z2Impl := by
  have evalEqZero_3 := FamImpl.famInProof_2 h
  have p : matrixInProof (W.ζ r X) (W.ζ r Y) = 0 := matrixEqZero_50 W evalEqZero_3 zero_ne_one r r
  have p' : matrixInProof (W.ζ r X') (W.ζ r Y) = 0 := matrixEqZero_50 W (.famInProof_2 h') zero_ne_one r r
  have hcd : W.contDiffAtEqFderiv (.fin P) (W.ζ r Y) (W.ζ r X) = 0 :=
    hg.1 _ _ h (Fin.forall_fin_two.2 ⟨hx.zModIff, hy.zModIff⟩) _ (rangeMembership_6 W evalEqZero_3 r 0) _ (rangeMembership_6 W evalEqZero_3 r 1)
  have h4 := distLePow_3 W (finInProof_4 hP) (p.trans p'.symm).le (W.distLeMul_64 hP hg hx (h.addGtLog 0) (h'.addGtLog 0) hr hc)
  rw [hcd, show idealEqLog (W.ζ r Y) = _ from W.mulIdentity_122 (h.addGtLog 1) r, NNReal.coe_natCast] at h4
  have h0 := valueNonneg_78 R.n r
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 (h4.trans_eq ?_)
  rw [mul_assoc √_, mul_pow √_, Real.sq_sqrt (by positivity)]
  ring

private theorem distLeMul_71 {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subInProof i) (hg : W.ValuationCondition 𝔖 P) {x y}
    (hx : TowerConstantsImpl R 𝔖 x) (hy : TowerConstantsImpl R 𝔖 y) {X Y X₂ Y₂ : submoduleProjectiveVarieties} (h : R.LocMeasureCondition_2 ![X, Y] ![x, y])
    (h₂ : R.LocMeasureCondition_2 ![X₂, Y₂] ![x, y]) {r : ℕ} (hr : 0 < r) (hX : R.RealZMODCondition (fun i => P i ^ r) X X₂)
    (hY : R.RealZMODCondition (fun i => P i ^ r) Y Y₂) :
    dist (W.ν (.fin P) (W.ζ r X ⊞ W.ζ r Y)) (W.ν (.fin P) (W.ζ r X₂ ⊞ W.ζ r Y₂)) ≤ depthInProof_6 R.n r * r * √W.z2Impl := by
  obtain ⟨X₃, c₁, c₂, e₁, e₂⟩ := existsRealZMODCondition h h₂ _ (oneLeExp hP (h.2.1 0) r) hX
  have s₁ := W.distLePow_44 hP hg hx hy h c₁ hr e₁
  have s₂ := W.distLePow_44 hP hg hy hx (finCasesInProof c₁) (finCasesInProof c₂) hr hY
  have s₃ := W.distLePow_44 hP hg hx hy c₂ h₂ hr e₂
  rw [MetricSpaceZeroMulActionCombClass.boxMidIdentityEq (W.ζ r Y), MetricSpaceZeroMulActionCombClass.boxMidIdentityEq (W.ζ r Y₂)] at s₂
  refine (dist_triangle4 _ _ _ _).trans ((add_le_add_three s₁ s₂ s₃).trans_eq ?_)
  rw [depthInProof_6]
  ring

theorem distLeMul_41 {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subInProof i) (hg : W.ValuationCondition 𝔖 P) {σ : Type}
    [Fintype σ] (hσ : Fintype.card σ ≤ 2) {z : σ → ℕ → ℝ} (hz : ∀ α, TowerConstantsImpl R 𝔖 (z α) ∧ 0 < R.logHeightLeFinrank_2 (z α))
    {Z Z₂ : σ → submoduleProjectiveVarieties} (h : R.LocMeasureCondition_2 Z z) (h₂ : R.LocMeasureCondition_2 Z₂ z) {r : ℕ} (hr : 0 < r)
    (hc : ∀ α, R.RealZMODCondition (fun i => P i ^ r) (Z α) (Z₂ α)) :
    dist (W.ν (.fin P) ((r : ℝ≥0) • W.K Z fun p => top R.n 1 p.2))
      (W.ν (.fin P) ((r : ℝ≥0) • W.K Z₂ fun p => top R.n 1 p.2)) ≤ depthInProof_6 R.n r * r * √W.z2Impl := by
  have scale : ∀ {Z : σ → submoduleProjectiveVarieties}, FamImpl R Z →
      (r : ℝ≥0) • W.K Z (fun p => top R.n 1 p.2) = W.K Z fun p => top R.n r p.2 := fun hZImpl => by
    rw [← W.combIdentityFamEq hZImpl]
    exact congrArg (W.K _) (funext fun p => by simp [top])
  have evalEqZero_3 := FamImpl.famInProof_2 h
  have hFamIdentity_13 := FamImpl.famInProof_2 h₂
  rw [scale evalEqZero_3, scale hFamIdentity_13]
  have hcases : Fintype.card σ = 0 ∨ Fintype.card σ = 1 ∨ Fintype.card σ = 2 := by omega
  rcases hcases with hk | hk | hk
  · have := Fintype.card_eq_zero_iff.1 hk
    rw [Subsingleton.elim Z₂ Z, dist_self]
    exact mul_nonneg (mul_nonneg ((valueNonneg_78 _ _).trans (valueNonnegLeSqrtOfSqLeLe _ _)) r.cast_nonneg) (Real.sqrt_nonneg _)
  · let e : Unit ≃ σ := Fintype.equivOfCardEq (by simp [hk])
    rw [← W.toEmbeddingAbsurdGt evalEqZero_3 e, ← W.toEmbeddingAbsurdGt hFamIdentity_13 e]
    refine (W.distLeMul_64 hP hg (hz (e ())).1 (h.addGtLog _) (h₂.addGtLog _) hr (hc _)).trans ?_
    gcongr
    exact valueNonnegLeSqrtOfSqLeLe _ _
  · let e : Fin 2 ≃ σ := Fintype.equivOfCardEq (by simp [hk])
    have pair : ∀ {β : Type} (f : σ → β), f ∘ e = ![f (e 0), f (e 1)] := fun f =>
      funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    have c : R.LocMeasureCondition_2 (Z ∘ e) (z ∘ e) := h.comp e.toEmbedding
    have c₂ : R.LocMeasureCondition_2 (Z₂ ∘ e) (z ∘ e) := h₂.comp e.toEmbedding
    rw [← W.toEmbeddingAbsurdGt evalEqZero_3 e, ← W.toEmbeddingAbsurdGt hFamIdentity_13 e]
    rw [pair, pair] at c c₂
    rw [pair, pair, topIdentity_23 W (.famInProof_2 c), topIdentity_23 W (.famInProof_2 c₂)]
    exact W.distLeMul_71 hP hg (hz _).1 (hz _).1 c c₂ hr (hc _) (hc _)
end ConeActMulActionDepthData
theorem tendstoAtTop_8 (n : ℕ) : Tendsto (depthInProof_6 n) atTop (𝓝 0) := by
  have inner : Tendsto (fun r : ℕ => (32 * n / r + 64 * n ^ 2 / r ^ 2 : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (32 * n : ℝ)).add
      (tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp (tendsto_natCast_atTop_atTop (R := ℝ))))
  have h : Tendsto (inlEqOne n) atTop (𝓝 0) := by
    unfold inlEqOne
    simpa using inner.sqrt
  unfold depthInProof_6
  simpa using ((h.const_mul 8).add ((h.pow 2).const_mul 4)).sqrt.const_mul 3

end ArithmeticProofFramework.Ultralimits
