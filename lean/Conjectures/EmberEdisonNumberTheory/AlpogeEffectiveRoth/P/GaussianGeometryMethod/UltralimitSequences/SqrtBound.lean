module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.UltralimitSequences.MvPolynomialIdentity

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits.AsymptoticsMeasureRealNonnegTheory
variable {R : UltrafilterFilterAtTopUniformOnData} {a b c : ℕ → ℕ}

noncomputable def subringIdentity (W : DistGtValuationSubringFilterDepth R a b c) (d : DistGtValuationSubringFilterDepth.BaseRedAlgebraMapOnFunData R) (k : d.ι) : W.X :=
  W.K (fun α : {α // d.detEqFromCols α = k} => d.Z α) fun p => top R.n 1 p.2

noncomputable def sqrtBound (d : DistGtValuationSubringFilterDepth.BaseRedAlgebraMapOnFunData R) : Set (ℕ → ℝ) :=
  Set.range fun p : d.σ × ℕ => fun i => d.z p.1 i + p.2 * Real.log (2 * R.J i ^ 2 * R.P₀ i)

theorem unionEqNumberField (W : DistGtValuationSubringFilterDepth R a b c) (d : DistGtValuationSubringFilterDepth.BaseRedAlgebraMapOnFunData R) {N : ℕ → ℕ} (hN : R.FilterExpCondition_2 (coeffEqSupport N))
    (inlInr : ∀ i, 0 < N i) {m : ℕ} (l : Fin m → d.ι) {w : ℝ} (hw : 0 < w) {r : ℕ} (hr : 0 < r)
    (ht : ∀ k, ∑ β with l β = k, r * w < d.t k) :
    ∃ (u : Fin m → ℕ → ℕ) (pt : ∀ β, W.B (.fin (u β))), (∀ β, (valuationSubringInProof.fin (u β)).SubringLamCondition R ∧ (valuationSubringInProof.fin (u β)).depth R = w) ∧
      (∀ i, Pairwise fun β β' => Nat.Coprime (u β i) (u β' i)) ∧ (∀ β i, Squarefree (u β i)) ∧
      (∀ β i, Nat.Coprime (u β i) (N i)) ∧
      (∃ H : Fin m → Set ProjectiveVarietiesImpl, UltrafilterFilterAtTopUniformOnData.ProjectiveVarietiesPairwiseCondition H ∧ ∀ β, ∀ g ∈ H β, g • pt β = pt β) ∧
      ∀ β, dist (pt β) (W.ν _ ((r : ℝ≥0) • subringIdentity W d (l β))) ≤ depthInProof_6 R.n r * r * √W.toConeActMulActionDepthData.z2Impl := by
  obtain ⟨𝒢, hIcoInclusion, hDepGtIdentity, hgood⟩ := W.good (sqrtBound d) (Set.countable_range _)
  obtain ⟨Ps, hPs, hdisj, hoff, hTendstoGtLog⟩ := R.pairwiseGtDisjoint_2 𝒢 hIcoInclusion hDepGtIdentity N hN inlInr m hw
  have prime : ∀ β i, ∀ P ∈ Ps β i, P.Prime := fun β i P hP => (Finset.mem_filter.1 (hIcoInclusion i (hPs β i hP))).2
  have hcop : ∀ i, Pairwise fun β β' => Nat.Coprime (∏ P ∈ Ps β i, P) (∏ P ∈ Ps β' i, P) := fun i β β' h =>
    Nat.Coprime.prod_left fun P hP => Nat.Coprime.prod_right fun P' hP' =>
      (Nat.coprime_primes (prime β i P hP) (prime β' i P' hP')).2 ((hdisj i h).forall_ne_finset hP hP')
  obtain ⟨H, hH, hcongrImpl⟩ := mulLeCard_2 d l (u := fun β i => ∏ P ∈ Ps β i, P)
    (fun β i => Finset.prod_pos fun P hP => (prime β i P hP).pos) hw hTendstoGtLog hcop hr ht
  have point := fun β => (hH.projectiveVarietiesIdentity β).elim fun G hG => (mvPolynomialIdentity_10 W.toConeActMulActionDepthData (𝔖 := sqrtBound d)
    (fun i => (hPs β i).trans (hIcoInclusion i)) (fun P hP => hgood P (hP.mono fun i hi => hPs β i hi))
    (finInProof_6 hw (hTendstoGtLog β)) ((Fintype.card_subtype _).trans_le (d.card (l β)))
    (fun α => ⟨fun k => ⟨(α, k), rfl⟩, d.valuePos_32 α⟩) (d.hElimGt (l β)) hr G
    fun g hg α => hcongrImpl β g (hG ▸ hg) α α.2).imp fun p hp =>
      And.intro (fun g (hg : g ∈ H β) => hp.1 g (by rwa [← hG] at hg)) hp.2
  choose pt fix isOpenMemTarget using point
  refine ⟨fun β i => ∏ P ∈ Ps β i, P, pt, fun β => ⟨finInProof_6 hw (hTendstoGtLog β), UltrafilterFilterAtTopUniformOnData.limsupENNRealIdentity (hTendstoGtLog β)⟩, hcop,
    fun β i => ?_, fun β i => ?_, ⟨H, hH, fix⟩, isOpenMemTarget⟩
  · refine Finset.squarefree_prod_of_pairwise_isCoprime (fun P hP P' hP' h => ?_)
      fun P hP => (prime β i P hP).squarefree
    exact Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (prime β i P hP) (prime β i P' hP')).2 h)
  · exact Nat.Coprime.prod_left fun P hP => (prime β i P hP).coprime_iff_not_dvd.2 (hoff β i P hP)

theorem matrixBound_96 (W : ConeActMulActionDepthData R) {𝔭 : valuationSubringInProof} (h : 𝔭.SubringLamCondition R) (x ω : W.X) (r : ℝ≥0) {p : W.B 𝔭} {e : ℝ}
    (isOpenMemTarget : dist p (W.ν 𝔭 (r • ω)) ≤ e) : r * matrixInProof x ω - idealEqLog x * e ≤ W.limUnderAtTop 𝔭 x p := by
  have h₁ := W.matrixBound_9 𝔭 x (r • ω) h
  have h₂ := W.lamLeDist h x (W.ν 𝔭 (r • ω)) p
  have h₃ := mul_le_mul_of_nonneg_left isOpenMemTarget (dist_nonneg : 0 ≤ idealEqLog x)
  rw [MetricSpaceZeroMulActionCombClass.matrixIdentity_90] at h₁
  rw [dist_comm] at h₂
  linarith

theorem distLeAdd_21 (W : ConeActMulActionDepthData R) {𝔭 : valuationSubringInProof} (h : 𝔭.SubringLamCondition R) (ω : W.X) (r : ℝ≥0) {p : W.B 𝔭} {e : ℝ}
    (isOpenMemTarget : dist p (W.ν 𝔭 (r • ω)) ≤ e) : dist p (W.ν 𝔭 0) ≤ r * idealEqLog ω + e := by
  have h₁ := dist_triangle p (W.ν 𝔭 (r • ω)) (W.ν 𝔭 0)
  rw [W.hDistIdentity_3 𝔭 _ h, MetricSpaceZeroMulActionCombClass.valuationIdentity_3] at h₁
  linarith

theorem subringIdentityLeMatrix (W : DistGtValuationSubringFilterDepth R a b c) (d : DistGtValuationSubringFilterDepth.BaseRedAlgebraMapOnFunData R) {s : d.ι → ℝ} {v : ℝ}
    (hs : ∀ k, |d.t k - s k| ≤ v) (x : W.X) :
    W.submoduleRatFunc d x - v * (∑ k, idealEqLog (subringIdentity W d k)) * idealEqLog x ≤ ∑ k, s k * matrixInProof x (subringIdentity W d k) := by
  rw [DistGtValuationSubringFilterDepth.submoduleRatFunc, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have h := mul_le_mul (hs k) (MetricSpaceZeroMulActionCombClass.matrixLeMul x (subringIdentity W d k)) (abs_nonneg _) ((abs_nonneg _).trans (hs k))
  rw [← abs_mul] at h
  have := (le_abs_self _).trans h
  unfold subringIdentity at this ⊢
  linarith

theorem tNeZMod (W : DistGtValuationSubringFilterDepth R a b c) (d : DistGtValuationSubringFilterDepth.BaseRedAlgebraMapOnFunData R) {N : ℕ → ℕ} (hN : R.FilterExpCondition_2 (coeffEqSupport N))
    (inlInr : ∀ i, 0 < N i) {r : ℕ} (hr : 0 < r) {v : ℝ} (hvImpl : 0 < v) :
    ∃ τ : W.toConeActMulActionDepthData.CharZeroInjectiveCondition, (∀ k i, Nat.Coprime (τ.u k i) (N i)) ∧ τ.m * v ≤ ∑ k, d.t k ∧
      τ.𝔞 = v * (∑ k, idealEqLog (subringIdentity W d k) + depthInProof_6 R.n r * √W.toConeActMulActionDepthData.z2Impl) ∧
      ∀ x, W.submoduleRatFunc d x - (v * ∑ k, idealEqLog (subringIdentity W d k) + (∑ k, d.t k) * (depthInProof_6 R.n r * √W.toConeActMulActionDepthData.z2Impl)) * idealEqLog x ≤
        τ.mvPolynomialInProof_4 x := by
  choose B hB hB' using fun k => expBound_23 (d.valuePos_5 k) hvImpl
  obtain ⟨m, l, hl⟩ := logPos_3 B
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have hrw : r * (v / r) = v := mul_div_cancel₀ v hr'.ne'
  have fibre : ∀ k, ∑ β with l β = k, r * (v / r) < d.t k := fun k => by
    rw [hrw, Finset.sum_filter, hl fun k' => if k' = k then v else 0]
    simpa using hB k
  obtain ⟨u, pt, ok, isRelPrimeBind, squarefreePull, off, fixed, isOpenMemTarget⟩ := unionEqNumberField W d hN inlInr l (div_pos hvImpl hr') hr fibre
  set e := depthInProof_6 R.n r * √W.toConeActMulActionDepthData.z2Impl with he
  have he0 : 0 ≤ e := by
    rw [he, depthInProof_6]
    positivity
  have valuationIff_2 : ∀ β, dist (pt β) (W.ν _ ((r : ℝ≥0) • subringIdentity W d (l β))) ≤ r * e := fun β =>
    (isOpenMemTarget β).trans_eq (by rw [he]; ring)
  have count : m * v ≤ ∑ k, d.t k := by
    have := hl fun _ => v
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at this
    exact this.trans_le (Finset.sum_le_sum fun k _ => (hB k).le)
  have hValuationSubringBound : ∀ β, (valuationSubringInProof.fin (u β)).depth R * dist (pt β) (W.ν _ 0) ≤ v * (∑ k, idealEqLog (subringIdentity W d k) + e) := fun β => by
    have h₁ := distLeAdd_21 W.toConeActMulActionDepthData (ok β).1 _ _ (valuationIff_2 β)
    have h₂ : idealEqLog (subringIdentity W d (l β)) ≤ ∑ k, idealEqLog (subringIdentity W d k) :=
      Finset.single_le_sum (f := fun k => idealEqLog (subringIdentity W d k)) (fun _ _ => dist_nonneg) (Finset.mem_univ _)
    rw [(ok β).2, div_mul_eq_mul_div, div_le_iff₀ hr', mul_assoc]
    refine mul_le_mul_of_nonneg_left (h₁.trans ?_) hvImpl.le
    rw [NNReal.coe_natCast, ← mul_add, mul_comm]
    gcongr
  refine ⟨⟨m, u, pt, fun β => (ok β).1, fun β β' h => Eventually.of_forall fun i => isRelPrimeBind i h, squarefreePull, fixed, _, hValuationSubringBound⟩,
    off, count, rfl, fun x => ?_⟩
  have one : ∀ β, v * matrixInProof x (subringIdentity W d (l β)) - v * (e * idealEqLog x) ≤ (valuationSubringInProof.fin (u β)).depth R * W.limUnderAtTop _ x (pt β) :=
    fun β => by
      rw [(ok β).2]
      refine le_trans (le_of_eq ?_)
        (mul_le_mul_of_nonneg_left (matrixBound_96 W.toConeActMulActionDepthData (ok β).1 x _ _ (valuationIff_2 β)) (div_pos hvImpl hr').le)
      rw [NNReal.coe_natCast]
      field_simp
  have total := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => one β
  rw [Finset.sum_sub_distrib, hl fun k => v * matrixInProof x (subringIdentity W d k), Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, ← mul_assoc] at total
  have round := subringIdentityLeMatrix W d (s := fun k => B k * v) (v := v)
    (fun k => abs_le.2 ⟨by linarith [hB k], by linarith [hB' k]⟩) x
  have tail := mul_le_mul_of_nonneg_right count (mul_nonneg he0 (dist_nonneg : 0 ≤ idealEqLog x))
  simp only [mul_assoc] at round total tail
  refine le_trans ?_ total
  linarith

end ArithmeticProofFramework.Ultralimits.AsymptoticsMeasureRealNonnegTheory
