module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.ExistsLift
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.FiltrationSystems.ValNeOfNeDown
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.OnePointComm

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits.CombToNNRealTheory
open RadialMetricAction ResidueGeometry Function

variable {p : ℕ} [Fact p.Prime] [NeZero p]

omit [NeZero p] in
theorem injectiveGtZMod : Injective (onePointAlgebraicClosure (p := p)) := fun _ _ h =>
  (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h)

def rangeBound (T : Finset (ZMod p)) : Finset (OnePoint (AlgebraicClosure (ZMod p))) := T.map ⟨onePointAlgebraicClosure, injectiveGtZMod⟩

def invFunInProof_3 {X : Type*} (z : ZMod p → X) (v : OnePoint (AlgebraicClosure (ZMod p))) : X := z (invFun onePointAlgebraicClosure v)

omit [NeZero p] in
@[simp] theorem invFunIdentity {X : Type*} (z : ZMod p → X) (s : ZMod p) : invFunInProof_3 z (onePointAlgebraicClosure s) = z s :=
  congrArg z (leftInverse_invFun injectiveGtZMod s)

omit [NeZero p] in
theorem coeffEqRange {X : Type*} (T : Finset (ZMod p)) (z : ZMod p → X) (f : _ → X → ℝ) :
    ∑ v ∈ rangeBound T, f v (invFunInProof_3 z v) = ∑ t ∈ T, f (onePointAlgebraicClosure t) (z t) := by
  rw [rangeBound, Finset.sum_map]
  exact Finset.sum_congr rfl fun t _ => congrArg _ (invFunIdentity z t)

variable {W : ResidueGeometry.ResidueGaussianGeometry p}

def expMemC (T : Finset (ZMod p)) (z : ZMod p → W.M.F) (s : ZMod p) : W.M.F := frobeniusLimit p (rangeBound T) (invFunInProof_3 z) (onePointAlgebraicClosure s)

omit [NeZero p] in
theorem sumBound_29 (T : Finset (ZMod p)) (z : ZMod p → W.M.F) (s : ZMod p) :
    RadialMetricAction.radius (expMemC T z s) ≤ ∑ t ∈ T, RadialMetricAction.radius (z t) :=
  (sumBound_5 p _ _ _).trans_eq (coeffEqRange T z fun _ => RadialMetricAction.radius)

omit [NeZero p] in
theorem matrixBound_62 (T : Finset (ZMod p)) (z : ZMod p → W.M.F) (s : ZMod p) (u : W.M.F) :
    ∑ t ∈ T, RadialMetricAction.conePairing (z t) u ≤ RadialMetricAction.conePairing (expMemC T z s) u :=
  (coeffEqRange T z fun _ x => RadialMetricAction.conePairing x u).ge.trans (matrixBound_6 p _ _ _ u)

omit [NeZero p] in
theorem evalIdentityEqUniv {k : ℕ} {N : Fin k → ZMod p} (hN : Injective N) (z : ZMod p → W.M.F) (s : ZMod p) :
    evalIdentity_7 p (fun v => onePointAlgebraicClosure (N v)) (fun v => z (N v)) (onePointAlgebraicClosure s) = expMemC (Finset.univ.map ⟨N, hN⟩) z s := by
  have statement_eq_proof_type : ∀ inst : DecidableEq (OnePoint (AlgebraicClosure (ZMod p))),
      (Finset.univ.image fun v => onePointAlgebraicClosure (N v)) = rangeBound (Finset.univ.map ⟨N, hN⟩) := by
    intro _
    ext v
    simp [rangeBound]
  rw [evalIdentity_7, statement_eq_proof_type _, expMemC]
  refine rangeConditionOnePointEq p _ _ _ _ fun v hvImpl => ?_
  obtain ⟨_, ht, rfl⟩ := Finset.mem_map.1 hvImpl
  obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 ht
  exact ((injectiveGtZMod.comp hN).extend_apply _ _ t).trans (invFunIdentity z _).symm

omit [NeZero p] in
theorem distLeMatrix_18 {T T' : Finset (ZMod p)} (hd : Disjoint T T') (h3 : 3 ≤ T'.card) (a r q : ZMod p → W.M.F)
    (h0 : ∀ v, (a v).firstMoment = 0 ∧ (r v).firstMoment = 0 ∧ (q v).firstMoment = 0) (ξ : ℝ≥0) (hξ : (T'.card : ℝ) - 2 ≤ ξ)
    (s : ZMod p) :
    ∑ v ∈ T, (RadialMetricAction.radius (expMemC T' q s) ^ 2 / ξ - dist (a v) (ξ⁻¹ • expMemC T' q v) * RadialMetricAction.radius (expMemC T' q s) +
        ∑ t ∈ T', RadialMetricAction.conePairing (q t) (r v)) -
      RadialMetricAction.radius (expMemC T' q s) * (∑ t ∈ T', RadialMetricAction.radius (q t) - RadialMetricAction.radius (expMemC T' q s)) ≤
    RadialMetricAction.conePairing (expMemC T (fun v => a v ⊞₂ r v) s) (expMemC T' q s) := by
  have := distLeMatrix_3 p W.mass (rangeBound T) (rangeBound T') ((Finset.disjoint_map _).2 hd) (by rwa [rangeBound, Finset.card_map])
    (invFunInProof_3 a) (invFunInProof_3 r) (invFunInProof_3 q) (fun v => h0 _) ξ (by rwa [rangeBound, Finset.card_map]) (onePointAlgebraicClosure s)
  simp only [rangeBound, Finset.sum_map, Embedding.coeFn_mk, invFunIdentity] at this
  exact this

variable {n : ℕ} {η : ℝ} {Λ : Finset ℝ} (𝒥 : ResidueGeometry.ExpSymSubmoduleValuationSubringData W n η Λ) {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}
  {E : σ → MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal fun ω δ => E δ ω) (hNeInProof : α ≠ γ)
include hE

theorem matrixIdentity_95 (w w' : σ × Λ × Fin n → ℝ≥0) : RadialMetricAction.conePairing (𝒥.comb E w) (𝒥.comb E w') = natDegreeIdentity η w w' :=
  𝒥.gram E w w' hE

theorem combIdentity_4 (w : σ × Λ × Fin n → ℝ≥0) : RadialMetricAction.radius (𝒥.comb E w) ^ 2 = natDegreeIdentity η w w := by
  rw [← matrixEqPow, matrixIdentity_95 𝒥 hE]

theorem combLeSum (h0 : 0 ≤ windowMass η) (h1 : windowMass η ≤ 1) (w : σ × Λ × Fin n → ℝ≥0) :
    RadialMetricAction.radius (𝒥.comb E w) ≤ n * ∑ q, (w q : ℝ) :=
  le_of_sq_le_sq (combIdentity_4 𝒥 hE w ▸ expIff h0 h1 w) (by positivity)

include hNeInProof

theorem polynomialEqComb (l : Λ) (j : Fin n) (s : ZMod p) :
    𝒥.polynomialInProof_2 l j (E α) (E γ) s = 𝒥.comb (aevalNeIdeal E α γ s) (existsMatrixTrace α γ l j) := by
  have inj : Injective ![α, γ] := by
    intro i i' h
    fin_cases i <;> fin_cases i' <;> simp_all [eq_comm]
  rw [𝒥.sub (aevalNeIdeal E α γ s) ⟨_, inj⟩ (existsMatrixTrace α γ l j) (zModInfty hE hNeInProof s) fun q hq =>
    valueEqZero_311 (fun h => hq ⟨0, h.symm⟩) (fun h => hq ⟨1, h.symm⟩) _ _ _ _]
  refine congrArg₂ 𝒥.comb (?_ : ![matrixZMod_5 E α γ s, E γ] = _) ?_
  · funext i
    fin_cases i
    · simp [aevalNeIdeal]
    · simp [aevalNeIdeal, update_of_ne hNeInProof.symm]
  · funext ⟨i, l', j'⟩
    fin_cases i
    · simp [zModIdentity_87 hNeInProof, zMod_3, ite_and]
    · simp [zModIdentity_74 hNeInProof, zMod_3, ite_and]

theorem toNNRealComb_2 (hK : 𝒥.SubmoduleZModCondition_2) (l : Λ) (j : Fin n) {T : Finset (ZMod p)} (h3 : 3 ≤ T.card) (s : ZMod p) :
    let q := fun t => (lo η l).toNNReal • 𝒥.comb (aevalNeIdeal E α γ t) (existsMatrixTrace α γ l j)
    RadialMetricAction.radius (expMemC T q s) ^ 2 = T.card ^ 2 * lo η l ^ 2 * (2 * j + 1) * windowMass η -
      2 * T.card * lo η l * (hiEnd η l - lo η l) + (hiEnd η l ^ 2 - lo η l ^ 2) ∧
    dist (expMemC T q s) ((T.card : ℝ≥0) • q s) ^ 2 = hiEnd η l ^ 2 - lo η l ^ 2 := by
  intro q
  have := hK l j (E α) (E γ) (T.map ⟨(↑), OnePoint.coe_injective⟩) s (coordGt_2 hE hNeInProof) (by rwa [Finset.card_map])
  have statement_eq_proof_type : frobeniusLimit p ((T.map ⟨(↑), OnePoint.coe_injective⟩).map (onePointEmbedding p))
      (fun v => (lo η l).toNNReal • 𝒥.polynomialInProof_2 l j (E α) (E γ) (invFun (onePointEmbedding p) v)) (onePointEmbedding p s) = expMemC T q s := by
    rw [Finset.map_map]
    refine rangeConditionOnePointEq p _ _ _ _ fun v hvImpl => ?_
    obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 hvImpl
    refine Eq.trans ?_ (invFunIdentity q t).symm
    rw [Embedding.trans_apply, leftInverse_invFun (onePointEmbedding p).injective]
    exact congrArg _ (polynomialEqComb 𝒥 hE hNeInProof l j t)
  simp only [statement_eq_proof_type, Finset.card_map, polynomialEqComb 𝒥 hE hNeInProof, mul_smul] at this
  exact this

theorem matrixIdentity_574 (l : Λ) (j : Fin n) {R : σ × Λ × Fin n → ℝ≥0} (hR : ∀ l m, 0 ≤ completionIdentity α γ R l m)
    (hR0Impl : completionIdentity α γ R l j = 0) {t v : ZMod p} (h : v ≠ t) :
    RadialMetricAction.conePairing (𝒥.comb (aevalNeIdeal E α γ t) (existsMatrixTrace α γ l j)) (𝒥.comb (aevalNeIdeal E α γ v) R) = natDegreeIdentity η (existsMatrixTrace α γ l j) R := by
  rw [combIdentity_6 hE hNeInProof 𝒥 h fun l m => completionIdentityIffSubMembership.1 (hR l m),
    combIdentity_5 hE hNeInProof 𝒥 h fun l' m => completionIdentityIffSubMembership.1 (by rw [completionIdentityIdentity hNeInProof]; positivity),
    matrixIdentity_95 𝒥 (equivProdProdProdComm hE hNeInProof h), equivIdentity_9, completionIdentityIdentity_4, hR0Impl, zero_mul, sub_zero]

omit hE hNeInProof in
private theorem powLeMul_64 {k k' c q ρ A d G H I : ℝ} (hk : 0 ≤ k) (hk' : 0 < k') (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hA : 0 ≤ A) (hd : 0 ≤ d) (hG : 0 ≤ G) (hH : 0 ≤ H) (hGLeMul_2 : G ≤ k' * q)
    (hG2Impl : G ^ 2 = k' ^ 2 * q ^ 2 - 2 * k' * A + d ^ 2)
    (test : k * (G ^ 2 / (k' / c) - c / k' * d * G + k' * ρ) - G * (k' * q - G) ≤ k' * I + H * d) :
    k * (c * (c * q ^ 2 + ρ)) - c * A - (k * (2 * A + d * q) + H * d) / k' ≤ c * I := by
  obtain ⟨g, rfl⟩ : ∃ g, G = k' * g := ⟨G / k', by field_simp⟩
  have hg : 0 ≤ g := (mul_nonneg_iff_of_pos_left hk').1 hG
  have hgq : g ≤ q := le_of_mul_le_mul_left hGLeMul_2 hk'
  have low : k' * q ^ 2 - 2 * A ≤ k' * g ^ 2 := le_of_mul_le_mul_left (by nlinarith [sq_nonneg d]) hk'
  have deg : k' * g * (k' * q - k' * g) ≤ k' * A := by nlinarith [sq_nonneg d, sq_nonneg (k' * q - k' * g)]
  have node : c * (k' * q ^ 2) - (2 * A + d * q) ≤ (k' * g) ^ 2 / (k' / c) - c / k' * d * (k' * g) := by
    have e : (k' * g) ^ 2 / (k' / c) - c / k' * d * (k' * g) = c * (k' * g ^ 2) - c * (d * g) := by field_simp
    have h₁ := mul_le_mul_of_nonneg_left low hc
    have h₂ : c * (d * g) ≤ d * q := (mul_le_of_le_one_left (by positivity) hc').trans (by gcongr)
    have h₃ : c * A ≤ A := mul_le_of_le_one_left hA hc'
    linarith
  have err : 0 ≤ k * (2 * A + d * q) + H * d := by have := hg.trans hgq; positivity
  have main : k' * (k * (c * q ^ 2 + ρ) - A - I) ≤ k * (2 * A + d * q) + H * d := by
    nlinarith [mul_le_mul_of_nonneg_left node hk]
  have := (mul_le_mul_of_nonneg_left main hc).trans (mul_le_of_le_one_left err hc')
  rw [sub_le_comm, le_div_iff₀ hk']
  linarith

private theorem toNNRealComb_3 (hK : 𝒥.SubmoduleZModCondition_2) (l : Λ) (j : Fin n) (h0 : 0 < lo η l) (h1 : lo η l ≤ hiEnd η l) {c : ℝ≥0}
    (hc0 : c ≠ 0) (hc : c ≤ 1) {R : σ × Λ × Fin n → ℝ≥0} (hR : ∀ l m, 0 ≤ completionIdentity α γ R l m)
    (hR0Impl : completionIdentity α γ R l j = 0) {T T' : Finset (ZMod p)} (hd : Disjoint T T') (h3 : 3 ≤ T'.card) (s : ZMod p) :
    let P := (lo η l).toNNReal • existsMatrixTrace α γ l j
    let h := expMemC T (fun v => 𝒥.comb (aevalNeIdeal E α γ v) (c • P + R)) s
    T.card * natDegreeIdentity η (c • P) (c • P + R) - c * (lo η l * (hiEnd η l - lo η l)) -
      (T.card * (2 * (lo η l * (hiEnd η l - lo η l)) + √(hiEnd η l ^ 2 - lo η l ^ 2) * √(natDegreeIdentity η P P)) +
        RadialMetricAction.radius h * √(hiEnd η l ^ 2 - lo η l ^ 2)) / T'.card ≤ RadialMetricAction.conePairing h (𝒥.comb (aevalNeIdeal E α γ s) (c • P)) := by
  intro P h
  have hL := zModInfty hE hNeInProof
  have hk' : (0 : ℝ) < T'.card := Nat.cast_pos.2 (by omega)
  have hlo : ((lo η l).toNNReal : ℝ) = lo η l := Real.coe_toNNReal _ h0.le
  set q := fun t => 𝒥.comb (aevalNeIdeal E α γ t) P with hq
  have IntegralBoundCenCondition := fun t => toNNRealComb_2 𝒥 hE hNeInProof hK l j h3 t
  simp only [← 𝒥.spanIdentityEq _ _ _ (hL _)] at IntegralBoundCenCondition
  simp only [𝒥.spanIdentityEq _ (T'.card : ℝ≥0) _ (hL _)] at IntegralBoundCenCondition
  have isOpenMemTarget : ∀ t, dist (expMemC T' q t) ((T'.card : ℝ≥0) • q t) = √(hiEnd η l ^ 2 - lo η l ^ 2) := fun t => by
    rw [← (IntegralBoundCenCondition t).2, Real.sqrt_sq dist_nonneg]
  have size : ∀ t, RadialMetricAction.radius (q t) = √(natDegreeIdentity η P P) := fun t => by
    rw [← combIdentity_4 𝒥 (hL t), Real.sqrt_sq (valueNonneg _)]
  have logHeightInProof_11 : √(natDegreeIdentity η P P) ^ 2 = natDegreeIdentity η P P := by rw [← size s, combIdentity_4 𝒥 (hL s)]
  have val : natDegreeIdentity η P P = lo η l ^ 2 * (2 * j + 1) * windowMass η := by
    rw [mulIdentity_244, sumCongrSumCommEq, mulIdentity_244, addIdentity_194 hNeInProof, hlo]
    ring
  have test := distLeMatrix_18 hd h3 (fun v => c • q v) (fun v => 𝒥.comb (aevalNeIdeal E α γ v) R) q
    (fun v => ⟨𝒥.spanIdentityEq _ c P (hL v) ▸ 𝒥.mean _ _ (hL v), 𝒥.mean _ _ (hL v), 𝒥.mean _ _ (hL v)⟩)
    (T'.card / c) (by
      have : (T'.card : ℝ) ≤ T'.card / c := le_div_self hk'.le (NNReal.coe_pos.2 hc0.pos) hc
      push_cast
      linarith) s
  have onePointInfinite : (fun v => c • q v ⊞₂ 𝒥.comb (aevalNeIdeal E α γ v) R) = fun v => 𝒥.comb (aevalNeIdeal E α γ v) (c • P + R) :=
    funext fun v => by rw [𝒥.addIdentity_7 _ _ _ (hL v), 𝒥.spanIdentityEq _ _ _ (hL v)]
  have stepBoundInProof_2 : ∀ v, dist (c • q v) (((T'.card : ℝ≥0) / c)⁻¹ • expMemC T' q v) =
      c / T'.card * √(hiEnd η l ^ 2 - lo η l ^ 2) := fun v => by
    have : c • q v = (c / T'.card : ℝ≥0) • (T'.card : ℝ≥0) • q v := by
      rw [← mul_smul, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (by omega))]
    rw [this, inv_div, RadialMetricAction.distIdentity, dist_comm, isOpenMemTarget]
    rfl
  have sumMemSubmodule_2 : ∀ v ∈ T, ∑ t ∈ T', RadialMetricAction.conePairing (q t) (𝒥.comb (aevalNeIdeal E α γ v) R) = T'.card * natDegreeIdentity η P R := by
    intro v hvImpl
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [hq, mulIdentity_244, ← matrixIdentity_574 𝒥 hE hNeInProof l j hR hR0Impl (hd.forall_ne_finset hvImpl ht), ← matrixIdentity_4,
      ← 𝒥.spanIdentityEq _ _ _ (hL t)]
  have back : RadialMetricAction.conePairing h (expMemC T' q s) ≤
      T'.card * RadialMetricAction.conePairing h (q s) + RadialMetricAction.radius h * √(hiEnd η l ^ 2 - lo η l ^ 2) := by
    have := matrixLeDist h (expMemC T' q s) ((T'.card : ℝ≥0) • q s)
    rw [isOpenMemTarget, matrixIdentity_2, NNReal.coe_natCast] at this
    linarith
  rw [onePointInfinite, Finset.sum_congr rfl fun v hvImpl => by rw [stepBoundInProof_2 v, sumMemSubmodule_2 v hvImpl]] at test
  simp only [size, Finset.sum_const, nsmul_eq_mul] at test
  have bound : RadialMetricAction.radius (expMemC T' q s) ≤ T'.card * √(natDegreeIdentity η P P) := by simpa [size] using sumBound_29 T' q s
  have := powLeMul_64 (A := lo η l * (hiEnd η l - lo η l)) T.card.cast_nonneg hk' c.2 hc
    (mul_nonneg h0.le (sub_nonneg.2 h1)) (Real.sqrt_nonneg _) (valueNonneg _) (valueNonneg h) bound
    (by rw [(IntegralBoundCenCondition s).1, logHeightInProof_11, val, Real.sq_sqrt (by nlinarith)]; ring) (test.trans back)
  rw [𝒥.spanIdentityEq _ _ _ (hL s), matrixIdentity_2, mulIdentity_244, sumCongrSumCommEq, addIdentity_136, mulIdentity_244,
    sumCongrSumCommEq R]
  rwa [logHeightInProof_11] at this

theorem toNNRealComb (hK : 𝒥.SubmoduleZModCondition_2) (hη : 0 < η) (existsCongr : η < 1 / 4) (l : Λ) (j : Fin n) {L : ℝ}
    (hl : 0 < l.1 ∧ hiEnd η l ≤ L) {c : ℝ≥0} (hc : c ≤ 1) {R : σ × Λ × Fin n → ℝ≥0} (hR : ∀ l m, 0 ≤ completionIdentity α γ R l m)
    (hR0Impl : completionIdentity α γ R l j = 0) {T : Finset (ZMod p)} (hT : 2 * T.card + 8 ≤ p) (s : ZMod p) :
    let P := (lo η l).toNNReal • existsMatrixTrace α γ l j
    let h := expMemC T (fun v => 𝒥.comb (aevalNeIdeal E α γ v) (c • P + R)) s
    T.card * natDegreeIdentity η (c • P) (c • P + R) - c * ((1 + η) * (lo η l ^ 2 * windowMass η)) -
      2 * (T.card * (2 + 2 * n) * L ^ 2 + RadialMetricAction.radius h * L) / p ≤ RadialMetricAction.conePairing h (𝒥.comb (aevalNeIdeal E α γ s) (c • P)) := by
  intro P h
  have h0 := valuePos_9 existsCongr hl.1
  have h1 := mulLeMulOfNonnegLeftLe hη hl.1
  have hL : 0 ≤ L := h0.le.trans (h1.trans hl.2)
  have hh := valueNonneg h
  rcases eq_or_ne c 0 with rfl | hc0
  · rw [𝒥.spanIdentityEq _ _ _ (zModInfty hE hNeInProof s), matrixIdentity_2, mulIdentity_244]
    simp only [NNReal.coe_zero, zero_mul, mul_zero, sub_self, zero_sub, neg_nonpos]
    positivity
  have card : Tᶜ.card = p - T.card := by rw [Finset.card_compl, ZMod.card]
  have mulMemOfReal : (p : ℝ) ≤ 2 * Tᶜ.card := by exact_mod_cast (by omega : p ≤ 2 * Tᶜ.card)
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (by omega)
  refine le_trans ?_ (toNNRealComb_3 𝒥 hE hNeInProof hK l j h0 h1 hc0 hc hR hR0Impl disjoint_compl_right (by omega) s)
  have deg : lo η l * (hiEnd η l - lo η l) ≤ (1 + η) * (lo η l ^ 2 * windowMass η) :=
    (mul_le_mul_of_nonneg_left (subLeAdd_4 hη existsCongr hl.1) h0.le).trans_eq (by ring)
  have hA : lo η l * (hiEnd η l - lo η l) ≤ L ^ 2 := by nlinarith [hl.2]
  have hd : √(hiEnd η l ^ 2 - lo η l ^ 2) ≤ L := Real.sqrt_le_iff.2 ⟨hL, by nlinarith [hl.2]⟩
  have hq : √(natDegreeIdentity η P P) ≤ n * (L * 2) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, (expIff (valueNonneg_31 hη existsCongr) (oneBound_72 hη existsCongr) P).trans ?_⟩
    gcongr
    simp only [P, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, ← Finset.mul_sum, Real.coe_toNNReal _ h0.le]
    exact mul_le_mul (h1.trans hl.2) (sumBound_73 l j) (by positivity) hL
  have err : T.card * (2 * (lo η l * (hiEnd η l - lo η l)) + √(hiEnd η l ^ 2 - lo η l ^ 2) * √(natDegreeIdentity η P P)) +
      RadialMetricAction.radius h * √(hiEnd η l ^ 2 - lo η l ^ 2) ≤ T.card * (2 + 2 * n) * L ^ 2 + RadialMetricAction.radius h * L :=
    calc _ ≤ T.card * (2 * L ^ 2 + L * (n * (L * 2))) + RadialMetricAction.radius h * L := by gcongr
      _ = _ := by ring
  have quot : (T.card * (2 + 2 * n) * L ^ 2 + RadialMetricAction.radius h * L) / Tᶜ.card ≤
      2 * (T.card * (2 + 2 * n) * L ^ 2 + RadialMetricAction.radius h * L) / p := by
    have num : 0 ≤ T.card * (2 + 2 * n) * L ^ 2 + RadialMetricAction.radius h * L := by positivity
    rw [div_le_div_iff₀ (by linarith) hp]
    nlinarith [mul_le_mul_of_nonneg_left mulMemOfReal num]
  exact sub_le_sub (sub_le_sub_left (mul_le_mul_of_nonneg_left deg c.2) _)
    ((div_le_div_of_nonneg_right err (Nat.cast_nonneg _)).trans quot)

end ArithmeticProofFramework.Ultralimits.CombToNNRealTheory
