import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.DenseGeometryEstimates.PrimeNeZeroCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.LocLeAdd

open scoped NNReal
noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory RadialMetricAction

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} {n j Q : ℕ} [NeZero Q] {J m e : ℝ}
  {X : MixedSampleSpace → ZMod Q} {a : W.M.F} {y : PrimePowerFiltrationRule W j}

private theorem powBoundInProof_384 (hJImpl : 0 < J) (hQ : m * J ^ 5 ≤ Q) : m / Q ≤ J⁻¹ ^ 5 := by
  have hAevalGtElim : (0 : ℝ) < Q := Nat.cast_pos.2 (NeZero.pos Q)
  rw [div_le_iff₀ hAevalGtElim, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  exact hQ

private theorem powBoundInProof_513 (hJImpl : 16 ≤ J) : J⁻¹ ^ 5 + J⁻¹ ^ 5 ≤ J⁻¹ ^ 4 / 2 := by
  have h0 : 0 ≤ J⁻¹ := inv_nonneg.2 (by linarith)
  have h1 : J⁻¹ ≤ 1 / 16 := by rw [one_div]; exact inv_anti₀ (by norm_num) hJImpl
  have : J⁻¹ ^ 5 = J⁻¹ ^ 4 * J⁻¹ := pow_succ _ _
  nlinarith [pow_nonneg h0 4]

omit [Fact p.Prime] in
private theorem zModLePow_7 {Δ : Type} {Z : MixedSampleSpace → Δ} (hX : IsUniformLocal X) (hi : Indep X Z) (hJImpl : 1 ≤ J)
    (hm : (p : ℝ) ^ n ≤ m) (hQ : m * J ^ 5 ≤ Q) :
    ∃ E : MixedSampleSpace → ZMod (p ^ n), IsUniformLocal E ∧ Indep E Z ∧ eventProbability (fun ω => E ω ≠ submoduleInProof_2 _ (lieLeNorm X) ω) ≤ J⁻¹ ^ 5 := by
  have hpn : (p : ℝ) ^ n * J ^ 5 ≤ Q := (mul_le_mul_of_nonneg_right hm (by positivity)).trans hQ
  have hpQ : p ^ n ≤ Q := by
    have : (p : ℝ) ^ n ≤ Q := le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hJImpl)) hpn
    exact_mod_cast this
  obtain ⟨E, hE, hEi, hpr⟩ := AbsSubLeExpectEqSumDivCardTheory.subgroupEquivEqApp (m := p ^ n) hpQ hX hi
  refine ⟨E, hE, hEi, le_trans (le_of_eq (ENNRealIsDenseTheory.propextSubmoduleEq fun ω => ?_)) (hpr.trans ?_)⟩
  · simp [submoduleInProof_2, lieLeNorm]
  · push_cast
    exact powBoundInProof_384 (by linarith) hpn

private theorem zModLeDist {Γ : Type} {T : MixedSampleSpace → Γ} {S : Γ → ℤ} (hX : IsUniformLocal X) (hT : Indep T X)
    (hS : ∀ ω, |(S (T ω) : ℝ)| ≤ m) (hjn : j ≤ n) (hJImpl : 16 ≤ J) (hm : (p : ℝ) ^ n ≤ m) (hQ : m * J ^ 5 ≤ Q)
    (hy : Eqv y)
    (isOpenMemTarget : ∀ E : MixedSampleSpace → ZMod (p ^ n), IsUniformLocal E → eventProbability (fun ω => E ω ≠ submoduleInProof_2 _ (lieLeNorm X) ω) ≤ J⁻¹ ^ 4 / 2 →
      dist a (y.up n E) ≤ e) :
    ∃ g, LocSubmoduleCondition_2 X id J T S g ∧ ∃ E : MixedSampleSpace → ZMod (p ^ n), IsUniformLocal E ∧ Indep E T ∧ dist a (y.up n E) ≤ e ∧
      dist (g • a) (y fun ω => lowDigits p j (E ω) + ((S (T ω) : ℤ) : ZMod (p ^ j))) ≤ e := by
  have hNormLeT := hT.symm
  obtain ⟨g, hSubmoduleSubfieldIdentity_2, hgT⟩ := addIdentity_34 (f := fun ω => ((S (T ω) : ℤ) : ZMod Q)) hX hNormLeT
    (fun ω ω' h => by simp only [h])
  obtain ⟨E₀, distInProof_12, hWrap_2, hSubmoduleEqBy_2⟩ := zModLePow_7 hX hNormLeT (by linarith) hm hQ
  have isCMCondition_4 : J⁻¹ ^ 5 ≤ J⁻¹ ^ 4 / 2 := by
    have := powBoundInProof_513 hJImpl
    have : 0 ≤ J⁻¹ ^ 5 := pow_nonneg (inv_nonneg.2 (by linarith)) 5
    linarith
  have hIndepEqLoc : Indep (moveVar g E₀) T := hgT ▸ hWrap_2.locInProof g
  obtain ⟨hCoeffMemExpBound, hIndepGtZMod_2⟩ := ENNRealIsDenseTheory.indepGt_6 (f := fun ω => ((S (T ω) : ℤ) : ZMod (p ^ n))) (distInProof_12.locInProof g) hIndepEqLoc
    (fun ω ω' h => by simp only [h])
  refine ⟨g, ⟨hgT, ?_⟩, _, hCoeffMemExpBound, hIndepGtZMod_2, isOpenMemTarget _ hCoeffMemExpBound ?_, ?_⟩
  · rw [ENNRealIsDenseTheory.valueEqZero_28 fun ω h => h (congrFun hSubmoduleSubfieldIdentity_2 ω)]
    positivity
  · have hloc : Loc fun ω => E₀ ω ≠ submoduleInProof_2 _ (lieLeNorm X) ω :=
      AbsSubLeExpectEqSumDivCardTheory.locGt distInProof_12.1 (hX.1.rootSharpMordellConjecture fun ω ω' h => by simp [submoduleInProof_2, lieLeNorm, h]) fun u v => u ≠ v
    have existsMatrixFull := locIdentity_2 g hloc
    have wrap := submoduleZModLePow (V := fun ω => S (T ω)) hX
      (ENNRealIsDenseTheory.indepInProof_2 hNormLeT fun ω ω' h => by simp only [h]) hS
    refine (ENNRealIsDenseTheory.addBound_5 (existsMatrixFull.trans_le hSubmoduleEqBy_2)
      (wrap.trans (powBoundInProof_384 (by linarith) hQ))
      fun ω h₁ h₂ => ?_).trans (powBoundInProof_513 hJImpl)
    simp only [not_not, moveVar, Function.comp_apply] at h₁ h₂ ⊢
    have hx : X (g.1.symm ω) = X ω + ((S (T ω) : ℤ) : ZMod Q) := congrFun hSubmoduleSubfieldIdentity_2 ω
    simp only [submoduleInProof_2, lieLeNorm] at h₁ h₂ ⊢
    rw [h₁, hx]
    rw [show (((X ω + ((S (T ω) : ℤ) : ZMod Q)).val : ℕ) : ℤ) = ((X ω).val : ℤ) + S (T ω) from h₂]
    push_cast
    ring
  · have h₀ := isOpenMemTarget E₀ distInProof_12 (hSubmoduleEqBy_2.trans isCMCondition_4)
    have hred : (fun ω => lowDigits p j ((fun ω => moveVar g E₀ ω - ((S (T ω) : ℤ) : ZMod (p ^ n))) ω) +
        ((S (T ω) : ℤ) : ZMod (p ^ j))) = moveVar g (lowDigits p j ∘ E₀) := funext fun ω => by
      simp only [polynomialIdentityEqZMod hjn, map_sub, map_intCast, sub_add_cancel, moveVar, Function.comp_apply]
    rw [hred, ← hy g _ (distInProof_12.comp (polynomialIdentityZMod hjn)), _root_.dist_smul]
    exact h₀

private theorem insertName (ρ : ℝ≥0) (hX : IsUniformLocal X) (hjn : j ≤ n) (hJImpl : 16 ≤ J) (hm : (p : ℝ) ^ n ≤ m)
    (hQ : m * J ^ 5 ≤ Q) (hy : Eqv y)
    (isOpenMemTarget : ∀ E : MixedSampleSpace → ZMod (p ^ n), IsUniformLocal E → eventProbability (fun ω => E ω ≠ submoduleInProof_2 _ (lieLeNorm X) ω) ≤ J⁻¹ ^ 4 / 2 →
      dist a (y.up n E) ≤ e) :
    PderivGtCondition X id (ρ • a) j m J (2 * ρ * e) := by
  intro Γ T S hT hS
  obtain ⟨g, hg, E, -, -, h₁, h₂⟩ := zModLeDist hX hT (fun ω => (hS ω).1) hjn hJImpl hm hQ hy isOpenMemTarget
  refine ⟨g, hg, ?_⟩
  have zero : (fun ω => lowDigits p j (E ω) + ((S (T ω) : ℤ) : ZMod (p ^ j))) = lowDigits p j ∘ E := funext fun ω => by
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (by exact_mod_cast (hS ω).2), add_zero]
    rfl
  rw [zero] at h₂
  rw [sMulCommClassGe W g ρ a, dist_smul_eq_mul]
  have := (dist_triangle (g • a) (y.up n E) a).trans (add_le_add h₂ (dist_comm a _ ▸ h₁))
  calc (ρ : ℝ) * dist (g • a) a ≤ ρ * (e + e) := by gcongr
    _ = 2 * ρ * e := by ring

private theorem addGt_45 (ρ : ℝ≥0) (hX : IsUniformLocal X) (hjn : j ≤ n) (hJImpl : 16 ≤ J) (hm : (p : ℝ) ^ n ≤ m)
    (hQ : m * J ^ 5 ≤ Q) (hy : Eqv y)
    (isOpenMemTarget : ∀ E : MixedSampleSpace → ZMod (p ^ n), IsUniformLocal E → eventProbability (fun ω => E ω ≠ submoduleInProof_2 _ (lieLeNorm X) ω) ≤ J⁻¹ ^ 4 / 2 →
      dist a (y.up n E) ≤ e) {q : PrimePowerFiltrationRule W j} {b : ℝ} (hq : DistSubmoduleCondition b y q) :
    SubmoduleIndepCondition X id (ρ • a) (fun E => ρ • q E) m J (ρ * (b + 2 * e)) := by
  intro Γ T S hT hS hB
  obtain ⟨g, hg, E, hE, hEi, h₁, h₂⟩ := zModLeDist hX hT hS hjn hJImpl hm hQ hy isOpenMemTarget
  refine ⟨g, hg, ?_⟩
  have hind : Indep (lowDigits p j ∘ E) (submoduleInProof_2 (p ^ j) (S ∘ T)) :=
    ENNRealIsDenseTheory.indepInProof_3 (ENNRealIsDenseTheory.indepInProof_2 hEi fun ω ω' h => by simp [submoduleInProof_2, h])
      fun ω ω' h => by simp [h]
  have hle := hq _ _ (ENNRealIsDenseTheory.finTwoArrowEquivLinearIndependent (hE.comp (polynomialIdentityZMod hjn)) hB hind)
  rw [sMulCommClassGe W g ρ a, ← boxIdentity, ← boxIdentity, dist_smul_eq_mul]
  gcongr
  set B := submoduleInProof_2 (p ^ j) (S ∘ T)
  calc dist (g • a ⊞₂ q B) (a ⊞₂ q B)
      ≤ dist (g • a ⊞₂ q B) (y (fun ω => (lowDigits p j ∘ E) ω + B ω) ⊞₂ q B) +
        dist (y (fun ω => (lowDigits p j ∘ E) ω + B ω) ⊞₂ q B) (y (lowDigits p j ∘ E) ⊞₂ q B) +
        dist (y (lowDigits p j ∘ E) ⊞₂ q B) (a ⊞₂ q B) := dist_triangle4 _ _ _ _
    _ ≤ e + b + e :=
        add_le_add (add_le_add ((distBound_17 _ _ _).trans h₂) hle)
          ((distBound_17 _ _ _).trans (dist_comm a _ ▸ h₁))
    _ = b + 2 * e := by ring

private theorem insertGtMul (resInProof_21 : SubmoduleIndepCondition_2) [W.IsDense] {l θ R ρ : ℝ≥0} {t : ℝ} (hN : NumberFieldLogHeightCondition p n l θ R t J)
    (hX : IsUniformLocal X) (hjn : j ≤ n) (hJImpl : 16 ≤ J) (hm : (p : ℝ) ^ n ≤ m) (hQ : m * J ^ 5 ≤ Q)
    (isOpenMemTarget : ∀ E : MixedSampleSpace → ZMod (p ^ n), IsUniformLocal E → eventProbability (fun ω => E ω ≠ submoduleInProof_2 _ (lieLeNorm X) ω) ≤ J⁻¹ ^ 4 / 2 →
      dist a (y.up n E) ≤ e) {r : PrimePowerFiltrationRule W j} {c : ℝ} (hr : Eqv r) (hGt_12 : Le r fun E => l • entropyFiltration W E)
    (hc : DistSubmoduleCondition c r fun E => ρ • y E) : idealMvPolynomial_2 X id (ρ • a) r (c + 2 * ρ * e + 1) := by
  intro E hE hEX
  obtain ⟨E₁, hCoeffMemExpBound, -, hWrap_3⟩ := zModLePow_7 hX hEX.symm (by linarith) hm hQ
  obtain ⟨h, hAddIdentity_31, hind⟩ := resInProof_21 (T := X) (Z := E) (E := E₁) hEX.symm hCoeffMemExpBound.1
  set E₀ := moveVar h E₁ with locInProof_72
  have distInProof_12 : IsUniformLocal E₀ := hCoeffMemExpBound.locInProof h
  have hSubmoduleEqBy_2 : eventProbability (fun ω => E₀ ω ≠ submoduleInProof_2 _ (lieLeNorm X) ω) ≤ J⁻¹ ^ 5 := by
    have hloc : Loc fun ω => E₁ ω ≠ submoduleInProof_2 _ (lieLeNorm X) ω :=
      AbsSubLeExpectEqSumDivCardTheory.locGt hCoeffMemExpBound.1 (hX.1.rootSharpMordellConjecture fun ω ω' h => by simp [submoduleInProof_2, lieLeNorm, h]) fun u v => u ≠ v
    refine le_trans (le_of_eq ?_) ((locIdentity_2 h hloc).trans_le hWrap_3)
    refine ENNRealIsDenseTheory.propextSubmoduleEq fun ω => ?_
    have hx : X (h.1.symm ω) = X ω := congrFun hAddIdentity_31 ω
    simp only [locInProof_72, moveVar, Function.comp_apply, submoduleInProof_2, lieLeNorm, hx]
  have isCMCondition_4 : J⁻¹ ^ 5 ≤ J⁻¹ ^ 4 / 2 := by
    have := powBoundInProof_513 hJImpl
    have : 0 ≤ J⁻¹ ^ 5 := pow_nonneg (inv_nonneg.2 (by linarith)) 5
    linarith
  set D := lowDigits p j ∘ E₀
  have hD : IsUniformLocal D := distInProof_12.comp (polynomialIdentityZMod hjn)
  have hEi : Indep E (pairVariables E₀ X) := hind.symm
  have hSumMemSupport := ENNRealIsDenseTheory.shift (f := fun ω => (((id (X ω)).val : ZMod (p ^ j)))) hE hEi
    fun ω ω' h => by simp only [Prod.mk.injEq] at h; simp [h.2]
  have boundedDegree_140 := ENNRealIsDenseTheory.shift (f := D) hE hEi fun ω ω' h => by simp only [Prod.mk.injEq] at h; simp [D, h.1]
  have pairInProof_27 : IsUniformLocal (pairVariables E D) :=
    ENNRealIsDenseTheory.finTwoArrowEquivLinearIndependent hE hD (ENNRealIsDenseTheory.indepInProof_2 hEi fun ω ω' h => by
      simp only [Prod.mk.injEq] at h; simp [D, h.1])
  have hτ : (2 : ℝ) * J⁻¹ ^ 3 ≤ 1 / 2 := by
    have h1 : J⁻¹ ≤ 1 / 16 := by rw [one_div]; exact inv_anti₀ (by norm_num) hJImpl
    have h0 : 0 ≤ J⁻¹ := inv_nonneg.2 (by linarith)
    nlinarith [pow_le_pow_left₀ h0 h1 3]
  have differentiableOnEqExp : Real.log (Fintype.card (ZMod (p ^ j))) ≤ J := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
    have hp : 0 ≤ Real.log p := Real.log_natCast_nonneg p
    obtain ⟨hNormLeX, -, hJt⟩ := hN.existsNeZeroInjective
    calc (j : ℝ) * Real.log p ≤ n * Real.log p := by gcongr
      _ ≤ J := hNormLeX.trans hJt
  have hCardEqBy : BinEntropyLogCondition (ZMod (p ^ j)) (2 * J⁻¹ ^ 3)
      (4 * √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)) := by
    refine ⟨hτ, ?_⟩
    have : 0 ≤ 2 * J⁻¹ ^ 3 := by positivity
    gcongr
  have hagreeImpl : eventProbability (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j))) ≠ E ω + D ω) ≤ 2 * J⁻¹ ^ 3 := by
    have pt : ∀ ω, E ω + (((id (X ω)).val : ZMod (p ^ j))) ≠ E ω + D ω → E₀ ω ≠ submoduleInProof_2 _ (lieLeNorm X) ω := by
      intro ω hNeInProof heq
      refine hNeInProof ?_
      simp only [D, Function.comp_apply, heq, submoduleInProof_2, lieLeNorm, polynomialIdentityEqZMod hjn, map_intCast, id]
      push_cast
      rfl
    refine (ENNRealIsDenseTheory.measureRealMonoSubmoduleLe pt).trans (hSubmoduleEqBy_2.trans ?_)
    · have h1 : J⁻¹ ≤ 1 / 16 := by rw [one_div]; exact inv_anti₀ (by norm_num) hJImpl
      have h0 : 0 ≤ J⁻¹ := inv_nonneg.2 (by linarith)
      have : J⁻¹ ^ 5 = J⁻¹ ^ 3 * (J⁻¹ * J⁻¹) := by ring
      nlinarith [pow_nonneg h0 3, mul_nonneg h0 h0]
  have hF := hCardEqBy.distLeMul_2 hr hGt_12 hSumMemSupport.1 boundedDegree_140.1 hagreeImpl
  have hl : (l : ℝ) * (4 * √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)) ≤ 1 := by
    have := hN.binEntropyBound
    have : 0 ≤ (l : ℝ) * √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) := by positivity
    nlinarith
  have ha : dist (ρ • a) (ρ • y D) ≤ ρ * e := by
    rw [dist_smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (isOpenMemTarget E₀ distInProof_12 (hSubmoduleEqBy_2.trans isCMCondition_4)) ρ.2
  have hComputableGt := hc E D pairInProof_27
  calc dist (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • a) (r E ⊞₂ ρ • a)
      ≤ dist (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • a)
          (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • y D) +
        dist (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • y D)
          (r (fun ω => E ω + D ω) ⊞₂ ρ • y D) +
        dist (r (fun ω => E ω + D ω) ⊞₂ ρ • y D) (r E ⊞₂ ρ • y D) +
        dist (r E ⊞₂ ρ • y D) (r E ⊞₂ ρ • a) := by
        linarith [dist_triangle4 (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • a)
          (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • y D)
          (r (fun ω => E ω + D ω) ⊞₂ ρ • y D) (r E ⊞₂ ρ • y D),
          dist_triangle (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • a) (r E ⊞₂ ρ • y D)
            (r E ⊞₂ ρ • a)]
    _ ≤ ρ * e + 1 + c + ρ * e :=
        add_le_add (add_le_add (add_le_add ((distBound_18 _ _ _).trans ha)
          ((distBound_17 _ _ _).trans (hF.trans hl))) hComputableGt)
          ((distBound_18 _ _ _).trans (dist_comm (ρ • a) _ ▸ ha))
    _ = c + 2 * ρ * e + 1 := by ring

theorem valuationIdentitySize (resInProof_21 : SubmoduleIndepCondition_2) : PrimeNeZeroCondition_23 := by
  intro p _ _ W _ n j Q _ l θ R ρ t J m e X a y hN hjn wrapInProof_2 hy hpmImpl isOpenMemTarget
  have hJImpl : 16 ≤ J := by obtain ⟨-, h4, hJImpl⟩ := hN.existsNeZeroInjective; nlinarith
  have hX : IsUniformLocal X := wrapInProof_2.valuationIdentity_2
  obtain ⟨-, hQ, -⟩ := wrapInProof_2.size
  exact ⟨insertName ρ hX hjn hJImpl hpmImpl hQ hy isOpenMemTarget, fun r c hr hGt_12 hc => insertGtMul resInProof_21 hN hX hjn hJImpl hpmImpl hQ isOpenMemTarget hr hGt_12 hc,
    fun q b hq => addGt_45 ρ hX hjn hJImpl hpmImpl hQ hy isOpenMemTarget hq⟩

end Arithmetic.E.DenseGeometryEstimates
