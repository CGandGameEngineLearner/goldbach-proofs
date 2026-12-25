module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.OnePointDrop

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
namespace MulIInfOfNeTendstoCofiniteTheory
open RealValuedLattice
variable {K : Type} [Field K] {Λ : Frobenius K} {M N : FiniteMassSubmoduleSystem.{0} K}

section Hom
variable (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem) (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A)
include hφ

theorem appIdentity_18 (𝔟 : SaturatedFamily M) (f : ℕ) (s : OnePoint K) : (𝔟.hom φ).at Λ f s = φ.app Unit (𝔟.at Λ f s) :=
  𝔟.appIdentity_5 φ hφ _

theorem appAppIdentity {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : SaturatedFamily M} {ε : ℝ} (h : CondSuccCondition Λ x f 𝔟 ε) :
    CondSuccCondition Λ (M := N) (fun s => φ.app Unit (x s)) f (𝔟.hom φ) ε :=
  ⟨(𝔟.iffAlgebraMapISupCongr φ hφ).2.1.2 h.1, fun s => by
    rw [appIdentity_18 φ hφ]
    exact (subBound_4 (L' := N.Sub Unit) (OrderHomClass.mono (φ.app Unit)) hφ _ _).trans (h.2 s)⟩

theorem coneIdentity_19 (𝔟 : SaturatedFamily M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    (𝔟.hom φ).submonoidEndSupportMonomial Λ f s (FiniteMassSubmoduleSystem.mapFiltration φ hφ z) = 𝔟.submonoidEndSupportMonomial Λ f s z := by
  rw [SaturatedFamily.submonoidEndSupportMonomial, ← FiniteMassSubmoduleSystem.coneIdentity_2, SaturatedFamily.monotoneZeroLeOneEq (by simp [matrixEqOne_2]), SaturatedFamily.submonoidEndSupportMonomial]
end Hom

section monotoneInProof_97
variable [DecidableEq K]

theorem onePointEqMatrix_3 (ψ : K →+* K) (γ : GL (Fin 2) K) (s : OnePoint K) :
    OnePoint.map ψ (γ • s) = Matrix.GeneralLinearGroup.map ψ γ • OnePoint.map ψ s := by
  cases s with
  | infty =>
    rw [OnePoint.map_infty, OnePoint.smul_infty_eq_ite, OnePoint.smul_infty_eq_ite]
    by_cases h : γ 1 0 = 0 <;> simp [h]
  | coe a =>
    have e : ∀ i, Matrix.GeneralLinearGroup.map ψ γ i 0 * ψ a + Matrix.GeneralLinearGroup.map ψ γ i 1 =
        ψ (γ i 0 * a + γ i 1) := fun i => by simp
    rw [OnePoint.map_some, OnePoint.smul_some_eq_ite, OnePoint.smul_some_eq_ite, e, e, ← map_div₀]
    by_cases h : γ 1 0 * a + γ 1 1 = 0 <;> simp only [h, map_eq_zero, ite_true, ite_false] <;> rfl

def residualByPow (Λ : Frobenius K) (f : ℕ) (γ : GL (Fin 2) K) : GL (Fin 2) K :=
  Matrix.GeneralLinearGroup.map ((Λ.φ.symm : K →+* K) ^ f) γ

theorem residualByPowIdentity_3 (f : ℕ) (γ : GL (Fin 2) K) (s : OnePoint K) :
    Λ.down f (γ • s) = residualByPow Λ f γ • Λ.down f s := by
  simpa only [Frobenius.down, residualByPow, RingHom.coe_pow, RingHom.coe_coe] using onePointEqMatrix_3 ((Λ.φ.symm : K →+* K) ^ f) γ s

theorem algebraMapIdentity_88 (γ : GL (Fin 2) K) (𝔟 : SaturatedFamily M) (f : ℕ) (s : OnePoint K) :
    (𝔟.algebraMapInProof_7 (residualByPow Λ f γ)).at Λ f s = 𝔟.at Λ f (γ • s) := by
  obtain ⟨c, hc, e⟩ := depIdentityEq (residualByPow Λ f γ) (Λ.down f s)
  rw [SaturatedFamily.at, SaturatedFamily.at, SaturatedFamily.algebraMapEqAdd, e, SaturatedFamily.matrixMatrixIdentityEq _ _ hc, residualByPowIdentity_3]

theorem algebraMapGt_4 (γ : GL (Fin 2) K) {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : SaturatedFamily M} {ε : ℝ}
    (h : CondSuccCondition Λ x f 𝔟 ε) : CondSuccCondition Λ (fun s => x (γ • s)) f (𝔟.algebraMapInProof_7 (residualByPow Λ f γ)) ε :=
  ⟨(𝔟.algebraMapIdentity_32 _).2.1.2 h.1, fun s => (algebraMapIdentity_88 γ 𝔟 f s).symm ▸ h.2 (γ • s)⟩

omit [DecidableEq K] in
theorem rIdentity_8 {r : Fin 2 → K} {s : OnePoint K} (h : r 0 * (homogeneousCoords s).1 + r 1 * (homogeneousCoords s).2 = 0) :
    ∃ a : K, r = a • toZeroMatrix s 0 := by
  cases s with
  | infty => exact ⟨r 1, funext (Fin.forall_fin_two.2 ⟨by simpa [homogeneousCoords, toZeroMatrix] using h, by simp [toZeroMatrix]⟩)⟩
  | coe a =>
    refine ⟨r 0, funext (Fin.forall_fin_two.2 ⟨by simp [toZeroMatrix], ?_⟩)⟩
    simpa [homogeneousCoords, toZeroMatrix] using eq_neg_of_add_eq_zero_right h

theorem algebraMapIdentity_152 (γ : GL (Fin 2) K) (𝔟 : SaturatedFamily M) (s : OnePoint K) (z : M.F) :
    (𝔟.algebraMapInProof_7 γ).isIntegralToSubring (toZeroMatrix s) z = 𝔟.isIntegralToSubring (toZeroMatrix (γ • s)) z := by
  have det : ∀ v : OnePoint K, (toZeroMatrix v).det ≠ 0 := fun v => by simp [matrixEqOne_2]
  obtain ⟨c, -, e⟩ := depIdentityEq γ s
  obtain ⟨a, ha⟩ := rIdentity_8 (r := (toZeroMatrix (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)) 0) (s := s) <| by
    have h₀ := congrArg Prod.fst e
    have h₁ := congrArg Prod.snd e
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h₀ h₁
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination toZeroMatrix (γ • s) 0 0 * h₀ + toZeroMatrix (γ • s) 0 1 * h₁ +
      c * (matrixIff_5 (γ • s) (γ • s)).2 rfl
  rw [← SaturatedFamily.algebraMapIdentity_34 (det (γ • s)) 𝔟 γ,
    SaturatedFamily.addIdentityHgEq (det s) _ (by rw [Matrix.det_mul]; exact mul_ne_zero (det _) γ.det_ne_zero) ha]

theorem algebraMapIdentity_91 (γ : GL (Fin 2) K) (𝔟 : SaturatedFamily M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    (𝔟.algebraMapInProof_7 (residualByPow Λ f γ)).submonoidEndSupportMonomial Λ f s z = 𝔟.submonoidEndSupportMonomial Λ f (γ • s) z := by
  rw [SaturatedFamily.submonoidEndSupportMonomial, SaturatedFamily.submonoidEndSupportMonomial, algebraMapIdentity_152, residualByPowIdentity_3]
end monotoneInProof_97

theorem pullIdentity_12 (𝔟 : SaturatedFamily M) (f : ℕ) (s : OnePoint K) : (𝔟.pull Λ).at Λ f s = 𝔟.at Λ f (Λ.up 1 s) := by
  rw [SaturatedFamily.at, SaturatedFamily.at, SaturatedFamily.pullIdentity_3 _ _ _ (valueNeZero_4 _), ← Frobenius.supportMonomialEq_2, Frobenius.inftyCommuteEq]

theorem addIdentity_377 (𝔟 : SaturatedFamily M) (f : ℕ) (s : OnePoint K) : 𝔟.at Λ (f + 1) s = 𝔟.at Λ f (Λ.down 1 s) := by
  cases s <;> rfl

theorem matrixLow {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : SaturatedFamily M} {ε : ℝ} (h : CondSuccCondition Λ x f 𝔟 ε) :
    CondSuccCondition Λ (fun s => x (Λ.up 1 s)) f (𝔟.pull Λ) ε :=
  ⟨(𝔟.pullIdentity_2 Λ).2.1.2 h.1, fun s => (pullIdentity_12 𝔟 f s).symm ▸ h.2 (Λ.up 1 s)⟩

theorem unfoldInl_2 {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : SaturatedFamily M} {ε : ℝ} (h : CondSuccCondition Λ x f 𝔟 ε) :
    CondSuccCondition Λ (fun s => x (Λ.down 1 s)) (f + 1) 𝔟 ε :=
  ⟨h.1, fun s => (addIdentity_377 𝔟 f s).symm ▸ h.2 (Λ.down 1 s)⟩

theorem pullIdentity_7 (𝔟 : SaturatedFamily M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    (𝔟.pull Λ).submonoidEndSupportMonomial Λ f s ((Λ.q : ℝ≥0) • z) = Λ.q * 𝔟.submonoidEndSupportMonomial Λ f (Λ.up 1 s) z := by
  rw [SaturatedFamily.submonoidEndSupportMonomial, SaturatedFamily.submonoidEndSupportMonomial, ← mul_smul, mul_comm (Λ.Q f), mul_smul, SaturatedFamily.pullEqMul, Frobenius.inftyCommuteEq, mul_div_assoc]

theorem addIdentity_221 (D : ℝ) (f : ℕ) : Λ.q * (D / Λ.Q (f + 1)) = D / Λ.Q f := by
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  simp only [Frobenius.Q, pow_succ]
  push_cast
  field_simp

theorem mulBoundInProof_72 {x : submonoidEnd_2 Λ M} {y : submonoidEnd_2 Λ N} {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ ε f 𝔟, CondSuccCondition Λ x.1 f 𝔟 ε → ∃ g 𝔠, CondSuccCondition Λ y.1 g 𝔠 ε ∧ a * (𝔠.degree / Λ.Q g) ≤ b * (𝔟.degree / Λ.Q f)) :
    a * y.ringHomEqSupport ≤ b * x.ringHomEqSupport := by
  simp only [submonoidEnd_2.ringHomEqSupport, ENNReal.mul_iSup, ENNReal.mul_iInf_of_ne (Nat.cast_ne_zero.2 ha) (ENNReal.natCast_ne_top a),
    ENNReal.mul_iInf_of_ne (Nat.cast_ne_zero.2 hb) (ENNReal.natCast_ne_top b)]
  refine iSup₂_mono fun ε _ => le_iInf₂ fun f 𝔟 => le_iInf fun isOpenMemTarget => ?_
  obtain ⟨g, 𝔠, valuationIff_2, le⟩ := h ε f 𝔟 isOpenMemTarget
  refine iInf₂_le_of_le g 𝔠 (iInf_le_of_le valuationIff_2 ?_)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul a.cast_nonneg,
    ← ENNReal.ofReal_mul b.cast_nonneg]
  exact ENNReal.ofReal_le_ofReal le

theorem curBound {x : submonoidEnd_2 Λ M} {y : submonoidEnd_2 Λ N}
    (h : ∀ ε f 𝔟, CondSuccCondition Λ x.1 f 𝔟 ε → ∃ 𝔠, CondSuccCondition Λ y.1 f 𝔠 ε ∧ 𝔠.degree ≤ 𝔟.degree) : y.ringHomEqSupport ≤ x.ringHomEqSupport := by
  simpa using mulBoundInProof_72 one_ne_zero one_ne_zero fun ε f 𝔟 hb => (h ε f 𝔟 hb).elim fun 𝔠 hc =>
    ⟨f, 𝔠, hc.1, by simpa using div_le_div_of_nonneg_right hc.2 (Λ.Q f).coe_nonneg⟩

variable [Infinite K]

theorem isClosedLeClosureSubsetLe {c c' : submonoidEnd_2 Λ M → ℝ} {A A' : ℝ} (hA : 0 ≤ A) (hA' : 0 ≤ A')
    (hc : ∀ x y, c x - c y ≤ A * √(rankDistance x y)) (hc' : ∀ x y, c' x - c' y ≤ A' * √(rankDistance x y))
    (h : ∀ f 𝔟 h, c (submonoidEnd_2.gen Λ f 𝔟 h) ≤ c' (submonoidEnd_2.gen Λ f 𝔟 h)) (x : submonoidEnd_2 Λ M) : c x ≤ c' x := by
  have lim : Tendsto (fun ε : ℝ => c' x + (A + A') * √ε) (𝓝[>] 0) (𝓝 (c' x)) :=
    (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim (eventually_nhdsWithin_of_forall fun ε hε => ?_)
  obtain ⟨f, 𝔟, hb⟩ := x.2 ε hε
  have isOpenMemTarget : √(rankDistance x (submonoidEnd_2.gen Λ f 𝔟 hb.1)) ≤ √ε := Real.sqrt_le_sqrt ((submonoidEnd_2.iffSubBoundMonotone ..).2 hb.2)
  have h₁ := (hc x _).trans (mul_le_mul_of_nonneg_left isOpenMemTarget hA)
  have h₂ := (hc' _ x).trans (mul_le_mul_of_nonneg_left (supCommInfCommEq x _ ▸ isOpenMemTarget) hA')
  linarith [h f 𝔟 hb.1]

theorem submonoidEndIdentity_4 {F : submonoidEnd_2 Λ M → submonoidEnd_2 Λ N} (hF : Monotone F) (hvImpl : ∀ x, val (F x) = val x) {k : ℝ} (hk : 0 ≤ k)
    {s s' : OnePoint K} {z : M.F} {z' : N.F}
    (h : ∀ f 𝔟 h, submonoidEnd_2.isIntegralToSubring s' z' (F (submonoidEnd_2.gen Λ f 𝔟 h)) = k * 𝔟.submonoidEndSupportMonomial Λ f s z) (x : submonoidEnd_2 Λ M) :
    submonoidEnd_2.isIntegralToSubring s' z' (F x) = k * submonoidEnd_2.isIntegralToSubring s z x := by
  have left : ∀ x y, submonoidEnd_2.isIntegralToSubring s' z' (F x) - submonoidEnd_2.isIntegralToSubring s' z' (F y) ≤ radius z' * √(rankDistance x y) := fun x y =>
    (submonoidEnd_2.subLeMatrix ..).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (subBound_4 hF hvImpl x y)) (valueNonneg _))
  have right : ∀ x y : submonoidEnd_2 Λ M, k * submonoidEnd_2.isIntegralToSubring s z x - k * submonoidEnd_2.isIntegralToSubring s z y ≤ k * radius z * √(rankDistance x y) := fun x y => by
    rw [← mul_sub, mul_assoc]
    exact mul_le_mul_of_nonneg_left (submonoidEnd_2.subLeMatrix ..) hk
  have hz := mul_nonneg hk (valueNonneg z)
  exact le_antisymm (isClosedLeClosureSubsetLe (valueNonneg _) hz left right (fun f 𝔟 hb => by rw [h, submonoidEnd_2.genIdentity_4]) x)
    (isClosedLeClosureSubsetLe hz (valueNonneg _) right left (fun f 𝔟 hb => by rw [h, submonoidEnd_2.genIdentity_4]) x)

section LaxHom
variable (d : FiniteMassSubmoduleSystem.LaxHom M N)

omit [Infinite K] in
theorem subBoundSubLe (A B : M.Sub Unit) : rankDistance (d.app Unit A) (d.app Unit B) ≤ rankDistance A B :=
  subBound_4 (L' := N.Sub Unit) (d.app Unit).monotone (d.rank_app Unit) A B

theorem tendstoGtCofinite_7 {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) (f : ℕ) :
    Tendsto (fun s => rankDistance ((𝔟.valueNonnegPolynomialLe d).at Λ f s) (d.app Unit (𝔟.at Λ f s))) cofinite (𝓝 0) :=
  (𝔟.tendstoIdentity_2 d h).2.2.2.comp (Function.LeftInverse.injective (Λ.sIdentity_5 f)).tendsto_cofinite

theorem tendstoGtCofinite_2 (x : submonoidEnd_2 Λ M) :
    ∃ c : submonoidEnd_2 Λ N, Tendsto (fun s => rankDistance (c.1 s) (d.app Unit (x.1 s))) cofinite (𝓝 0) :=
  submonoidEnd_2.ncardEqAlgebraMap fun ε hε => by
    obtain ⟨f, 𝔟, hb⟩ := x.2 _ (half_pos hε)
    refine ⟨submonoidEnd_2.gen Λ f _ (𝔟.tendstoIdentity_2 d hb.1).1, ?_⟩
    filter_upwards [(tendstoGtCofinite_7 (Λ := Λ) d hb.1 f).eventually_lt_const (half_pos hε)] with s hs
    have h₁ := relBound_4 ((𝔟.valueNonnegPolynomialLe d).at Λ f s) (d.app Unit (𝔟.at Λ f s)) (d.app Unit (x.1 s))
    have h₂ := subBoundSubLe d (𝔟.at Λ f s) (x.1 s)
    exact h₁.trans (by linarith [hb.2 s, supCommInfCommEq (x.1 s) (𝔟.at Λ f s)])
end LaxHom

section FilterCondition
variable {x y : submonoidEnd_2 Λ M} {g g' : OnePoint K → M.Sub Unit}

theorem xLeY_6 (hx : Tendsto (fun s => rankDistance (x.1 s) (g s)) cofinite (𝓝 0))
    (hy : Tendsto (fun s => rankDistance (y.1 s) (g' s)) cofinite (𝓝 0)) (h : ∀ s, g s ≤ g' s) : x ≤ y := by
  refine submonoidEnd_2.xLeY_3 (squeeze_zero (fun _ => relNonneg _ _) (fun s => ?_) (by simpa using hx.add hy))
  linarith [relBound_2 (x.1 s) (g s) (y.1 s), relBound_3 (h s) (y.1 s), relIdentity_2 (x.1 s) (g s),
    relIdentity_2 (y.1 s) (g' s), relNonneg (g s) (x.1 s), relNonneg (y.1 s) (g' s)]

theorem hEqSpec (hx : Tendsto (fun s => rankDistance (x.1 s) (g s)) cofinite (𝓝 0))
    (hy : Tendsto (fun s => rankDistance (y.1 s) (g s)) cofinite (𝓝 0)) : x = y :=
  (xLeY_6 hx hy fun _ => le_rfl).antisymm (xLeY_6 hy hx fun _ => le_rfl)

theorem rIdentity_2 (hx : Tendsto (fun s => rankDistance (x.1 s) (g s)) cofinite (𝓝 0)) {r : ℝ} (h : ∀ s, val (g s) = r) :
    val x = r :=
  sub_eq_zero.1 (abs_nonpos_iff.1 (ge_of_tendsto' hx fun s => by
    rw [← submonoidEnd_2.aevalEqEval_2 s x, ← h s]
    exact subBound _ _))
end FilterCondition

end MulIInfOfNeTendstoCofiniteTheory
end BinaryForms
end ArithmeticProofFramework
