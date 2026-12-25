import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.TowerConstants.DepthCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AbcPolynomialMethod
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits E
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 UltrafilterTendstoAtTopRepData)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (subalgebraMvPolynomial_2 atomSupEq)

section CMFieldPropertiesImpl
variable {ι V : Type} {e : ℝ}

def arithmeticInProof_356 (e : ℝ) (r : SubmoduleAtomRulesData ι V) : SubmoduleAtomRulesData ι V :=
  { r with
    θ := (1 - e) * r.θ - e
    γ := (1 - e) * r.γ + e
    pl := r.pl.map fun f => ⟨f.ϖ, (1 - e) * f.g, f.P.map (maxIdentitySubmodule e)⟩ }

theorem unfoldSubmoduleEq (o : V) (r : SubmoduleAtomRulesData ι V) : (arithmeticInProof_356 e r).K o = (r.K o).map (maxIdentitySubmodule e) := by
  unfold SubmoduleAtomRulesData.K submoduleInProof_6.map
  rw [submoduleInProof_6.submoduleIdentity_34, List.map_map]
  refine congrArg _ ((List.map_map ..).trans (List.map_congr_left fun f _ => ?_))
  show _ ⊓ submoduleInProof_6.atom (IhCases.t o {f.ϖ} ((1 - e) * f.g + ((1 - e) * r.θ - e))) =
    _ ⊓ submoduleInProof_6.atom (IhCases.t o {f.ϖ} ((1 - e) * (f.g + r.θ) - e))
  rw [mul_add, add_sub_assoc]
  rfl

theorem mulNonneg_2 {θ k : ℝ} (he : 0 ≤ e) (heImpl : e ≤ 1 / 4) (h : 2 * e ≤ θ) (h' : θ ≤ k) :
    0 ≤ (1 - e) * θ - e ∧ (1 - e) * θ - e ≤ k := ⟨by nlinarith, by nlinarith⟩

theorem forAllDataGtSubalgebra {k : ℕ} {A : Set V} (he : 0 ≤ e) (heImpl : e ≤ 1 / 4) (hk : 1 ≤ k) {x : submoduleInProof_6 (IhCases ι V)}
    (h : x.ForAllDataInProof fun a => a.SubringLamCondition k ∧ a.subalgebraInProof A) (h' : x.ForAllDataInProof (maxIdentitySubmodule_2 (2 * e))) :
    (x.map (maxIdentitySubmodule e)).ForAllDataInProof fun a => a.SubringLamCondition k ∧ a.subalgebraInProof A := by
  induction x with
  | atom a =>
    cases a with
    | t z T θ => exact ⟨⟨h.1.1, mulNonneg_2 he heImpl h' h.1.2.2⟩, h.2⟩
    | c ω γ =>
      have k1Impl : (1 : ℝ) ≤ k := by exact_mod_cast hk
      obtain ⟨⟨h₁, h₂, h₃, h₄⟩, -⟩ := h
      exact ⟨⟨h₁, h₂, by nlinarith, by nlinarith⟩, trivial⟩
  | sup x y ih ih' => exact ⟨ih h.1 h'.1, ih' h.2 h'.2⟩
  | inf x y ih ih' => exact ⟨ih h.1 h'.1, ih' h.2 h'.2⟩
end CMFieldPropertiesImpl

@[reducible] def rulesInProof_4 (e : ℝ) (T : FinDecDepRulesData) : FinDecDepRulesData := { T with rules := T.rules.map (arithmeticInProof_356 e) }

variable {T : FinDecDepRulesData} {maxIdentity : T.V → ℝ} {e : ℝ}

theorem rulesInProof_7 (wf : T.ArithmeticBoundConditionCondition) (he : 0 ≤ e) (heImpl : e ≤ 1 / 4) (sp : RulesMaxIdentityCondition T maxIdentity e) : (rulesInProof_4 e T).ArithmeticBoundConditionCondition := by
  refine ⟨wf.card, wf.ne, wf.dep, wf.tau, wf.zero, ?_, fun r' hr' => ?_⟩
  · refine le_trans (le_of_eq (congrArg List.sum ((List.map_map ..).trans (List.map_congr_left fun r _ => ?_)))) wf.size
    exact (congrArg subalgebraMvPolynomial_2 (unfoldSubmoduleEq T.o r)).trans (atomSupEq _ _)
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
    obtain ⟨h₁, h₂, h₃⟩ := wf.rule r hr
    obtain ⟨-, -, s₁, s₂⟩ := sp r hr
    refine ⟨⟨h₁.1, mulNonneg_2 he heImpl s₁ h₁.2.2⟩, ?_, fun f' hf' => ?_⟩
    · rw [unfoldSubmoduleEq]
      exact forAllDataGtSubalgebra he heImpl wf.card.2.2 h₂ s₂
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hf'
      exact ⟨(h₃ f hf).1, mul_nonneg (by linarith) (h₃ f hf).2⟩

theorem rulesInProof_5 {Q q : ℕ} {J : ℝ} {y : T.V → T.ι → ℤ} {a : T.V → T.ι → ℕ} (h : AdmLogSmallRulesData T Q J q y a) :
    AdmLogSmallRulesData (rulesInProof_4 e T) Q J q y a := by
  refine ⟨h.zero, h.adm, h.small, fun r' hr' => ?_, fun r' hr' => ?_⟩
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
    exact h.wt r hr
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
    refine ⟨fun f' hf' => ?_, List.pairwise_map.2 (h.mvPolynomialIffValuation r hr).2⟩
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hf'
    exact (h.mvPolynomialIffValuation r hr).1 f hf

theorem maxIdentityGtLen {len : submoduleInProof_6 (IhCases T.ι T.V) → submoduleInProof_6 (IhCases T.ι T.V) → ℝ} {dp : T.V → T.ι → ℝ} {F η η' : ℝ}
    (he : 0 ≤ e) (heImpl : e ≤ 1 / 4) (hF : 0 ≤ F) (hη : F * η ≤ (1 - e) * η')
    (pos : ∀ x x', 0 ≤ F * len (submoduleInProof_6.map (maxIdentitySubmodule e) x) (submoduleInProof_6.map (maxIdentitySubmodule e) x'))
    (h : RulesSumCondition_3 (rulesInProof_4 e T) (fun v => (1 - e) * maxIdentity v - e) len dp 0 η) :
    RulesSumCondition_3 T maxIdentity (fun x x' => F * len (x.map (maxIdentitySubmodule e)) (x'.map (maxIdentitySubmodule e))) dp (2 * e) η' := by
  intro r hr
  have h₀ := h _ (List.mem_map.2 ⟨r, hr, rfl⟩)
  rw [unfoldSubmoduleEq] at h₀
  have h₁ : ((arithmeticInProof_356 e r).pl.map fun f => dp r.z f.ϖ * f.g).sum =
      (1 - e) * (r.pl.map fun f => dp r.z f.ϖ * f.g).sum := by
    rw [← List.sum_map_mul_left]
    exact congrArg List.sum ((List.map_map ..).trans (List.map_congr_left fun f _ => mul_left_comm _ _ _))
  have h₂ : F * ((arithmeticInProof_356 e r).pl.map fun f => dp r.z f.ϖ * f.g * (len ((srcStrictBound maxIdentity r).map (maxIdentitySubmodule e)) f.P +
      len ((srcStrictBound maxIdentity r).map (maxIdentitySubmodule e)) (.atom (.t r.z {f.ϖ} ((1 - e) * r.θ - e))))).sum =
      (1 - e) * (r.pl.map fun f => dp r.z f.ϖ * f.g * (F * len ((srcStrictBound maxIdentity r).map (maxIdentitySubmodule e)) (f.P.map (maxIdentitySubmodule e)) +
        F * len ((srcStrictBound maxIdentity r).map (maxIdentitySubmodule e)) (.atom (.t r.z {f.ϖ} ((1 - e) * r.θ - e))))).sum := by
    rw [← List.sum_map_mul_left, ← List.sum_map_mul_left]
    refine congrArg List.sum ((List.map_map ..).trans (List.map_congr_left fun f _ => ?_))
    simp only [Function.comp]
    ring
  have h₃ := mul_le_mul_of_nonneg_left h₀ hF
  have h₄ := pos (srcStrictBound maxIdentity r) (r.K T.o)
  change F * ((((arithmeticInProof_356 e r).pl.map fun f => dp r.z f.ϖ * f.g).sum - ((1 - e) * r.γ + e) - 0) *
    len ((srcStrictBound maxIdentity r).map (maxIdentitySubmodule e)) ((r.K T.o).map (maxIdentitySubmodule e))) ≤ _ at h₃
  rw [mul_add, h₁, mul_left_comm] at h₃
  refine le_of_mul_le_mul_left (a := 1 - e) ?_ (by linarith)
  rw [mul_add]
  refine le_trans ?_ (h₃.trans (add_le_add h₂.le hη))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith) h₄

set_option maxHeartbeats 800000 in
theorem cardLeSelfPow : AbcStatementRelativeInequalityAt_3 := by
  intro hD L hL T maxIdentity c E wf hτ hc hE sp J hJImpl M hM hMJ
  obtain ⟨s, sAImpl, hBGtDep, spanToList, sF, bGt⟩ := hD T.dep T.n c E wf.ne wf.dep hc hE
  have FrameCondition_2 : 4 ≤ logSqrtLog c T.n E := by
    have pos : 0 < logSqrtLog c T.n E := Nat.pos_of_ne_zero fun h => by
      rw [h, Nat.cast_zero, zero_mul] at sF
      exact absurd sF (by norm_num)
    exact Nat.le_of_dvd pos ((Dvd.intro _ rfl).mul_right _)
  unfold constantFamilyComparisonConstant_2 at hJImpl ⊢
  generalize logSqrtLog c T.n E = F at *
  have SubPairwiseCondition : (4 : ℝ) ≤ E := by exact_mod_cast hE
  have he : (0 : ℝ) ≤ 1 / E := by positivity
  have heImpl : (1 : ℝ) / E ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) SubPairwiseCondition
  generalize (1 : ℝ) / E = e at *
  have mvPolynomialInProof : (0 : ℝ) < T.k := Nat.cast_pos.2 wf.card.2.2
  have hFrameConditionIdentity : (4 : ℝ) ≤ F := by exact_mod_cast FrameCondition_2
  have hm : (((T.k + 1) * F ^ 2 : ℕ) : ℝ) = (T.k + 1) * F * F := by push_cast; ring
  have instFintypeInProof : 4 * ((T.k : ℝ) + 1) ≤ (T.k + 1) * F := by nlinarith
  have subringInProof_4 : (F : ℝ) ≤ ((T.k + 1) * F ^ 2 : ℕ) := by rw [hm]; nlinarith
  have km : (T.k : ℝ) + 1 ≤ ((T.k + 1) * F ^ 2 : ℕ) := by rw [hm]; nlinarith
  have J0Impl : 0 ≤ J := (Nat.cast_nonneg _).trans hJImpl
  obtain ⟨q, hq, hMStrictBound, hq2Impl, hy⟩ := hL (rulesInProof_4 e T) (fun v => (1 - e) * maxIdentity v - e) s ((T.k + 1) * F ^ 2) J
    ⟨rulesInProof_7 wf he heImpl sp, hτ, Nat.cast_le.1 ((le_add_of_nonneg_right zero_le_one).trans km), sAImpl.trans subringInProof_4, hBGtDep, spanToList,
      sF.trans (mul_le_mul_of_nonneg_right subringInProof_4 s.valuePos_7.le)⟩
    (fun r' hr' => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
      exact mulNonneg_2 he heImpl (sp r hr).1 (sp r hr).2.1)
    hJImpl M hM (hMJ.trans (mul_le_mul_of_nonneg_right (by linarith) J0Impl))
  refine ⟨q, hq, hMStrictBound, hq2Impl, fun y a hV => ?_⟩
  obtain ⟨p, hp, hp0, W, ζ, σ, X, hPDvdM, ex, un, hMem_34, hRules_3, rules⟩ := hy y a (rulesInProof_5 hV)
  have σ1 : 1 ≤ σ := by linarith
  have inlInr_2 := s.valuePos_7
  have low : ((T.k : ℝ) + 1) * F ≤ s.N * σ :=
    calc ((T.k : ℝ) + 1) * F ≤ (T.k + 1) * F * (F * s.N) := le_mul_of_one_le_right (by positivity) sF
      _ = s.N * ((T.k + 1) * F * F) := by ring
      _ ≤ s.N * σ := mul_le_mul_of_nonneg_left (hm ▸ hMem_34) inlInr_2.le
  have high : s.N * σ ≤ σ := mul_le_of_le_one_left (by linarith) spanToList
  refine ⟨p, hp, (1 - e) * (s.N * σ), hPDvdM, ?_, by nlinarith, ?_, fun y' hy' => ?_⟩
  · exact_mod_cast (km.trans hMem_34).trans ((le_self_pow₀ σ1 (by norm_num)).trans hRules_3)
  · exact (pow_le_pow_left₀ (mul_nonneg (by linarith) (by positivity)) (by nlinarith) 3).trans hRules_3
  · let len (x x' : submoduleInProof_6 (IhCases T.ι T.V)) : ℝ :=
      RealValuedLattice.rel (G.subInProof_4 s ζ X σ y' x) (G.subInProof_4 s ζ X σ y' x')
    let liftedLen (x x' : submoduleInProof_6 (IhCases T.ι T.V)) : ℝ :=
      F * len (x.map (maxIdentitySubmodule e)) (x'.map (maxIdentitySubmodule e))
    let dp (v : T.V) (l : T.ι) : ℝ := intLogHeight (y v l) / J
    have law : PrimesSubNormFinrankData p T.dep ((1 - e) * (s.N * σ)) e T.k y' liftedLen :=
      bGt p W ζ σ X y' T.k wf.card.2.2 ex un hMem_34 hRules_3
    have inputRules : RulesSumCondition_3 (rulesInProof_4 e T)
        (fun v => (1 - e) * maxIdentity v - e) len dp 0
        (1 / (((T.k + 1) * F ^ 2 : ℕ) : ℝ)) := rules y' hy'
    have scale : (F : ℝ) * (1 / (((T.k + 1) * F ^ 2 : ℕ) : ℝ)) ≤
        (1 - e) * (1 / (T.k : ℝ)) := by
      rw [hm, mul_one_div, mul_one_div, div_le_div_iff₀ (by positivity) mvPolynomialInProof,
        ← mul_assoc, mul_comm (F : ℝ)]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
    have outputRules : RulesSumCondition_3 T maxIdentity liftedLen dp (2 * e) (1 / T.k) :=
      maxIdentityGtLen (e := e) (len := len) (dp := dp) he heImpl
        (Nat.cast_nonneg F) scale law.nonneg inputRules
    exact ⟨liftedLen, law, outputRules⟩

end Arithmetic.AbcPolynomialMethod
