import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.IntegerPointAtomBounds.CardCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomialIffAeval
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.NumberFieldAtomBounds.MonomialMemSubmoduleDep

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.AtomDepTheory_2
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

variable [CardNatAbsCondition]

section arith

private theorem sizeBound_4 (k : ℕ) : 2 ≤ CardNatAbsCondition.sz k := by have := CardNatAbsCondition.factorialBound k; omega

private theorem powBoundInProof_1337 (k : ℕ) : 36 * k ^ 3 ≤ CardNatAbsCondition.sz k := by have := CardNatAbsCondition.factorialBound k; omega

private theorem sizePos (k : ℕ) : (0 : ℝ) < CardNatAbsCondition.sz k := by
  have := sizeBound_4 k
  exact_mod_cast (show 0 < CardNatAbsCondition.sz k by omega)

private theorem mulBoundInProof_62 {k : ℕ} (hk : 0 < k) : (3 * k : ℝ) / CardNatAbsCondition.sz k ≤ DepZMODTheory.explicitBounds_16
    k := by
  have hR : (36 * (k : ℝ) ^ 3) ≤ CardNatAbsCondition.sz k := by exact_mod_cast powBoundInProof_1337 k
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hIdealEqPosOfNeZero := sizePos k
  have hk2Impl : (0 : ℝ) < 12 * (k : ℝ) ^ 2 := by positivity
  rw [DepZMODTheory.explicitBounds_16, div_le_div_iff₀ hIdealEqPosOfNeZero hk2Impl]
  nlinarith

private theorem valuePos_58 {k : ℕ} (s : ℕ) (hk : 0 < k) : 0 < DepZMODTheory.explicitBounds_12 k s := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hq : 0 < DepZMODTheory.explicitBounds_28 k := by unfold DepZMODTheory.explicitBounds_28; positivity
  have he : 0 < DepZMODTheory.explicitBounds_16 k := by unfold DepZMODTheory.explicitBounds_16; positivity
  have hc : 0 < DepZMODTheory.explicitBounds_23 k s 1 := by
    unfold DepZMODTheory.explicitBounds_23
    rw [if_neg one_ne_zero]
    positivity
  unfold DepZMODTheory.explicitBounds_12
  positivity

end arith

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

private theorem maxLexLeOne (x : ExplicitBoundsCarrier_5 ι φ s k) (l : ι) : (maxLex x l : ℝ) ≤ 1 :=
    by
  have h2 := sizeBound_4 k
  have hx : (x.1 l : ℕ) < CardNatAbsCondition.sz k := (x.1 l).isLt
  have hle : (max 2 (x.1 l : ℕ) : ℕ) ≤ CardNatAbsCondition.sz k := max_le h2 hx.le
  simp only [maxLex, NNReal.coe_div, NNReal.coe_natCast]
  rw [div_le_one (sizePos k)]
  exact_mod_cast hle

private theorem lexLeOne (x : ExplicitBoundsCarrier_5 ι φ s k) (l : DepZMODTheory.BGtPrimePrimeSetoidData ι κ φ s) :
    (lexInProof x l : ℝ) ≤ 1 := by
  rcases l with l | c | pf | ⟨j, l⟩ | u
  · exact maxLexLeOne x l
  · simp [lexInProof]
  · simp [lexInProof]
  · exact maxLexLeOne x l
  · simp [lexInProof]

private theorem inlIdentity_20 (x : ExplicitBoundsCarrier_5 ι φ s k) (i : Fin s) (l : ι) : (univFilterLex κ x i
    (.inl l) : ℝ) = maxLex x l := by
  have hT : (Sum.inl l : DepZMODTheory.BGtPrimePrimeSetoidData ι κ φ s) ∈ DepZMODTheory.univFilter_5 κ i :=
      by simp [DepZMODTheory.univFilter_5]
  simp only [univFilterLex, hT, ↓reduceIte]
  rfl

private theorem reduceIteLe (x : ExplicitBoundsCarrier_5 ι φ s k) (i : Fin s) (l : DepZMODTheory.BGtPrimePrimeSetoidData ι κ φ s) :
    (univFilterLex κ x i l : ℝ) ≤ valuationLtOne_2 (DepZMODTheory.univFilter_5 κ i) l := by
  by_cases h : l ∈ DepZMODTheory.univFilter_5 κ i
  · simp only [univFilterLex, valuationLtOne_2, h, ↓reduceIte]
    exact lexLeOne x l
  · simp [univFilterLex, valuationLtOne_2, h]

private theorem addIdentity_154 {ι' : Type} {dep : ι' → ℕ} (τ : ι' → ℝ) (c : ℝ) (b : ProjectiveVarietiesCondition dep) :
    asIdealEqP p (fun l => τ l + c) b = asIdealEqP p τ b + c * asIdealEqP p 1 b := by
  induction b using Finsupp.induction_linear with
  | zero => simp [asIdealEqP]
  | add a b ha hb =>
    rw [mLeAdd, mLeAdd, mLeAdd, ha, hb]; ring
  | single v e =>
    simp only [asIdealEqP, Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply]; ring

omit [Fact p.Prime] in
private theorem injectiveInProof_53 : Function.Injective (DepZMODTheory.elimInr_45 (ι := ι) (κ := κ) (φ := φ)
    (s := s) n) :=
    by
  intro v w h
  have h' := congrArg (fun u : elimInr (DepZMODTheory.depthInProof_3 ι κ φ n s) => u.1) h
  simp only [DepZMODTheory.elimInr_45, Prod.mk.injEq, Sum.inl.injEq] at h'
  exact Subtype.ext (Prod.ext h'.1 h'.2)

private theorem finsuppMapDomain_2 (ω : DepZMODTheory.BGtPrimePrimeSetoidData ι κ φ s → ℝ) (b : ProjectiveVarietiesCondition (fun _ : ι => n)) :
    asIdealEqP p ω (Finsupp.mapDomain (DepZMODTheory.elimInr_45 (κ := κ) (φ := φ) (s := s) n) b) = asIdealEqP p
            (fun l => ω
            (.inl l)) b := by
  induction b using Finsupp.induction_linear with
  | zero => simp [asIdealEqP]
  | add a b ha hb => rw [Finsupp.mapDomain_add, mLeAdd, mLeAdd, ha, hb]
  | single v e =>
    rw [Finsupp.mapDomain_single]
    simp only [asIdealEqP, Finsupp.weight_single]
    rfl

private theorem supIdentity_9 {ω : DepZMODTheory.BGtPrimePrimeSetoidData ι κ φ s → ℝ} {γ : ℝ} {P : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p)
    (fun _ : ι => n)}
    (h : P ∈ submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) (fun l => ω (.inl l)) γ) :
    DepZMODTheory.subfieldInProof_20 (κ := κ) (φ := φ) (s := s) p n P ∈ submoduleDep p (DepZMODTheory.depthInProof_3 ι κ φ n s)
        (ResidueGeometry.PrimeFieldClosure p) ω γ := by
  classical
  refine depIffSupport.2 fun a ha => ?_
  change a ∈ (rename (DepZMODTheory.elimInr_45 (κ := κ) (φ := φ) (s := s) n) P).support at ha
  rw [support_rename_of_injective injectiveInProof_53] at ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
  rw [finsuppMapDomain_2]
  exact depIffSupport.1 h b hb

private theorem prodMemDep {K : Type} [CommRing K] {ι' : Type} {dep : ι' → ℕ} {ω : ι' → ℝ}
    {γ : ℝ} :
    ∀ (m : ℕ) (Q : Fin m → idealMvPowerSeries K dep), (∀ a, Q a ∈ submoduleDep p dep K ω γ) → ∏ a, Q a ∈ submoduleDep p dep K ω (m * γ)
  | 0, Q, _ => by
    rw [Fin.prod_univ_zero]
    simpa using powMemDep (Submodule.zero_mem (submoduleDep p dep K ω γ)) 0
  | m + 1, Q, h => by
    rw [Fin.prod_univ_succ]
    have hh := mulMemDep (h 0) (prodMemDep m (fun a => Q a.succ) fun a => h a.succ)
    have e : ((m + 1 : ℕ) : ℝ) * γ = γ + m * γ := by push_cast; ring
    rw [e]
    exact hh

end

theorem ltOfLtOfLeUnfold_4 : CardPrimeCondition_10 := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hsk g τ γ x p _ N elimSym_2 hN i m P hm hP R hR
  have hk : 0 < k := lt_of_lt_of_le hn hnk
  have hValueEqZero_15 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨-, hfτ, hAevalNeZero_6⟩ := elimSym_2
  have hUnfoldIdentity_8 : 0 ≤ explicitBounds_43 x i := by unfold explicitBounds_43; positivity
  have hExpIdentity_2 := mulBoundInProof_62 hk
  have he : 0 ≤ DepZMODTheory.explicitBounds_16 k := by unfold DepZMODTheory.explicitBounds_16; positivity
  have hfac : ∀ a, DepZMODTheory.subfieldInProof_20 (κ := κ) (φ := φ) (s := s) p n (P a) ∈
      submoduleDep p (DepZMODTheory.depthInProof_3 ι κ φ n s) (ResidueGeometry.PrimeFieldClosure p) (fun l => (univFilterLex κ x i l : ℝ))
              (explicitBounds_43 x i) := by
    intro a
    apply supIdentity_9
    refine depIffSupport.2 fun b hb => ?_
    have h1 : asIdealEqP p 1 b ≤ k := depIffSupport.1 (hP a).1 b hb
    have h2 : asIdealEqP p τ b ≤ γ i := depIffSupport.1 (hP a).2 b hb
    have hc : 0 ≤ DepZMODTheory.explicitBounds_16 k / k + 3 / CardNatAbsCondition.sz k :=
        by unfold DepZMODTheory.explicitBounds_16; positivity
    have h3 : (DepZMODTheory.explicitBounds_16 k / k + 3 / CardNatAbsCondition.sz k) * asIdealEqP p 1 b ≤ (DepZMODTheory.explicitBounds_16 k / k +
        3 / CardNatAbsCondition.sz k) * k :=
      mul_le_mul_of_nonneg_left h1 hc
    have lamInProof_86 : DepZMODTheory.explicitBounds_16 k / k * k = DepZMODTheory.explicitBounds_16 k := by field_simp
    have lamInProof_87 : 3 / (CardNatAbsCondition.sz k : ℝ) * k = 3 * k / CardNatAbsCondition.sz k := by ring
    have h4 : (DepZMODTheory.explicitBounds_16 k / k + 3 / CardNatAbsCondition.sz k) * k = DepZMODTheory.explicitBounds_16 k + 3 * k /
        CardNatAbsCondition.sz k := by rw [add_mul, lamInProof_86, lamInProof_87]
    have h5 := hAevalNeZero_6 i
    have key : asIdealEqP p
        (fun l => τ l + (DepZMODTheory.explicitBounds_16 k / k + 3 / CardNatAbsCondition.sz k)) b ≤ explicitBounds_43 x i := by
      rw [addIdentity_154]
      linarith
    refine (supportIdentitySumLeSumLe (fun l => ?_) b).trans key
    show (univFilterLex κ x i (.inl l) : ℝ) ≤ _
    rw [inlIdentity_20]
    linarith [(hfτ l).2]
  have hprodImpl := prodMemDep m
      (fun a => DepZMODTheory.subfieldInProof_20 (κ := κ) (φ := φ) (s := s) p n (P a)) hfac
  have hR' := SupportMonomialSubsetWeightTheory.qMemDep_2 (reduceIteLe (κ := κ) x i) le_rfl hR
  have hmul := mulMemDep hprodImpl hR'
  have hθ := valuePos_58 s hk
  have hNpos : 0 < N := lt_of_lt_of_le (sizePos k) hN
  have hmgImpl := mul_le_mul_of_nonneg_right hm hUnfoldIdentity_8
  have hNBound_7 := mul_pos hθ hNpos
  refine depIffSupport_4.2 fun a ha => ?_
  have hd := depIffSupport.1 hmul a ha
  unfold DepZMODTheory.explicitBounds_32
  nlinarith

end ExplicitBounds.AtomDepTheory_2
