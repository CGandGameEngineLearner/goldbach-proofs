module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.LamIsRat
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.TowerStepDistances.SubmoduleBound3

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.TranscendentalAevalCondition
open RadialMetricAction

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {n C₀ : ℕ}

theorem arithmeticInProof_23 {s : Sc} {𝒮 : FamImpl A n C₀ s} {x} {z ε ε' D D' : ℝ} (h : IsRatValuationIdentityCondition d 𝒮 x z ε D) (hε : ε ≤ ε')
    (hD : D ≤ D') : IsRatValuationIdentityCondition d 𝒮 x z ε' D' := fun L hL =>
  let ⟨y, hy, hl⟩ := h L hL
  ⟨y, hy.mono le_rfl hD, hl.mono hε hε⟩

theorem oneLeLog {z : ℝ} (hz : 0 ≤ z) :
    1 ≤ expSubIff z ∧ z / 2 - 1 ≤ Real.log (expSubIff z) ∧ Real.log (expSubIff z) ≤ z / 2 := by
  have h₁ : 1 ≤ Real.exp (z / 2) := Real.one_le_exp (by linarith)
  have hQ : 1 ≤ expSubIff z := Nat.le_floor (by exact_mod_cast h₁)
  have hQ' : (1 : ℝ) ≤ expSubIff z := by exact_mod_cast hQ
  refine ⟨hQ, ?_, (Real.log_le_iff_le_exp (by linarith)).2 (Nat.floor_le (by linarith))⟩
  rw [Real.le_log_iff_exp_le (by linarith), Real.exp_sub, div_le_iff₀ (Real.exp_pos 1)]
  have h₂ : Real.exp (z / 2) < expSubIff z + 1 := Nat.lt_floor_add_one _
  nlinarith [Real.add_one_le_exp 1]

variable (hA : NumberFieldAlgebraMapCondition d C) (h₀ : 10 ≤ C₀)
include hA h₀

theorem injectiveIdentity_2 : ∀ᶠ s : Sc in subIff_2, ∀ (𝒮 : FamImpl A n C₀ s) x (y : A.M.F) (L : MixedSampleSpace → ℤ) (z ς e ε D : ℝ),
    (∀ p, Eqv (x p) ∧ Le (x p) (entropyFiltration (𝒮 p).W)) → s.logSubIff n C₀ ≤ z → MeasureUniformOnCondition s.J z L → IsRat d y (s.t + 1) D →
    RedAlgebraMapMapAlgebraMapOnFunData 𝒮 ς e y x L → ς ≤ ε → e + s.tiImpl 1 ≤ ε → IsRatValuationIdentityCondition d 𝒮 x z ε D := by
  filter_upwards [arithmeticSubIff_8 (A := A) (n := n) h₀ 1, MeasureUniformOnCondition.mulEqCard n (C₀ := C₀) (by omega)]
    with s isOpenMemTarget mulEqCard 𝒮 x y L z ς e ε D hx hz hL hy hl renamingInProof_10 he L' hL'
  obtain ⟨g, hg⟩ := hL.conj hL'
  exact ⟨g • y, hy.g hA g,
    (isOpenMemTarget 𝒮 ς e _ x _ L' hx (mulEqCard z L' hz hL') hg (hl.g (fun p => (hx p).1) hL.detLog g)).mono renamingInProof_10 he⟩

theorem lamBound_28 (C₁ : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff_2, ∀ (𝒮 : FamImpl A n C₀ s) (j : ℕ) (α z ς e ε D : ℝ) (L : MixedSampleSpace → ℤ)
    (w : A.M.F) (u : ∀ p, (𝒮 p).W.M.F), j < n → α ∈ Set.Icc (0 : ℝ) 1 → s.logSubIff n C₀ ≤ z → MeasureUniformOnCondition s.J z L →
    IsRat d w (s.lam ^ C₁) D → D ≤ 2 * s.J ^ 2 → (EvalGtNcardCondition ς fun p => dist (A.reduceFiltration p.1 w) ((𝒮 p).evalEqZero_2 (u p)) ≤ e) →
    (∀ p E, FilterPrimesPrimesCondition s E L → dist (projFixedByStabilizer L (u p)) ((𝒮 p).T.ValuationMvPolynomialCondition j α E) ≤ s.tiImpl 1) →
    ς + s.tiImpl 1 ≤ ε → e + 4 * s.tiImpl 1 ≤ ε → ε ≤ 1 / 2 →
    IsRatValuationIdentityCondition d 𝒮 (fun p => (𝒮 p).T.ValuationMvPolynomialCondition j α) z ε (D + s.lam ^ C') := by
  obtain ⟨C', hproj⟩ := bLeIsRat (n := n) hA h₀ (C₁ + 1)
  refine ⟨C', ?_⟩
  filter_upwards [hproj, arithmeticSubIff_3 (n := n) hA h₀ 1, injectiveIdentity_2 (n := n) hA h₀, MeasureUniformOnCondition.mulEqCard n (C₀ := C₀) (by omega),
    antitoneStrictBound, arithmeticSubIff_2, powBoundInProof_19 n 0 1, cLeLam 1]
    with s hproj hSupIdentity htrImpl mulEqCard ⟨_, erImpl, pos, anti⟩ hw hn hl 𝒮 j α z ς e ε D L w u hj hα hz hL logHeightLeNum hD isOpenMemTarget hu renamingInProof_10 he hε
  have tiImpl : s.tiImpl (C₁ + 1) ≤ s.tiImpl 1 := anti (by omega)
  have hw₀ : 0 ≤ windowMass s.subringMembership := by linarith [hw.hLe_7, hw.pos]
  obtain ⟨w', hRationalPointUnivCard, -, hred⟩ := hproj 𝒮 L w _ D u hL.detLog logHeightLeNum (pow_le_pow_right₀ hl (by omega)) hD
  have lift : RedAlgebraMapMapAlgebraMapOnFunData 𝒮 (ς + s.tiImpl 1) (e + 2 * s.tiImpl 1) w' (fun p => (𝒮 p).T.ValuationMvPolynomialCondition j α) L :=
    (isOpenMemTarget.depGt hred).mono (by linarith) fun p ⟨h₁, h₂⟩ E hE => by
      have h₃ := hu p E hE
      rw [← (𝒮 p).distIdentity_8] at h₃
      linarith [dist_triangle (A.reduceFiltration p.1 w') ((𝒮 p).evalEqZero_2 (projFixedByStabilizer L (u p))) ((𝒮 p).evalEqZero_2 ((𝒮 p).T.ValuationMvPolynomialCondition j α E))]
  have unit : √(n * windowMass s.subringMembership) ≤ 1 := by
    have h₁ : s.erImpl 1 ≤ 1 := by simpa [Sc.erImpl] using erImpl (Nat.zero_le 1)
    have h₂ : n * windowMass s.subringMembership ≤ n * s.erImpl 2 := by gcongr; exact hw.expBound_2
    rw [pow_zero, mul_one] at hn
    exact Real.sqrt_le_one.2 (by linarith)
  obtain ⟨y, hy, hlift⟩ := hSupIdentity 𝒮 _ _ _ _ w' _ L (fun p E hE => ⟨((𝒮 p).T.toNNRealEqPow j hj α hα E hE).1,
    (mulBoundInProof_12 _ hj hα hw₀ hE).trans unit, ((icc_5 _ hj hα).isCentered E hE).eNNRealLeBall⟩) (mulEqCard z L hz hL) (by linarith)
    (by linarith [pos 1]) hRationalPointUnivCard lift
  exact htrImpl 𝒮 _ y L z _ _ ε _ (fun p => ⟨(icc_5 _ hj hα).eqv, loLe _ hj hα⟩) hz hL hy hlift renamingInProof_10 (by linarith)

theorem adjoinIdentity_2 (C₁ : ℝ) (κ : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff_2, ∀ (𝒮 : FamImpl A n C₀ s) (j k : ℕ), j < n → 5 ≤ k →
    k ≤ 2 * s.t ^ κ → ∀ α z ε₁ ε₂ D₁ D₂ : ℝ, 30 * s.logSubIff n C₀ ≤ z → z ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 →
    IsRatValuationIdentityCondition d 𝒮 (fun p => (𝒮 p).T.ValuationMvPolynomialCondition j α) (z / 2 + s.logSubIff n C₀) ε₁ D₁ →
    IsRatValuationIdentityCondition d 𝒮 (fun p => (𝒮 p).T.G j) (z - Real.log (expSubIff z)) ε₂ D₂ →
    k * (ε₁ + ε₂) ≤ √(windowMass s.subringMembership) / (16 * √n * √s.t) → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    IsRatValuationIdentityCondition d 𝒮 (fun p => (𝒮 p).T.ValuationMvPolynomialCondition j (α - 1 / k)) z (ε₁ + ε₂ + 2 * s.subringMembership * √(windowMass s.subringMembership) / k + s.erImpl (κ + 5))
      (D₁ + D₂ + s.valuationIdentity_5 * Real.log (expSubIff z) + s.lam ^ C') := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, .of_forall fun _ _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
  obtain ⟨c₁, hSLeUniv⟩ := polynomialEqIdeal (n := n) hA h₀ C₁ κ
  obtain ⟨c₂, hrem⟩ := lamBound_28 (n := n) hA h₀ 4
  refine ⟨c₁ + c₂ + 1, ?_⟩
  filter_upwards [hSLeUniv, hrem, addNeLog n (C₀ := C₀) (by omega), submoduleBound_5 n h₀ 1, MeasureUniformOnCondition.mulEqCard n (C₀ := C₀) (by omega),
    mulLePow_2 n (C₀ := C₀) (by omega), mulLeLam_3 hn κ, arithmeticSubIff_5, arithmeticSubIff_2, lamNonneg, mulBoundInProof_7 16 (κ + 5), antitoneStrictBound,
    aevalIdentity_9 2 κ, lamBound 2 c₁, lamBound (2 * C₁) 1, lamBound_2, evalEqDep 8, valuePos_13 h₀]
    with s hSLeUniv hrem hVarsSubsetUniv hloc mulEqCard ⟨hΔ, _⟩ ⟨sqrtLeAdd, _⟩ ⟨_, hMulMemAdjoin⟩ hw ⟨_, slope⟩ hti ⟨_, erImpl, pos, _⟩ hκ hc₁ hC₁
      ⟨_, htlImpl, hLamEqDivEqMulInv⟩ ht hnPImpl 𝒮 j k hj hk zeroLeCardDistinct α z ε₁ ε₂ D₁ D₂ hz hzJ hα hα' h₁ h₂ hε hPowBound_73 hPowBound_75
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hJImpl : 8 ≤ s.J := ht.trans (htlImpl.trans hLamEqDivEqMulInv)
  obtain ⟨hQ, -, differentiableOnEqExp⟩ := oneLeLog (show 0 ≤ z by linarith)
  have hk₀ : (0 : ℝ) ≤ 1 / k := by positivity
  have hk₁ : (1 : ℝ) / k ≤ 1 / 5 := by gcongr
  have m₁ : α - 1 / k ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have m₂ : (1 : ℝ) / k ∈ Set.Icc (0 : ℝ) 1 := ⟨hk₀, by linarith⟩
  have nonnegativeStarIdentity := submoduleInProof_83 (J := s.J) (z := z / 2 + s.logSubIff n C₀) (by linarith) (by linarith) 0
  have sY := submoduleInProof_83 (J := s.J) (z := z - Real.log (expSubIff z)) (by linarith) (by linarith) 1
  obtain ⟨linearMapFstAdd, hg, hEImpl⟩ := hVarsSubsetUniv z 0 1 hz fun h => zero_ne_one (congrArg Prod.snd h)
  choose g hg using fun v : Fin k => hg (existsIdealMvPolynomial k v) (by
    simpa [existsIdealMvPolynomial] using (Nat.cast_le.2 v.2.le).trans (zeroLeCardDistinct.trans hκ))
  choose E' hEImpl using hEImpl
  choose E₁ E₂ valuationIdentity_2 isOpenMemTarget hu using fun p => hloc p (𝒮 p).W ((𝒮 p).T.ValuationMvPolynomialCondition j (α - 1 / k)) ((𝒮 p).T.ValuationMvPolynomialCondition j (1 / k)) _ _
    (expSubIff z) (E' p) (icc_5 _ hj m₁) (icc_5 _ hj m₂) (loLe _ hj m₁) (loLe _ hj m₂) nonnegativeStarIdentity.detLog sY.detLog
    (mulEqCard z _ (by linarith) linearMapFstAdd) (hEImpl p).1 (hEImpl p).2.1 (hEImpl p).2.2
  obtain ⟨y₁, r₁, l₁⟩ := h₁ _ nonnegativeStarIdentity
  obtain ⟨y₂, r₂, l₂⟩ := h₂ _ sY
  obtain ⟨w, logHeightLeNum, hred⟩ := hSLeUniv 𝒮 j k (expSubIff z) α ε₁ ε₂ D₁ D₂ ⟨_, _, nonnegativeStarIdentity.detLog, sY.detLog, y₁, y₂, r₁, r₂, l₁, l₂, g, E₁, E₂,
    valuationIdentity_2, fun p v => locInProof_15 (by linarith) (valuationIdentity_2 p) (isOpenMemTarget p) (hg v)⟩ hj hk zeroLeCardDistinct hQ (by linarith) hα hα' hε hPowBound_73 hPowBound_75
  have hw₁ : 0 ≤ 2 * s.subringMembership * √(windowMass s.subringMembership) / k := by have := hw.pos; positivity
  refine arithmeticInProof_23 (hrem 𝒮 j _ z _ _ _ _ _ w _ hj m₁ (by linarith) linearMapFstAdd logHeightLeNum ?_ hred hu (by linarith [pos 1])
    (by linarith) ?_) le_rfl (by linarith [powBoundInProof_35 (show 2 ≤ s.lam by linarith) c₁ c₂])
  · have h₃ : s.valuationIdentity_5 * Real.log (expSubIff z) ≤ s.lam * (C₁ * s.J) :=
      mul_le_mul slope (by linarith) (Real.log_natCast_nonneg _) (by linarith)
    have h₄ : 2 * C₁ * s.lam ^ 1 * s.J ≤ s.J * s.J := by gcongr
    nlinarith
  · have inv : s.t⁻¹ ≤ 8⁻¹ := by gcongr
    have h₃ : s.erImpl (κ + 5) ≤ s.t⁻¹ := by simpa [Sc.erImpl] using erImpl (show 1 ≤ κ + 5 by omega)
    have h₄ := le_mul_of_one_le_left (add_nonneg (powNonneg l₁ hnPImpl) (powNonneg l₂ hnPImpl))
      (show (1 : ℝ) ≤ k by linarith)
    have h₅ : 2 * s.subringMembership * √(windowMass s.subringMembership) / k ≤ 2 * (1 / 4) * 8⁻¹ / 1 := by
      gcongr
      exacts [hw.small.le, hMulMemAdjoin.trans inv, by linarith]
    linarith

end ArithmeticProofFramework.ResidueGeometry.TranscendentalAevalCondition
