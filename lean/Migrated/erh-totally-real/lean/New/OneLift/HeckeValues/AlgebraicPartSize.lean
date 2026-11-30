import New.OneLift.HeckeValues.AlgebraicPartIntegrality
import New.OneLift.HeckeValues.TwistedRatio

/-!
# Archimedean bounds and heights of squared norms of rank-one theta lifts

This file bounds the absolute values of the conjugates under `Aut ℂ` of the squared norm `‖φ‖²`
of the lift `φ = New.Data.CriticalPair.trivialLift` of a critical pair for the trivial twist. It
also bounds the conjugates of `New.Data.CriticalPair.integralAlgebraicPart` for flat pairs
(`New.Data.CriticalPair.HasEmptyRow`, `c = z`). A conjugate of the squared norm is a multiple of the
squared norm of the lift for the conjugate character, and this is an `L`-value times explicit
factors. The file shows that flat pairs exist over a given character of weight zero and bounds the
range of the jet degrees of a main pair (`New.Data.CriticalPair.IsMainPair`). It bounds the height
(`New.HeightLe`) of the squared norm of the untwisted lift of a main pair.

## Main definitions and results

* `New.Data.heightLe_norm_trivialLift_sq`: for a main pair, a bound for the height of the squared
  norm of the untwisted lift.
* `New.Data.CriticalPair.norm_map_integralAlgebraicPart_le`: for a flat pair, every conjugate under
  `Aut ℂ` of `integralAlgebraicPart` at the trivial twist has absolute value at most
  `exp (x ^ 34)`.

Notions from other files:
* `New.Data.CriticalPair`: An integer 1 ≤ z ≤ t and a character ν of U(1)(𝔸) of weight −c, z ≤ c(v)
  ≤ 4b, with tame part supported on the chosen places.
* `New.Data.CriticalPair.integralAlgebraicPart`: The product of
  `n_L = chosenGroupOrder * denomBound ^ 2` and the algebraic part `‖φ‖² / N(Q) ^ (2 z - 1)`
  (`New.Data.CriticalPair.algPart`); the first factor of `n_L` clears the orders of automorphism
  groups, the second the denominators of `φ`.

## Relation to the literature

Critical Hecke L-values of CM fields as squared norms of theta lifts from U(1). See
`Lib.SiegelWeil.RallisInner.SharpData` for sources.
-/

noncomputable section

/-! ## Archimedean bounds for the algebraic part of flat pairs -/

section AlgebraicPartSize

open New Fintype Real LValueData Ideal LevelPlaces «GL» DescentPair

/-- Per-embedding archimedean bound for one value of the theta kernel of a flat pair `p = (ν, z)`
(`HasEmptyRow`, degree `0` so valid for ANY source profile `s₀ : D.Φ → ℂ` with zero `μ_emb`
dependence and ZERO sup over conjugates). -/
lemma New.Data.CriticalPair.sqrt_weylNormSq_pointKernel_le {kBase : Type} [Field kBase]
    [NumberField kBase] [NumberField.IsTotallyReal kBase] {P : Parameters kBase} {D : Data P}
    {s₀ : D.Φ → ℂ} {F : IntermediateField ℚ ℂ} [NumberField F]
    {μ_emb : (F →ₐ[ℚ] ℂ) → D.Φ → ℝ} {M_emb : (F →ₐ[ℚ] ℂ) → ℕ → ℝ}
    (h_vac : P.HasIntegralVacuum)
    (h_at : ERH.HasConjugateDatumAt P D.towerExp s₀ F μ_emb M_emb)
    {p : D.CriticalPair}
    {n : Type} [Fintype n] [DecidableEq n] (hp : p.HasEmptyRow n) (σ : ℂ ≃+* ℂ) (u : Gf D.E Unit)
    (g : Gf D.E n) :
    √(weylNormSq (σ ∘ pointKernel hp.2 TameChar.one u g)) ≤
      (D.M ^ D.f : ℝ) ^ card n *
        exp (M_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom (card n) +
          D.f * card n * log 4) := by
  let L : LValueData D.E n := lValueData hp.2 .one
  have h_weight : L.descentPair.columnCount = 0 := by
    ext τ h
    simp [L, DescentPair.columnCount, mixedWeight, hp.1, Pi.single_apply]
  have h_vec : weylNormSq (σ ∘ (1 : WeylIndexFamily (fun _ : D.Φ ↦ Unit) 0 → ℂ)) = 1 := by
    refine (congrArg weylNormSq ?_).trans (weylNormSq_weylEval_permArray (rowEquivFin _))
    simp [funext_iff, weylEval, Exchange.nablaBasis_eq_one]
  have h_card : card ((D.levelPlaces .one).levelModulus 1).ResidueRing = D.M ^ D.f := by
    have h_twist : IsEmpty (D.levelPlaces .one).TwistIndex := ⟨nofun⟩
    rw [card_levelModulus_residueRing, pow_one, prod_empty (ι := TwistIndex _), mul_one]
    exact prod_q_chosenPlace
  have h_values (σ : ℂ ≃+* ℂ) (y : Matrix n Unit (L.descentPair.levelModulus 1).ResidueRing) :
      ‖σ (L.descentPair.identityBlockIndicator y)‖ ≤ 1 := by
    simp only [identityBlockIndicator]
    split_ifs <;> simp
  obtain ⟨r, h_size, h_eq_r⟩ := P.isVacuumCombination_vacuumDatum 1 h_values
  have := L.charW_hasWeight
  have := L.charV_hasWeight
  let u_wt : D.Φ → ℝ := fun τ ↦ μ_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom τ
  have h_bound := h_at.sqrt_weylNormSq_schurJet_le h_vac σ
      (a_ch := L.descentPair.charW) (b_ch := L.descentPair.charV) (c := fun _ ↦ (1 : ℂ))
      r (h_size σ) u g 1 L.isLiftWeight u_wt
      (fun τ ↦ by simp [u_wt]) (1 : WeylIndex Unit L.descentPair.columnCount → ℂ)
  have h_deg_zero :
      schurJet L.descentPair.columnCount
          (((stdSpace D.E Unit).hom (stdSpace D.E n)).jetSeriesPi D.periodProfile
            (pairWeil (stdSpace D.E Unit) (stdSpace D.E n) L.descentPair.charW L.descentPair.charV
              ((1, u), 1, g) (pointDatum hp.2 .one).val)) =
        schurJet L.descentPair.columnCount
          (((stdSpace D.E Unit).hom (stdSpace D.E n)).jetSeriesPi (fun τ ↦ (1 : ℂ) * s₀ τ)
            (pairWeil (stdSpace D.E Unit) (stdSpace D.E n) L.descentPair.charW L.descentPair.charV
              ((1, u), 1, g) (pointDatum hp.2 .one).val)) := by
    rw [schurJet_jetSeriesPi_eq_smul L.isLiftWeight.1,
      schurJet_jetSeriesPi_eq_smul L.isLiftWeight.1]
    congr 1
    rw [h_weight]
    simp
  have h_pk_pi : pointKernel hp.2 .one u g =
      (schurJet L.descentPair.columnCount
        (((stdSpace D.E Unit).hom (stdSpace D.E n)).jetSeriesPi D.periodProfile
          (pairWeil (stdSpace D.E Unit) (stdSpace D.E n) L.descentPair.charW L.descentPair.charV
            ((1, u), 1, g) (pointDatum hp.2 .one).val))).mulVec 1 := by
    change (schurJet L.descentPair.columnCount
        (MvPowerSeries.rescale (fun x : NumberField.InfinitePlace D.E × n × Unit ↦ D.periodProfile x.1)
          (Space.jetSeries ((stdSpace D.E Unit).hom (stdSpace D.E n)) 1
            (L.descentPair.pairThetaKernel.ω ((1, u), 1, g) (pointDatum hp.2 .one).val)))).mulVec 1 = _
    congr 2
    rw [Space.jetSeries_eq_jetSeriesPi, ← Space.jetSeriesPi_mul_eq_rescale]
    simp only [mul_one]
  have h_lhs : pointKernel hp.2 .one u g =
      (schurJet L.descentPair.columnCount
        (((stdSpace D.E Unit).hom (stdSpace D.E n)).jetSeriesPi (fun τ ↦ (1 : ℂ) * s₀ τ)
          (pairWeil (stdSpace D.E Unit) (stdSpace D.E n) L.descentPair.charW L.descentPair.charV
            ((1, u), 1, g)
            (∑ x ∈ r.support, r x •
              ((stdSpace D.E Unit).hom (stdSpace D.E n)).finHeisenbergOp x
                (P.intVacuum ((stdSpace D.E Unit).hom (stdSpace D.E n))))))).mulVec 1 := by
    rw [h_pk_pi, h_deg_zero]
    exact congrArg (fun f ↦ (schurJet L.descentPair.columnCount
      (((stdSpace D.E Unit).hom (stdSpace D.E n)).jetSeriesPi (fun τ ↦ (1 : ℂ) * s₀ τ)
        (pairWeil (stdSpace D.E Unit) (stdSpace D.E n) L.descentPair.charW L.descentPair.charV
          ((1, u), 1, g) f))).mulVec 1) h_eq_r
  rw [h_lhs]
  refine h_bound.trans_eq ?_
  have h_card_mat :
      (card (n × Unit → (L.descentPair.levelModulus 1).ResidueRing) : ℝ) * 1 =
        (D.M ^ D.f : ℝ) ^ card n := by
    change (card (n × Unit → ((D.levelPlaces .one).levelModulus 1).ResidueRing) : ℝ) * 1 = _
    simp [h_card]
  have h_pow4 : (4 : ℝ) ^ (D.f * card n) = exp ((D.f : ℝ) * card n * log 4) := by
    rw [show (D.f : ℝ) * card n * log 4 = ((D.f * card n : ℕ) : ℝ) * log 4 by push_cast; ring,
      exp_nat_mul, exp_log (by norm_num)]
  rw [h_weight, h_vec, h_card_mat]
  simp only [schurGrowthExponentPi, diagramWeight, card_prod, Fintype.card_unit, mul_one,
    Real.sqrt_one, Pi.zero_apply, zero_smul, Finset.sum_const_zero, Finsupp.zero_apply,
    Nat.cast_zero, zero_div, Nat.factorial_zero, Nat.cast_one, Real.log_one, zero_mul,
    add_zero, show (2 * ((1 : ℕ+) : ℝ) + 2) = 4 by norm_num, h_pow4, ← exp_add]

/-- **Arbitrary-CM per-place archimedean `normSqAt` bound for a scaled lift** (R9 §4–§5 flat-size
ledger on an arbitrary CM field `E` with `[WeilData E]`): for ANY lift data `X : LValueData E n`
(twisted or untwisted), vacuum scale `a : ℂ`, per-place jet scales `b : InfinitePlace E → ℂ`, and
automorphism `σ : ℂ ≃+* ℂ`, if `U(1)` classes at `X.chosenLevel` have trivial stabilisers and every
`σ`-conjugate of `X.pointKernel a b u g` has Gram norm at most `C`, then the scaled lift
`(a ^ card n * ∏ τ, b τ ^ X.rowLength τ) • X.trivialLift` satisfies
`normSqAt σ ≤ #Classes(X.descentPair.levelGroup) * (#Classes(X.chosenLevel) * #TwistGL * C) ^ 2`. -/
lemma New.LValueData.normSqAt_scaledLift_le {E n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] (X : LValueData E n) (a : ℂ)
    (b : NumberField.InfinitePlace E → ℂ) (σ : ℂ ≃+* ℂ) {C : ℝ}
    (h_aut : ∀ g : Gf E Unit, classAut (stdSpace E Unit).Γf X.chosenLevel g = ⊥)
    (h_ker : ∀ (u : Gf E Unit) (g : Gf E n),
      √(weylNormSq (σ ∘ X.pointKernel a b u g)) ≤ C) :
    ((a ^ card n * ∏ τ : NumberField.InfinitePlace E, b τ ^ X.rowLength τ) •
        X.trivialLift).normSqAt σ ≤
      Nat.card (StdClasses X.descentPair.levelGroup) *
        (Nat.card (StdClasses (n := Unit) X.chosenLevel) *
          Nat.card (TwistGL X.toLevelPlaces Unit) * C) ^ 2 := by
  have hC : 0 ≤ C := (sqrt_nonneg _).trans (h_ker 1 1)
  have h_value (g : Gf E n) :
      √(weylNormSq (σ ∘
          ((a ^ card n * ∏ τ : NumberField.InfinitePlace E, b τ ^ X.rowLength τ) •
            X.trivialLift) g)) ≤
        Nat.card (StdClasses (n := Unit) X.chosenLevel) *
          Nat.card (TwistGL X.toLevelPlaces Unit) * C := by
    grw (transparency := default) [X.scaledLift_apply a b h_aut, sqrt_weylNormSq_sum_le, h_ker]
    simp [← Nat.card_eq_fintype_card, Nat.card_prod]
  exact classSum_le_card_mul_sq h_value

/-- **Arbitrary-CM per-place archimedean bound for `‖σ ⟪φ, φ⟫‖` of a scaled lift** (R9 §4–§5):
given `C, C'` bounding `√(weylNormSq (σ ∘ X.pointKernel a b u g))` at `σ` and
`(starRingAut.trans σ).trans starRingAut` respectively, Cauchy–Schwarz gives
`‖σ ⟪φ, φ⟫‖ ≤ #Classes(X.descentPair.levelGroup) * (#Classes(X.chosenLevel) * #TwistGL) ^ 2 * (C * C')`
for `φ = (a ^ card n * ∏ τ, b τ ^ X.rowLength τ) • X.trivialLift`. -/
lemma New.LValueData.norm_map_inner_scaledLift_le {E n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] (X : LValueData E n) (a : ℂ)
    (b : NumberField.InfinitePlace E → ℂ) (σ : ℂ ≃+* ℂ) {C C' : ℝ}
    (h_aut : ∀ g : Gf E Unit, classAut (stdSpace E Unit).Γf X.chosenLevel g = ⊥)
    (h_ker : ∀ (u : Gf E Unit) (g : Gf E n),
      √(weylNormSq (σ ∘ X.pointKernel a b u g)) ≤ C)
    (h_ker_conj : ∀ (u : Gf E Unit) (g : Gf E n),
      √(weylNormSq (((starRingAut.trans σ).trans starRingAut) ∘ X.pointKernel a b u g)) ≤ C') :
    let φ := (a ^ card n * ∏ τ : NumberField.InfinitePlace E, b τ ^ X.rowLength τ) • X.trivialLift
    ‖σ (inner ℂ φ φ)‖ ≤
      Nat.card (StdClasses X.descentPair.levelGroup) *
        (Nat.card (StdClasses (n := Unit) X.chosenLevel) *
          Nat.card (TwistGL X.toLevelPlaces Unit)) ^ 2 * (C * C') := by
  intro φ
  have h1 := X.normSqAt_scaledLift_le a b σ h_aut h_ker
  have h2 := X.normSqAt_scaledLift_le a b ((starRingAut.trans σ).trans starRingAut) h_aut h_ker_conj
  have hC : 0 ≤ C := (sqrt_nonneg _).trans (h_ker 1 1)
  have hC' : 0 ≤ C' := (sqrt_nonneg _).trans (h_ker_conj 1 1)
  calc ‖σ (inner ℂ φ φ)‖
      ≤ √(φ.normSqAt σ) * √(φ.normSqAt ((starRingAut.trans σ).trans starRingAut)) :=
        φ.norm_map_inner_le φ σ
    _ ≤ √(Nat.card (StdClasses X.descentPair.levelGroup) *
          (Nat.card (StdClasses (n := Unit) X.chosenLevel) *
            Nat.card (TwistGL X.toLevelPlaces Unit) * C) ^ 2) *
        √(Nat.card (StdClasses X.descentPair.levelGroup) *
          (Nat.card (StdClasses (n := Unit) X.chosenLevel) *
            Nat.card (TwistGL X.toLevelPlaces Unit) * C') ^ 2) := by
        gcongr
    _ = Nat.card (StdClasses X.descentPair.levelGroup) *
        (Nat.card (StdClasses (n := Unit) X.chosenLevel) *
          Nat.card (TwistGL X.toLevelPlaces Unit)) ^ 2 * (C * C') := by
        rw [sqrt_mul (Nat.cast_nonneg _), sqrt_mul (Nat.cast_nonneg _),
          sqrt_sq (by positivity), sqrt_sq (by positivity)]
        calc (√(Nat.card (StdClasses X.descentPair.levelGroup) : ℝ) *
              (Nat.card (StdClasses (n := Unit) X.chosenLevel) *
                Nat.card (TwistGL X.toLevelPlaces Unit) * C)) *
            (√(Nat.card (StdClasses X.descentPair.levelGroup) : ℝ) *
              (Nat.card (StdClasses (n := Unit) X.chosenLevel) *
                Nat.card (TwistGL X.toLevelPlaces Unit) * C'))
            = (√(Nat.card (StdClasses X.descentPair.levelGroup) : ℝ) *
                √(Nat.card (StdClasses X.descentPair.levelGroup) : ℝ)) *
              ((Nat.card (StdClasses (n := Unit) X.chosenLevel) *
                Nat.card (TwistGL X.toLevelPlaces Unit)) ^ 2 * (C * C')) := by ring
          _ = _ := by rw [mul_self_sqrt (Nat.cast_nonneg _), mul_assoc]

/-- For a flat pair `p = (ν, z)` (`HasEmptyRow`: `ν` has weight `-z` at every infinite place), the
integer `D.chosenGroupOrder * p.denomBound ^ 2`, by which `integralAlgebraicPart` multiplies the
algebraic part `algPart`, is at most `exp (x ^ 33)`, where `x = D.x` is the length of the prime sum.
-/
lemma New.Data.CriticalPair.chosenGroupOrder_mul_denomBound_sq_le {kBase : Type} [Field kBase]
    [NumberField kBase] [NumberField.IsTotallyReal kBase] {P : Parameters kBase} {D : Data P}
    {p : D.CriticalPair} {n : Type} [Fintype n] (hp : p.HasEmptyRow n) :
    (D.chosenGroupOrder * p.denomBound ^ 2 : ℝ) ≤ exp (D.x ^ 33) := by
  -- The rows are empty, so `p.denomBound = D.M ^ (4 f z)`.
  have h_row : p.rowLengthSum = 0 := by simp [hp]
  have h_denom_eq : (p.denomBound : ℝ) = (D.M : ℝ) ^ (4 * D.f * p.z) := by
    rw [denomBound, h_row]
    push_cast
    rw [pow_zero, mul_one, show 2 * D.f * (2 * p.z) = 4 * D.f * p.z by ring]
  have h_log : log (D.chosenGroupOrder * p.denomBound ^ 2) ≤
      log D.chosenGroupOrder + 8 * D.f * p.z * log D.M := by
    have hcg_pos : (0 : ℝ) < D.chosenGroupOrder := mod_cast NeZero.pos D.chosenGroupOrder
    have hd_pos : (0 : ℝ) < p.denomBound := mod_cast NeZero.pos p.denomBound
    rw [log_mul hcg_pos.ne' (by positivity), log_pow, h_denom_eq, log_pow]
    push_cast
    linarith
  exact le_exp_of_log_le (h_log.trans D.le_of_hasLogBound)

/-- Per-embedding Fock deviation for a flat pair of rank `C = card n` over `conjClosure F`
(`archimedean-weighted-kernel.md` §§2, 4, ZERO sup over conjugates). -/
noncomputable def New.Data.flatVacDev {kBase : Type} [Field kBase] [NumberField kBase]
    [NumberField.IsTotallyReal kBase] {P : Parameters kBase} (D : Data P)
    {F : IntermediateField ℚ ℂ} [NumberField F] (M_emb : (F →ₐ[ℚ] ℂ) → ℕ → ℝ)
    (C : ℕ) (emb : conjClosure F →ₐ[ℚ] ℂ) : ℝ :=
  let inc : F →ₐ[ℚ] conjClosure F := IntermediateField.inclusion (le_conjClosure F)
  let embF : F →ₐ[ℚ] ℂ := emb.comp inc
  let embF' : F →ₐ[ℚ] ℂ :=
    (complexConjRatEquiv.toAlgHom.comp (emb.comp (conjClosureEquiv F).toAlgHom)).comp inc
  (M_emb embF C - P.constantBound * (P.q₁ D.towerExp * C + 1) ^ 2) +
    (M_emb embF' C - P.constantBound * (P.q₁ D.towerExp * C + 1) ^ 2)

lemma New.Data.avgOverComplexEmbs_flatVacDev_le_zero {kBase : Type} [Field kBase]
    [NumberField kBase] [NumberField.IsTotallyReal kBase] {P : Parameters kBase} (D : Data P)
    {F : IntermediateField ℚ ℂ} [NumberField F] {M_emb : (F →ₐ[ℚ] ℂ) → ℕ → ℝ}
    (hM_avg : ∀ C : ℕ, avgOverComplexEmbs F (fun emb ↦ M_emb emb C) ≤
      P.constantBound * (P.q₁ D.towerExp * C + 1) ^ 2) (C : ℕ) :
    avgOverComplexEmbs (conjClosure F) (D.flatVacDev M_emb C) ≤ 0 := by
  let inc : F →ₐ[ℚ] conjClosure F := IntermediateField.inclusion (le_conjClosure F)
  let f (emb : conjClosure F →ₐ[ℚ] ℂ) : ℝ :=
    M_emb (emb.comp inc) C - P.constantBound * (P.q₁ D.towerExp * C + 1) ^ 2
  have hf : avgOverComplexEmbs (conjClosure F) f ≤ 0 := by
    have h_eq : f = (fun emb ↦ M_emb (emb.comp inc) C) +
        fun _ ↦ -(P.constantBound * (P.q₁ D.towerExp * C + 1) ^ 2) := by
      ext emb; simp only [f, Pi.add_apply]; ring
    rw [h_eq, avgOverComplexEmbs_add, avgOverComplexEmbs_const,
      avgOverComplexEmbs_comap (le_conjClosure F) (fun emb ↦ M_emb emb C)]
    linarith [hM_avg C]
  have hf_conj : avgOverComplexEmbs (conjClosure F)
      (fun emb ↦ f (complexConjRatEquiv.toAlgHom.comp (emb.comp (conjClosureEquiv F).toAlgHom))) =
      avgOverComplexEmbs (conjClosure F) f :=
    avgOverComplexEmbs_conjClosure F f
  have h_split : D.flatVacDev M_emb C = f +
      fun emb ↦ f (complexConjRatEquiv.toAlgHom.comp (emb.comp (conjClosureEquiv F).toAlgHom)) := rfl
  rw [h_split, avgOverComplexEmbs_add, hf_conj]
  linarith

/-- Archimedean mean bound for flat pairs of rank `card n`: there exist a number field `F ⊆ ℂ`
and an embedding-indexed table `a : (F →ₐ[ℚ] ℂ) → ℝ` with `avgOverComplexEmbs F a ≤ D.x ^ 34`
such that for EVERY flat pair `p = (ν, z)` on `n` (`HasEmptyRow`) and EVERY `σ ∈ Aut ℂ`,
`‖σ (integralAlgebraicPart hp.2 TameChar.one)‖ ≤ exp (a (σ|_F))` (ZERO sup over conjugates). -/
lemma New.Data.CriticalPair.norm_map_integralAlgebraicPart_le {kBase : Type} [Field kBase]
    [NumberField kBase] [NumberField.IsTotallyReal kBase] {P : Parameters kBase} {D : Data P}
    {s₀ : D.Φ → ℂ} (h_vac : P.HasIntegralVacuum)
    (h_conj : ERH.HasConjugateDatum P D.towerExp s₀)
    (n : Type) [Fintype n] [DecidableEq n] :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (a : (F →ₐ[ℚ] ℂ) → ℝ),
      avgOverComplexEmbs F a ≤ D.x ^ 34 ∧
      ∀ {p : D.CriticalPair} (hp : p.HasEmptyRow n) (σ : ℂ ≃+* ℂ),
        ‖σ (integralAlgebraicPart hp.2 TameChar.one)‖ ≤
          exp (a (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom) := by
  obtain ⟨F_conj, hF_conj, μ_emb, M_emb, -, hM_avg, h_at⟩ := h_conj
  let a (emb : conjClosure F_conj →ₐ[ℚ] ℂ) : ℝ := D.x ^ 34 + D.flatVacDev M_emb (card n) emb
  refine ⟨conjClosure F_conj, inferInstance, a, ?_, fun {p} hp σ ↦ ?_⟩
  · have h_avg : avgOverComplexEmbs (conjClosure F_conj) a =
        D.x ^ 34 + avgOverComplexEmbs (conjClosure F_conj) (D.flatVacDev M_emb (card n)) := by
      change avgOverComplexEmbs (conjClosure F_conj)
        ((fun _ ↦ D.x ^ 34) + D.flatVacDev M_emb (card n)) = _
      rw [avgOverComplexEmbs_add, avgOverComplexEmbs_const]
    linarith [D.avgOverComplexEmbs_flatVacDev_le_zero hM_avg (card n)]
  let φ : (lValueData hp.2 .one).descentPair.FormV := trivialLift hp.2 .one
  let σ' : ℂ ≃+* ℂ := (starRingAut.trans σ).trans starRingAut
  let d1 : ℝ := M_emb (σ.toRingHom.comp F_conj.val.toRingHom).toRatAlgHom (card n) -
    P.constantBound * (P.q₁ D.towerExp * card n + 1) ^ 2
  let d2 : ℝ := M_emb (σ'.toRingHom.comp F_conj.val.toRingHom).toRatAlgHom (card n) -
    P.constantBound * (P.q₁ D.towerExp * card n + 1) ^ 2
  have h_dev : D.flatVacDev M_emb (card n)
      (σ.toRingHom.comp (conjClosure F_conj).val.toRingHom).toRatAlgHom = d1 + d2 := by
    have h1 : ((σ.toRingHom.comp (conjClosure F_conj).val.toRingHom).toRatAlgHom).comp
        (IntermediateField.inclusion (le_conjClosure F_conj)) =
        (σ.toRingHom.comp F_conj.val.toRingHom).toRatAlgHom := by ext x; rfl
    have h2 : (complexConjRatEquiv.toAlgHom.comp
        (((σ.toRingHom.comp (conjClosure F_conj).val.toRingHom).toRatAlgHom).comp
          (conjClosureEquiv F_conj).toAlgHom)).comp
        (IntermediateField.inclusion (le_conjClosure F_conj)) =
        (σ'.toRingHom.comp F_conj.val.toRingHom).toRatAlgHom := by ext x; rfl
    simp only [Data.flatVacDev, h1, h2, d1, d2]
  let C : ℝ := (D.M ^ D.f : ℝ) ^ card n *
    exp (P.constantBound * (P.q₁ D.towerExp * card n + 1) ^ 2 + D.f * card n * log 4)
  have h_aut (g : Gf D.E Unit) : classAut (stdSpace D.E Unit).Γf D.chosenLevel g = ⊥ :=
    D.classAut_eq_bot_of_le_chosenLevel le_rfl (by simpa using D.nat_le_of_hasLogBound) g
  have h_classes_one : Nat.card (StdClasses (n := Unit) D.chosenLevel) ≤ exp (D.x ^ 30) :=
    D.card_stdClasses_le_exp (D.principalLevel_le_chosenLevel (dvd_mul_right ..))
      (by simpa using D.nat_le_of_hasLogBound)
  have h_level :
      principalLevel n (D.piM * D.piN) ≤ (lValueData hp.2 .one).descentPair.levelGroup := by
    refine principalLevel_le_levelOf ?_
    rintro (⟨i, w, hw⟩ | w)
    exacts [mul_mem_right _ _ hw.1, nomatch w]
  have h_classes : Nat.card (StdClasses (lValueData hp.2 .one).descentPair.levelGroup) ≤ exp
    (D.x ^ 30) :=
    D.card_stdClasses_le_exp h_level (hp.2.1.trans_le D.nat_le_of_hasLogBound)
  have h_twist : IsEmpty (D.levelPlaces .one).TwistIndex := ⟨nofun⟩
  have h_inner : ‖σ (inner ℂ φ φ)‖ ≤
      exp (D.x ^ 30) * (exp (D.x ^ 30) * C) ^ 2 * exp (d1 + d2) := by
    have h_gen := (lValueData hp.2 .one).norm_map_inner_scaledLift_le (P.vacuumScale D.towerExp)
      D.periodProfile σ h_aut
      (C := C * exp d1) (C' := C * exp d2)
      (fun u g ↦ by
        refine (sqrt_weylNormSq_pointKernel_le h_vac h_at hp σ u g).trans_eq ?_
        simp only [C, mul_assoc, ← exp_add, d1]
        congr 2; ring)
      (fun u g ↦ by
        refine (sqrt_weylNormSq_pointKernel_le h_vac h_at hp σ' u g).trans_eq ?_
        simp only [C, mul_assoc, ← exp_add, d2]
        congr 2; ring)
    dsimp only at h_gen
    rw [(Nat.card_unique : Nat.card (TwistGL (D.levelPlaces .one) Unit) = 1), Nat.cast_one,
      mul_one] at h_gen
    have hC : 0 ≤ C := by positivity
    calc ‖σ (inner ℂ φ φ)‖
      _ ≤ Nat.card (StdClasses (lValueData hp.2 .one).descentPair.levelGroup) *
            (Nat.card (StdClasses (n := Unit) (lValueData hp.2 .one).chosenLevel)) ^ 2 *
            (C * exp d1 * (C * exp d2)) := h_gen
      _ = Nat.card (StdClasses (lValueData hp.2 .one).descentPair.levelGroup) *
            ((Nat.card (StdClasses (n := Unit) (lValueData hp.2 .one).chosenLevel) : ℝ) * C) ^ 2 *
            exp (d1 + d2) := by
          rw [exp_add]; ring
      _ ≤ exp (D.x ^ 30) * (exp (D.x ^ 30) * C) ^ 2 * exp (d1 + d2) := by
          gcongr
          exact h_classes_one
  have h_log : log (exp (D.x ^ 33) * (exp (D.x ^ 30) * (exp (D.x ^ 30) * C) ^ 2)) ≤ D.x ^ 34 := by
    have hM_pos : (0 : ℝ) < D.M := mod_cast (NeZero.pos D.M)
    have hC_pos : 0 < C := by positivity
    have h_logC : log C ≤ D.x ^ 33 := by
      have h1 : (card n : ℝ) * (D.f * log D.M) ≤ D.x ^ 33 / 3 := by
        simpa [hp] using (D.le_of_hasLogBound : (2 * p.z : ℝ) * (D.f * log D.M) ≤ D.x ^ 33 / 3)
      have h2 : P.constantBound * (P.q₁ D.towerExp * card n + 1) ^ 2 ≤ D.x ^ 33 / 3 := by
        simpa [hp] using
          (D.le_of_hasLogBound : P.constantBound * (P.q₁ D.towerExp * (2 * p.z : ℝ) + 1) ^ 2 ≤ D.x ^ 33 / 3)
      have h3 : (D.f : ℝ) * card n * log 4 ≤ D.x ^ 33 / 3 := by
        simpa [hp] using (D.le_of_hasLogBound : (D.f : ℝ) * (2 * p.z : ℝ) * log 4 ≤ D.x ^ 33 / 3)
      have h_eq : log C = (card n : ℝ) * (D.f * log D.M) +
          (P.constantBound * (P.q₁ D.towerExp * card n + 1) ^ 2 + D.f * card n * log 4) := by
        simp [C, log_mul, log_pow, log_exp, NeZero.ne]
      linarith
    have h_eq : log (exp (D.x ^ 33) * (exp (D.x ^ 30) * (exp (D.x ^ 30) * C) ^ 2)) =
        D.x ^ 33 + 3 * D.x ^ 30 + 2 * log C := by
      simp [log_mul, log_pow, hC_pos.ne']
      ring
    have h30 : D.x ^ 30 ≤ D.x ^ 33 := D.le_of_hasLogBound
    have h33 : 6 * D.x ^ 33 ≤ D.x ^ 34 := D.le_of_hasLogBound
    linarith
  have h_base : exp (D.x ^ 33) * (exp (D.x ^ 30) * (exp (D.x ^ 30) * C) ^ 2) ≤ exp (D.x ^ 34) :=
    le_exp_of_log_le h_log
  dsimp only [a]
  rw [h_dev, exp_add]
  calc ‖σ (integralAlgebraicPart hp.2 .one)‖
      = D.chosenGroupOrder * p.denomBound ^ 2 * ‖σ (inner ℂ φ φ)‖ := by
        simp [integralAlgebraicPart, toAutChar_one_and_toTwist_one_and_Q_one, φ]
    _ ≤ exp (D.x ^ 33) * (exp (D.x ^ 30) * (exp (D.x ^ 30) * C) ^ 2 * exp (d1 + d2)) := by
        grw [h_inner, chosenGroupOrder_mul_denomBound_sq_le hp]
    _ = (exp (D.x ^ 33) * (exp (D.x ^ 30) * (exp (D.x ^ 30) * C) ^ 2)) * exp (d1 + d2) := by ring
    _ ≤ exp (D.x ^ 34) * exp (d1 + d2) := mul_le_mul_of_nonneg_right h_base (exp_pos _).le

end AlgebraicPartSize

/-!
## Galois conjugates of the squared norm of the lift

`New.Data.CriticalPair.exists_log_norm_map_norm_sq_trivialLift_eq_add_sum_jetSize` estimates the
absolute values of the conjugates under `Aut(ℂ/K)` of the squared norm of the lift for the trivial
twist. A conjugate of the squared norm is a multiple of the squared norm of the lift for the
conjugate character, and this is an `L`-value times explicit factors.
-/

section AlgebraicPartConjugates

open Real Fintype New Parameters LValueData

/-- Let `p = (ν, z)` be a critical pair with `card n = 2 z ≥ 4` and `ν` of weight `-p.negWeight`,
let `ϑ` be a tame character and `J = p.rowLengthSum = ∑ τ, (p.negWeight τ - z)`. Let `A` be
`jetScale ^ J` times the lift of `ν ϑ` to `U(n)` without scaling. The normalised lift
`φ = trivialLift H ϑ` is `vacuumScale ^ card n * (star piMBar) ^ J` times `A`, where `piMBar` is an
integer of `P.F` of norm `M = D.M`. Hence `‖φ‖² = ‖vacuumScale ^ card n‖² * M ^ J * ⟪A, A⟫`. -/
lemma New.Data.CriticalPair.norm_trivialLift_sq_eq_mul_inner {kBase : Type} [Field kBase]
    [NumberField kBase] [NumberField.IsTotallyReal kBase] {P : Parameters kBase} {D : Data P}
    {p : D.CriticalPair}
    {n : Type} [Fintype n] [DecidableEq n] (H : p.HasLiftRank n) (ϑ : D.TameChar) :
    let A : (lValueData H ϑ).descentPair.FormV :=
      (∏ τ : D.Φ, D.sourceProfile τ ^ (lValueData H ϑ).rowLength τ) • (lValueData H ϑ).trivialLift
    (‖trivialLift H ϑ‖ ^ 2 : ℂ) =
      (‖P.vacuumScale D.towerExp ^ card n‖ ^ 2 : ℝ) *
        (∏ τ : D.Φ, (D.M : ℂ) ^ (lValueData H ϑ).rowLength τ) * inner ℂ A A := by
  intro A
  have h_smul :
      trivialLift H ϑ =
        (P.vacuumScale D.towerExp ^ card n *
          ∏ τ : D.Φ, Φ τ (star (algebraMap P.F D.E (D.piMBar : P.F))) ^
            (lValueData H ϑ).rowLength τ) • A := by
    rw [trivialLift, smul_smul, mul_assoc]
    congr 1
    rw [← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun τ _ ↦ ?_
    rw [← mul_pow, Data.periodProfile]
  have h_prod_sq :
      ‖∏ τ : D.Φ, Φ τ (star (algebraMap P.F D.E (D.piMBar : P.F))) ^
          (lValueData H ϑ).rowLength τ‖ ^ 2 =
        ∏ τ : D.Φ, (D.M : ℝ) ^ (lValueData H ϑ).rowLength τ := by
    rw [norm_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun τ _ ↦ ?_
    rw [norm_pow, pow_right_comm,
      show ‖Φ τ (star (algebraMap P.F D.E (D.piMBar : P.F)))‖ ^ 2 = (D.M : ℝ) from
        D.norm_map_phi_star_piMBar_sq (RingEquiv.refl ℂ) τ]
  have h_norm : ‖trivialLift H ϑ‖ ^ 2 =
      ‖P.vacuumScale D.towerExp ^ card n‖ ^ 2 *
        (∏ τ : D.Φ, (D.M : ℝ) ^ (lValueData H ϑ).rowLength τ) * ‖A‖ ^ 2 := by
    rw [h_smul, norm_smul, norm_mul, mul_pow, mul_pow, h_prod_sq]
  rw [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow, h_norm]
  simp

/-- Pull back a `MulChar R ℂ` along a multiplicative equivalence `f : R' ≃* R` and post-compose
with a ring homomorphism `σ : ℂ →+* ℂ`. -/
private def mulCharPull {R R' : Type*} [CommMonoidWithZero R] [CommMonoidWithZero R']
    (χ : MulChar R ℂ) (f : R' ≃* R) (σ : ℂ →+* ℂ) : MulChar R' ℂ where
  toFun x := σ (χ (f x))
  map_one' := by simp
  map_mul' x y := by simp [map_mul]
  map_nonunit' x hx := by
    have hfx : ¬IsUnit (f x) := fun hu ↦ hx (by simpa using hu.map f.symm.toMonoidHom)
    simp [χ.map_nonunit hfx]

private lemma mulCharPull_one {R R' : Type*} [CommMonoidWithZero R] [CommMonoidWithZero R']
    (f : R' ≃* R) (σ : ℂ →+* ℂ) : mulCharPull (1 : MulChar R ℂ) f σ = 1 := by
  ext x
  change σ ((1 : MulChar R ℂ) (f x)) = (1 : MulChar R' ℂ) x
  have hfx : IsUnit (f x) := x.isUnit.map f.toMonoidHom
  rw [MulChar.one_apply hfx, MulChar.one_apply x.isUnit, map_one]

/-- Two-space `AutChar.HasWeight.exists_conj` along a field isomorphism `φE : E ≃+* E'` and
place bijection `e : InfinitePlace E ≃ InfinitePlace E'` with `σ (Φ v x) = Φ (e v) (φE x)`
(ZERO `PreservesCMType`). -/
private lemma exists_conj_to {E E' : Type} [Field E] [CMType E] [Field E'] [CMType E']
    {μ : AutChar E} {ewt : NumberField.InfinitePlace E → ℤ}
    {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ} (h : μ.HasWeight ewt ψ)
    {σ : ℂ ≃+* ℂ} (φE : E ≃+* E') {e : NumberField.InfinitePlace E ≃ NumberField.InfinitePlace E'}
    (he : ∀ (v : NumberField.InfinitePlace E) (x : E), σ (Φ v x) = Φ (e v) (φE x)) :
    let ψ' : (w' : FinPlace E') → MulChar (ResField w') ℂ := fun w' ↦
      mulCharPull (ψ ((placeEquiv φE).symm w'))
        (resFieldEquiv φE.symm w').toMulEquiv (σ : ℂ →+* ℂ)
    ∃ ν : AutChar E',
      ν.HasWeight (ewt ∘ e.symm) ψ' ∧
      ∀ g : Gf E Unit, ν.val (detFin 1 (gfEquiv φE Unit g)) = σ (μ.val (detFin 1 g)) := by
  classical
  intro ψ'
  let pullFin (u' : unitary (𝔸 E')) : unitary (𝔸 E) :=
    ⟨(1, (adeleEquiv φE).symm (u' : 𝔸 E').snd), by
      have h1 : star (u' : 𝔸 E').snd * (u' : 𝔸 E').snd = 1 :=
        congrArg Prod.snd (Unitary.mem_iff.1 u'.2).1
      have h2 : (u' : 𝔸 E').snd * star (u' : 𝔸 E').snd = 1 :=
        congrArg Prod.snd (Unitary.mem_iff.1 u'.2).2
      have hstar (z : 𝔸f E') : (adeleEquiv φE).symm (star z) = star ((adeleEquiv φE).symm z) :=
        adeleMap_star (f := φE.symm.toRingHom) z
      refine Unitary.mem_iff.2 ⟨Prod.ext (by simp) ?_, Prod.ext (by simp) ?_⟩
      · change star ((adeleEquiv φE).symm (u' : 𝔸 E').snd) * (adeleEquiv φE).symm (u' : 𝔸 E').snd = 1
        rw [← hstar, ← map_mul, h1, map_one]
      · change (adeleEquiv φE).symm (u' : 𝔸 E').snd * star ((adeleEquiv φE).symm (u' : 𝔸 E').snd) = 1
        rw [← hstar, ← map_mul, h2, map_one]⟩
  have h_pullFin_one : pullFin 1 = 1 := Subtype.ext (Prod.ext rfl (map_one _))
  have h_pullFin_mul (a b : unitary (𝔸 E')) : pullFin (a * b) = pullFin a * pullFin b :=
    Subtype.ext (Prod.ext (by simp [pullFin]) (map_mul _ _ _))
  let χ : unitary (𝔸 E') →* ℂ :=
    { toFun u' :=
        (∏ v : NumberField.InfinitePlace E, (u' : 𝔸 E').fst (e v) ^ ewt v) *
          σ (μ.val (pullFin u'))
      map_one' := by simp [h_pullFin_one]
      map_mul' a b := by
        simp only [h_pullFin_mul, map_mul, Submonoid.coe_mul, Prod.fst_mul, Pi.mul_apply, mul_zpow,
          Finset.prod_mul_distrib, Circle.coe_mul]
        ring }
  have h_fin_mem (u : unitary (𝔸 E)) : ((1, (u : 𝔸 E).snd) : 𝔸 E) ∈ unitary (𝔸 E) := by
    have h1 : star (u : 𝔸 E).snd * (u : 𝔸 E).snd = 1 :=
      congrArg Prod.snd (Unitary.mem_iff.1 u.2).1
    have h2 : (u : 𝔸 E).snd * star (u : 𝔸 E).snd = 1 :=
      congrArg Prod.snd (Unitary.mem_iff.1 u.2).2
    exact Unitary.mem_iff.2 ⟨Prod.ext (by simp) h1, Prod.ext (by simp) h2⟩
  have h_arch_mem (u : unitary (𝔸 E)) : (((u : 𝔸 E).fst, 1) : 𝔸 E) ∈ unitary (𝔸 E) := by
    have h1 : star (u : 𝔸 E).fst * (u : 𝔸 E).fst = 1 :=
      congrArg Prod.fst (Unitary.mem_iff.1 u.2).1
    have h2 : (u : 𝔸 E).fst * star (u : 𝔸 E).fst = 1 :=
      congrArg Prod.fst (Unitary.mem_iff.1 u.2).2
    exact Unitary.mem_iff.2 ⟨Prod.ext h1 (by simp), Prod.ext h2 (by simp)⟩
  have h_arch_fin (u : unitary (𝔸 E)) :
      μ.val u = (∏ v : NumberField.InfinitePlace E, (u : 𝔸 E).fst v ^ ewt v) *
        μ.val ⟨(1, (u : 𝔸 E).snd), h_fin_mem u⟩ := by
    let u_arch : unitary (𝔸 E) := ⟨((u : 𝔸 E).fst, 1), h_arch_mem u⟩
    let u_fin : unitary (𝔸 E) := ⟨(1, (u : 𝔸 E).snd), h_fin_mem u⟩
    have h_split : u = u_arch * u_fin :=
      Subtype.ext (Prod.ext (by simp [u_arch, u_fin]) (by simp [u_arch, u_fin]))
    have h_arch : μ.val u_arch = ∏ v : NumberField.InfinitePlace E, (u : 𝔸 E).fst v ^ ewt v := by
      have h1 := h.apply_eq u_arch (one_mem (Ô E))
      have h_tame : (∏ᶠ w : FinPlace E, ψ w (reduceAt w ⟨(u_arch : 𝔸 E).snd, one_mem (Ô E)⟩)) = 1 := by
        have h_one (w : FinPlace E) :
            ψ w (reduceAt w ⟨(u_arch : 𝔸 E).snd, one_mem (Ô E)⟩) = 1 := by
          change ψ w (reduceAt w 1) = 1
          rw [map_one, map_one]
        simp [h_one]
      simpa [u_arch, h_tame] using h1
    conv_lhs => rw [h_split]
    rw [map_mul, Circle.coe_mul, h_arch]
  have h_rat : rationalU1 (E := E') ≤ χ.ker := by
    intro u' hu'
    obtain ⟨y', hy'⟩ := exists_unitary_of_mem_rationalU1 (E := E') hu'
    let y : unitary E := ⟨φE.symm y'.val, by
      have h1 : star y'.val * y'.val = 1 := (Unitary.mem_iff.1 y'.2).1
      have h2 : y'.val * star y'.val = 1 := (Unitary.mem_iff.1 y'.2).2
      have hstar : star (φE.symm y'.val) = φE.symm (star y'.val) :=
        (map_star_CM (f := φE.symm.toRingHom) y'.val).symm
      refine Unitary.mem_iff.2 ⟨?_, ?_⟩
      · change star (φE.symm y'.val) * φE.symm y'.val = 1
        rw [hstar, ← map_mul, h1, map_one]
      · change φE.symm y'.val * star (φE.symm y'.val) = 1
        rw [hstar, ← map_mul, h2, map_one]⟩
    let u : unitary (𝔸 E) :=
      ⟨toAdele (E := E) y.val, by
        have h1 : star y.val * y.val = 1 := (Unitary.mem_iff.1 y.2).1
        have h2 : y.val * star y.val = 1 := (Unitary.mem_iff.1 y.2).2
        refine Unitary.mem_iff.2 ⟨?_, ?_⟩
        · change star (toAdele (E := E) y.val) * toAdele (E := E) y.val = 1
          rw [star_toAdele, ← map_mul, h1, map_one]
        · change toAdele (E := E) y.val * star (toAdele (E := E) y.val) = 1
          rw [star_toAdele, ← map_mul, h2, map_one]⟩
    have hu_rat : u ∈ rationalU1 (E := E) := ⟨y, rfl⟩
    have hμ_one : (μ.val u : ℂ) = 1 := congrArg Subtype.val (μ.property u hu_rat)
    have h_pull_eq : pullFin u' = ⟨(1, (u : 𝔸 E).snd), h_fin_mem u⟩ := by
      apply Subtype.ext
      refine Prod.ext rfl ?_
      have hsnd : (u' : 𝔸 E').snd = algebraMap E' (𝔸f E') y'.val := by simp [← hy']
      change (adeleEquiv φE).symm (u' : 𝔸 E').snd = algebraMap E (𝔸f E) (φE.symm y'.val)
      rw [hsnd, adeleEquiv_symm_apply, adeleMap_algebraMap]
      rfl
    have h_mul := h_arch_fin u
    rw [hμ_one, ← h_pull_eq] at h_mul
    have h_σ := congrArg (σ : ℂ →+* ℂ) h_mul.symm
    rw [map_mul, map_one, map_prod] at h_σ
    have h_arch (v : NumberField.InfinitePlace E) :
        (u' : 𝔸 E').fst (e v) = σ (Φ v y.val) := by
      have h1 : (u' : 𝔸 E').fst (e v) = Φ (e v) y'.val := by simp [← hy']
      have h2 : φE y.val = y'.val := φE.apply_symm_apply y'.val
      rw [h1, ← h2, he]
    change χ u' = 1
    dsimp only [χ, MonoidHom.coe_mk, OneHom.coe_mk]
    have h_eq_prod : (∏ v : NumberField.InfinitePlace E, (u' : 𝔸 E').fst (e v) ^ ewt v) =
        ∏ v : NumberField.InfinitePlace E, σ ((u : 𝔸 E).fst v ^ ewt v) := by
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      rw [h_arch v, map_zpow₀]
      rfl
    rw [h_eq_prod]
    exact h_σ
  have h_level : ∀ w' : FinPlace E',
      w' ∉ (h.finite_ramification.toFinset.image (placeEquiv φE)) → ψ' w' = 1 := by
    intro w' hw'
    have hw : (placeEquiv φE).symm w' ∉ h.finite_ramification.toFinset := fun hmem ↦
      hw' (Finset.mem_image.2 ⟨(placeEquiv φE).symm w', hmem, (placeEquiv φE).apply_symm_apply w'⟩)
    have hψ1 : ψ ((placeEquiv φE).symm w') = 1 := by
      simpa [AutChar.HasWeight.finite_ramification] using hw
    dsimp only [ψ']
    rw [hψ1]
    exact mulCharPull_one _ _
  have h_formula : ∀ (u' : unitary (𝔸 E')) (hu' : (u' : 𝔸 E').snd ∈ Ô E'),
      χ u' = (∏ v : NumberField.InfinitePlace E', (u' : 𝔸 E').fst v ^ (ewt ∘ e.symm) v) *
        ∏ᶠ w' : FinPlace E', ψ' w' (reduceAt w' ⟨(u' : 𝔸 E').snd, hu'⟩) := by
    intro u' hu'
    have hu_mem : (pullFin u' : 𝔸 E).snd ∈ Ô E :=
      (adeleEquiv_mem_Ô φE _).1 (by simpa [pullFin] using hu')
    have h_pull_val := h.apply_eq (pullFin u') hu_mem
    have h_arch_one : (∏ v : NumberField.InfinitePlace E, (pullFin u' : 𝔸 E).fst v ^ ewt v) = 1 := by
      simp [pullFin]
    rw [h_arch_one, one_mul] at h_pull_val
    have h_prod_arch : (∏ v : NumberField.InfinitePlace E, (u' : 𝔸 E').fst (e v) ^ ewt v) =
        ∏ v : NumberField.InfinitePlace E', (u' : 𝔸 E').fst v ^ (ewt ∘ e.symm) v := by
      rw [← e.symm.prod_comp]
      simp [Function.comp_apply]
    have h_finprod :
        σ (∏ᶠ w : FinPlace E, ψ w (reduceAt w ⟨(pullFin u' : 𝔸 E).snd, hu_mem⟩)) =
          ∏ᶠ w' : FinPlace E', ψ' w' (reduceAt w' ⟨(u' : 𝔸 E').snd, hu'⟩) := by
      rw [MulEquivClass.map_finprod]
      rw [← finprod_comp_equiv (placeEquiv φE).symm]
      refine finprod_congr fun w' ↦ ?_
      change σ (ψ ((placeEquiv φE).symm w')
          (reduceAt ((placeEquiv φE).symm w') ⟨(adeleEquiv φE).symm (u' : 𝔸 E').snd, hu_mem⟩)) =
        σ (ψ ((placeEquiv φE).symm w')
          (resFieldEquiv φE.symm w' (reduceAt w' ⟨(u' : 𝔸 E').snd, hu'⟩)))
      rw [resFieldEquiv_reduceAt φE.symm w' ⟨(u' : 𝔸 E').snd, hu'⟩]
      rfl
    change (∏ v : NumberField.InfinitePlace E, (u' : 𝔸 E').fst (e v) ^ ewt v) *
        σ (μ.val (pullFin u')) = _
    rw [h_prod_arch, h_pull_val, h_finprod]
  obtain ⟨ν, hν, hνχ⟩ :=
    AutChar.exists_hasWeight (E := E') (e := ewt ∘ e.symm) χ h_rat h_level h_formula
  refine ⟨ν, hν, fun g ↦ ?_⟩
  rw [hνχ]
  have h_fst : (detFin 1 (gfEquiv φE Unit g) : 𝔸 E').fst = 1 := by
    ext v; simp
  have h_det_pull : pullFin (detFin 1 (gfEquiv φE Unit g)) = detFin 1 g := by
    apply Subtype.ext; apply Prod.ext (by ext v; simp [pullFin])
    change (adeleEquiv φE).symm (gfEquiv φE Unit g).val.det = g.val.det
    have hdet : (gfEquiv φE Unit g).val.det = adeleEquiv φE g.val.det := by
      change ((g.val.val.map (adeleEquiv φE)).det) = adeleEquiv φE g.val.val.det
      exact (RingHom.map_det (adeleEquiv φE).toRingHom g.val.val).symm
    rw [hdet, (adeleEquiv φE).symm_apply_apply]
  change (∏ v : NumberField.InfinitePlace E,
      (detFin 1 (gfEquiv φE Unit g) : 𝔸 E').fst (e v) ^ ewt v) *
    σ (μ.val (pullFin (detFin 1 (gfEquiv φE Unit g)))) = _
  rw [h_fst, h_det_pull]
  simp

/-- Two-space preservation of `DescentPair.levelGroup` along `gfEquiv φE n` when `TwistIndex`
is empty. -/
private lemma gfEquiv_mem_descentLevelGroup {E E' n : Type} [Field E] [CMType E] [Field E']
    [CMType E'] [Fintype n] [DecidableEq n] (φE : E ≃+* E')
    (S : LevelPlaces E) (hS : IsEmpty S.TwistIndex) (u : Unit ↪ n) (g : Gf E n) :
    gfEquiv φE n g ∈ levelOf (S.map φE).placeAt (descentResidueLevel (S.map φE) u) ↔
      g ∈ levelOf S.placeAt (descentResidueLevel S u) := by
  have h_char {K : Type} [Field K] [CMType K] (T : LevelPlaces K)
      (hT : IsEmpty T.TwistIndex) (x : Gf K n) :
      x ∈ levelOf T.placeAt (descentResidueLevel T u) ↔
        ∃ hx : x ∈ stdLevel K n, ∀ (i : T.ChosenIndex) (a : n) (b : Unit),
          ∑ k : n, reduceAt (T.chosenPlace i) ⟨x.val.val a k, mem_stdLevel.1 hx a k⟩ *
              inclMatrix (ResField (T.chosenPlace i)) u k b =
            inclMatrix (ResField (T.chosenPlace i)) u a b := by
    simp only [mem_levelOf, mem_descentResidueLevel_iff, IsEmpty.forall_iff, and_true]
    refine exists_congr fun hx ↦ forall_congr' fun i ↦ ?_
    rw [← Matrix.ext_iff]
    refine forall_congr' fun a ↦ forall_congr' fun b ↦ ?_
    rfl
  rw [h_char (S.map φE) hS, h_char S hS]
  simp only [gfEquiv_mem_stdLevel]
  refine exists_congr fun hg ↦ forall_congr' fun (i : S.ChosenIndex) ↦
    forall_congr' fun a ↦ forall_congr' fun b ↦ ?_
  have h_inc (r : n) (c : Unit) :
      resFieldEquiv φE (S.chosenPlace i) (inclMatrix (ResField (S.chosenPlace i)) u r c) =
        inclMatrix (ResField (placeEquiv φE (S.chosenPlace i))) u r c := by
    simp only [inclMatrix, Matrix.submatrix_apply, id_eq, Matrix.one_apply,
      apply_ite (resFieldEquiv φE (S.chosenPlace i)), map_one, map_zero]
  have h_sum :
      ∑ k : n, reduceAt (placeEquiv φE (S.chosenPlace i))
          ⟨adeleEquiv φE (g.val.val a k), (adeleEquiv_mem_Ô φE _).2 (mem_stdLevel.1 hg a k)⟩ *
          inclMatrix (ResField (placeEquiv φE (S.chosenPlace i))) u k b =
        resFieldEquiv φE (S.chosenPlace i)
          (∑ k : n, reduceAt (S.chosenPlace i) ⟨g.val.val a k, mem_stdLevel.1 hg a k⟩ *
            inclMatrix (ResField (S.chosenPlace i)) u k b) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, resFieldEquiv_reduceAt φE (S.chosenPlace i) ⟨g.val.val a k, mem_stdLevel.1 hg a k⟩,
      h_inc k b]
  change (∑ k : n, reduceAt (placeEquiv φE (S.chosenPlace i))
      ⟨adeleEquiv φE (g.val.val a k), (adeleEquiv_mem_Ô φE _).2 (mem_stdLevel.1 hg a k)⟩ *
      inclMatrix (ResField (placeEquiv φE (S.chosenPlace i))) u k b =
      inclMatrix (ResField (placeEquiv φE (S.chosenPlace i))) u a b) ↔ _
  rw [h_sum, ← h_inc a b]
  exact (resFieldEquiv φE (S.chosenPlace i)).injective.eq_iff

/-- Two-space `LevelPlaces.map_inner_self_eq` along a field isomorphism `φE : E ≃+* E'` and
place bijection `e : InfinitePlace E ≃ InfinitePlace E'`. -/
private lemma map_inner_self_eq_to {E E' n : Type} [Field E] [CMType E] [Field E'] [CMType E']
    [Fintype n] [DecidableEq n] (φE : E ≃+* E')
    {S : LevelPlaces E}
    {H : Subgroup (∀ i : S.ChosenIndex ⊕ S.TwistIndex, GL n (ResField (S.placeAt i)))}
    {H' : Subgroup (∀ i : (S.map φE).ChosenIndex ⊕ (S.map φE).TwistIndex,
      GL n (ResField ((S.map φE).placeAt i)))}
    {χ : H →* ℂ} {χ' : H' →* ℂ}
    {κ : NumberField.InfinitePlace E → ℕ → ℕ}
    {ewt : NumberField.InfinitePlace E → ℤ} {ewt' : NumberField.InfinitePlace E' → ℤ}
    (σ : ℂ ≃+* ℂ) (φ : S.LevelForm H χ κ ewt)
    {p : NumberField.InfinitePlace E ≃ NumberField.InfinitePlace E'} {c c' : ℂ}
    {ψ : (S.map φE).LevelForm H' χ' (fun τ' : NumberField.InfinitePlace E' ↦ κ (p.symm τ')) ewt'}
    {a a' : Gf E n → ℂ}
    (hH : ∀ g : Gf E n, gfEquiv φE n g ∈ levelOf (S.map φE).placeAt H' ↔ g ∈ levelOf S.placeAt H)
    (hφ : ∀ (g : Gf E n) (i : WeylIndex n κ),
      σ (φ g i) = c * a g * ψ (gfEquiv φE n g) (p.piCongrLeft' _ i))
    (hφ_star : ∀ (g : Gf E n) (i : WeylIndex n κ),
      star (σ (star (φ g i))) = c' * a' g * ψ (gfEquiv φE n g) (p.piCongrLeft' _ i))
    (ha : ∀ g : Gf E n, a g * star (a' g) = 1) :
    σ (inner ℂ φ φ) = star c' * c * inner ℂ ψ ψ := by
  set f : WeylIndex n κ ≃ WeylIndex n fun τ' : NumberField.InfinitePlace E' ↦ κ (p.symm τ') :=
    p.piCongrLeft' _
  have h_star (g : Gf E n) (i : WeylIndex n κ) :
      σ (starRingEnd ℂ (φ g i)) = starRingEnd ℂ c' * starRingEnd ℂ (a' g) *
        starRingEnd ℂ (ψ (gfEquiv φE n g) (f i)) := by
    simpa [f] using congrArg star (hφ_star g i)
  have h_gram (g : Gf E n) :
      σ (gramForm (φ g) (φ g)) = star c' * c * gramForm (ψ (gfEquiv φE n g)) (ψ (gfEquiv φE n g)) := by
    simp only [gramForm_apply, dotProduct, Matrix.mulVec, Finset.mul_sum, reindex_equiv f, map_sum,
      map_mul, map_intCast, Matrix.map_apply, Pi.star_apply, RCLike.star_def,
      «GL».weylGram_eq_submatrix κ p, Matrix.submatrix_apply, hφ, h_star]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    have ha_conj : a g * starRingEnd ℂ (a' g) = 1 := ha g
    linear_combination (starRingEnd ℂ c' * c * starRingEnd ℂ (ψ (gfEquiv φE n g) (f x)) *
      (weylGram (fun _ ↦ n) (fun τ' ↦ κ (p.symm τ')) (f x) (f y) : ℂ) *
      ψ (gfEquiv φE n g) (f y)) * ha_conj
  have h_psi_left (γ : Gf E' n) (hγ : γ ∈ stdRatPoints) (g' : Gf E' n) :
      gramForm (ψ (γ * g')) (ψ (γ * g')) = gramForm (ψ g') (ψ g') := by
    rcases hγ with ⟨δ, rfl⟩
    have h_eq : ψ (stdEmbFin δ * g') =
        (stdSpace E' n).weightRep (fun τ' ↦ κ (p.symm τ')) ewt' δ (ψ g') := ψ.val.2.2 δ g'
    rw [h_eq]
    simpa using gramForm_map_weightRep 1 δ (ψ g') (ψ g')
  have h_psi_right (k : Gf E' n) (hk : k ∈ levelOf (S.map φE).placeAt H') (g' : Gf E' n) :
      gramForm (ψ (g' * k)) (ψ (g' * k)) = gramForm (ψ g') (ψ g') := by
    have h_norm : ‖χ' (levelOf.reduction (S.map φE).placeAt H' ⟨k, hk⟩)‖ = 1 :=
      (χ'.isOfFinOrder (isMulTorsion_of_finite _)).norm_eq_one
    simp [LevelPlaces.LevelForm.apply_mul_eq_smul _ hk, ← mul_assoc, RCLike.mul_conj, h_norm]
  rw [LevelPlaces.LevelForm.inner_eq_stdClassSum, LevelPlaces.LevelForm.inner_eq_stdClassSum,
    map_classSum]
  simp_rw [h_gram]
  rw [← mul_classSum]
  have h_cs := classSum_map_mulEquiv (gfEquiv φE n) stdRatPoints (levelOf S.placeAt H)
    stdRatPoints (levelOf (S.map φE).placeAt H')
    (gfEquiv_mem_stdRatPoints φE) hH
    (fun g ↦ gramForm (ψ (gfEquiv φE n g)) (ψ (gfEquiv φE n g)))
    (fun g' ↦ gramForm (ψ g') (ψ g'))
    h_psi_left h_psi_right (fun _ ↦ rfl)
  exact congrArg (star c' * c * ·) h_cs.symm

/-- **Two-space, per-place conjugates of the squared norm of a scaled character lift over arbitrary
CM fields `(E, E')` with `[WeilData E]` and `[WeilData E']`** (R9 §4, `conjugate-datum-repair.md`
§§3, 7): given `φE : E ≃+* E'`, automorphisms `σ` and `σ' = star ∘ σ ∘ star`, place bijection
`e : InfinitePlace E ≃ InfinitePlace E'` with `σ (Φ v x) = Φ (e v) (φE x)` (ZERO `PreservesCMType`),
per-place scales `(s₀, t, t')`, and two-space `Space.IsJetConjugationToPi` maps `(L, L')` with
self-dual additive-character laws `(hψ, hψ')`, there is a constant `a > 0` such that for every
`X : LValueData E n` on `S` (no twist places) of even rank `card n = 2 * k`,
`‖σ ⟪(∏ τ, s₀ τ ^ X.rowLength τ) • X.trivialLift, …⟫‖` equals
`(∏ τ, (‖t' (e τ)‖ * ‖t (e τ)‖) ^ X.rowLength τ) * a * ‖⟪Y.trivialLift, Y.trivialLift⟫‖`
for conjugate data `Y : LValueData E' n` on `S.map φE` with `Y.rowLength (e τ) = X.rowLength τ`. -/
lemma New.LValueData.exists_norm_map_inner_trivialLift_eq_mul {E E' n : Type} [Field E] [CMType E]
    [WeilData E] [Field E'] [CMType E'] [WeilData E'] [Fintype n] [DecidableEq n]
    (S : LevelPlaces E) (hS : IsEmpty S.TwistIndex)
    {σ σ' : ℂ ≃+* ℂ} (φE : E ≃+* E') {e : NumberField.InfinitePlace E ≃ NumberField.InfinitePlace E'}
    {s₀ : NumberField.InfinitePlace E → ℂ} {t t' : NumberField.InfinitePlace E' → ℂ}
    {b b' : 𝔸f E'}
    {L : 𝒮 (stdLineHom E n) →ₛₗ[(σ : ℂ →+* ℂ)] 𝒮 (stdLineHom E' n)}
    {L' : 𝒮 (stdLineHom E n) →ₛₗ[(σ' : ℂ →+* ℂ)] 𝒮 (stdLineHom E' n)}
    (hσ' : ∀ x : ℂ, σ' x = star (σ (star x)))
    (he : ∀ (v : NumberField.InfinitePlace E) (x : E), σ (Φ v x) = Φ (e v) (φE x))
    (hL_vac_ne : L (stdLineHom E n).vacElem ≠ 0)
    (hL'_vac_ne : L' (stdLineHom E n).vacElem ≠ 0)
    (hψ : ∀ z : 𝔸f E, σ (stdLattice.selfDualAddChar E z) =
      stdLattice.selfDualAddChar E' (b * star b * adeleEquiv φE z))
    (hψ' : ∀ z : 𝔸f E, σ' (stdLattice.selfDualAddChar E z) =
      stdLattice.selfDualAddChar E' (b' * star b' * adeleEquiv φE z))
    (hL : (stdLineHom E n).IsJetConjugationToPi (stdLineHom E' n) (σ : ℂ →+* ℂ) e s₀ t
      ((AddMonoidHom.mulLeft b).comp (adeleEquiv φE).toAddMonoidHom) L)
    (hL' : (stdLineHom E n).IsJetConjugationToPi (stdLineHom E' n) (σ' : ℂ →+* ℂ) e s₀ t'
      ((AddMonoidHom.mulLeft b').comp (adeleEquiv φE).toAddMonoidHom) L') :
    ∃ a : ℝ, 0 < a ∧ ∀ (X : LValueData E n) (k : ℕ), X.toLevelPlaces = S → card n = 2 * k →
      let A : X.descentPair.FormV :=
        (∏ τ : NumberField.InfinitePlace E, s₀ τ ^ X.rowLength τ) • X.trivialLift
      ∃ Y : LValueData E' n,
        Y.toLevelPlaces = S.map φE ∧
        (∀ τ : NumberField.InfinitePlace E, Y.rowLength (e τ) = X.rowLength τ) ∧
        ‖σ (inner ℂ A A)‖ =
          (∏ τ : NumberField.InfinitePlace E, (‖t' (e τ)‖ * ‖t (e τ)‖) ^ X.rowLength τ) *
            a * ‖inner ℂ Y.trivialLift Y.trivialLift‖ := by
  obtain ⟨c, u, hc : c ≠ 0, h_law⟩ :=
    LValueData.map_trivialLift n S hS φE hL_vac_ne hψ hL
  obtain ⟨c', u', hc' : c' ≠ 0, h_law'⟩ :=
    LValueData.map_trivialLift n S hS φE hL'_vac_ne hψ' hL'
  refine ⟨‖c'‖ * ‖c‖, by positivity, fun X k hX h_card ↦ ?_⟩
  intro A
  obtain ⟨ν, hν_weight, hν⟩ := exists_conj_to X.hasWeight φE he
  have hν' (g : Gf E Unit) :
      ν.val (detFin 1 (gfEquiv φE Unit g)) = σ' (X.u1Char.val (detFin 1 g)) := by
    simp [hσ', ← Circle.coe_inv_eq_conj, ← hν g]
  let ψ' : (w' : FinPlace E') → MulChar (ResField w') ℂ := fun w' ↦
    mulCharPull (X.tamePart ((placeEquiv φE).symm w'))
      (resFieldEquiv φE.symm w').toMulEquiv (σ : ℂ →+* ℂ)
  have hψ'_unram (w' : FinPlace E') (hw' : w' ∉ (X.toLevelPlaces.map φE).places) : ψ' w' = 1 := by
    have hw : (placeEquiv φE).symm w' ∉ X.places := fun hmem ↦ by
      apply hw'
      rw [LevelPlaces.map_places]
      exact ⟨(placeEquiv φE).symm w', hmem, (placeEquiv φE).apply_symm_apply w'⟩
    dsimp only [ψ']
    rw [X.unramified _ hw]
    exact mulCharPull_one _ _
  let Y : LValueData E' n :=
    { toLevelPlaces := X.toLevelPlaces.map φE
      rowLength τ' := X.rowLength (e.symm τ')
      u1Char := ν
      tamePart := ψ'
      hasWeight := hν_weight
      one_lt_card := X.one_lt_card
      unramified := hψ'_unram }
  let toPair (h : Gf E n) : Gf E (n × Unit) :=
    (G.onHom (s := X.descentPair.signs) (s' := 1) (1, 1, h)).2
  let toPair' (h : Gf E n) : Gf E' (n × Unit) :=
    (G.onHom (s := Y.descentPair.signs) (s' := 1) (1, 1, gfEquiv φE n h)).2
  let tProd : ℂ := ∏ τ : NumberField.InfinitePlace E, t (e τ) ^ X.rowLength τ
  let t'Prod : ℂ := ∏ τ : NumberField.InfinitePlace E, t' (e τ) ^ X.rowLength τ
  have h_map (h : Gf E n) (i : WeylIndex n X.descentPair.columnCount) :
      σ (A h i) = tProd * (c * Y.descentPair.charV.val u) *
        multiplierRatioTo σ (toPair h) (toPair' h) *
        Y.trivialLift (gfEquiv φE n h) fun τ' ↦ i (e.symm τ') :=
    h_law hν_weight Y.unramified hX h_card hν h i
  have h_map' (h : Gf E n) (i : WeylIndex n X.descentPair.columnCount) :
      star (σ (star (A h i))) =
        t'Prod * (c' * Y.descentPair.charV.val u') *
          multiplierRatioTo σ' (toPair h) (toPair' h) *
          Y.trivialLift (gfEquiv φE n h) fun τ' ↦ i (e.symm τ') :=
    (hσ' _).symm.trans (h_law' hν_weight Y.unramified hX h_card hν' h i)
  have h_cancel (h : Gf E n) :
      multiplierRatioTo σ (toPair h) (toPair' h) *
        star (multiplierRatioTo σ' (toPair h) (toPair' h)) = 1 := by
    have h_onHom : toPair' h = gfEquiv φE (n × Unit) (toPair h) := by
      change (G.onHom (s := 1) (s' := 1) ((1, (1 : Gf E' Unit)), 1, gfEquiv φE n h)).2 =
        gfEquiv φE (n × Unit) (G.onHom (s := 1) (s' := 1) ((1, (1 : Gf E Unit)), 1, h)).2
      simpa [map_one] using (gfEquiv_onHom φE (1 : Gf E Unit) h).symm
    rw [h_onHom]
    exact multiplierRatioTo_mul_star_conj hσ' (norm_finMultiplier_gfEquiv φE (toPair h))
  have h_level_iff (h : Gf E n) :
      gfEquiv φE n h ∈ Y.descentPair.levelGroup ↔ h ∈ X.descentPair.levelGroup := by
    have hX_S : IsEmpty X.toLevelPlaces.TwistIndex := hX.symm ▸ hS
    exact gfEquiv_mem_descentLevelGroup φE X.toLevelPlaces hX_S _ h
  have h_inner : σ (inner ℂ A A) = star (t'Prod * (c' * Y.descentPair.charV.val u')) *
      (tProd * (c * Y.descentPair.charV.val u)) * inner ℂ Y.trivialLift Y.trivialLift :=
    map_inner_self_eq_to φE σ A h_level_iff h_map h_map' h_cancel
  refine ⟨Y, by simp [Y, hX], fun τ ↦ by simp [Y], ?_⟩
  have h_t_norm : ‖t'Prod‖ * ‖tProd‖ =
      ∏ τ : NumberField.InfinitePlace E, (‖t' (e τ)‖ * ‖t (e τ)‖) ^ X.rowLength τ := by
    simp only [t'Prod, tProd, norm_prod, norm_pow, ← Finset.prod_mul_distrib, ← mul_pow]
  rw [h_inner]
  simp only [norm_mul, norm_star, Circle.norm_coe, mul_one]
  rw [← h_t_norm]
  ring

/-- Size of the squared norm of a lift without twist over an arbitrary CM field `E`. Let `S` be
level places of `E` without twist places. There is a constant `c` such that for all data `Y` on `S`
of a theta lift from `U(1)` to `U(n)`, with `card n = 2 k ≥ 4`, the lift `φ = Y.trivialLift` has
`⟪φ, φ⟫ ≠ 0` and `log ‖⟪φ, φ⟫‖ = c + r + ∑ τ, log (Y.rowLength τ)!` with `-4 f ≤ r`, and `r ≤ 4 f`
if all row lengths vanish. Here `f = Core.numInfPlaces E` is the number of infinite places `τ`. -/
lemma New.LValueData.exists_log_norm_inner_trivialLift_eq {E : Type} [Field E] [CMType E]
    [WeilData E] (n : Type) [Fintype n] [DecidableEq n] (S : LevelPlaces E)
    (hS : IsEmpty S.TwistIndex) :
    ∃ c : ℝ, ∀ (Y : LValueData E n) (k : ℕ), Y.toLevelPlaces = S → card n = 2 * k → 2 ≤ k →
      inner ℂ Y.trivialLift Y.trivialLift ≠ 0 ∧
      ∃ r : ℝ,
        -(4 * Core.numInfPlaces E) ≤ r ∧
        ((∀ τ : NumberField.InfinitePlace E, Y.rowLength τ = 0) → r ≤ 4 * Core.numInfPlaces E) ∧
        log ‖inner ℂ Y.trivialLift Y.trivialLift‖ =
          c + r + ∑ τ : NumberField.InfinitePlace E, log (Y.rowLength τ).factorial := by
  -- In `LValueData.inner_trivialLift_self_eq_L` the factors `C` and `unitsCard` depend on `n` and
  -- `S` only, and `r` is the logarithm of the dimension `d` times the `L`-value `ℓ`.
  let C : ℂ :=
    (stdSpace E n).quotMeasure.real ⊤ * (stdSpace E Unit).quotMeasure.real ⊤ /
      eulerProd (K := E) placeSign (card n / 2 : ℕ)
  let unitsCard : ℕ := ∏ i : S.ChosenIndex, ((S.chosenPlace i).q - 1)
  refine ⟨log ‖C‖ + log unitsCard, ?_⟩
  rintro Y k rfl h_card hk
  let ℓ : ℂ := Y.u1Char⁻¹.L Y.places k
  let d : ℕ := card (WeylIndex n Y.descentPair.columnCount)
  have h_unitsCard_pos : 0 < unitsCard := by simp [unitsCard]
  have hd_pos : 0 < d := NeZero.pos _
  obtain ⟨hC_ne, h_inner⟩ : C ≠ 0 ∧ inner ℂ Y.trivialLift Y.trivialLift =
      C * unitsCard * hookNumber Y.descentPair.columnCount (rankAt fun _ ↦ n) * d * ℓ *
        (∏ i : Y.TwistIndex, (Y.twistPlace i).q : ℕ) ^ (card n - 1) :=
    Y.inner_trivialLift_self_eq_L h_card.symm hk
  -- The `L`-value is taken at `k ≥ 2`, where the Euler product is bounded.
  obtain ⟨hℓ_ne : ℓ ≠ 0, h_log⟩ :=
    eulerProd_ne_zero_and_abs_log_norm_le Y.hasWeight.inv.isHeckeOfType.norm_heckeCoeff_le le_rfl
      (mod_cast hk : (2 : ℝ) ≤ k)
  obtain ⟨h_log_ge, h_log_le⟩ :
      -(4 * Core.numInfPlaces E) ≤ log ‖ℓ‖ ∧ log ‖ℓ‖ ≤ 4 * Core.numInfPlaces E :=
    abs_le.1 <| h_log.trans_eq <| by
      norm_num [finrank_eq_two_mul_card_infinitePlace, ← mul_assoc]
  have h_norm : ‖inner ℂ Y.trivialLift Y.trivialLift‖ =
      ‖C‖ * unitsCard * (∏ τ : NumberField.InfinitePlace E, (Y.rowLength τ).factorial : ℝ) * d *
        ‖ℓ‖ := by
    rw [h_inner, hookNumber_eq_prod_factorial, prod_empty fun i ↦ (Y.twistPlace i).q]
    simp
  refine ⟨norm_pos_iff.1 (by rw [h_norm]; positivity), log d + log ‖ℓ‖,
    by linarith [log_natCast_nonneg d], fun h_zero ↦ ?_, ?_⟩
  · -- In degree zero all basis polynomials are `1`, so the weight has dimension one.
    have hd_le : d ≤ 1 := card_le_one_iff.2 fun _ _ ↦
      linearIndependent_nablaBasis (R := ℂ).injective (by simp [Exchange.nablaBasis_eq_one, h_zero])
    simpa [hd_le.antisymm hd_pos] using h_log_le
  · rw [h_norm, ← log_prod (fun _ _ ↦ by positivity)]
    simp (disch := positivity) only [log_mul]
    ring

/-- **Per-place archimedean log-norm of the conjugates of a scaled character lift over an
arbitrary CM field `E` with `[WeilData E]`** (R9 §4 eqs. (8), (10), §6 item 2, `DATUM Z7`):
given automorphisms `σ` and `σ' = star ∘ σ ∘ star` of `ℂ`, a permutation `e` of `InfinitePlace E`
matching `σ`, per-place jet scales `s₀, t, t'` (`t, t' ≠ 0`) with jet conjugations `(L, L')` along
`e`, a vacuum scale `v₀ ≠ 0`, and per-place marking/level factors `u₀ : InfinitePlace E → ℂ`
(`u₀ ≠ 0`), there is a constant `c : ℝ` independent of `X` such that for every `X : LValueData E n`
on `S` (no twist places) of even rank `card n = 2 * k ≥ 4`:
```
log ‖σ (v₀ * (∏ τ, u₀ τ ^ X.rowLength τ) * ⟪(∏ τ, s₀ τ ^ X.rowLength τ) • X.trivialLift, …⟫)‖ =
  c + r + ∑ τ, (log (X.rowLength τ)! + X.rowLength τ * log (‖σ (u₀ τ)‖ * ‖t' (e τ)‖ * ‖t (e τ)‖))
```
with `-4 f ≤ r` (and `r ≤ 4 f` when all row lengths vanish). Subtracting a flat companion `Y`
cancels `c` and produces `-J_{μ_σ}(l) + 8 f` directly for `LValueData.heightLe_norm_sq_scaledLift`. -/
lemma New.LValueData.exists_log_norm_map_norm_sq_scaledLift_eq {E E' n : Type} [Field E] [CMType E]
    [WeilData E] [Field E'] [CMType E'] [WeilData E'] [Fintype n] [DecidableEq n]
    (S : LevelPlaces E) (hS : IsEmpty S.TwistIndex)
    {σ σ' : ℂ ≃+* ℂ} (φE : E ≃+* E') {e : NumberField.InfinitePlace E ≃ NumberField.InfinitePlace E'}
    {s₀ u₀ : NumberField.InfinitePlace E → ℂ} {t t' : NumberField.InfinitePlace E' → ℂ}
    {v₀ : ℂ} {b b' : 𝔸f E'}
    {L : 𝒮 (stdLineHom E n) →ₛₗ[(σ : ℂ →+* ℂ)] 𝒮 (stdLineHom E' n)}
    {L' : 𝒮 (stdLineHom E n) →ₛₗ[(σ' : ℂ →+* ℂ)] 𝒮 (stdLineHom E' n)}
    (hv₀ : v₀ ≠ 0) (hu₀ : ∀ τ, u₀ τ ≠ 0) (ht : ∀ τ, t τ ≠ 0) (ht' : ∀ τ, t' τ ≠ 0)
    (hσ' : ∀ x : ℂ, σ' x = star (σ (star x)))
    (he : ∀ (v : NumberField.InfinitePlace E) (x : E), σ (Φ v x) = Φ (e v) (φE x))
    (hL_vac_ne : L (stdLineHom E n).vacElem ≠ 0)
    (hL'_vac_ne : L' (stdLineHom E n).vacElem ≠ 0)
    (hψ : ∀ z : 𝔸f E, σ (stdLattice.selfDualAddChar E z) =
      stdLattice.selfDualAddChar E' (b * star b * adeleEquiv φE z))
    (hψ' : ∀ z : 𝔸f E, σ' (stdLattice.selfDualAddChar E z) =
      stdLattice.selfDualAddChar E' (b' * star b' * adeleEquiv φE z))
    (hL : (stdLineHom E n).IsJetConjugationToPi (stdLineHom E' n) (σ : ℂ →+* ℂ) e s₀ t
      ((AddMonoidHom.mulLeft b).comp (adeleEquiv φE).toAddMonoidHom) L)
    (hL' : (stdLineHom E n).IsJetConjugationToPi (stdLineHom E' n) (σ' : ℂ →+* ℂ) e s₀ t'
      ((AddMonoidHom.mulLeft b').comp (adeleEquiv φE).toAddMonoidHom) L') :
    ∃ c : ℝ, ∀ (X : LValueData E n) (k : ℕ), X.toLevelPlaces = S → card n = 2 * k → 2 ≤ k →
      let A : X.descentPair.FormV :=
        (∏ τ : NumberField.InfinitePlace E, s₀ τ ^ X.rowLength τ) • X.trivialLift
      ∃ r : ℝ,
        -(4 * Core.numInfPlaces E) ≤ r ∧
        ((∀ τ : NumberField.InfinitePlace E, X.rowLength τ = 0) → r ≤ 4 * Core.numInfPlaces E) ∧
        log ‖σ (v₀ * (∏ τ : NumberField.InfinitePlace E, u₀ τ ^ X.rowLength τ) *
            inner ℂ A A)‖ =
          c + r + ∑ τ : NumberField.InfinitePlace E,
            (log (X.rowLength τ).factorial +
              X.rowLength τ * log (‖σ (u₀ τ)‖ * (‖t' (e τ)‖ * ‖t (e τ)‖))) := by
  obtain ⟨a, ha_pos, h_conj⟩ := LValueData.exists_norm_map_inner_trivialLift_eq_mul S hS φE hσ' he
    hL_vac_ne hL'_vac_ne hψ hψ' hL hL'
  obtain ⟨c₀, h_size⟩ := LValueData.exists_log_norm_inner_trivialLift_eq n (S.map φE) hS
  have h_numInf : Core.numInfPlaces E' = Core.numInfPlaces E :=
    Fintype.card_congr e.symm
  have hv₀_pos : 0 < ‖σ v₀‖ := norm_pos_iff.2 ((map_ne_zero σ).2 hv₀)
  refine ⟨log ‖σ v₀‖ + log a + c₀, fun X k hX h_card hk ↦ ?_⟩
  intro A
  obtain ⟨Y, hY_places, hY_len, h_inner⟩ := h_conj X k hX h_card
  obtain ⟨hY_ne, r, hr_ge, hr_le, h_log⟩ := h_size Y k hY_places h_card hk
  have hY_pos : 0 < ‖inner ℂ Y.trivialLift Y.trivialLift‖ := norm_pos_iff.2 hY_ne
  refine ⟨r, by simpa [h_numInf] using hr_ge, fun h_zero ↦ ?_, ?_⟩
  · have h_r := hr_le fun τ' ↦ by
      obtain ⟨τ, rfl⟩ := e.surjective τ'
      rw [hY_len, h_zero]
    simpa [h_numInf] using h_r
  have h_fact : ∑ τ' : NumberField.InfinitePlace E', log (Y.rowLength τ').factorial =
      ∑ τ : NumberField.InfinitePlace E, log (X.rowLength τ).factorial := by
    simp only [← hY_len, Equiv.sum_comp e fun τ' ↦ log (Y.rowLength τ').factorial]
  have h_u_pos (τ : NumberField.InfinitePlace E) : 0 < ‖σ (u₀ τ)‖ :=
    norm_pos_iff.2 ((map_ne_zero σ).2 (hu₀ τ))
  have h_t_pos (τ : NumberField.InfinitePlace E) : 0 < ‖t' (e τ)‖ * ‖t (e τ)‖ :=
    mul_pos (norm_pos_iff.2 (ht' (e τ))) (norm_pos_iff.2 (ht (e τ)))
  have h_norm :
      ‖σ (v₀ * (∏ τ : NumberField.InfinitePlace E, u₀ τ ^ X.rowLength τ) * inner ℂ A A)‖ =
        ‖σ v₀‖ *
          (∏ τ : NumberField.InfinitePlace E,
            (‖σ (u₀ τ)‖ * (‖t' (e τ)‖ * ‖t (e τ)‖)) ^ X.rowLength τ) *
          (a * ‖inner ℂ Y.trivialLift Y.trivialLift‖) := by
    rw [map_mul, map_mul, map_prod, norm_mul, norm_mul, norm_prod, h_inner]
    simp only [map_pow, norm_pow, mul_pow, Finset.prod_mul_distrib]
    ring
  have h_prod_ne :
      (∏ τ : NumberField.InfinitePlace E,
        (‖σ (u₀ τ)‖ * (‖t' (e τ)‖ * ‖t (e τ)‖)) ^ X.rowLength τ) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun τ _ ↦ pow_ne_zero _ (mul_pos (h_u_pos τ) (h_t_pos τ)).ne'
  rw [h_norm, log_mul (mul_ne_zero hv₀_pos.ne' h_prod_ne) (mul_pos ha_pos hY_pos).ne',
    log_mul hv₀_pos.ne' h_prod_ne, log_mul ha_pos.ne' hY_pos.ne',
    log_prod fun τ _ ↦ pow_ne_zero _ (mul_pos (h_u_pos τ) (h_t_pos τ)).ne', h_log, h_fact]
  simp only [log_pow, Finset.sum_add_distrib]
  ring

end AlgebraicPartConjugates

/-!
## Critical pairs with an empty row and the height of the squared norm of the lift

* `New.Data.exists_hasEmptyRow`: critical pairs with an empty row over a given character of weight
  zero.
* `New.Data.heightLe_norm_trivialLift_sq`: the height of the untwisted value of a main pair.
* `New.Data.CriticalPair.IsMainPair.negWeight_sub_z_mem_Icc`: the range of the jet degrees of a main
  pair.
-/

namespace New.Data

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
  {P : Parameters kBase} {D : Data P}

open Fintype Real WeilData CriticalPair AutChar

/-- Let `card n` be even and between `4` and the number `D.t = 5 * D.r` of the data `D`. Let
`χ = (μ, ψ)` be a character `μ` of `U(1)(𝔸)` of weight zero with its tame part `ψ`, which is trivial
off the chosen places. Then some critical pair `p = (ν, z)` has an empty row on `n`, has tame part
`ψ`, and has `ν υ ^ (card n / 2) = μ`, where `υ` is the splitting character on the norm-one ideles
(`New.rankTwist`). -/
lemma exists_hasEmptyRow (n : Type) [Fintype n] (h_four_le : 4 ≤ card n) (h_le_t : card n ≤ D.t)
    (h_even : 2 ∣ card n) (χ : tameChars D.finite_isChosen.toFinset) :
    ∃ p : D.CriticalPair, (rankTwist p.character n = χ.val.1 ∧ p.tamePart = χ.val.2) ∧ p.HasEmptyRow
      n := by
  -- Take `p.character = ν υ ^ (-z)` and the constant `negWeight` `z`, with `z = card n / 2`.
  obtain ⟨⟨ν, ψ⟩, h_weight : ν.HasWeight 0 ψ,
    h_tame : ∀ w ∉ D.finite_isChosen.toFinset, ψ w = 1⟩ := χ
  obtain ⟨z, hz : card n = 2 * z⟩ := h_even
  have h_weight_twist : (ν * (upsilonU1 ^ z)⁻¹).HasWeight (fun _ ↦ -(z : ℤ)) ψ := by
    have h_mul : (ν * (upsilonU1 ^ z)⁻¹).HasWeight (0 + -fun _ ↦ (z : ℤ)) (ψ * 1⁻¹) :=
      h_weight.mul (hasWeight_upsilonU1_pow z).inv
    rwa [zero_add, inv_one, mul_one] at h_mul
  have hz_mem : z ∈ Set.Icc 1 D.t := ⟨by lia, by lia⟩
  have hz_le : (z : ℝ) ≤ 4 * D.b :=
    calc (z : ℝ) ≤ D.t := mod_cast hz_mem.2
      _ ≤ 4 * D.b := D.le_of_hasLogBound
  let p : D.CriticalPair :=
    { character := ν * (upsilonU1 ^ z)⁻¹
      negWeight _ := z
      tamePart := ψ
      z := z
      hasWeight := h_weight_twist
      tamePart_eq_one w hw := h_tame w (by simpa using hw)
      z_mem := hz_mem
      le_negWeight _ := le_rfl
      negWeight_le _ := hz_le }
  have h_twist : rankTwist p.character n = ν := by simp [p, rankTwist, hz]
  have h_rank : p.HasLiftRank n := ⟨hz, show 2 ≤ z by lia⟩
  exact ⟨p, ⟨h_twist, rfl⟩, fun _ ↦ rfl, h_rank⟩

lemma CriticalPair.HasEmptyRow.hasLiftRank {p : D.CriticalPair} {n : Type} [Fintype n]
    (h_flat : p.HasEmptyRow n) :
    p.HasLiftRank n :=
  h_flat.2

/-- Let `p = (ν, z)` be a main pair for `j` (`IsMainPair`: `m < z ≤ r`, tame part `D.chiMLocal ^ j`,
and `w_j + r - t ≤ c ≤ w_j` at every infinite place, for the weight `-c` of `ν` and
`w_j = D.liftWeight j`). At every infinite place `τ`, the row length `c τ - z` lies between the
weight `κ(τ) = D.weight τ` and `κ(τ) + x ^ 42`, where `x = D.x` is the length of the prime sum. -/
lemma CriticalPair.IsMainPair.negWeight_sub_z_mem_Icc {p : D.CriticalPair} {j : ℕ}
    (hp : p.IsMainPair j) (τ : D.Φ) :
    ((p.negWeight τ - p.z : ℕ) : ℝ) ∈ Set.Icc (D.weight τ : ℝ) (D.weight τ + D.x ^ 42) := by
  -- As `z ≤ r`, the degree lies in `[w_j - t, w_j]`; and `κ + t ≤ w_j ≤ κ + x ^ 42`.
  have hz_le : p.z ≤ D.r := hp.z_mem.2
  have hc_le : p.negWeight τ ≤ D.liftWeight j τ := hp.negWeight_le τ
  have hc_ge : D.liftWeight j τ + D.r ≤ p.negWeight τ + D.t := hp.le_negWeight τ
  have h_gap : D.weight τ + D.t ≤ D.liftWeight j τ := by
    rw [D.liftWeight_eq j τ]
    linarith [D.k_add_t_add_one_le_halfGap, Nat.zero_le (j * D.gap), Nat.zero_le D.k]
  exact ⟨Nat.cast_le.2 (by omega),
    (Nat.cast_le.2 (by omega : p.negWeight τ - p.z ≤ D.liftWeight j τ)).trans
      (D.liftWeight_le_weight_add (by linarith [hp.j_mem.2]) τ)⟩

/-- **Per-place jet-size sum `J_μ(l) = ∑ τ, (log (l τ)! + l τ * μ τ)`** on an arbitrary CM field `E`
(R9 / `intrinsic-hecke-height-join.md` §4 eq. (8), without equal-partial-height assumptions across
infinite places `τ`). -/
noncomputable def _root_.New.LValueData.perPlaceJetSize {E : Type} [Field E] [NumberField E]
    (μ : NumberField.InfinitePlace E → ℝ) (l : NumberField.InfinitePlace E → ℕ) : ℝ :=
  ∑ τ : NumberField.InfinitePlace E, (log (l τ).factorial + l τ * μ τ)

/-- **Per-place direction amount `h_{dir,μ} = J_μ(κ) - P_κ`** on an arbitrary number field `E`
(R9 / `intrinsic-hecke-height-join.md` §4 eq. (8)): here `μ τ` is the per-place mean squared native
marked height and `P_κ` is the finite prime-sum term. -/
noncomputable def _root_.New.LValueData.perPlaceDirectionAmount {E : Type} [Field E] [NumberField E]
    (μ : NumberField.InfinitePlace E → ℝ) (κ : NumberField.InfinitePlace E → ℕ) (P_κ : ℝ) : ℝ :=
  LValueData.perPlaceJetSize μ κ - P_κ

/-- **Per-place degree-window remainder `R_μ(l, κ) = J_μ(l) - J_μ(κ)`** on an arbitrary number field `E`
(R9 / `intrinsic-hecke-height-join.md` §4 eq. (12)). -/
noncomputable def _root_.New.LValueData.perPlaceRemainder {E : Type} [Field E] [NumberField E]
    (μ : NumberField.InfinitePlace E → ℝ) (l κ : NumberField.InfinitePlace E → ℕ) : ℝ :=
  LValueData.perPlaceJetSize μ l - LValueData.perPlaceJetSize μ κ

/-- **Termwise lower bound on `R_μ(l, κ)`** (R9 eq. (12)): even when some per-place marked heights
`μ τ` are negative (bounded below by `-M_neg`), on any degree window `κ τ ≤ l τ ≤ κ τ + H` we have
`-f * H * M_neg ≤ R_μ(l, κ)`. -/
lemma _root_.New.LValueData.perPlaceRemainder_ge_neg_window {E : Type} [Field E] [NumberField E]
    {μ : NumberField.InfinitePlace E → ℝ} {l κ : NumberField.InfinitePlace E → ℕ}
    {H M_neg : ℝ} (hM : 0 ≤ M_neg)
    (h_ge : ∀ τ, κ τ ≤ l τ) (h_le : ∀ τ, (l τ : ℝ) ≤ κ τ + H)
    (h_neg : ∀ τ, -M_neg ≤ μ τ) :
    -(card (NumberField.InfinitePlace E) * H * M_neg) ≤ LValueData.perPlaceRemainder μ l κ := by
  have h_sum : LValueData.perPlaceRemainder μ l κ =
      ∑ τ : NumberField.InfinitePlace E,
        ((log (l τ).factorial - log (κ τ).factorial) + ((l τ : ℝ) - κ τ) * μ τ) := by
    simp only [LValueData.perPlaceRemainder, LValueData.perPlaceJetSize, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun τ _ ↦ by ring
  rw [h_sum]
  have h_lhs : -(card (NumberField.InfinitePlace E) * H * M_neg) =
      ∑ _τ : NumberField.InfinitePlace E, (-(H * M_neg)) := by
    simp [Finset.sum_const, nsmul_eq_mul]
    ring
  rw [h_lhs]
  refine Finset.sum_le_sum fun τ _ ↦ ?_
  have h_fact : log (κ τ).factorial ≤ log (l τ).factorial :=
    log_le_log (Nat.cast_pos.2 (Nat.factorial_pos _))
      (Nat.cast_le.2 (Nat.factorial_le (h_ge τ)))
  have h_diff_nonneg : (0 : ℝ) ≤ (l τ : ℝ) - κ τ := sub_nonneg.2 (Nat.cast_le.2 (h_ge τ))
  have h_diff_le : (l τ : ℝ) - κ τ ≤ H := sub_le_iff_le_add'.2 (h_le τ)
  have h_mu : -(H * M_neg) ≤ ((l τ : ℝ) - κ τ) * μ τ := by
    calc -(H * M_neg) = H * (-M_neg) := by ring
      _ ≤ ((l τ : ℝ) - κ τ) * (-M_neg) := by nlinarith
      _ ≤ ((l τ : ℝ) - κ τ) * μ τ := mul_le_mul_of_nonneg_left (h_neg τ) h_diff_nonneg
  linarith

/-- **Nonnegativity of `R_μ(l, κ)` when every per-place marked height satisfies `0 ≤ μ τ`**
(R9 eq. (12)): once `log M₀` dominates the finitely many primitive partial heights, `0 ≤ R_μ(l, κ)`
for every `l ≥ κ`. -/
lemma _root_.New.LValueData.perPlaceRemainder_nonneg {E : Type} [Field E] [CMType E]
    {μ : NumberField.InfinitePlace E → ℝ} {l κ : NumberField.InfinitePlace E → ℕ}
    (h_ge : ∀ τ, κ τ ≤ l τ) (hμ : ∀ τ, 0 ≤ μ τ) :
    0 ≤ LValueData.perPlaceRemainder μ l κ := by
  have h := LValueData.perPlaceRemainder_ge_neg_window (H := ∑ τ, (l τ : ℝ)) (M_neg := 0) le_rfl
    h_ge (fun τ ↦ by
      have h1 : (l τ : ℝ) ≤ ∑ σ, (l σ : ℝ) :=
        Finset.single_le_sum (fun σ _ ↦ Nat.cast_nonneg (l σ)) (Finset.mem_univ τ)
      linarith [Nat.cast_nonneg (α := ℝ) (κ τ)])
    (fun τ ↦ by simpa using hμ τ)
  simpa using h

/-- **Height of the squared norm of an untwisted scaled lift on an arbitrary CM field `E` with
per-place native marked heights `μ : InfinitePlace E → ℝ` and archimedean mean over embeddings
(R9 / `intrinsic-hecke-height-join.md` §4 eqs. (8), (10), §6 item 2).**
Let `X, Y : LValueData E n` be lift data with nonzero profilewise scalars `sX, sY` (allowing
per-place scales `∏ τ, s_τ ^ l_τ` for the fixed row profile `l = X.rowLength`), and let `A, d > 0`
satisfy (i) `A * d ^ 2 * ‖sY • Y.trivialLift‖ ^ 2` is integral at every prime `ι`, and (ii) the
logarithm of `‖σ (A * d ^ 2 * ‖sY • Y.trivialLift‖ ^ 2 / ‖sX • X.trivialLift‖ ^ 2)‖` is bounded by
`a (σ|_F)` with embedding average `avgOverComplexEmbs F a ≤ log (A * d ^ 2) + 8 f - J_μ(l)`, where
`J_μ(l) = LValueData.perPlaceJetSize μ l = ∑ τ, (log (l τ)! + l τ * μ τ)` (no equal-partial-height
assumption across places `τ`). Then the constant family `‖sX • X.trivialLift‖ ^ 2` has height at
most `log (A * d ^ 2) + 8 f - J_μ(l)`. -/
theorem _root_.New.LValueData.heightLe_norm_sq_scaledLift {E n : Type} [Field E] [CMType E]
    [WeilData E] [Fintype n] [DecidableEq n] (F : IntermediateField ℚ ℂ) [NumberField F]
    (X Y : LValueData E n) (sX sY : ℂ) {A d : ℕ} {μ : NumberField.InfinitePlace E → ℝ}
    {a : (F →ₐ[ℚ] ℂ) → ℝ} (hA0 : A ≠ 0) (hd0 : d ≠ 0)
    (hX_ne : sX • X.trivialLift ≠ 0) (hY_ne : sY • Y.trivialLift ≠ 0)
    (h_int : ∀ ι : PrimePadicIso,
      ‖ι.2 (((A * d ^ 2 : ℕ) : ℂ) * (‖sY • Y.trivialLift‖ : ℂ) ^ 2)‖ ≤ 1)
    (h_conj : ∀ σ : ℂ ≃+* ℂ,
      log ‖σ (((A * d ^ 2 : ℕ) : ℂ) * (‖sY • Y.trivialLift‖ : ℂ) ^ 2 /
          (‖sX • X.trivialLift‖ : ℂ) ^ 2)‖ ≤
        a (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom)
    (h_mean : avgOverComplexEmbs F a ≤
      log (A * d ^ 2 : ℕ) + 8 * card (NumberField.InfinitePlace E) -
        LValueData.perPlaceJetSize μ X.rowLength) :
    HeightLe (log (A * d ^ 2 : ℕ) + 8 * card (NumberField.InfinitePlace E) -
        LValueData.perPlaceJetSize μ X.rowLength)
      fun _ : PrimePadicIso ↦ (‖sX • X.trivialLift‖ : ℂ) ^ 2 := by
  let normSqX : ℂ := (‖sX • X.trivialLift‖ : ℂ) ^ 2
  let normSqY : ℂ := (‖sY • Y.trivialLift‖ : ℂ) ^ 2
  have hNX : normSqX ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hX_ne))
  have hNY : normSqY ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hY_ne))
  have hAd : ((A * d ^ 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (mul_ne_zero hA0 (pow_ne_zero 2 hd0))
  let mult : ℂ := ((A * d ^ 2 : ℕ) : ℂ) * normSqY / normSqX
  refine .of_mul_mean_le_over F (H := mult)
    (α := log (A * d ^ 2 : ℕ) + 8 * card (NumberField.InfinitePlace E) -
      LValueData.perPlaceJetSize μ X.rowLength)
    (a := a) (e := 0) (div_ne_zero (mul_ne_zero hAd hNY) hNX)
    (fun σ ↦ le_exp_of_log_le (h_conj σ)) h_mean (fun ι ↦ ?_) (by simp [avgOverPrimesAbove])
  have h_prod : mult * normSqX = ((A * d ^ 2 : ℕ) : ℂ) * normSqY := div_mul_cancel₀ _ hNX
  change ‖ι.2 (mult * normSqX)‖ ≤ exp 0
  rw [h_prod, exp_zero]
  exact h_int ι

/-- **End-to-end R9 §4 eqs. (8)+(10) & `DATUM Z7` per-place averaged-height theorem for an
untwisted scaled character lift over an arbitrary CM field `E` with `[WeilData E]` and number
field `F ⊆ ℂ`.**
Given untwisted lift data `X, Y : LValueData E n` on `S` (`IsEmpty S.TwistIndex`, `card n = 2 k ≥ 4`)
with `Y` flat (`∀ τ, Y.rowLength τ = 0`), profilewise scales `sX, sY` factoring through `(v₀, u₀, s₀)`,
clearing integers `A, d > 0` making `(A * d ^ 2) * ‖sY • Y.trivialLift‖ ^ 2` integral at every
`ι : PrimePadicIso`, and per-place jet conjugations for every `σ : ℂ ≃+* ℂ` (up to an isometric
`σ_eff`, e.g. `σ` or `σ ∘ star`) whose per-place logarithmic scale satisfies
`μ_emb (σ|_F) τ ≤ log (‖σ_eff (u₀ τ)‖ * (‖t' (e τ)‖ * ‖t (e τ)‖))`, the constant `c` of
`LValueData.exists_log_norm_map_norm_sq_scaledLift_eq` cancels between `Y` and `X` at each `σ`,
and averaging over `F →ₐ[ℚ] ℂ` yields:
```
HeightLe (log (A * d ^ 2) + 8 f - ∑ τ, (log (X.rowLength τ)! + X.rowLength τ * ⟨μ_emb · τ⟩_∞))
  (fun _ ↦ ‖sX • X.trivialLift‖ ^ 2)
```
with no equal-partial-height assumption across places `τ` and no equal-conjugate assumption across
embeddings `σ`. -/
theorem _root_.New.LValueData.heightLe_norm_sq_of_jetConjugations {E n : Type} [Field E] [CMType E]
    [WeilData E] [Fintype n] [DecidableEq n] (F : IntermediateField ℚ ℂ) [NumberField F]
    (S : LevelPlaces E) (hS : IsEmpty S.TwistIndex)
    (X Y : LValueData E n) {k : ℕ} (hX_places : X.toLevelPlaces = S)
    (hY_places : Y.toLevelPlaces = S) (h_rank : card n = 2 * k) (hk : 2 ≤ k)
    (hY_flat : ∀ τ : NumberField.InfinitePlace E, Y.rowLength τ = 0)
    (sX sY v₀ : ℂ) (s₀ u₀ : NumberField.InfinitePlace E → ℂ) {A d : ℕ}
    (hA0 : A ≠ 0) (hd0 : d ≠ 0) (hv₀ : v₀ ≠ 0) (hu₀ : ∀ τ, u₀ τ ≠ 0)
    (hX_ne : sX • X.trivialLift ≠ 0) (hY_ne : sY • Y.trivialLift ≠ 0)
    (h_normX : (‖sX • X.trivialLift‖ : ℂ) ^ 2 =
      v₀ * (∏ τ : NumberField.InfinitePlace E, u₀ τ ^ X.rowLength τ) *
        inner ℂ
          ((∏ τ : NumberField.InfinitePlace E, s₀ τ ^ X.rowLength τ) • X.trivialLift)
          ((∏ τ : NumberField.InfinitePlace E, s₀ τ ^ X.rowLength τ) • X.trivialLift))
    (h_normY : (‖sY • Y.trivialLift‖ : ℂ) ^ 2 =
      v₀ * (∏ τ : NumberField.InfinitePlace E, u₀ τ ^ Y.rowLength τ) *
        inner ℂ
          ((∏ τ : NumberField.InfinitePlace E, s₀ τ ^ Y.rowLength τ) • Y.trivialLift)
          ((∏ τ : NumberField.InfinitePlace E, s₀ τ ^ Y.rowLength τ) • Y.trivialLift))
    (h_int : ∀ ι : PrimePadicIso,
      ‖ι.2 (((A * d ^ 2 : ℕ) : ℂ) * (‖sY • Y.trivialLift‖ : ℂ) ^ 2)‖ ≤ 1)
    (μ_emb : (F →ₐ[ℚ] ℂ) → NumberField.InfinitePlace E → ℝ)
    (h_jet_conj : ∀ σ : ℂ ≃+* ℂ,
      ∃ (E' : Type) (_ : Field E') (_ : CMType E') (_ : WeilData E')
        (φE : E ≃+* E')
        (σ_eff σ' : ℂ ≃+* ℂ) (e : NumberField.InfinitePlace E ≃ NumberField.InfinitePlace E')
        (t t' : NumberField.InfinitePlace E' → ℂ) (b b' : 𝔸f E')
        (L : 𝒮 (stdLineHom E n) →ₛₗ[(σ_eff : ℂ →+* ℂ)] 𝒮 (stdLineHom E' n))
        (L' : 𝒮 (stdLineHom E n) →ₛₗ[(σ' : ℂ →+* ℂ)] 𝒮 (stdLineHom E' n)),
        (∀ z : ℂ, ‖σ z‖ = ‖σ_eff z‖) ∧
        (∀ τ, t τ ≠ 0) ∧ (∀ τ, t' τ ≠ 0) ∧
        (∀ x : ℂ, σ' x = star (σ_eff (star x))) ∧
        (∀ (v : NumberField.InfinitePlace E) (x : E), σ_eff (Φ v x) = Φ (e v) (φE x)) ∧
        L (stdLineHom E n).vacElem ≠ 0 ∧
        L' (stdLineHom E n).vacElem ≠ 0 ∧
        (∀ z : 𝔸f E, σ_eff (stdLattice.selfDualAddChar E z) =
          stdLattice.selfDualAddChar E' (b * star b * adeleEquiv φE z)) ∧
        (∀ z : 𝔸f E, σ' (stdLattice.selfDualAddChar E z) =
          stdLattice.selfDualAddChar E' (b' * star b' * adeleEquiv φE z)) ∧
        (stdLineHom E n).IsJetConjugationToPi (stdLineHom E' n) (σ_eff : ℂ →+* ℂ) e s₀ t
          ((AddMonoidHom.mulLeft b).comp (adeleEquiv φE).toAddMonoidHom) L ∧
        (stdLineHom E n).IsJetConjugationToPi (stdLineHom E' n) (σ' : ℂ →+* ℂ) e s₀ t'
          ((AddMonoidHom.mulLeft b').comp (adeleEquiv φE).toAddMonoidHom) L' ∧
        ∀ τ : NumberField.InfinitePlace E,
          μ_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom τ ≤
            log (‖σ_eff (u₀ τ)‖ * (‖t' (e τ)‖ * ‖t (e τ)‖))) :
    HeightLe (log (A * d ^ 2 : ℕ) + 8 * card (NumberField.InfinitePlace E) -
        LValueData.perPlaceJetSize (fun τ ↦ avgOverComplexEmbs F (fun emb ↦ μ_emb emb τ))
          X.rowLength)
      fun _ : PrimePadicIso ↦ (‖sX • X.trivialLift‖ : ℂ) ^ 2 := by
  let a (emb : F →ₐ[ℚ] ℂ) : ℝ :=
    log (A * d ^ 2 : ℕ) + 8 * card (NumberField.InfinitePlace E) -
      LValueData.perPlaceJetSize (μ_emb emb) X.rowLength
  have h_mean : avgOverComplexEmbs F a ≤
      log (A * d ^ 2 : ℕ) + 8 * card (NumberField.InfinitePlace E) -
        LValueData.perPlaceJetSize (fun τ ↦ avgOverComplexEmbs F (fun emb ↦ μ_emb emb τ))
          X.rowLength := by
    have h_sum_avg :
        avgOverComplexEmbs F (fun emb ↦ LValueData.perPlaceJetSize (μ_emb emb) X.rowLength) =
          LValueData.perPlaceJetSize (fun τ ↦ avgOverComplexEmbs F (fun emb ↦ μ_emb emb τ))
            X.rowLength := by
      simp only [LValueData.perPlaceJetSize]
      rw [avgOverComplexEmbs, Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      change avgOverComplexEmbs F
        ((fun _ ↦ log (X.rowLength τ).factorial) + fun emb ↦ (X.rowLength τ : ℝ) * μ_emb emb τ) = _
      rw [avgOverComplexEmbs_add, avgOverComplexEmbs_const, avgOverComplexEmbs_const_mul]
    have h_eq : avgOverComplexEmbs F a =
        log (A * d ^ 2 : ℕ) + 8 * card (NumberField.InfinitePlace E) -
          LValueData.perPlaceJetSize (fun τ ↦ avgOverComplexEmbs F (fun emb ↦ μ_emb emb τ))
            X.rowLength := by
      have h_sub : a = (fun _ ↦ log (A * d ^ 2 : ℕ) + 8 * card (NumberField.InfinitePlace E)) +
          fun emb ↦ (-1 : ℝ) * LValueData.perPlaceJetSize (μ_emb emb) X.rowLength := by
        ext emb
        simp [a, sub_eq_add_neg]
      rw [h_sub, avgOverComplexEmbs_add, avgOverComplexEmbs_const, avgOverComplexEmbs_const_mul,
        h_sum_avg]
      ring
    exact h_eq.le
  refine LValueData.heightLe_norm_sq_scaledLift F X Y sX sY
    (μ := fun τ ↦ avgOverComplexEmbs F (fun emb ↦ μ_emb emb τ)) (a := a) hA0 hd0 hX_ne hY_ne
    h_int (fun σ ↦ ?_) h_mean
  obtain ⟨E', _, _, _, φE, σ_eff, σ', e, t, t', b, b', L, L', h_iso, ht, ht', hσ', he,
    hL_vac, hL'_vac, hψ, hψ', hL, hL', hμ_le⟩ := h_jet_conj σ
  obtain ⟨c, hc⟩ := LValueData.exists_log_norm_map_norm_sq_scaledLift_eq S hS φE hv₀ hu₀ ht ht' hσ'
    he hL_vac hL'_vac hψ hψ' hL hL'
  obtain ⟨r₀, -, hr₀_le, h_logY⟩ := hc Y k hY_places h_rank hk
  obtain ⟨r, hr_ge, -, h_logX⟩ := hc X k hX_places h_rank hk
  rw [← h_normY] at h_logY
  rw [← h_normX] at h_logX
  have hY_sum :
      ∑ τ : NumberField.InfinitePlace E,
        (log (Y.rowLength τ).factorial +
          Y.rowLength τ * log (‖σ_eff (u₀ τ)‖ * (‖t' (e τ)‖ * ‖t (e τ)‖))) = 0 := by
    simp [hY_flat]
  have hAd_ne : ((A * d ^ 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (mul_ne_zero hA0 (pow_ne_zero 2 hd0))
  have hX_norm_ne : (‖sX • X.trivialLift‖ : ℂ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hX_ne))
  have hY_norm_ne : (‖sY • Y.trivialLift‖ : ℂ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hY_ne))
  have h_log_mult :
      log ‖σ (((A * d ^ 2 : ℕ) : ℂ) * (‖sY • Y.trivialLift‖ : ℂ) ^ 2 /
          (‖sX • X.trivialLift‖ : ℂ) ^ 2)‖ =
        log (A * d ^ 2 : ℕ) + log ‖σ_eff ((‖sY • Y.trivialLift‖ : ℂ) ^ 2)‖ -
          log ‖σ_eff ((‖sX • X.trivialLift‖ : ℂ) ^ 2)‖ := by
    rw [h_iso, map_div₀, map_mul, norm_div, norm_mul, map_natCast, Complex.norm_natCast,
      log_div (mul_ne_zero (Nat.cast_ne_zero.2 (mul_ne_zero hA0 (pow_ne_zero 2 hd0)))
        (norm_ne_zero_iff.2 ((map_ne_zero σ_eff).2 hY_norm_ne)))
        (norm_ne_zero_iff.2 ((map_ne_zero σ_eff).2 hX_norm_ne)),
      log_mul (Nat.cast_ne_zero.2 (mul_ne_zero hA0 (pow_ne_zero 2 hd0)))
        (norm_ne_zero_iff.2 ((map_ne_zero σ_eff).2 hY_norm_ne))]
  have h_sum_le :
      LValueData.perPlaceJetSize (μ_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom)
          X.rowLength ≤
      ∑ τ : NumberField.InfinitePlace E,
        (log (X.rowLength τ).factorial +
          X.rowLength τ * log (‖σ_eff (u₀ τ)‖ * (‖t' (e τ)‖ * ‖t (e τ)‖))) :=
    Finset.sum_le_sum fun τ _ ↦
      add_le_add_right (mul_le_mul_of_nonneg_left (hμ_le τ) (Nat.cast_nonneg _)) _
  have h_f : (Core.numInfPlaces E : ℝ) = card (NumberField.InfinitePlace E) := rfl
  have hr₀' := hr₀_le hY_flat
  dsimp only [a]
  linarith

/-- **Per-place lift height bound at any integral-ratio vacuum scalar `a`** (`erh-6` `#1699`
`81c07d983b6`): for ANY critical pair `p = (ν, z)` with lift rank `H : p.HasLiftRank n`
(`card n = 2 z ≥ 4`, `card n ≤ D.t`), ANY nonzero per-place source profile `s₀ : D.Φ → ℂ`
(`ERH.HasConjugateDatum P D.towerExp s₀`), and ANY vacuum scalar `a : ℂ` whose ratio
`a / P.vacuumScale D.towerExp` is an algebraic integer (possibly a non-unit, e.g. from
`IsVacuumScale.norm_div_le_one_and_isIntegral`), the squared norm of
`(a ^ card n * ∏ τ, (Φ τ (star D.piMBar) * s₀ τ) ^ (p.negWeight τ - p.z)) •
  (lValueData H .one).trivialLift` has height at most
`D.x ^ 33 + 8 * D.f - ∑ τ, D.jetSize (p.negWeight τ - p.z)`. -/
lemma heightLe_norm_trivialLift_sq_of_isIntegral_vacuumRatio
    (a : ℂ) (ha : IsIntegral ℤ (a / P.vacuumScale D.towerExp))
    {s₀ : D.Φ → ℂ} (hs₀ : ∀ τ : D.Φ, s₀ τ ≠ 0)
    (h_conj : ERH.HasConjugateDatum P D.towerExp s₀)
    (h_div : P.HasStandardDataIntegrality D.src)
    {n : Type} [Fintype n] [DecidableEq n] {p : D.CriticalPair}
    (H : p.HasLiftRank n) (h_le_t : card n ≤ D.t) :
    HeightLe (D.x ^ 33 + 8 * D.f - ∑ τ : D.Φ, D.jetSize (p.negWeight τ - p.z))
      fun _ : PrimePadicIso ↦
        (‖(a ^ card n *
            ∏ τ : D.Φ,
              (Φ τ (star (algebraMap P.F D.E (D.piMBar : P.F))) * s₀ τ) ^
                (p.negWeight τ - p.z)) • (lValueData H .one).trivialLift‖ : ℂ) ^ 2 := by
  -- Compare `p` with a flat pair `q` of the same rank via `LValueData.heightLe_norm_sq_of_jetConjugations`.
  obtain ⟨F, hF_num, μ_emb, M_emb, -, -, h_all⟩ := h_conj
  obtain ⟨ν_emb, hν_avg, h_all⟩ := h_all
  have h_four_le : 4 ≤ card n := by linarith [H.1, H.2]
  obtain ⟨q, -, h_flat⟩ := D.exists_hasEmptyRow n h_four_le h_le_t
    ⟨p.z, H.1⟩ ⟨(1, 1), .one, fun _ _ ↦ rfl⟩
  let X : LValueData D.E n := lValueData H .one
  let Y : LValueData D.E n := lValueData h_flat.2 .one
  let πΦ : D.Φ → ℂ := fun τ ↦ Φ τ (star (algebraMap P.F D.E (D.piMBar : P.F)))
  have hπΦ_sq (τ : D.Φ) : ‖πΦ τ‖ ^ 2 = (D.M : ℝ) := by
    simpa [πΦ, Data.M] using D.norm_map_phi_star_piMBar_sq (RingEquiv.refl ℂ) τ
  have hπΦ_ne (τ : D.Φ) : πΦ τ ≠ 0 := by
    intro h0
    have hsq := hπΦ_sq τ
    rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
    exact (Nat.cast_ne_zero.2 (NeZero.ne D.M)) hsq.symm
  let sX : ℂ := P.vacuumScale D.towerExp ^ card n *
    ∏ τ : D.Φ, (πΦ τ * s₀ τ) ^ X.rowLength τ
  let sY : ℂ := P.vacuumScale D.towerExp ^ card n *
    ∏ τ : D.Φ, (πΦ τ * s₀ τ) ^ Y.rowLength τ
  have hY_zero (τ : D.Φ) : Y.rowLength τ = 0 := by simp [Y, h_flat.1]
  have h_eqY : sY • Y.trivialLift = trivialLift h_flat.2 .one := by
    simp [sY, h_flat.1, CriticalPair.trivialLift, Y]
  have h_norm_scaled (Z : LValueData D.E n) :
      (‖(P.vacuumScale D.towerExp ^ card n * ∏ τ : D.Φ, (πΦ τ * s₀ τ) ^ Z.rowLength τ) •
          Z.trivialLift‖ : ℂ) ^ 2 =
        ((‖P.vacuumScale D.towerExp ^ card n‖ ^ 2 : ℝ) : ℂ) *
          (∏ τ : D.Φ, (D.M : ℂ) ^ Z.rowLength τ) *
          inner ℂ
            ((∏ τ : D.Φ, s₀ τ ^ Z.rowLength τ) • Z.trivialLift)
            ((∏ τ : D.Φ, s₀ τ ^ Z.rowLength τ) • Z.trivialLift) := by
    have h_split :
        (P.vacuumScale D.towerExp ^ card n * ∏ τ : D.Φ, (πΦ τ * s₀ τ) ^ Z.rowLength τ) •
            Z.trivialLift =
          (P.vacuumScale D.towerExp ^ card n * ∏ τ : D.Φ, πΦ τ ^ Z.rowLength τ) •
            ((∏ τ : D.Φ, s₀ τ ^ Z.rowLength τ) • Z.trivialLift) := by
      rw [smul_smul, mul_assoc, ← Finset.prod_mul_distrib]
      congr 2
      exact Finset.prod_congr rfl fun τ _ ↦ mul_pow _ _ _
    have h_pi_norm :
        ‖∏ τ : D.Φ, πΦ τ ^ Z.rowLength τ‖ ^ 2 = ∏ τ : D.Φ, (D.M : ℝ) ^ Z.rowLength τ := by
      rw [norm_prod, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun τ _ ↦ ?_
      rw [norm_pow, pow_right_comm, hπΦ_sq τ]
    rw [h_split, norm_smul, norm_mul, ← Complex.ofReal_pow, mul_pow, mul_pow, h_pi_norm,
      inner_self_eq_norm_sq_to_K]
    simp [mul_assoc]
  have h_normX := h_norm_scaled X
  have h_normY := h_norm_scaled Y
  have hX_ne : sX • X.trivialLift ≠ 0 := by
    have h_triv_ne : X.trivialLift ≠ 0 := by
      intro h0
      have h1 := trivialLift_ne_zero H .one
      rw [CriticalPair.trivialLift, show (lValueData H .one).trivialLift = X.trivialLift from rfl,
        h0, smul_zero] at h1
      exact h1 rfl
    refine smul_ne_zero (mul_ne_zero (by simp) (Finset.prod_ne_zero_iff.2 fun τ _ ↦
      pow_ne_zero _ (mul_ne_zero (hπΦ_ne τ) (hs₀ τ)))) h_triv_ne
  have h_int (ι : PrimePadicIso) :
      ‖ι.2 (((D.chosenGroupOrder * q.denomBound ^ 2 : ℕ) : ℂ) *
        (‖sY • Y.trivialLift‖ : ℂ) ^ 2)‖ ≤ 1 := by
    rw [h_eqY]
    simpa [CriticalPair.integralAlgebraicPart, toAutChar_one_and_toTwist_one_and_Q_one] using
      norm_integralAlgebraicPart_one_le_one h_div h_flat.2 ι.2
  have hM_pos : (0 : ℝ) < D.M := mod_cast NeZero.pos D.M
  have hΩ_pos : 0 < P.bigOmega D.towerExp := P.bigOmega_pos
  have h_height := LValueData.heightLe_norm_sq_of_jetConjugations F
    (D.levelPlaces .one) ⟨nofun⟩ X Y rfl rfl H.1 H.2
    hY_zero sX sY
    ((‖P.vacuumScale D.towerExp ^ card n‖ ^ 2 : ℝ) : ℂ)
    s₀ (fun _ ↦ (D.M : ℂ))
    (NeZero.ne _) (NeZero.ne _) (by simp) (fun _ ↦ Nat.cast_ne_zero.2 (NeZero.ne D.M))
    hX_ne
    (h_eqY.symm ▸ trivialLift_ne_zero h_flat.2 .one)
    h_normX h_normY h_int (fun emb τ ↦ log D.M + ν_emb emb τ) fun σ ↦ by
      obtain ⟨E', _, _, _, φE, σ₁, σ', e, b, b', hσ₁, hσ', h_phi, hψ, hψ', hV⟩ := h_all σ
      obtain ⟨V', hV', t, t', Λ, Λ', ht, ht', -, hμ_le, hΛ_vac, hΛ'_vac, hΛ, hΛ', -⟩ :=
        hV (stdLineHom D.E n)
      have hV'_eq : V' = stdLineHom E' n :=
        Space.ext (hV'.point_eq_one.trans (Space.IsStd.point_eq_one (V := stdLineHom E' n)).symm)
      subst hV'_eq
      refine ⟨E', inferInstance, inferInstance, inferInstance, φE, σ₁, σ', e, t, t', b, b',
        Λ, Λ', hσ₁, ht, ht', hσ', h_phi, hΛ_vac, hΛ'_vac, hψ, hψ', hΛ, hΛ', fun τ ↦ ?_⟩
      have ht_pos : 0 < ‖t' (e τ)‖ * ‖t (e τ)‖ :=
        mul_pos (norm_pos_iff.2 (ht' (e τ))) (norm_pos_iff.2 (ht (e τ)))
      rw [map_natCast, Complex.norm_natCast, log_mul hM_pos.ne' ht_pos.ne']
      gcongr
      exact hμ_le τ
  have h_local (ι : PrimePadicIso) :
      ‖ι.iso ((‖(a ^ card n * ∏ τ, (πΦ τ * s₀ τ) ^ X.rowLength τ) • X.trivialLift‖ : ℂ) ^ 2)‖ ≤
        ‖ι.iso ((‖sX • X.trivialLift‖ : ℂ) ^ 2)‖ := by
    let u : ℂ := (a / P.vacuumScale D.towerExp) ^ card n
    have hu : IsIntegral ℤ u := ha.pow _
    have hu_sq : ‖ι.iso (u * (starRingEnd ℂ) u)‖ ≤ 1 :=
      norm_le_one_of_isIntegral ι.iso.toRingHom (hu.mul (hu.map (starRingEnd ℂ).toIntAlgHom))
    have h_smul : (a ^ card n * ∏ τ, (πΦ τ * s₀ τ) ^ X.rowLength τ) • X.trivialLift =
        u • (sX • X.trivialLift) := by
      rw [smul_smul]
      congr 1
      have hne : P.vacuumScale D.towerExp ^ card n ≠ 0 := pow_ne_zero _ (P.vacuumScale_ne_zero _)
      simp only [u, sX, div_pow]
      field_simp [hne]
    rw [h_smul, norm_smul, Complex.ofReal_mul, mul_pow, ← Complex.mul_conj', map_mul, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hu_sq
  refine h_height.mono ?_ h_local
  have h_log_int : log (D.chosenGroupOrder * q.denomBound ^ 2 : ℕ) ≤ D.x ^ 33 := by
    have hcg_pos : (0 : ℝ) < D.chosenGroupOrder := mod_cast NeZero.pos D.chosenGroupOrder
    have hq_pos : (0 : ℝ) < q.denomBound := mod_cast NeZero.pos q.denomBound
    simpa only [Nat.cast_mul, Nat.cast_pow] using
      (log_le_iff_le_exp (by positivity)).2 (chosenGroupOrder_mul_denomBound_sq_le h_flat)
  have h_avg_le (τ : D.Φ) :
      log (D.M / P.bigOmega D.towerExp) ≤ avgOverComplexEmbs F (fun emb ↦ log D.M + ν_emb emb τ) := by
    change _ ≤ avgOverComplexEmbs F ((fun _ ↦ log D.M) + fun emb ↦ ν_emb emb τ)
    rw [avgOverComplexEmbs_add, avgOverComplexEmbs_const, log_div hM_pos.ne' hΩ_pos.ne',
      sub_eq_add_neg]
    linarith [hν_avg τ]
  have h_jet_sum :
      ∑ τ : D.Φ, D.jetSize (p.negWeight τ - p.z) ≤
        LValueData.perPlaceJetSize
          (fun τ ↦ avgOverComplexEmbs F (fun emb ↦ log D.M + ν_emb emb τ)) X.rowLength := by
    simp only [LValueData.perPlaceJetSize, X, Data.jetSize]
    refine Finset.sum_le_sum fun τ _ ↦ ?_
    gcongr
    exact h_avg_le τ
  have h_f : (card (NumberField.InfinitePlace D.E) : ℝ) = D.f := rfl
  linarith

/-- Let `p = (ν, z)` be any critical pair with lift rank `H : p.HasLiftRank n` (`card n = 2 z ≥ 4`)
and `card n ≤ D.t`, and let `s₀ : D.Φ → ℂ` be ANY nonzero per-place source profile
(`ERH.HasConjugateDatum P D.towerExp s₀`, e.g. `D.sourceProfile` or `fun _ ↦ P.jetScale D.towerExp`).
Take the squared norm of the per-place scaled untwisted lift
`(P.vacuumScale D.towerExp ^ card n * ∏ τ, (Φ τ (star D.piMBar) * s₀ τ) ^ (p.negWeight τ - p.z)) •
  (lValueData H .one).trivialLift` as a constant family, indexed by the primes `l` with an
isomorphism `ℂ ≃ ℚ̄_l`. Then it has height (`New.HeightLe`) at most
`x ^ 33 + 8 f - ∑ τ, jetSize (p.negWeight τ - p.z)` (R9 eq. (10), retaining the exact row-length
jet sum `J(l)` without requiring `IsMainPair` or dropping to `D.weight`). Here `f = D.f` is the
number of infinite places `τ`, and `jetSize i = log i! + i log (M / Ω)` is the size of a derivative
of order `i`, with `M = D.M` and `Ω = P.bigOmega D.towerExp`. -/
lemma heightLe_norm_trivialLift_sq
    {s₀ : D.Φ → ℂ} (hs₀ : ∀ τ : D.Φ, s₀ τ ≠ 0)
    (h_conj : ERH.HasConjugateDatum P D.towerExp s₀)
    (h_div : P.HasStandardDataIntegrality D.src)
    {n : Type} [Fintype n] [DecidableEq n] {p : D.CriticalPair}
    (H : p.HasLiftRank n) (h_le_t : card n ≤ D.t) :
    HeightLe (D.x ^ 33 + 8 * D.f - ∑ τ : D.Φ, D.jetSize (p.negWeight τ - p.z))
      fun _ : PrimePadicIso ↦
        (‖(P.vacuumScale D.towerExp ^ card n *
            ∏ τ : D.Φ,
              (Φ τ (star (algebraMap P.F D.E (D.piMBar : P.F))) * s₀ τ) ^
                (p.negWeight τ - p.z)) • (lValueData H .one).trivialLift‖ : ℂ) ^ 2 :=
  heightLe_norm_trivialLift_sq_of_isIntegral_vacuumRatio (P.vacuumScale D.towerExp)
    (by simpa only [div_self (P.vacuumScale_ne_zero _)] using (isIntegral_one : IsIntegral ℤ (1 : ℂ)))
    hs₀ h_conj h_div H h_le_t

end New.Data

end
