import New.Derivatives.Sharpness.BoundAttained
import New.Derivatives.Sharpness.GeometricSuppliers
import New.Derivatives.Sharpness.ExitFractionAverage
import New.Derivatives.Sharpness.SmallPrimeChartConstructor

/-!
# The H.1 formal-module bound from the five-regime chart data

`ERH.GeometricSuppliers.H1LocalFormalModuleBound` asks, at every reading, for an element of the
power-one marginal image `P_l = powerOneMarginalImage TM l` with a coefficient of norm at least
`p ^ (-(h + E_p))`. The sharpness engines of `Cases.lean` (`fiveRegime_formal_witness_of_charts`)
produce, from the six families of chart data, twelve series `F_all` in the Lie coordinates of the
copies and an allocation `α` of the degree `l` with

`p ^ (-h) * ‖T_reg‖ ≤ ‖∏ (l τ)!‖ * ∏ idx, ‖coeff (α idx) (F_all idx)‖`.

This file joins the two on ONE `ERH.ThetaModel`:

* `IsPowerOneRealized TM l F_all`: the external product of the twelve series is, modulo degree
  `|l| + 1`, an element of the power-one formal module `M_|l| = powerOneFormalModule TM |l|`;
* `IsOneCopyRealized`, `IsOneCopyRealized.isPowerOneRealized`: it is enough that each of the twelve
  series is `θ · g(x)` with integral `g` (the landed `prod_rename_oneCopy_mem_powerOneFormalModule`);
* `IsPowerOneRealized.exists_marginal`: then the allocation `α` gives an element of `P_l` and a
  multi-index of marginal `l` whose coefficient has norm `‖∏ (l τ)!‖ * ∏ idx, ‖coeff (α idx) (F_all idx)‖`;
* `fiveRegimeCommonInt`: the common integer `T_S * T_P * T_small * T_loss` of the five regimes, with
  `log T ≤ (cost of S and P_aux) + f m b / (2 k)` (`log_fiveRegimeCommonInt_le`);
* `H1LocalFormalModuleBound.ofFiveRegimeCharts`: the instance, with `errSupp` the prime factors of
  the common integer, `E_p = v_p(T)`, and the chart data realised in the power-one module as input;
* `exists_nativeLowerWitness_of_fiveRegimeCharts`: its consumer
  `exists_nativeLowerWitness_of_suppliers`, applied;
* `allDataH1LocalFormalModuleBound_of_fiveRegimeCharts`: the hypothesis `hH1` of the endpoint
  (`ERH.lowerWitness_of_thetaModel_geometricSuppliers`, `EndpointInputs.lean`).

* `H1LocalFormalModuleBound.ofFiveRegimeChartsExitSum`, `allDataH1LocalFormalModuleBound_of_exitSumCharts`,
  `H1FormalModuleAttainment.ofExitSum`: the same with `F = galoisClosureC P.F` and the exit sum
  `h = D.exitSum W` of the datum for an exit weight `W` (`New.Data.IsExitWeight`), whose prime-sum
  average is proved in `H1PrimeSum.lean`.

* `sum_ceil_h1ErrorEnvelope_mul_log_le`, `H1LocalFormalModuleBound.ofEnvelopeCharts`,
  `allDataH1LocalFormalModuleBound_of_envelopeCharts`: with the exponents `⌈h1ErrorEnvelope⌉` at the
  fixed support and the auxiliary prime, whose budget is proved.

What remains an input: the chart data themselves with `P_real := IsPowerOneRealized TM l` (the
output of the argument modulo `p` on the model: pattern form of the coupling series and the cyclic
charts) with the exit bound against `D.exitSum W`, the exit weight at the primes ramified in the
base field, and the budget of the fixed support.
-/

noncomputable section

namespace ERH.GeometricSuppliers

open Finset MvPowerSeries New New.JetModuleCriterion

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
variable {P : New.Parameters kBase}

/-- **The twelve chart series are realised in the power-one formal module:** the external product
`∏ b, F_all b (z_b)` over the twelve copies is, modulo total degree `|l| + 1`, an element of
`M_|l| = θ(z_1) ⋯ θ(z_12) R[[x_1, …, x_12]]` (`powerOneFormalModule TM |l|`). -/
def IsPowerOneRealized {D : New.Data P} {p : ℕ} [Fact p.Prime] [New.PadicPlace p]
    (TM : ERH.ThetaModel P D.towerExp) (l : D.Φ → ℕ)
    (F_all : Fin 12 → MvPowerSeries (D.Φ × Unit) ℂ_[p]) : Prop :=
  jetTrunc (∑ τ : D.Φ, l τ) (∏ b : Fin 12, rename (New.copyEmbedding b) (F_all b)) ∈
    powerOneFormalModule (D := D) TM (∑ τ : D.Φ, l τ)

/-- For twelve series realised in the power-one formal module, an allocation `α` of the degree `l`
over the copies gives an element `v` of the marginal image `P_l` and a multi-index of marginal `l`
with `‖v α'‖ = ‖∏ (l τ)!‖ * ∏ idx, ‖coeff (α idx) (F_all idx)‖`. -/
theorem IsPowerOneRealized.exists_marginal {D : New.Data P} {p : ℕ} [Fact p.Prime]
    [New.PadicPlace p] {TM : ERH.ThetaModel P D.towerExp} {l : D.Φ → ℕ}
    {F_all : Fin 12 → MvPowerSeries (D.Φ × Unit) ℂ_[p]}
    (h : IsPowerOneRealized (D := D) TM l F_all) (α : Fin 12 → D.Φ × Unit →₀ ℕ)
    (hα : ∑ idx : Fin 12, α idx = Finsupp.equivFunOnFinite.symm fun x : D.Φ × Unit ↦ l x.1) :
    ∃ (v : MarginalIdx D.Φ l → ℂ_[p]) (α' : MarginalIdx D.Φ l),
      v ∈ powerOneMarginalImage (D := D) TM l ∧
      ‖v α'‖ =
        ‖((∏ x : D.Φ × Unit,
            ((Finsupp.equivFunOnFinite.symm fun x : D.Φ × Unit ↦ l x.1) x).factorial : ℕ) :
              ℂ_[p])‖ *
          ∏ idx : Fin 12, ‖coeff (α idx) (F_all idx)‖ := by
  have h_marg : ∀ τ : D.Φ, ∑ b : Fin 12, New.copyExponent α (τ, b, ()) = l τ := fun τ ↦ by
    simp only [New.copyExponent_apply]
    have h1 := congrArg (fun f : D.Φ × Unit →₀ ℕ ↦ f (τ, ())) hα
    simpa [Finsupp.finsetSum_apply] using h1
  have h_fact :
      ((∏ x : D.Φ × Unit,
          ((Finsupp.equivFunOnFinite.symm fun x : D.Φ × Unit ↦ l x.1) x).factorial : ℕ) :
            ℂ_[p]) = ∏ τ : D.Φ, ((l τ).factorial : ℂ_[p]) := by
    rw [Fintype.prod_prod_type]
    simp only [Fintype.prod_unique, Finsupp.equivFunOnFinite_symm_apply_apply, Nat.cast_prod]
  refine ⟨marginalCoeffMap l
      (jetTrunc (∑ τ : D.Φ, l τ) (∏ b : Fin 12, rename (New.copyEmbedding b) (F_all b))),
    ⟨New.copyExponent α, h_marg⟩, Submodule.mem_map_of_mem h, ?_⟩
  simp only [marginalCoeffMap_apply, jetTrunc_apply]
  rw [New.coeff_prod_rename_copyEmbedding, ← h_fact, norm_mul, norm_prod]

/-- **Each chart series is `θ · g(x)` with integral `g`:** the realisation of twelve chart series
on the model, copy by copy — `F_all b = U(z) · g_b(X(z))` with `g_b ∈ R[[x]]`, `R = valRingCp p`,
`U = TM.U` the Hermitian frame and `X = TM.X` the formal coordinates. -/
def IsOneCopyRealized {D : New.Data P} {p : ℕ} [Fact p.Prime] [New.PadicPlace p]
    (TM : ERH.ThetaModel P D.towerExp)
    (F_all : Fin 12 → MvPowerSeries (D.Φ × Unit) ℂ_[p]) : Prop :=
  ∀ b : Fin 12, ∃ g : MvPowerSeries D.Φ (New.valRingCp p),
    F_all b = rename (fun τ : D.Φ ↦ (τ, ()))
      (TM.U.map (New.ιₚ.comp TM.K.val.toRingHom) *
        (g.map (algebraMap (New.valRingCp p) ℂ_[p])).subst
          (fun τ ↦ (TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom)))

/-- **The landed twelve-copy lemma applied to the charts:** twelve chart series each of the form
`θ · g(x)` with integral `g` are realised in the power-one formal module
(`prod_rename_oneCopy_mem_powerOneFormalModule`). -/
theorem IsOneCopyRealized.isPowerOneRealized {D : New.Data P} {p : ℕ} [Fact p.Prime]
    [New.PadicPlace p] {TM : ERH.ThetaModel P D.towerExp} (l : D.Φ → ℕ)
    {F_all : Fin 12 → MvPowerSeries (D.Φ × Unit) ℂ_[p]}
    (hF : IsOneCopyRealized (D := D) TM F_all) :
    IsPowerOneRealized (D := D) TM l F_all := by
  choose g hg using hF
  have h_eq (b : Fin 12) : rename (New.copyEmbedding b) (F_all b) =
      rename (twelveCopyEmb D.Φ b)
        (TM.U.map (New.ιₚ.comp TM.K.val.toRingHom) *
          ((g b).map (algebraMap (New.valRingCp p) ℂ_[p])).subst
            (fun τ ↦ (TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom))) := by
    rw [hg b, MvPowerSeries.rename_rename]
    rfl
  unfold IsPowerOneRealized
  simp only [h_eq]
  exact prod_rename_oneCopy_mem_powerOneFormalModule TM (∑ τ : D.Φ, l τ) g

/-- **The common integer of the five regimes**, `T_S * T_P * T_small * T_loss`
(`sharpness-all-primes-theorem.md` §2; the same integer as in
`ERH.lowerWitness_of_fiveRegime_jetImage`). -/
def fiveRegimeCommonInt (D : New.Data P) (l : D.Φ → ℕ) (S : Finset ℕ) (E_S : ℕ → ℕ)
    (P_aux E_P : ℕ) : ℕ :=
  New.AllPrimeSharpness.fixedSupportCommonInt S E_S * P_aux ^ E_P *
      New.AllPrimeSharpness.smallPrimeCommonInt D.k
        ⌈(D.f : ℝ) * (D.x ^ 42 + 1 + New.l₀ D.towerExp * (D.a / D.x₁) +
          2 * D.b / (3 : ℝ) ^ ((New.l₀ D.towerExp + 1) / 2) +
          2 + 2 * (1 + Real.log (2 * D.b) / Real.log 3))⌉₊ *
    ∏ τ : D.Φ, D.lossProduct (l τ) ^ 8

lemma fiveRegimeCommonInt_pos (D : New.Data P) (l : D.Φ → ℕ) {S : Finset ℕ}
    (hS_prime : ∀ q ∈ S, q.Prime) (E_S : ℕ → ℕ) {P_aux : ℕ} (hP : 0 < P_aux) (E_P : ℕ) :
    0 < fiveRegimeCommonInt D l S E_S P_aux E_P :=
  mul_pos (mul_pos (mul_pos (New.AllPrimeSharpness.fixedSupportCommonInt_pos hS_prime E_S)
    (pow_pos hP E_P)) (New.AllPrimeSharpness.smallPrimeCommonInt_pos D.k _))
    (Finset.prod_pos fun τ _ ↦ pow_pos (Nat.pos_of_ne_zero (D.lossProduct_ne_zero (l τ))) 8)

/-- For the common integer of the five regimes, `log T` is at most the cost
`∑ p ∈ S, E_S p * log p + E_P * log P_aux` of the fixed support and the auxiliary prime plus
`f m b / (2 k)` (the unconditional budgets of `T_small` and `T_loss`). -/
lemma log_fiveRegimeCommonInt_le (D : New.Data P) {l : D.Φ → ℕ}
    (hl : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42)
    {S : Finset ℕ} (hS_prime : ∀ q ∈ S, q.Prime) (E_S : ℕ → ℕ) {P_aux : ℕ} (hP : 0 < P_aux)
    (E_P : ℕ) :
    Real.log (fiveRegimeCommonInt D l S E_S P_aux E_P : ℝ) ≤
      (∑ p ∈ S, (E_S p : ℝ) * Real.log (p : ℝ) + (E_P : ℝ) * Real.log (P_aux : ℝ)) +
        (D.f : ℝ) * D.m * D.b / (2 * D.k) := by
  have hTS : 0 < New.AllPrimeSharpness.fixedSupportCommonInt S E_S :=
    New.AllPrimeSharpness.fixedSupportCommonInt_pos hS_prime E_S
  have hTP : 0 < P_aux ^ E_P := pow_pos hP E_P
  have hTsmall := New.AllPrimeSharpness.smallPrimeCommonInt_pos D.k
    ⌈(D.f : ℝ) * (D.x ^ 42 + 1 + New.l₀ D.towerExp * (D.a / D.x₁) +
      2 * D.b / (3 : ℝ) ^ ((New.l₀ D.towerExp + 1) / 2) +
      2 + 2 * (1 + Real.log (2 * D.b) / Real.log 3))⌉₊
  have hTloss : 0 < ∏ τ : D.Φ, D.lossProduct (l τ) ^ 8 :=
    Finset.prod_pos fun τ _ ↦ pow_pos (Nat.pos_of_ne_zero (D.lossProduct_ne_zero (l τ))) 8
  have h_logTS := New.AllPrimeSharpness.log_fixedSupportCommonInt hS_prime E_S
  have h_logTP : Real.log ((P_aux ^ E_P : ℕ) : ℝ) = (E_P : ℝ) * Real.log (P_aux : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
  have h_logTsmall := (New.AllPrimeSharpness.smallPrimeCommonInt_budget_on_data D).2
  have h_2b : ∀ τ : D.Φ, (l τ : ℝ) ≤ 2 * D.b := fun τ ↦ by
    have h1 : (D.weight τ : ℝ) ≤ D.b := D.weight_le_b τ
    have h2 : D.x ^ 42 ≤ D.b := D.le_of_hasLogBound
    linarith [(hl τ).2]
  have h_logTloss : Real.log ((∏ τ : D.Φ, D.lossProduct (l τ) ^ 8 : ℕ) : ℝ) ≤
      (D.f : ℝ) * D.m * D.b / (4 * D.k) := by
    have hcast : ((∏ τ : D.Φ, D.lossProduct (l τ) ^ 8 : ℕ) : ℝ) =
        ∏ τ : D.Φ, ((D.lossProduct (l τ) : ℝ) ^ 8) := by
      simp [Nat.cast_prod, Nat.cast_pow]
    rw [hcast]
    exact New.AllPrimeSharpness.log_prod_lossProduct_pow_eight_le_quarter_allowance D h_2b
  have hTS' : (New.AllPrimeSharpness.fixedSupportCommonInt S E_S : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 hTS.ne'
  have hTP' : ((P_aux ^ E_P : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hTP.ne'
  have hTsmall' := (Nat.cast_ne_zero (R := ℝ)).2 hTsmall.ne'
  have hTloss' : ((∏ τ : D.Φ, D.lossProduct (l τ) ^ 8 : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 hTloss.ne'
  have h_log : Real.log (fiveRegimeCommonInt D l S E_S P_aux E_P : ℝ) =
      Real.log (New.AllPrimeSharpness.fixedSupportCommonInt S E_S : ℝ) +
        Real.log ((P_aux ^ E_P : ℕ) : ℝ) +
        Real.log ((New.AllPrimeSharpness.smallPrimeCommonInt D.k
          ⌈(D.f : ℝ) * (D.x ^ 42 + 1 + New.l₀ D.towerExp * (D.a / D.x₁) +
            2 * D.b / (3 : ℝ) ^ ((New.l₀ D.towerExp + 1) / 2) +
            2 + 2 * (1 + Real.log (2 * D.b) / Real.log 3))⌉₊ : ℕ) : ℝ) +
        Real.log ((∏ τ : D.Φ, D.lossProduct (l τ) ^ 8 : ℕ) : ℝ) := by
    rw [fiveRegimeCommonInt, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      Real.log_mul (mul_ne_zero (mul_ne_zero hTS' hTP') hTsmall') hTloss',
      Real.log_mul (mul_ne_zero hTS' hTP') hTsmall', Real.log_mul hTS' hTP']
  have h_id : (D.f : ℝ) * D.m * D.b / (4 * D.k) + (D.f : ℝ) * D.m * D.b / (4 * D.k) =
      (D.f : ℝ) * D.m * D.b / (2 * D.k) := by ring
  rw [h_log, h_logTS, h_logTP]
  linarith [h_logTsmall, h_logTloss, h_id]

/-- A divisor `T_reg` of the common integer `T` costs at most `v_p(T)` at the prime `p`. -/
private lemma rpow_neg_add_padicValNat_le {p : ℕ} [hp : Fact p.Prime] {T_reg T : ℕ}
    (hdvd : T_reg ∣ T) (hT : T ≠ 0) (h : ℝ) :
    (p : ℝ) ^ (-(h + (padicValNat p T : ℝ))) ≤ (p : ℝ) ^ (-h) * ‖(T_reg : ℂ_[p])‖ := by
  have hp_pos : (0 : ℝ) < p := mod_cast hp.out.pos
  obtain ⟨q, rfl⟩ := hdvd
  have hT_norm : ‖((T_reg * q : ℕ) : ℂ_[p])‖ =
      (p : ℝ) ^ (-(padicValNat p (T_reg * q) : ℝ)) := by
    rw [New.norm_natCast_eq_inv_pow_padicValNat hT, Real.rpow_neg hp_pos.le, Real.rpow_natCast,
      inv_pow]
  have hq : ‖(q : ℂ_[p])‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one ℂ_[p] q
  have hle : ‖((T_reg * q : ℕ) : ℂ_[p])‖ ≤ ‖(T_reg : ℂ_[p])‖ := by
    rw [Nat.cast_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hq
  rw [neg_add, Real.rpow_add hp_pos, ← hT_norm]
  exact mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hp_pos.le _)

/-- A positive integer is the product of its prime powers, written with the ceilings of the real
valuations as in `H1LocalFormalModuleBound.commonInt`. -/
private lemma prod_primeFactors_pow_ceil_padicValNat {T : ℕ} (hT : T ≠ 0) :
    ∏ p ∈ T.primeFactors, p ^ ⌈(padicValNat p T : ℝ)⌉₊ = T := by
  calc ∏ p ∈ T.primeFactors, p ^ ⌈(padicValNat p T : ℝ)⌉₊
      = ∏ p ∈ T.primeFactors, p ^ T.factorization p :=
        Finset.prod_congr rfl fun p hp ↦ by
          rw [Nat.ceil_natCast, Nat.factorization_def T (Nat.prime_of_mem_primeFactors hp),
            Nat.padicValNat_def]
    _ = T := (Nat.prod_primeFactors_pow_factorization hT).symm

/-- **The chart data of every regime off the level primes, realised in the power-one formal
module:** at every reading `ι` whose prime is not a level prime of `D`, with
`h_val = h (ι.placeBelow F)`, the chart data of the regime of `ι.prime` (fixed support `S`,
auxiliary prime, large mid, large high, small) with the realisation predicate
`P_real := IsPowerOneRealized TM l`. These are the chart-data structures of `Cases.lean` consumed by
`New.AllPrimeSharpness.fiveRegime_formal_witness_of_charts`. (At the level primes the attainment is
unconditional: `exists_mem_powerOneMarginalImage_norm_eq_one_of_levelPrime`.) -/
def HasPowerOneCharts {D : New.Data P} (TM : ERH.ThetaModel P D.towerExp) (l : D.Φ → ℕ)
    (F : IntermediateField ℚ ℂ) [NumberField F] (h : New.FinPlace F → ℝ)
    (S : Finset ℕ) (E_S : ℕ → ℕ) (P_aux E_P : ℕ) : Prop :=
  ∀ ι : New.PrimePadicIso,
    (ι.prime : ℕ) ≠ D.levelPrime 0 → (ι.prime : ℕ) ≠ D.levelPrime 1 →
    letI : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
    let h_val : ℝ := h (ι.placeBelow F)
    let P_H1 : (Fin 12 → MvPowerSeries (D.Φ × Unit) ℂ_[ι.prime]) → Prop :=
      IsPowerOneRealized (D := D) TM l
    ((ι.prime : ℕ) ∈ S →
      Nonempty (New.AllPrimeSharpness.FixedSupportChartData D ι.prime l
        (E_S ι.prime) h_val P_H1)) ∧
    ((ι.prime : ℕ) ∉ S → (ι.prime : ℕ) = P_aux →
      Nonempty (New.AllPrimeSharpness.AuxPrimeChartData D ι.prime l E_P h_val P_H1)) ∧
    ((ι.prime : ℕ) ∉ S → (ι.prime : ℕ) ≠ P_aux →
      D.k < (ι.prime : ℕ) → (ι.prime : ℕ) ≤ D.lossFactorCount →
      Nonempty (New.AllPrimeSharpness.LargePrimeMidChartData D ι.prime l h_val P_H1)) ∧
    ((ι.prime : ℕ) ∉ S → (ι.prime : ℕ) ≠ P_aux →
      D.k < (ι.prime : ℕ) → D.lossFactorCount < (ι.prime : ℕ) →
      Nonempty (New.AllPrimeSharpness.LargePrimeHighChartData D ι.prime l h_val P_H1)) ∧
    ((ι.prime : ℕ) ∉ S → (ι.prime : ℕ) ≠ P_aux →
      3 ≤ (ι.prime : ℕ) → (ι.prime : ℕ) ≤ D.k →
      Nonempty (New.AllPrimeSharpness.SmallPrimeChartData D ι.prime l h_val P_H1))

/-- **An instance of `H1LocalFormalModuleBound` from the five-regime chart data.**
On one `TM : ERH.ThetaModel P D.towerExp`: given the exit sum `h` on the finite places of a number
field `F ⊆ ℂ` with the prime-sum average (H1.b), the fixed support `S` with exponents `E_S` and
the auxiliary prime `P_aux` with exponent `E_P` within three quarters of the allowance
`errorUnit / (m k) / logB`, and at every
reading the chart data of its regime REALISED IN THE POWER-ONE FORMAL MODULE
(`P_real := IsPowerOneRealized TM l`), the sharpness engines of `Cases.lean`
(`fiveRegime_formal_witness_of_charts`) give the local attainment (H1.a) on
`P_l = powerOneMarginalImage TM l` with `E_p = v_p(T)` for the common integer
`T = fiveRegimeCommonInt D l S E_S P_aux E_P`, whose rounding `commonInt` is `T` itself, and the
budget (H1.c) follows from `log T ≤ (cost of S and P_aux) + f m b / (2 k)` and
`f m b / k ≤ allowance / 2`. -/
def H1LocalFormalModuleBound.ofFiveRegimeCharts {D : New.Data P}
    (TM : ERH.ThetaModel P D.towerExp) {l : D.Φ → ℕ}
    (hl : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42)
    (F : IntermediateField ℚ ℂ) [NumberField F] (h : New.FinPlace F → ℝ)
    (h_nn : ∀ v : New.FinPlace F, 0 ≤ h v)
    (h_fin : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) →
      2 * ∑ p ∈ T, New.avgOverPrimesAbove F p h * Real.log (p : ℝ) ≤
        ∑ τ : D.Φ, D.primeSum (D.weight τ) τ)
    (S : Finset ℕ) (hS_prime : ∀ q ∈ S, q.Prime) (h2S : 2 ∈ S) (E_S : ℕ → ℕ)
    {P_aux : ℕ} (hP : 0 < P_aux) (E_P : ℕ)
    (h_bud : ∑ p ∈ S, (E_S p : ℝ) * Real.log (p : ℝ) + (E_P : ℝ) * Real.log (P_aux : ℝ) ≤
      3 / 4 * (D.errorUnit / (D.m * D.k) / D.logB))
    (h_charts : HasPowerOneCharts (D := D) TM l F h S E_S P_aux E_P) :
    H1LocalFormalModuleBound (D := D) TM l where
  F := F
  h := h
  errSupp := (fiveRegimeCommonInt D l S E_S P_aux E_P).primeFactors
  errSupp_prime := fun _ hp ↦ Nat.prime_of_mem_primeFactors hp
  E_p := fun p ↦ (padicValNat p (fiveRegimeCommonInt D l S E_S P_aux E_P) : ℝ)
  E_p_nonneg := fun _ ↦ Nat.cast_nonneg _
  E_p_eq_zero_of_notMem := fun p hp hmem ↦ by
    have hT := (fiveRegimeCommonInt_pos D l hS_prime E_S hP E_P).ne'
    have hndvd : ¬p ∣ fiveRegimeCommonInt D l S E_S P_aux E_P := fun hdvd ↦
      hmem (Nat.mem_primeFactors.2 ⟨hp, hdvd, hT⟩)
    simp only [Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd hndvd, Nat.cast_zero]
  attained := fun ι ↦ by
    let : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
    by_cases hpL : (ι.prime : ℕ) = D.levelPrime 0 ∨ (ι.prime : ℕ) = D.levelPrime 1
    · -- level primes: unconditional attainment with norm one
      obtain ⟨v, α, hv, h_one⟩ :=
        exists_mem_powerOneMarginalImage_norm_eq_one_of_levelPrime TM hl ι.prime hpL
      refine ⟨v, α, hv, ?_⟩
      rw [h_one]
      exact Real.rpow_le_one_of_one_le_of_nonpos (mod_cast ι.prime.prop.one_le)
        (neg_nonpos.2 (add_nonneg (h_nn _) (Nat.cast_nonneg _)))
    · push Not at hpL
      obtain ⟨h_rS, h_rP, h_rMid, h_rHi, h_rLe⟩ := h_charts ι hpL.1 hpL.2
      obtain ⟨F_all, α_f, h_inc, hα_f_sum, h_fw⟩ :=
        New.AllPrimeSharpness.fiveRegime_formal_witness_of_charts D hl S ∅ hS_prime h2S E_S
          P_aux E_P (h (ι.placeBelow F)) (IsPowerOneRealized (D := D) TM l)
          (fun hL ↦ absurd hL (Finset.notMem_empty _)) (fun _ ↦ h_rS) (fun _ ↦ h_rP)
          (fun _ ↦ h_rMid) (fun _ ↦ h_rHi) (fun _ ↦ h_rLe)
      obtain ⟨v, α', hv, h_norm⟩ := IsPowerOneRealized.exists_marginal h_inc α_f hα_f_sum
      refine ⟨v, α', hv, ?_⟩
      rw [h_norm]
      refine le_trans (rpow_neg_add_padicValNat_le ?_
        (fiveRegimeCommonInt_pos D l hS_prime E_S hP E_P).ne' _) h_fw
      unfold fiveRegimeCommonInt
      split_ifs
      · exact one_dvd _
      · exact ((dvd_mul_right _ _).mul_right _).mul_right _
      · exact ((dvd_mul_left _ _).mul_right _).mul_right _
      · exact dvd_mul_left _ _
      · exact (dvd_mul_left _ _).mul_right _
  primeSum_le := h_fin
  errorBudget_le := by
    have hT_pos := fiveRegimeCommonInt_pos D l hS_prime E_S hP E_P
    rw [prod_primeFactors_pow_ceil_padicValNat hT_pos.ne']
    have h_log := log_fiveRegimeCommonInt_le D hl hS_prime E_S hP E_P
    have h_bud1 : D.f * D.m / D.k * D.b ≤ (D.errorUnit / (D.m * D.k) / D.logB) / 2 :=
      D.le_of_hasLogBound
    have h_eq1 : (D.f : ℝ) * D.m * D.b / (2 * D.k) = D.f * D.m / D.k * D.b / 2 := by ring
    have h_logM : 0 ≤ Real.log (D.M : ℝ) := Real.log_nonneg (mod_cast NeZero.one_le)
    have h_f : 0 ≤ 6 * (D.f : ℝ) * Real.log (D.M : ℝ) := by positivity
    linarith

/-- **The consumer applied:** the native lower-witness tuple of
`exists_nativeLowerWitness_of_suppliers` for the instance
`H1LocalFormalModuleBound.ofFiveRegimeCharts`: scalar `t = T / D_β ^ 12` with
`T = fiveRegimeCommonInt D l S E_S P_aux E_P`, exit sum `h`, from the fixed-marginal finite-jet
image at `c_v = 1` and the chart data realised in the power-one module. -/
theorem exists_nativeLowerWitness_of_fiveRegimeCharts {D : New.Data P}
    (TM : ERH.ThetaModel P D.towerExp) {l : D.Φ → ℕ}
    (hl : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42)
    (hFJ : ∀ (𝔪 : New.Modulus D.E), 𝔪.ideal = .span {D.piM} →
      ∀ (p : ℕ) [Fact p.Prime] [New.PadicPlace p],
        FixedMarginalFiniteJetImageAt (D := D) TM l 𝔪 p 1)
    (F : IntermediateField ℚ ℂ) [NumberField F] (h : New.FinPlace F → ℝ)
    (h_nn : ∀ v : New.FinPlace F, 0 ≤ h v)
    (h_fin : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) →
      2 * ∑ p ∈ T, New.avgOverPrimesAbove F p h * Real.log (p : ℝ) ≤
        ∑ τ : D.Φ, D.primeSum (D.weight τ) τ)
    (S : Finset ℕ) (hS_prime : ∀ q ∈ S, q.Prime) (h2S : 2 ∈ S) (E_S : ℕ → ℕ)
    {P_aux : ℕ} (hP : 0 < P_aux) (E_P : ℕ)
    (h_bud : ∑ p ∈ S, (E_S p : ℝ) * Real.log (p : ℝ) + (E_P : ℝ) * Real.log (P_aux : ℝ) ≤
      3 / 4 * (D.errorUnit / (D.m * D.k) / D.logB))
    (h_charts : HasPowerOneCharts (D := D) TM l F h S E_S P_aux E_P) :
    ∃ (F' : IntermediateField ℚ ℂ) (_ : NumberField F') (t : ℂ)
      (a_t : (F' →ₐ[ℚ] ℂ) → ℝ) (h' : New.FinPlace F' → ℝ),
      t ≠ 0 ∧
      (∀ σ : ℂ ≃+* ℂ,
        ‖σ t‖ ≤ Real.exp (a_t (σ.toRingHom.comp F'.val.toRingHom).toRatAlgHom)) ∧
      (∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) →
        2 * New.avgOverComplexEmbs F' a_t +
            2 * ∑ p ∈ T, New.avgOverPrimesAbove F' p h' * Real.log (p : ℝ) ≤
          ∑ τ : D.Φ, D.primeSum (D.weight τ) τ + 2 * (D.errorUnit / (D.m * D.k) / D.logB)) ∧
      ∀ 𝔪 : New.Modulus D.E, 𝔪.ideal = .span {D.piM} →
        ∀ ι : New.PrimePadicIso,
          ∃ (α : D.Φ × Fin 12 × Unit →₀ ℕ) (y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing),
            (∀ τ : D.Φ, ∑ b : Fin 12, α (τ, b, ()) = l τ) ∧
            ((ι.prime : ℕ) : ℝ) ^ (-h' (ι.placeBelow F')) ≤
              ‖ι.iso
                (TM.a ^ 12 / t *
                  ((∏ τ : D.Φ, ((l τ).factorial : ℂ)) /
                    α.prod fun _ k ↦ (k.factorial : ℂ)) *
                  (∏ τ : D.Φ,
                    (New.Φ τ (star (algebraMap P.F D.E (D.piMBar : P.F))) * TM.s_upper τ) ^ l τ) *
                  New.modKernel (New.stdSpace D.E Unit) (New.stdSpace D.E (Fin 12)) 1 1 𝔪
                    (Pi.single y₀ 1) (.monomial α 1) (1, 1) 1)‖ :=
  exists_nativeLowerWitness_of_suppliers TM l hFJ
    (H1LocalFormalModuleBound.ofFiveRegimeCharts TM hl F h h_nn h_fin S hS_prime h2S E_S hP E_P
      h_bud h_charts)

/-- **The hypothesis `hH1` of the endpoint, from the chart data:**
`ERH.GeometricSuppliers.AllDataH1LocalFormalModuleBound TM` (consumed by
`ERH.lowerWitness_of_thetaModel_geometricSuppliers` in `EndpointInputs.lean`) holds when every datum
`D` and near-weight profile `l` has an exit sum with the prime-sum average, a fixed support and an
auxiliary prime within the budget, and the chart data of every regime realised in the power-one
formal module of `TM D.towerExp`. -/
theorem allDataH1LocalFormalModuleBound_of_fiveRegimeCharts (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (h_all : ∀ (D : New.Data P) (l : D.Φ → ℕ),
      (∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42) →
      ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (h : New.FinPlace F → ℝ)
        (S : Finset ℕ) (E_S : ℕ → ℕ) (P_aux E_P : ℕ),
        (∀ v : New.FinPlace F, 0 ≤ h v) ∧
        (∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) →
          2 * ∑ p ∈ T, New.avgOverPrimesAbove F p h * Real.log (p : ℝ) ≤
            ∑ τ : D.Φ, D.primeSum (D.weight τ) τ) ∧
        (∀ q ∈ S, q.Prime) ∧ 2 ∈ S ∧ 0 < P_aux ∧
        (∑ p ∈ S, (E_S p : ℝ) * Real.log (p : ℝ) + (E_P : ℝ) * Real.log (P_aux : ℝ) ≤
          3 / 4 * (D.errorUnit / (D.m * D.k) / D.logB)) ∧
        HasPowerOneCharts (D := D) (TM D.towerExp) l F h S E_S P_aux E_P) :
    AllDataH1LocalFormalModuleBound TM := by
  intro D l hl
  obtain ⟨F, _, h, S, E_S, P_aux, E_P, h_nn, h_fin, hS_prime, h2S, hP, h_bud, h_charts⟩ :=
    h_all D l hl
  exact ⟨H1LocalFormalModuleBound.ofFiveRegimeCharts (TM D.towerExp) hl F h h_nn h_fin S
    hS_prime h2S E_S hP E_P h_bud h_charts⟩

/-! ## The instances with the exit sum of the datum: `F`, `h` and the prime-sum average constructed -/

/-- **`H1LocalFormalModuleBound` with the exit sum of the datum.** The fields `F`, `h` and
`primeSum_le` are constructed: `F = galoisClosureC P.F`, `h = D.exitSum W` for an exit weight `W`
(`H1PrimeSum.lean`: the summands of `D.primeSum` before averaging, with
`D.two_mul_sum_avg_exitSum_le`). What remains an input is the exit weight, the chart data of every
regime realised in the power-one formal module with the exit bound against `D.exitSum W`, and the
budget of the fixed support and the auxiliary prime. -/
def H1LocalFormalModuleBound.ofFiveRegimeChartsExitSum {D : New.Data P}
    (TM : ERH.ThetaModel P D.towerExp) {l : D.Φ → ℕ}
    (hl : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42)
    {W : ℕ → ℕ → New.FinPlace (NumberField.maximalRealSubfield (New.galoisClosureC P.F)) → ℝ}
    (hW : New.Data.IsExitWeight P W)
    (S : Finset ℕ) (hS_prime : ∀ q ∈ S, q.Prime) (h2S : 2 ∈ S) (E_S : ℕ → ℕ)
    {P_aux : ℕ} (hP : 0 < P_aux) (E_P : ℕ)
    (h_bud : ∑ p ∈ S, (E_S p : ℝ) * Real.log (p : ℝ) + (E_P : ℝ) * Real.log (P_aux : ℝ) ≤
      3 / 4 * (D.errorUnit / (D.m * D.k) / D.logB))
    (h_charts : HasPowerOneCharts (D := D) TM l (New.galoisClosureC P.F) (D.exitSum W)
      S E_S P_aux E_P) :
    H1LocalFormalModuleBound (D := D) TM l :=
  H1LocalFormalModuleBound.ofFiveRegimeCharts TM hl (New.galoisClosureC P.F) (D.exitSum W)
    (D.exitSum_nonneg hW) (D.two_mul_sum_avg_exitSum_le hW) S hS_prime h2S E_S hP E_P h_bud
    h_charts

/-- **The hypothesis `hH1` of the endpoint with the exit sum of the datum:** only the exit weight,
the fixed support, the auxiliary prime, their budget and the chart data remain to be supplied for
every datum and near-weight profile. -/
theorem allDataH1LocalFormalModuleBound_of_exitSumCharts (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    {W : ℕ → ℕ → New.FinPlace (NumberField.maximalRealSubfield (New.galoisClosureC P.F)) → ℝ}
    (hW : New.Data.IsExitWeight P W)
    (h_all : ∀ (D : New.Data P) (l : D.Φ → ℕ),
      (∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42) →
      ∃ (S : Finset ℕ) (E_S : ℕ → ℕ) (P_aux E_P : ℕ),
        (∀ q ∈ S, q.Prime) ∧ 2 ∈ S ∧ 0 < P_aux ∧
        (∑ p ∈ S, (E_S p : ℝ) * Real.log (p : ℝ) + (E_P : ℝ) * Real.log (P_aux : ℝ) ≤
          3 / 4 * (D.errorUnit / (D.m * D.k) / D.logB)) ∧
        HasPowerOneCharts (D := D) (TM D.towerExp) l (New.galoisClosureC P.F) (D.exitSum W)
          S E_S P_aux E_P) :
    AllDataH1LocalFormalModuleBound TM := by
  intro D l hl
  obtain ⟨S, E_S, P_aux, E_P, hS_prime, h2S, hP, h_bud, h_charts⟩ := h_all D l hl
  exact ⟨H1LocalFormalModuleBound.ofFiveRegimeChartsExitSum (TM D.towerExp) hl hW S
    hS_prime h2S E_S hP E_P h_bud h_charts⟩

/-- **`H1FormalModuleAttainment` with the exit sum of the datum.** The fields `F`, `h_exit`,
`h_exit_nn` and `h_exit_avg` are constructed (`D.exitSum W`, `D.exitSum_nonneg`,
`D.two_mul_sum_avg_exitSum_le`) and the envelope is `h1ErrorEnvelope`
(`H1FormalModuleAttainment.of_h1ErrorEnvelope`); what remains an input is the exit weight, the
fixed bad support and the local attainment off the level primes. -/
def H1FormalModuleAttainment.ofExitSum {D : New.Data P}
    (TM : ERH.ThetaModel P D.towerExp) {l : D.Φ → ℕ}
    (hl : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42)
    {W : ℕ → ℕ → New.FinPlace (NumberField.maximalRealSubfield (New.galoisClosureC P.F)) → ℝ}
    (hW : New.Data.IsExitWeight P W)
    (S_bad : Finset ℕ) (hS_prime : ∀ p ∈ S_bad, p.Prime)
    (hS_bd : ∑ p ∈ S_bad, Real.log (p : ℝ) + (S_bad.card : ℝ) ≤ P.constantBound)
    (attained_offLevel : ∀ ι : New.PrimePadicIso,
      (ι.prime : ℕ) ≠ D.levelPrime 0 → (ι.prime : ℕ) ≠ D.levelPrime 1 →
      letI : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
      ∃ (v : MarginalIdx D.Φ l → ℂ_[ι.prime]) (α : MarginalIdx D.Φ l),
        v ∈ powerOneMarginalImage (D := D) TM l ∧
        ((ι.prime : ℕ) : ℝ) ^ (-(D.exitSum W (ι.placeBelow (New.galoisClosureC P.F)) +
          h1ErrorEnvelope D S_bad l ι.prime)) ≤ ‖v α‖) :
    H1FormalModuleAttainment (D := D) TM l :=
  H1FormalModuleAttainment.of_h1ErrorEnvelope TM hl (New.galoisClosureC P.F) (D.exitSum W)
    (D.exitSum_nonneg hW) (D.two_mul_sum_avg_exitSum_le hW) S_bad hS_prime hS_bd
    attained_offLevel

/-- **`H1LocalFormalModuleBound` with the exit sum of the datum and the envelope `h1ErrorEnvelope`**
(`H1LocalFormalModuleBound.of_h1ErrorEnvelope_offLevel` with `F = galoisClosureC P.F`,
`h_exit = D.exitSum W`): the fields `F`, `h`, `primeSum_le` are constructed here, the level primes,
the envelope and its budget there; what remains an input is the exit weight, the fixed bad support
and the local attainment off the level primes. -/
def H1LocalFormalModuleBound.ofExitSum_offLevel {D : New.Data P}
    (TM : ERH.ThetaModel P D.towerExp) {l : D.Φ → ℕ}
    (hl : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42)
    {W : ℕ → ℕ → New.FinPlace (NumberField.maximalRealSubfield (New.galoisClosureC P.F)) → ℝ}
    (hW : New.Data.IsExitWeight P W)
    (S_bad : Finset ℕ) (hS_prime : ∀ p ∈ S_bad, p.Prime)
    (hS_bd : ∑ p ∈ S_bad, Real.log (p : ℝ) + (S_bad.card : ℝ) ≤ P.constantBound)
    (attained_offLevel : ∀ ι : New.PrimePadicIso,
      (ι.prime : ℕ) ≠ D.levelPrime 0 → (ι.prime : ℕ) ≠ D.levelPrime 1 →
      letI : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
      ∃ (v : MarginalIdx D.Φ l → ℂ_[ι.prime]) (α : MarginalIdx D.Φ l),
        v ∈ powerOneMarginalImage (D := D) TM l ∧
        ((ι.prime : ℕ) : ℝ) ^ (-(D.exitSum W (ι.placeBelow (New.galoisClosureC P.F)) +
          h1ErrorEnvelope D S_bad l ι.prime)) ≤ ‖v α‖) :
    H1LocalFormalModuleBound (D := D) TM l :=
  H1LocalFormalModuleBound.of_h1ErrorEnvelope_offLevel TM hl (New.galoisClosureC P.F)
    (D.exitSum W) (D.exitSum_nonneg hW) (D.two_mul_sum_avg_exitSum_le hW) S_bad hS_prime hS_bd
    attained_offLevel

/-! ## The fixed support and the auxiliary prime with the exponents of the envelope: budget proved -/

/-- **The budget of a fixed bad support with the exponents `⌈h1ErrorEnvelope⌉`:**
`∑ p ∈ S_bad, ⌈h1ErrorEnvelope D S_bad l p⌉₊ * log p` is at most three quarters of the allowance
`errorUnit / (m k) / logB` (the eq. (15) sum `h1ErrorEnvelope_sum_le`, the rounding `∑ log p ≤
constantBound`, and the growth of the datum). -/
lemma sum_ceil_h1ErrorEnvelope_mul_log_le (D : New.Data P) {S_bad : Finset ℕ}
    (hS_prime : ∀ p ∈ S_bad, p.Prime)
    (hS_bd : ∑ p ∈ S_bad, Real.log (p : ℝ) + (S_bad.card : ℝ) ≤ P.constantBound) {l : D.Φ → ℕ}
    (hl : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42) :
    ∑ p ∈ S_bad, (⌈h1ErrorEnvelope D S_bad l p⌉₊ : ℝ) * Real.log (p : ℝ) ≤
      3 / 4 * (D.errorUnit / (D.m * D.k) / D.logB) := by
  have h_log_nn : ∀ p ∈ S_bad, 0 ≤ Real.log (p : ℝ) := fun p hp ↦
    Real.log_nonneg (mod_cast (hS_prime p hp).one_le)
  have h_card_nn : (0 : ℝ) ≤ S_bad.card := Nat.cast_nonneg _
  have h_sumlog_nn : 0 ≤ ∑ p ∈ S_bad, Real.log (p : ℝ) := Finset.sum_nonneg h_log_nn
  -- rounding, once per prime of the support
  have h_round : ∑ p ∈ S_bad, (⌈h1ErrorEnvelope D S_bad l p⌉₊ : ℝ) * Real.log (p : ℝ) ≤
      ∑ p ∈ S_bad, h1ErrorEnvelope D S_bad l p * Real.log (p : ℝ) +
        ∑ p ∈ S_bad, Real.log (p : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hceil : (⌈h1ErrorEnvelope D S_bad l p⌉₊ : ℝ) ≤ h1ErrorEnvelope D S_bad l p + 1 :=
      (Nat.ceil_lt_add_one (h1ErrorEnvelope_nonneg D hS_prime l p)).le
    calc (⌈h1ErrorEnvelope D S_bad l p⌉₊ : ℝ) * Real.log (p : ℝ)
        ≤ (h1ErrorEnvelope D S_bad l p + 1) * Real.log (p : ℝ) :=
          mul_le_mul_of_nonneg_right hceil (h_log_nn p hp)
      _ = h1ErrorEnvelope D S_bad l p * Real.log (p : ℝ) + Real.log (p : ℝ) := by ring
  -- the support is part of the full error support of eq. (15)
  have h_sub : ∑ p ∈ S_bad, h1ErrorEnvelope D S_bad l p * Real.log (p : ℝ) ≤
      ∑ p ∈ S_bad ∪ (Finset.Icc 2 (2 * D.natB)).filter Nat.Prime,
        h1ErrorEnvelope D S_bad l p * Real.log (p : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun p hp _ ↦ by
      have hp_prime : p.Prime := by
        rcases Finset.mem_union.1 hp with h1 | h2
        · exact hS_prime p h1
        · exact (Finset.mem_filter.1 h2).2
      exact mul_nonneg (h1ErrorEnvelope_nonneg D hS_prime l p)
        (Real.log_nonneg (mod_cast hp_prime.one_le))
  have h15 := h1ErrorEnvelope_sum_le D hS_prime hl
  -- growth of the datum
  have h_logB_ge : (1 : ℝ) ≤ D.logB := D.le_of_hasLogBound
  have h_log2b : Real.log (2 * D.b) ≤ 2 * D.logB := by
    rw [New.Data.b, Real.log_mul two_ne_zero (Real.exp_pos D.logB).ne', Real.log_exp]
    have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have h_q1 : (D.f : ℝ) * D.b / D.k * D.logB ≤
      D.errorUnit / (D.m * D.k) / D.logB / 1000 := D.le_of_hasLogBound
  have h_q2 : P.constantBound * (D.f : ℝ) * D.k * D.x ^ 42 * D.logB ≤
      D.errorUnit / (D.m * D.k) / D.logB / 2000 := D.le_of_hasLogBound
  have h_q3 : P.constantBound * (D.f : ℝ) * D.k * D.offWeight * D.logB ≤
      D.errorUnit / (D.m * D.k) / D.logB / 2000 := D.le_of_hasLogBound
  have h_q4 : P.constantBound ≤ D.errorUnit / (D.m * D.k) / D.logB / 100 := D.le_of_hasLogBound
  have h_fbk_nn : 0 ≤ (D.f : ℝ) * (D.b / D.k) := by positivity
  have h_fk_nn : 0 ≤ (D.f : ℝ) * D.k * (D.x ^ 42 + D.offWeight) := by positivity
  have h_cb_ge : (1 : ℝ) ≤ P.constantBound := by
    linarith [(New.Data.le_constantBound (P := P)).1]
  have h1 : 100 * (D.f : ℝ) * (D.b / D.k) * Real.log (2 * D.b) ≤
      200 * ((D.f : ℝ) * D.b / D.k * D.logB) := by
    have h_m : 100 * (D.f : ℝ) * (D.b / D.k) * Real.log (2 * D.b) ≤
        100 * (D.f : ℝ) * (D.b / D.k) * (2 * D.logB) := by
      rw [mul_assoc (100 : ℝ)]
      exact mul_le_mul_of_nonneg_left h_log2b (by positivity)
    linarith [show 100 * (D.f : ℝ) * (D.b / D.k) * (2 * D.logB) =
      200 * ((D.f : ℝ) * D.b / D.k * D.logB) by ring]
  have h2 : 100 * (1 + ∑ p ∈ S_bad, Real.log (p : ℝ) + (S_bad.card : ℝ)) * (D.f : ℝ) * D.k *
      (D.x ^ 42 + D.offWeight) * Real.log (2 * D.b) ≤
      400 * (P.constantBound * (D.f : ℝ) * D.k * D.x ^ 42 * D.logB) +
        400 * (P.constantBound * (D.f : ℝ) * D.k * D.offWeight * D.logB) := by
    have h_step1 : 100 * (1 + ∑ p ∈ S_bad, Real.log (p : ℝ) + (S_bad.card : ℝ)) * (D.f : ℝ) *
          D.k * (D.x ^ 42 + D.offWeight) * Real.log (2 * D.b) ≤
        100 * (2 * P.constantBound) * (D.f : ℝ) * D.k * (D.x ^ 42 + D.offWeight) *
          Real.log (2 * D.b) := by
      have h_mul1 : 100 * (1 + ∑ p ∈ S_bad, Real.log (p : ℝ) + (S_bad.card : ℝ)) ≤
          100 * (2 * P.constantBound) := by linarith
      have h_log2b_nn : 0 ≤ Real.log (2 * D.b) := by
        have hb1 : (1 : ℝ) ≤ D.b := by
          rw [New.Data.b]; exact Real.one_le_exp (by linarith)
        exact Real.log_nonneg (by linarith)
      have h_rhs_nn : 0 ≤ (D.f : ℝ) * D.k * (D.x ^ 42 + D.offWeight) * Real.log (2 * D.b) :=
        mul_nonneg h_fk_nn h_log2b_nn
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h_mul1 h_rhs_nn
    have h_step2 : 100 * (2 * P.constantBound) * (D.f : ℝ) * D.k *
          (D.x ^ 42 + D.offWeight) * Real.log (2 * D.b) ≤
        100 * (2 * P.constantBound) * (D.f : ℝ) * D.k * (D.x ^ 42 + D.offWeight) *
          (2 * D.logB) :=
      mul_le_mul_of_nonneg_left h_log2b (by positivity)
    have h_eq : 100 * (2 * P.constantBound) * (D.f : ℝ) * D.k * (D.x ^ 42 + D.offWeight) *
          (2 * D.logB) =
        400 * (P.constantBound * (D.f : ℝ) * D.k * D.x ^ 42 * D.logB) +
          400 * (P.constantBound * (D.f : ℝ) * D.k * D.offWeight * D.logB) := by ring
    linarith
  have h3 : ∑ p ∈ S_bad, Real.log (p : ℝ) ≤ P.constantBound := by linarith
  linarith

/-- **`H1LocalFormalModuleBound` from the chart data with the exponents of the envelope.**
The fixed support `S` and the auxiliary prime `P_aux ∉ S` carry the exponents
`⌈h1ErrorEnvelope D (insert P_aux S) l p⌉₊`; their budget is proved
(`sum_ceil_h1ErrorEnvelope_mul_log_le`), the exit sum is that of the datum, the level primes are
unconditional. What remains an input: the exit weight, the bound `∑ log p + card ≤ constantBound`
of the bad support, and the chart data off the level primes. -/
def H1LocalFormalModuleBound.ofEnvelopeCharts {D : New.Data P}
    (TM : ERH.ThetaModel P D.towerExp) {l : D.Φ → ℕ}
    (hl : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42)
    {W : ℕ → ℕ → New.FinPlace (NumberField.maximalRealSubfield (New.galoisClosureC P.F)) → ℝ}
    (hW : New.Data.IsExitWeight P W)
    (S : Finset ℕ) (hS_prime : ∀ q ∈ S, q.Prime) (h2S : 2 ∈ S)
    {P_aux : ℕ} (hP : P_aux.Prime) (hPS : P_aux ∉ S)
    (hS_bd : ∑ p ∈ insert P_aux S, Real.log (p : ℝ) + ((insert P_aux S).card : ℝ) ≤
      P.constantBound)
    (h_charts : HasPowerOneCharts (D := D) TM l (New.galoisClosureC P.F) (D.exitSum W) S
      (fun p ↦ ⌈h1ErrorEnvelope D (insert P_aux S) l p⌉₊) P_aux
      ⌈h1ErrorEnvelope D (insert P_aux S) l P_aux⌉₊) :
    H1LocalFormalModuleBound (D := D) TM l :=
  H1LocalFormalModuleBound.ofFiveRegimeChartsExitSum TM hl hW S hS_prime h2S _ hP.pos _
    (by
      have h_prime : ∀ p ∈ insert P_aux S, p.Prime := fun p hp ↦ by
        rcases Finset.mem_insert.1 hp with rfl | h
        · exact hP
        · exact hS_prime p h
      have h := sum_ceil_h1ErrorEnvelope_mul_log_le D h_prime hS_bd hl
      rw [Finset.sum_insert hPS] at h
      linarith)
    h_charts

/-- **The hypothesis `hH1` of the endpoint, with every arithmetic field constructed.**
`AllDataH1LocalFormalModuleBound TM` holds for an exit weight `W` as soon as every datum `D` and
near-weight profile `l` has a fixed support `S ∋ 2` and an auxiliary prime `P_aux ∉ S` with
`∑ log p + card ≤ constantBound` and the chart data off the level primes, realised in the power-one
formal module of `TM D.towerExp`, with the exit bound against `D.exitSum W` and the exponents
`⌈h1ErrorEnvelope⌉` at `S` and `P_aux`. Constructed here or by Team C: the field `F`, the exit sum
and its prime-sum average, the error support and envelope with its budget, the level primes. -/
theorem allDataH1LocalFormalModuleBound_of_envelopeCharts (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    {W : ℕ → ℕ → New.FinPlace (NumberField.maximalRealSubfield (New.galoisClosureC P.F)) → ℝ}
    (hW : New.Data.IsExitWeight P W)
    (h_all : ∀ (D : New.Data P) (l : D.Φ → ℕ),
      (∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42) →
      ∃ (S : Finset ℕ) (P_aux : ℕ),
        (∀ q ∈ S, q.Prime) ∧ 2 ∈ S ∧ P_aux.Prime ∧ P_aux ∉ S ∧
        (∑ p ∈ insert P_aux S, Real.log (p : ℝ) + ((insert P_aux S).card : ℝ) ≤
          P.constantBound) ∧
        HasPowerOneCharts (D := D) (TM D.towerExp) l (New.galoisClosureC P.F) (D.exitSum W) S
          (fun p ↦ ⌈h1ErrorEnvelope D (insert P_aux S) l p⌉₊) P_aux
          ⌈h1ErrorEnvelope D (insert P_aux S) l P_aux⌉₊) :
    AllDataH1LocalFormalModuleBound TM := by
  intro D l hl
  obtain ⟨S, P_aux, hS_prime, h2S, hP, hPS, hS_bd, h_charts⟩ := h_all D l hl
  exact ⟨H1LocalFormalModuleBound.ofEnvelopeCharts (TM D.towerExp) hl hW S hS_prime h2S hP hPS
    hS_bd h_charts⟩

/-- **`H1LocalFormalModuleBound` with the unconditional all-prime exit fraction `P.exitFraction`**
(`New.Data.isExitWeight_exitFraction`), removing the external exit-weight hypothesis `W` / `hW`
at every prime including `p ∣ discr kBase`. -/
def H1LocalFormalModuleBound.ofEnvelopeChartsExitFraction {D : New.Data P}
    (TM : ERH.ThetaModel P D.towerExp) {l : D.Φ → ℕ}
    (hl : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42)
    (S : Finset ℕ) (hS_prime : ∀ q ∈ S, q.Prime) (h2S : 2 ∈ S)
    {P_aux : ℕ} (hP : P_aux.Prime) (hPS : P_aux ∉ S)
    (hS_bd : ∑ p ∈ insert P_aux S, Real.log (p : ℝ) + ((insert P_aux S).card : ℝ) ≤
      P.constantBound)
    (h_charts : HasPowerOneCharts (D := D) TM l (New.galoisClosureC P.F)
      (D.exitSum P.exitFraction) S
      (fun p ↦ ⌈h1ErrorEnvelope D (insert P_aux S) l p⌉₊) P_aux
      ⌈h1ErrorEnvelope D (insert P_aux S) l P_aux⌉₊) :
    H1LocalFormalModuleBound (D := D) TM l :=
  H1LocalFormalModuleBound.ofEnvelopeCharts TM hl (New.Data.isExitWeight_exitFraction P)
    S hS_prime h2S hP hPS hS_bd h_charts

/-- **`AllDataH1LocalFormalModuleBound TM` with the unconditional all-prime exit fraction
`P.exitFraction`:** every arithmetic field (the field `galoisClosureC P.F`, the exit weight
`P.exitFraction` at all primes including `p ∣ discr kBase`, the exit sum and its prime-sum
average, the error envelope and its budget, and the level primes) is now constructed. -/
theorem allDataH1LocalFormalModuleBound_of_envelopeChartsExitFraction
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (h_all : ∀ (D : New.Data P) (l : D.Φ → ℕ),
      (∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42) →
      ∃ (S : Finset ℕ) (P_aux : ℕ),
        (∀ q ∈ S, q.Prime) ∧ 2 ∈ S ∧ P_aux.Prime ∧ P_aux ∉ S ∧
        (∑ p ∈ insert P_aux S, Real.log (p : ℝ) + ((insert P_aux S).card : ℝ) ≤
          P.constantBound) ∧
        HasPowerOneCharts (D := D) (TM D.towerExp) l (New.galoisClosureC P.F)
          (D.exitSum P.exitFraction) S
          (fun p ↦ ⌈h1ErrorEnvelope D (insert P_aux S) l p⌉₊) P_aux
          ⌈h1ErrorEnvelope D (insert P_aux S) l P_aux⌉₊) :
    AllDataH1LocalFormalModuleBound TM :=
  allDataH1LocalFormalModuleBound_of_envelopeCharts TM (New.Data.isExitWeight_exitFraction P) h_all

/-! ## Multi-cycle `SmallPrimeChartData` constructor wired into `HasPowerOneCharts` & H.1 -/

private lemma smallPrime_of_actual {D : New.Data P}
    (TM : ERH.ThetaModel P D.towerExp) (l : D.Φ → ℕ)
    (ι : New.PrimePadicIso) [New.PadicPlace ι.prime]
    (hι : (New.ιₚ : ℂ →+* ℂ_[ι.prime]) = New.complexToCp ι.iso)
    {hcop : (ι.prime : ℕ).Coprime (P.q₁ D.towerExp)} {hp_d : (ι.prime : ℕ) ≠ P.d}
    (hC : Nonempty (ActualSmallPrimeChart D TM ι.prime l hcop hp_d)) :
    Nonempty (New.AllPrimeSharpness.SmallPrimeChartData D ι.prime l
      (D.exitSum P.exitFraction (ι.placeBelow (New.galoisClosureC P.F)))
      (IsPowerOneRealized (D := D) TM l)) :=
  ActualSmallPrimeChart.nonempty_smallPrimeChartData_of_iso hι hC
    (IsPowerOneRealized (D := D) TM l)
    (prod_rename_oneCopySeries_mem_powerOneFormalModule TM l)

/-- **Constructor of `HasPowerOneCharts` discharging `SmallPrimeChartData` at the actual chart:**
replaces the 5th conjunct `Nonempty (SmallPrimeChartData ...)` by the multi-cycle Frobenius-orbit
chart `ActualSmallPrimeChart D TM ι.prime l hcop hp_d` (`SmallPrimeChartConstructor.lean`),
discharging every arithmetic, Frobenius-orbit, radius-recurrence, loss-budget (`Bf.loss = D.f`),
exit-sum (`hS_le` with equality against `D.exitSum P.exitFraction`), unit-series (`F₀`), and
power-one-realization (`IsPowerOneRealized`) field unconditionally. -/
theorem HasPowerOneCharts.ofActualSmallPrime {D : New.Data P}
    (TM : ERH.ThetaModel P D.towerExp) (l : D.Φ → ℕ)
    (S : Finset ℕ) (E_S : ℕ → ℕ) (P_aux E_P : ℕ)
    (h_other : ∀ ι : New.PrimePadicIso,
      (ι.prime : ℕ) ≠ D.levelPrime 0 → (ι.prime : ℕ) ≠ D.levelPrime 1 →
      letI : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
      let h_val : ℝ := D.exitSum P.exitFraction (ι.placeBelow (New.galoisClosureC P.F))
      let P_H1 : (Fin 12 → MvPowerSeries (D.Φ × Unit) ℂ_[ι.prime]) → Prop :=
        IsPowerOneRealized (D := D) TM l
      ((ι.prime : ℕ) ∈ S →
        Nonempty (New.AllPrimeSharpness.FixedSupportChartData D ι.prime l
          (E_S ι.prime) h_val P_H1)) ∧
      ((ι.prime : ℕ) ∉ S → (ι.prime : ℕ) = P_aux →
        Nonempty (New.AllPrimeSharpness.AuxPrimeChartData D ι.prime l E_P h_val P_H1)) ∧
      ((ι.prime : ℕ) ∉ S → (ι.prime : ℕ) ≠ P_aux →
        D.k < (ι.prime : ℕ) → (ι.prime : ℕ) ≤ D.lossFactorCount →
        Nonempty (New.AllPrimeSharpness.LargePrimeMidChartData D ι.prime l h_val P_H1)) ∧
      ((ι.prime : ℕ) ∉ S → (ι.prime : ℕ) ≠ P_aux →
        D.k < (ι.prime : ℕ) → D.lossFactorCount < (ι.prime : ℕ) →
        Nonempty (New.AllPrimeSharpness.LargePrimeHighChartData D ι.prime l h_val P_H1)))
    (h_small : ∀ (ι : New.PrimePadicIso) [New.PadicPlace ι.prime],
      (New.ιₚ : ℂ →+* ℂ_[ι.prime]) = New.complexToCp ι.iso →
      (ι.prime : ℕ) ≠ D.levelPrime 0 → (ι.prime : ℕ) ≠ D.levelPrime 1 →
      (ι.prime : ℕ) ∉ S → (ι.prime : ℕ) ≠ P_aux →
      3 ≤ (ι.prime : ℕ) → (ι.prime : ℕ) ≤ D.k →
      ∃ (hcop : (ι.prime : ℕ).Coprime (P.q₁ D.towerExp)) (hp_d : (ι.prime : ℕ) ≠ P.d),
        Nonempty (ActualSmallPrimeChart D TM ι.prime l hcop hp_d)) :
    HasPowerOneCharts (D := D) TM l (New.galoisClosureC P.F) (D.exitSum P.exitFraction)
      S E_S P_aux E_P := by
  intro ι h0 h1
  obtain ⟨hS, hP, hMid, hHi⟩ := h_other ι h0 h1
  refine ⟨hS, hP, hMid, hHi, fun hnotS hneP h3 hle ↦ ?_⟩
  let : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
  obtain ⟨hcop, hp_d, hC⟩ := h_small ι rfl h0 h1 hnotS hneP h3 hle
  exact smallPrime_of_actual TM l ι rfl hC

/-- **`AllDataH1LocalFormalModuleBound TM` consuming `ActualSmallPrimeChart`:**
every arithmetic field (`galoisClosureC P.F`, `P.exitFraction`, `D.exitSum`, `h1ErrorEnvelope`
budget, level primes) AND the entire multi-cycle small-prime `SmallPrimeChartData` construction
(`ActualSmallPrimeChart.toSmallPrimeChartData_of_iso`) are discharged on `Main.lean`'s closure. -/
theorem allDataH1LocalFormalModuleBound_of_actualSmallPrimeCharts
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (h_all : ∀ (D : New.Data P) (l : D.Φ → ℕ),
      (∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42) →
      ∃ (S : Finset ℕ) (P_aux : ℕ),
        (∀ q ∈ S, q.Prime) ∧ 2 ∈ S ∧ P_aux.Prime ∧ P_aux ∉ S ∧
        (∑ p ∈ insert P_aux S, Real.log (p : ℝ) + ((insert P_aux S).card : ℝ) ≤
          P.constantBound) ∧
        (∀ ι : New.PrimePadicIso,
          (ι.prime : ℕ) ≠ D.levelPrime 0 → (ι.prime : ℕ) ≠ D.levelPrime 1 →
          letI : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
          let h_val : ℝ := D.exitSum P.exitFraction (ι.placeBelow (New.galoisClosureC P.F))
          let P_H1 : (Fin 12 → MvPowerSeries (D.Φ × Unit) ℂ_[ι.prime]) → Prop :=
            IsPowerOneRealized (D := D) (TM D.towerExp) l
          ((ι.prime : ℕ) ∈ S →
            Nonempty (New.AllPrimeSharpness.FixedSupportChartData D ι.prime l
              ⌈h1ErrorEnvelope D (insert P_aux S) l ι.prime⌉₊ h_val P_H1)) ∧
          ((ι.prime : ℕ) ∉ S → (ι.prime : ℕ) = P_aux →
            Nonempty (New.AllPrimeSharpness.AuxPrimeChartData D ι.prime l
              ⌈h1ErrorEnvelope D (insert P_aux S) l P_aux⌉₊ h_val P_H1)) ∧
          ((ι.prime : ℕ) ∉ S → (ι.prime : ℕ) ≠ P_aux →
            D.k < (ι.prime : ℕ) → (ι.prime : ℕ) ≤ D.lossFactorCount →
            Nonempty (New.AllPrimeSharpness.LargePrimeMidChartData D ι.prime l h_val P_H1)) ∧
          ((ι.prime : ℕ) ∉ S → (ι.prime : ℕ) ≠ P_aux →
            D.k < (ι.prime : ℕ) → D.lossFactorCount < (ι.prime : ℕ) →
            Nonempty (New.AllPrimeSharpness.LargePrimeHighChartData D ι.prime l h_val P_H1))) ∧
        (∀ (ι : New.PrimePadicIso) [New.PadicPlace ι.prime],
          (New.ιₚ : ℂ →+* ℂ_[ι.prime]) = New.complexToCp ι.iso →
          (ι.prime : ℕ) ≠ D.levelPrime 0 → (ι.prime : ℕ) ≠ D.levelPrime 1 →
          (ι.prime : ℕ) ∉ S → (ι.prime : ℕ) ≠ P_aux →
          3 ≤ (ι.prime : ℕ) → (ι.prime : ℕ) ≤ D.k →
          ∃ (hcop : (ι.prime : ℕ).Coprime (P.q₁ D.towerExp)) (hp_d : (ι.prime : ℕ) ≠ P.d),
            Nonempty (ActualSmallPrimeChart D (TM D.towerExp) ι.prime l hcop hp_d))) :
    AllDataH1LocalFormalModuleBound TM := by
  refine allDataH1LocalFormalModuleBound_of_envelopeChartsExitFraction TM fun D l hl ↦ ?_
  obtain ⟨S, P_aux, hS_pr, h2S, hP_pr, hPS, hS_bd, h_other, h_small⟩ := h_all D l hl
  exact ⟨S, P_aux, hS_pr, h2S, hP_pr, hPS, hS_bd,
    HasPowerOneCharts.ofActualSmallPrime (TM D.towerExp) l S
      (fun p ↦ ⌈h1ErrorEnvelope D (insert P_aux S) l p⌉₊) P_aux
      ⌈h1ErrorEnvelope D (insert P_aux S) l P_aux⌉₊ h_other h_small⟩

/-- **`AllDataH1LocalFormalModuleBound TM` on the canonical bad-prime support `(P.q₀.primeFactors, P.d)`
(unconditionally closing `C/END-27` AND small-prime coprimality `hcop`/`hp_d`):**
instantiates `S := P.q₀.primeFactors` and `P_aux := P.d` unconditionally for every totally real
number field `kBase` and every `P : Parameters kBase` via
`New.Parameters.sum_log_add_card_insert_d_q₀_primeFactors_le_constantBound`, discharging the
entire existential support & budget (`C/END-27`), `hcop : p.Coprime (P.q₁ D.towerExp)`, and
`hp_d : p ≠ P.d` automatically. -/
theorem allDataH1LocalFormalModuleBound_of_canonicalCharts
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (h_all : ∀ (D : New.Data P) (l : D.Φ → ℕ),
      (∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42) →
      (∀ ι : New.PrimePadicIso,
        (ι.prime : ℕ) ≠ D.levelPrime 0 → (ι.prime : ℕ) ≠ D.levelPrime 1 →
        letI : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
        let S : Finset ℕ := P.q₀.primeFactors
        let h_val : ℝ := D.exitSum P.exitFraction (ι.placeBelow (New.galoisClosureC P.F))
        let P_H1 : (Fin 12 → MvPowerSeries (D.Φ × Unit) ℂ_[ι.prime]) → Prop :=
          IsPowerOneRealized (D := D) (TM D.towerExp) l
        ((ι.prime : ℕ) ∈ S →
          Nonempty (New.AllPrimeSharpness.FixedSupportChartData D ι.prime l
            ⌈h1ErrorEnvelope D (insert P.d S) l ι.prime⌉₊ h_val P_H1)) ∧
        ((ι.prime : ℕ) = P.d →
          Nonempty (New.AllPrimeSharpness.AuxPrimeChartData D ι.prime l
            ⌈h1ErrorEnvelope D (insert P.d S) l P.d⌉₊ h_val P_H1)) ∧
        ((ι.prime : ℕ) ∉ S → (ι.prime : ℕ) ≠ P.d →
          D.k < (ι.prime : ℕ) → (ι.prime : ℕ) ≤ D.lossFactorCount →
          Nonempty (New.AllPrimeSharpness.LargePrimeMidChartData D ι.prime l h_val P_H1)) ∧
        ((ι.prime : ℕ) ∉ S → (ι.prime : ℕ) ≠ P.d →
          D.k < (ι.prime : ℕ) → D.lossFactorCount < (ι.prime : ℕ) →
          Nonempty (New.AllPrimeSharpness.LargePrimeHighChartData D ι.prime l h_val P_H1))) ∧
      (∀ (ι : New.PrimePadicIso) [New.PadicPlace ι.prime],
        (New.ιₚ : ℂ →+* ℂ_[ι.prime]) = New.complexToCp ι.iso →
        (ι.prime : ℕ) ≠ D.levelPrime 0 → (ι.prime : ℕ) ≠ D.levelPrime 1 →
        (hnotS : (ι.prime : ℕ) ∉ P.q₀.primeFactors) → (hp_d : (ι.prime : ℕ) ≠ P.d) →
        3 ≤ (ι.prime : ℕ) → (ι.prime : ℕ) ≤ D.k →
        Nonempty (ActualSmallPrimeChart D (TM D.towerExp) ι.prime l
          (P.coprime_q₁_of_notMem_q₀_primeFactors ι.prime.prop hnotS) hp_d))) :
    AllDataH1LocalFormalModuleBound TM := by
  refine allDataH1LocalFormalModuleBound_of_actualSmallPrimeCharts TM fun D l hl ↦ ?_
  obtain ⟨h_other, h_small⟩ := h_all D l hl
  refine ⟨P.q₀.primeFactors, P.d, fun q hq ↦ Nat.prime_of_mem_primeFactors hq,
    P.two_mem_q₀_primeFactors, P.d_prime, P.d_notMem_q₀_primeFactors,
    P.sum_log_add_card_insert_d_q₀_primeFactors_le_constantBound, fun ι h0 h1 ↦ ?_,
    fun ι _ hι h0 h1 hnotS hp_d h3 hle ↦
      ⟨P.coprime_q₁_of_notMem_q₀_primeFactors ι.prime.prop hnotS, hp_d,
        h_small ι hι h0 h1 hnotS hp_d h3 hle⟩⟩
  obtain ⟨hS, hP, hMid, hHi⟩ := h_other ι h0 h1
  exact ⟨hS, fun _ hEq ↦ hP hEq, hMid, hHi⟩

end ERH.GeometricSuppliers

end
