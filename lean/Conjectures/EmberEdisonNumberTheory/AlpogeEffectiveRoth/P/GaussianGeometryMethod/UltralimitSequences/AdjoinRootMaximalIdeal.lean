module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.ZeroSmulLast

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits.ProbabilityTheoryMeasurableIdTheory
open UltrafilterFilterAtTopUniformOnData

variable {R : UltrafilterFilterAtTopUniformOnData} {τ : Type} [Fintype τ]

theorem belowInProof_2 {Y : submoduleProjectiveVarieties} {N N' : ℕ → ℝ} (h : R.BelowInProof Y N) {u : uniformOnInProof}
    (hu : ∀ᶠ i in (R.U : Filter ℕ), |(u i : ℝ)| * N i ≤ N' i) : R.BelowInProof (u • Y) N' := by
  refine FilterRealCondition.mono' h (Eventually.of_forall fun _ => measureReal_nonneg) (hu.mono fun i hi => ?_)
  refine measureReal_mono fun ω hω => ?_
  by_contra hle
  have hY : |(Y i ω : ℝ)| ≤ N i := not_lt.1 hle
  have hlt : N' i < |((u i * Y i ω : ℤ) : ℝ)| := hω
  rw [Int.cast_mul, abs_mul] at hlt
  exact absurd ((mul_le_mul_of_nonneg_left hY (abs_nonneg _)).trans hi) (not_le.2 hlt)

theorem expGt_4 {Z : submoduleProjectiveVarieties} {V : τ → submoduleProjectiveVarieties} (l : ∀ i, Loc (Z i)) (l' : ∀ β i, Loc (V β i)) (h : R.ProdRealCondition Z V)
    (β : τ) : R.FilterRealCondition fun i => fderivEqAdd (productUniformMeasure.map fun ω => (Z i ω, V β i ω)) ((productUniformMeasure.map (Z i)).prod (productUniformMeasure.map (V β i))) := by
  refine FilterRealCondition.mono h (fun _ => valueNonneg_27 _ _) fun i => ?_
  have := ciSupLeMapMeasureRealApplyLe (productUniformMeasure.map fun ω => (Z i ω, fun α => V α i ω)) ((productUniformMeasure.map (Z i)).prod (productUniformMeasure.map fun ω α => V α i ω))
    (Prod.map id fun x => x β)
  rwa [Measure.map_map Measurable.of_discrete ((measurableInProof (l i)).prodMk (measurableGt_2 (l' · i))),
    ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
    Measure.map_map Measurable.of_discrete (measurableGt_2 (l' · i))] at this

theorem addGtOneMul {Z : submoduleProjectiveVarieties} {z} {V : τ → submoduleProjectiveVarieties} (h : R.MeasureUniformOnCondition Z z) (l : ∀ β i, Loc (V β i))
    (hi : R.ProdRealCondition Z V) (u : uniformOnInProof) (β : τ) (hb : R.BelowInProof (u • V β) fun i => Real.exp (z i) / R.J i) :
    R.MeasureUniformOnCondition (Z + u • V β) z ∧ R.ProdRealCondition (Z + u • V β) V :=
  addGt_9 h l hi (fun i x => u i * x β) ⟨1, by simp only [one_mul]; exact hb⟩

theorem measureRealNonneg_2 {Z Z' : submoduleProjectiveVarieties} {z} (h : R.MeasureUniformOnCondition Z z) (l : ∀ i, Loc (Z' i)) (e : R.RealCondition_2 Z Z') :
    R.MeasureUniformOnCondition Z' z :=
  LocMeasureCondition_2.monoValueNonneg_2 h (fun _ => l) (monoValueNonneg_3 h.1 (fun _ => l) fun _ => e)

theorem realCondition_2 (V : submoduleProjectiveVarieties) {Z Z' : submoduleProjectiveVarieties} (e : R.RealCondition_2 Z Z') : R.RealCondition_2 (V + Z) (V + Z') :=
  FilterRealCondition.mono e (fun _ => measureReal_nonneg) fun i =>
    measureReal_mono fun ω hω hc => hω (congrArg (V i ω + ·) hc)

theorem finCasesInProof {X Y : submoduleProjectiveVarieties} {x y} (h : R.LocMeasureCondition_2 ![X, Y] ![x, y]) : R.LocMeasureCondition_2 ![Y, X] ![y, x] := by
  have := h.comp ⟨![1, 0], by decide⟩
  convert this using 1 <;> funext a <;> fin_cases a <;> rfl

theorem measureRealNonneg {Z : submoduleProjectiveVarieties} {z} {V : τ → submoduleProjectiveVarieties} (h : R.MeasureUniformOnCondition Z z) (l : ∀ β i, Loc (V β i))
    (hi : R.ProdRealCondition Z V) (β : τ) {v} (hvImpl : R.MeasureUniformOnCondition (V β) v) : R.LocMeasureCondition_2 ![Z, V β] ![z, v] :=
  IndexOfDiscreteTheory.optionFinCases_2 h hvImpl (hi.comp (h.1 ()) l fun _ _ x => x β)

theorem finInfLeExp {u : uniformOnInProof} (hu : ∀ i, 0 ≤ u i) {z : ℕ → ℕ → ℝ} {r : ℕ}
    (h : ∀ α < r, ∀ᶠ i in (R.U : Filter ℕ), R.J i * u i * Real.exp (z (α + 1) i) ≤ Real.exp (z α i)) :
    ∀ᶠ i in (R.U : Filter ℕ), |((u ^ r) i : ℝ)| * Real.exp (z r i) ≤ Real.exp (z 0 i) := by
  induction r with
  | zero => simp
  | succ r ih =>
    filter_upwards [ih fun α hα => h α (by omega), h r r.lt_succ_self, tendstoFilter.eventually_ge_atTop 1]
      with i h₁ h₂ hJImpl
    have h0 : (0 : ℝ) ≤ u i := by exact_mod_cast hu i
    have h₃ : u i * Real.exp (z (r + 1) i) ≤ Real.exp (z r i) := by
      refine le_trans ?_ h₂
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by positivity) hJImpl
    rw [Pi.pow_apply, Int.cast_pow, abs_of_nonneg (by positivity)] at h₁ ⊢
    rw [pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left h₃ (by positivity)).trans h₁

theorem finInfNonneg (𝔭 : valuationSubringInProof) (i : ℕ) : 0 ≤ 𝔭.finInf i := by
  cases 𝔭 <;> simp [valuationSubringInProof.finInf]

noncomputable abbrev zModGtSub (R : UltrafilterFilterAtTopUniformOnData) (i : ℕ) : ℝ := Real.log (2 * R.J i ^ 2 * R.P₀ i)

theorem oneLePowLeCeilLe {i : ℕ} (hJImpl : 1 ≤ R.J i) : (1 : ℝ) ≤ R.P₀ i := (one_le_pow₀ hJImpl).trans (Nat.le_ceil _)

theorem oneLePow_5 {i : ℕ} (hJImpl : 1 ≤ R.J i) : 1 ≤ 2 * R.J i ^ 2 * R.P₀ i :=
  one_le_mul_of_one_le_of_one_le (by nlinarith) (oneLePowLeCeilLe hJImpl)

theorem expEqPow_3 {i : ℕ} (hJImpl : 1 ≤ R.J i) : Real.exp (zModGtSub R i) = 2 * R.J i ^ 2 * R.P₀ i :=
  Real.exp_log (zero_lt_one.trans_le (oneLePow_5 hJImpl))

theorem tendstoGtFilter_2 : Tendsto (fun i => zModGtSub R i / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  have differentiableOnEqExp : Tendsto (fun i => 14 * (Real.log (R.J i) / R.J i)) (R.U : Filter ℕ) (𝓝 0) := by
    simpa using (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (tendstoFilter (R := R))).const_mul 14
  refine squeeze_zero' ?_ ?_ differentiableOnEqExp
  · filter_upwards [tendstoFilter.eventually_ge_atTop 1] with i hJImpl
    exact div_nonneg (Real.log_nonneg (oneLePow_5 hJImpl)) (zero_le_one.trans hJImpl)
  · filter_upwards [tendstoFilter.eventually_ge_atTop 2] with i hJImpl
    have hJ1 : 1 ≤ R.J i := one_le_two.trans hJImpl
    have hP : (R.P₀ i : ℝ) ≤ 2 * R.J i ^ 10 := by
      have := Nat.ceil_lt_add_one (zero_le_one.trans (one_le_pow₀ (n := 10) hJ1))
      have h1 := one_le_pow₀ (n := 10) hJ1
      rw [P₀]
      linarith
    have hle : 2 * R.J i ^ 2 * R.P₀ i ≤ R.J i ^ 14 :=
      calc 2 * R.J i ^ 2 * R.P₀ i ≤ R.J i * R.J i ^ 2 * (R.J i * R.J i ^ 10) := by
            gcongr
            exact hP.trans (by gcongr)
        _ = R.J i ^ 14 := by ring
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (zero_le_one.trans hJ1)
    refine (Real.log_le_log (zero_lt_one.trans_le (oneLePow_5 hJ1)) hle).trans_eq ?_
    rw [Real.log_pow]
    norm_num

theorem addGt_19 {z : ℕ → ℝ} (h : R.FilterLogCondition z) (k : ℕ) : R.FilterLogCondition fun i => z i + k * zModGtSub R i := by
  refine (tIdentity_2 ?_ h.valueNonneg_55.2 ?_).1
  · filter_upwards [h.1, tendstoFilter.eventually_ge_atTop 1] with i hi hJImpl
    exact hi.trans (le_add_of_nonneg_right (mul_nonneg k.cast_nonneg (Real.log_nonneg (oneLePow_5 hJImpl))))
  · simpa only [add_div, mul_div_assoc, mul_zero, add_zero] using h.tendstoGtAtTop_5.add (tendstoGtFilter_2.const_mul (k : ℝ))

variable {P : ℕ → ℕ}

theorem finInProof_4 (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subInProof i) : (valuationSubringInProof.fin P).SubringLamCondition R := by
  refine ⟨?_, ⟨11, ?_⟩, fun u hu => by cases hu⟩
  · filter_upwards [hP, tendstoFilter.eventually_ge_atTop 1] with i hi hJImpl using (R.primeLePow hi hJImpl).1.two_le
  · filter_upwards [hP, tendstoFilter.eventually_ge_atTop 2] with i hi hJImpl
    have hexpImpl : R.J i ≤ Real.exp (R.J i) := by linarith [Real.add_one_le_exp (R.J i)]
    calc |((coeffEqSupport (valuationSubringInProof.fin P).u i : ℤ) : ℝ)| = P i := by simp [valuationSubringInProof.u]
      _ ≤ 2 * R.J i ^ 10 := (R.primeLePow hi (one_le_two.trans     hJImpl)).2.2.1
      _ ≤ Real.exp (R.J i) * Real.exp (R.J i) ^ 10 := by        gcongr; exact hJImpl.trans hexpImpl
      _ = Real.exp (11 * R.J i) := by rw [← pow_succ',          ← Real.exp_nat_mul]; norm_num

theorem oneLeExp (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subInProof i) {z : ℕ → ℝ} (hz : R.FilterLogCondition z) (r : ℕ) :
    ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ P i ^ r ∧ R.J i * (P i ^ r : ℕ) ≤ Real.exp (z i) := by
  filter_upwards [hP, hz.1, tendstoFilter.eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp tendstoFilter).eventually_ge_atTop ((11 * r + 1 : ℕ) : ℝ)] with i hi hz hJImpl differentiableOnEqExp
  obtain ⟨hprime, -, hupImpl, -⟩ := R.primeLePow hi (one_le_two.trans hJImpl)
  have hpos : 0 < R.J i := two_pos.trans_le hJImpl
  refine ⟨Nat.one_le_pow _ _ hprime.pos, ?_⟩
  calc R.J i * (P i ^ r : ℕ) = R.J i * (P i : ℝ) ^ r := by rw [Nat.cast_pow]
    _ ≤ R.J i * (R.J i * R.J i ^ 10) ^ r := by gcongr; exact hupImpl.trans (by gcongr)
    _ = R.J i ^ (11 * r + 1) := by ring
    _ = Real.exp ((11 * r + 1 : ℕ) * Real.log (R.J i)) := by rw [Real.exp_nat_mul, Real.exp_log hpos]
    _ ≤ Real.exp (Real.log (R.J i) ^ 2) := by
      rw [sq]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right differentiableOnEqExp (Real.log_nonneg (one_le_two.trans hJImpl)))
    _ ≤ Real.exp (z i) := Real.exp_le_exp.2 hz

def adjoinRootMaximalIdeal (Q : ℕ → ℕ) (X X₂ : submoduleProjectiveVarieties) : submoduleProjectiveVarieties := fun i ω => (X₂ i ω - X i ω) / Q i

theorem locInProof_20 (Q : ℕ → ℕ) {X X₂ : submoduleProjectiveVarieties} (l : ∀ i, Loc (X i)) (l₂ : ∀ i, Loc (X₂ i)) (i : ℕ) :
    Loc (adjoinRootMaximalIdeal Q X X₂ i) :=
  ((l i).evalEqZero (l₂ i)).comp fun c => (c.2 - c.1) / (Q i : ℤ)

theorem realCondition {Q : ℕ → ℕ} {X X₂ : submoduleProjectiveVarieties} (h : R.RealZMODCondition Q X X₂) : R.RealCondition_2 X₂ (X + coeffEqSupport Q • adjoinRootMaximalIdeal Q X X₂) := by
  refine FilterRealCondition.mono h (fun _ => measureReal_nonneg) fun i => measureReal_mono fun ω hω hc => hω ?_
  change X₂ i ω = X i ω + Q i * ((X₂ i ω - X i ω) / Q i)
  rw [Int.mul_ediv_cancel' hc.dvd, add_sub_cancel]

theorem belowInProof_6 (Q : ℕ → ℕ) {X X₂ : submoduleProjectiveVarieties} {z} (h : R.MeasureUniformOnCondition X z) (h₂ : R.MeasureUniformOnCondition X₂ z) {N : ℕ → ℝ}
    (hN : ∀ᶠ i in (R.U : Filter ℕ), 2 * Real.exp (z i) ≤ N i) : R.BelowInProof (adjoinRootMaximalIdeal Q X X₂) N := by
  refine FilterRealCondition.mono' (FilterRealCondition.add h.finitePlaceEqFinrank h₂.finitePlaceEqFinrank) (Eventually.of_forall fun _ => measureReal_nonneg)
    (hN.mono fun i hi => ?_)
  refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hc
  have hq : |(adjoinRootMaximalIdeal Q X X₂ i ω : ℝ)| ≤ |(X₂ i ω : ℝ) - X i ω| := by
    exact_mod_cast Int.abs_ediv_le_abs (X₂ i ω - X i ω) (Q i)
  have hlt : N i < |(adjoinRootMaximalIdeal Q X X₂ i ω : ℝ)| := hω
  linarith [abs_sub (X₂ i ω : ℝ) (X i ω), hc.1, hc.2]

end ArithmeticProofFramework.Ultralimits.ProbabilityTheoryMeasurableIdTheory
