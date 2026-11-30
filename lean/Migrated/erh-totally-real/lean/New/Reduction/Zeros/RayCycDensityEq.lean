import New.Reduction.Zeros.SplitTentLower
import New.Reduction.Zeros.SplitPrimeWindows

/-!
# The ray-cyclotomic density is the reciprocal of the field degree

`rayCycDensity B hm M` is defined as the share of principal pairs among the pairs of a character
of the ray class group of modulus `m` and a Dirichlet character modulo `M`. Let `J` be a number
field such that

* the split-prime tent sum of `J` is the ideal-theoretic sum `t14SplitPrimeIdealSum B hm M` for
  all large centres, and
* beyond some `N₀`, a rational prime with one unramified factor of degree one in `J` splits
  completely in `J`.

Then `rayCycDensity B hm M * [J : ℚ] = [B : ℚ]`. The proof compares two asymptotic formulas for
`[J : ℚ] · levelSplitTent J V`: the count over the base `B` (`abs_t14SplitPrimeIdealSum_sub_le`)
and the count of the primes of degree one of `J` itself (`finrank_mul_levelSplitTent_le`,
`finrank_mul_levelSplitTent_ge`).
-/

noncomputable section

open Complex Real Set Filter NumberField Finset Topology
open scoped Classical

namespace New

/-- A function within `A (V + 1) e^{θ V}` of `L e^V`, `θ < 1`, is asymptotic to `L e^V`. -/
lemma tendsto_div_exp_of_eventually_abs_sub_le {F : ℝ → ℝ} {L A θ : ℝ} (hθ : θ < 1)
    (h : ∀ᶠ V in atTop, |F V - L * Real.exp V| ≤ A * (V + 1) * Real.exp (θ * V)) :
    Tendsto (fun V ↦ F V / Real.exp V) atTop (𝓝 L) := by
  have hgap : 0 < 1 - θ := by linarith
  have hsmall : Tendsto (fun V : ℝ ↦ A * (V + 1) * Real.exp (-((1 - θ) * V))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun V : ℝ ↦ V * Real.exp (-((1 - θ) * V))) atTop (𝓝 0) := by
      have := (isLittleO_pow_exp_pos_mul_atTop 1 hgap).tendsto_div_nhds_zero
      refine this.congr fun V ↦ ?_
      rw [pow_one, Real.exp_neg, div_eq_mul_inv]
    have h2 : Tendsto (fun V : ℝ ↦ Real.exp (-((1 - θ) * V))) atTop (𝓝 0) := by
      have := (isLittleO_pow_exp_pos_mul_atTop 0 hgap).tendsto_div_nhds_zero
      refine this.congr fun V ↦ ?_
      rw [pow_zero, Real.exp_neg, one_div]
    have h3 := (h1.add h2).const_mul A
    rw [add_zero, mul_zero] at h3
    refine h3.congr fun V ↦ ?_
    ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun V ↦ norm_nonneg _) ?_ hsmall
  filter_upwards [h] with V hV
  have hpos := Real.exp_pos V
  rw [Real.norm_eq_abs, show F V / Real.exp V - L = (F V - L * Real.exp V) / Real.exp V by
    field_simp, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  calc |F V - L * Real.exp V| ≤ A * (V + 1) * Real.exp (θ * V) := hV
    _ = A * (V + 1) * Real.exp (-((1 - θ) * V)) * Real.exp V := by
        rw [mul_assoc (A * (V + 1)), ← Real.exp_add]
        congr 2
        ring

/-- The value of the tent kernel at `1` is the tent constant. -/
lemma tentKernel_one_eighth_one_re : (tentKernel (1 / 8) 1).re = levelTentConstant := by
  rw [tentKernel, levelTentConstant]
  have : (Complex.exp (((1 / 8 : ℝ) : ℂ) * 1) - 1) ^ 2 / (((1 / 8 : ℝ) : ℂ) * 1 ^ 2) =
      ((8 * (Real.exp (1 / 8) - 1) ^ 2 : ℝ) : ℂ) := by
    rw [mul_one, one_pow, mul_one, ← Complex.ofReal_exp]
    push_cast
    field_simp
  rw [this, Complex.ofReal_re]

/-- **The density identity.** -/
theorem rayCycDensity_mul_finrank_eq (B : Type) [Field B] [NumberField B] [IsGalois ℚ B]
    {m_q : Ideal (𝓞 B)} (hm_q : m_q ≠ ⊥) (M : ℕ) [NeZero M]
    (J : Type) [Field J] [NumberField J] (N₀ : ℕ)
    (hdeg : ∀ p : ℕ, p.Prime → N₀ < p →
      (∃ w : FinPlace J, (p : 𝓞 J) ∈ w.asIdeal ∧ w.q = p ∧ (p : 𝓞 J) ∉ w.asIdeal ^ 2) →
        SplitsCompletely J p)
    (heq : ∀ᶠ V in atTop, levelSplitTent J V = t14SplitPrimeIdealSum B hm_q M (Real.exp V)) :
    rayCycDensity B hm_q M * (Module.finrank ℚ J : ℝ) = (Module.finrank ℚ B : ℝ) := by
  set dJ : ℝ := (Module.finrank ℚ J : ℝ)
  set dB : ℝ := (Module.finrank ℚ B : ℝ)
  have hdJ : 0 < dJ := Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := J))
  have hdB : 0 < dB := Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := B))
  set c : ℝ := levelTentConstant
  have hc : 0 < c := by
    have : (1 : ℝ) / 8 ≤ levelTentConstant := by
      unfold levelTentConstant
      have h := Real.add_one_le_exp (1 / 8 : ℝ)
      nlinarith only [h, sq_nonneg (Real.exp (1 / 8) - 1 - 1 / 8)]
    linarith
  set F : ℝ → ℝ := fun V ↦ dJ * levelSplitTent J V
  -- the count over `J`
  obtain ⟨Cu, hCu, hupper⟩ := finrank_mul_levelSplitTent_le J
  obtain ⟨Cl, hCl, hlower⟩ := finrank_mul_levelSplitTent_ge J N₀ hdeg
  have hJ : Tendsto (fun V ↦ F V / Real.exp V) atTop (𝓝 c) := by
    refine tendsto_div_exp_of_eventually_abs_sub_le (A := Cu + Cl) (θ := 125 / 128)
      (by norm_num) ?_
    have hN : ∀ᶠ V : ℝ in atTop, (N₀ : ℝ) ≤ Real.exp V :=
      Real.tendsto_exp_atTop.eventually_ge_atTop _
    have hD : ∀ᶠ V : ℝ in atTop, ((NumberField.discr J).natAbs : ℝ) ≤ Real.exp V :=
      Real.tendsto_exp_atTop.eventually_ge_atTop _
    filter_upwards [eventually_ge_atTop (1 : ℝ), hN, hD] with V hV hN hD
    have h1 := hupper V hV
    have h2 := hlower V hV hN hD
    have hpos : 0 ≤ (V + 1) * Real.exp (125 / 128 * V) := by positivity
    rw [abs_le]
    constructor
    · change -((Cu + Cl) * (V + 1) * Real.exp (125 / 128 * V)) ≤
        dJ * levelSplitTent J V - c * Real.exp V
      nlinarith
    · change dJ * levelSplitTent J V - c * Real.exp V ≤
        (Cu + Cl) * (V + 1) * Real.exp (125 / 128 * V)
      nlinarith
  -- the count over `B`
  obtain ⟨CB, hCB, hcount⟩ := abs_t14SplitPrimeIdealSum_sub_le B
  set ρ : ℝ := rayCycDensity B hm_q M
  set L₀ : ℝ := 1 + Real.log ((m_q.absNorm : ℝ) * (M : ℝ))
  set D₀ : ℝ := Real.log (NumberField.discr B).natAbs
  have hD₀ : 0 ≤ D₀ :=
    Real.log_nonneg (by exact_mod_cast Int.natAbs_pos.mpr (NumberField.discr_ne_zero B))
  set A₂ : ℝ := CB * |L₀| + 2 + D₀
  have hB : Tendsto (fun V ↦ F V / Real.exp V) atTop (𝓝 (dJ * (ρ * c / dB))) := by
    refine tendsto_div_exp_of_eventually_abs_sub_le (A := dJ * A₂) (θ := 127 / 128)
      (by norm_num) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ), heq] with V hV hVeq
    have hX1 : (1 : ℝ) ≤ Real.exp V := Real.one_le_exp (by linarith)
    have h1 := hcount hm_q M hX1
    rw [tentKernel_one_eighth_one_re] at h1
    have hE : Real.exp V ^ (63 / 64 : ℝ) = Real.exp (63 / 64 * V) := by
      rw [← Real.exp_mul]; congr 1; ring
    have he1 : Real.exp (63 / 64 * V) ≤ Real.exp (127 / 128 * V) :=
      Real.exp_le_exp.mpr (by linarith)
    have he2 : Real.exp (V / 2) ≤ Real.exp (127 / 128 * V) :=
      Real.exp_le_exp.mpr (by linarith)
    have he3 : (1 : ℝ) ≤ Real.exp (127 / 128 * V) := Real.one_le_exp (by linarith)
    have hsq : Real.sqrt (2 * Real.exp V) * Real.log (2 * Real.exp V) ≤
        2 * ((V + 1) * Real.exp (127 / 128 * V)) := by
      have hs1 : Real.sqrt (2 * Real.exp V) ≤ 2 * Real.exp (V / 2) := by
        rw [Real.sqrt_le_left (by positivity)]
        have : (2 * Real.exp (V / 2)) ^ 2 = 4 * Real.exp V := by
          rw [mul_pow, ← Real.exp_nat_mul]
          have h2 : ((2 : ℕ) : ℝ) * (V / 2) = V := by push_cast; ring
          rw [h2]
          norm_num
        rw [this]
        have := Real.exp_pos V
        linarith
      have hs2 : Real.log (2 * Real.exp V) ≤ V + 1 := by
        rw [Real.log_mul (by norm_num) (Real.exp_pos V).ne', Real.log_exp]
        have := Real.log_two_lt_d9
        linarith
      have hs3 : 0 ≤ Real.log (2 * Real.exp V) := Real.log_nonneg (by linarith)
      calc Real.sqrt (2 * Real.exp V) * Real.log (2 * Real.exp V)
          ≤ (2 * Real.exp (V / 2)) * (V + 1) :=
            mul_le_mul hs1 hs2 hs3 (by positivity)
        _ ≤ (2 * Real.exp (127 / 128 * V)) * (V + 1) := by gcongr
        _ = 2 * ((V + 1) * Real.exp (127 / 128 * V)) := by ring
    have hV1 : (1 : ℝ) ≤ V + 1 := by linarith
    have hT : |t14SplitPrimeIdealSum B hm_q M (Real.exp V) - ρ * c * Real.exp V / dB| ≤
        A₂ * ((V + 1) * Real.exp (127 / 128 * V)) := by
      refine h1.trans ?_
      rw [hE]
      have t1 : CB * Real.exp (63 / 64 * V) * L₀ ≤
          CB * |L₀| * ((V + 1) * Real.exp (127 / 128 * V)) := by
        calc CB * Real.exp (63 / 64 * V) * L₀ ≤ CB * Real.exp (63 / 64 * V) * |L₀| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
          _ ≤ CB * (1 * Real.exp (127 / 128 * V)) * |L₀| := by
              rw [one_mul]; gcongr
          _ ≤ CB * ((V + 1) * Real.exp (127 / 128 * V)) * |L₀| := by gcongr
          _ = CB * |L₀| * ((V + 1) * Real.exp (127 / 128 * V)) := by ring
      have t3 : D₀ ≤ D₀ * ((V + 1) * Real.exp (127 / 128 * V)) := by
        have : (1 : ℝ) ≤ (V + 1) * Real.exp (127 / 128 * V) := by nlinarith
        nlinarith
      change _ ≤ (CB * |L₀| + 2 + D₀) * ((V + 1) * Real.exp (127 / 128 * V))
      linarith
    change |dJ * levelSplitTent J V - dJ * (ρ * c / dB) * Real.exp V| ≤ _
    rw [hVeq, show dJ * t14SplitPrimeIdealSum B hm_q M (Real.exp V) -
        dJ * (ρ * c / dB) * Real.exp V =
        dJ * (t14SplitPrimeIdealSum B hm_q M (Real.exp V) - ρ * c * Real.exp V / dB) by ring,
      abs_mul, abs_of_pos hdJ]
    calc dJ * |t14SplitPrimeIdealSum B hm_q M (Real.exp V) - ρ * c * Real.exp V / dB|
        ≤ dJ * (A₂ * ((V + 1) * Real.exp (127 / 128 * V))) :=
          mul_le_mul_of_nonneg_left hT hdJ.le
      _ = dJ * A₂ * (V + 1) * Real.exp (127 / 128 * V) := by ring
  have huniq := tendsto_nhds_unique hJ hB
  -- `c = dJ * (ρ * c / dB)` with `c > 0`
  have : c * dB = dJ * ρ * c := by
    have h : c * dB = dJ * (ρ * c / dB) * dB := congrArg (fun z ↦ z * dB) huniq
    rw [h]
    field_simp
  have h2 : dB = dJ * ρ := by
    have := mul_right_cancel₀ hc.ne' (by linarith : dB * c = dJ * ρ * c)
    exact this
  linarith

end New

end
